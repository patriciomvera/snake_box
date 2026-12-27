import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1724140 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 10469212167) (lf 286725) (lf 286725)) (lf 59926672416811) (lf 6241787981) (lf 13503584176538449985582)) (node (node (lf 13825851536) (lf 105564659515436) (lf 13825851536) (lf 13825851536)) (lf 7084346957107568115856) (lf 1827033) (lf 208915598884972)) (node (node (lf 51129505521685) (lf 13422420040) (lf 51129505521685) (lf 51129505521685)) (lf 103916399665325) (lf 140202833862875) (lf 3408153)) (node (lf 29140078338053) (lf 1859779) (lf 1044962122311188646) (lf 3293515))) (node (node (node (lf 4630814725) (lf 11543085080) (lf 4630814725) (lf 4630814725)) (lf 130304812884133) (lf 663631) (lf 130857454665904)) (node (node (lf 1812111379) (lf 109963242962996) (lf 1812111379) (lf 1812111379)) (lf 169328347856916) (lf 6107586587) (lf 69826438225983)) (node (node (lf 4228128799) (lf 16912449615) (lf 4228128799) (lf 4228128799)) (lf 7084401006900703232156) (lf 1013431976714764496) (lf 3326247)) (node (lf 125906229436549) (lf 125907840311429) (lf 15638241449) (lf 3277149))) (node (node (node (lf 40133852209157) (lf 94568469331996) (lf 40133852209157) (lf 40133852209157)) (lf 91277957943850287122169894) (lf 123709085556881) (lf 1859795)) (node (node (lf 29139004465157) (lf 123157785346106) (lf 29139004465157) (lf 29139004465157)) (lf 1515687) (lf 68725987057741) (lf 3187075)) (node (node (lf 53330676293649) (lf 138553901154406) (lf 53330676293649) (lf 53330676293649)) (lf 12953575599) (lf 8634112179769926238370) (lf 3375413)) (node (lf 22542605918217) (lf 12101424440460528091144) (lf 9224444023324234498218) (lf 3424613))) (node (node (node (lf 9887797121270329483268) (lf 98967321215016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11215841098488869093392) (lf 1531274456545771588) (lf 8523833451)) (node (node (lf 153933305774088) (lf 13422362691) (lf 153933305774088) (lf 153933305774088)) (lf 11585104749883086422042) (lf 139103322218701) (lf 3227913)) (node (lf 11476983971) (lf 106115691421881) (lf 1044961022799544484) (lf 3547567)) (node (lf 32438613270563) (lf 745551) (lf 16980484325) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 12482723847) (lf 1335429) (lf 1335429)) (lf 11068262641749675245580) (lf 5167947789) (lf 17114718383)) (node (node (lf 3288473609) (lf 11543371820) (lf 3288473609) (lf 3288473609)) (lf 3557187603) (lf 14564368585) (lf 139105067180253)) (node (node (lf 88521223397525) (lf 125357748158536) (lf 88521223397525) (lf 88521223397525)) (lf 139100906021037) (lf 1843297) (lf 3522841)) (node (lf 95119098552483) (lf 55531042054213) (lf 57731273498697) (lf 3260753))) (node (node (node (lf 13221568645) (lf 548888) (lf 13221568645) (lf 13221568645)) (lf 8707709976289488486540) (lf 1712335) (lf 974931)) (node (node (lf 10109185075051814354963) (lf 123157382692916) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 103916265447589) (lf 14832853147) (lf 14093884496544365527102)) (node (node (lf 1318945) (lf 123159530176596) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 1013430876934635680) (lf 3457321)) (node (lf 1368103) (lf 8412670170696942895236) (lf 15638012073) (lf 3277151))) (node (node (node (lf 40134926016521) (lf 10469531676) (lf 40134926016521) (lf 40134926016521)) (lf 11745452199) (lf 15101206673) (lf 8523800679)) (node (node (lf 83417800140907063963435012) (lf 139650460008506) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1515701) (lf 68725718491165) (lf 3260675)) (node (lf 123708011454609) (lf 17114325179) (lf 59930430971941) (lf 3506485)) (node (lf 10920688686960707141640) (lf 128106595147973) (lf 68726792478765) (lf 3359079))) (node (node (node (lf 112710479126669) (lf 13087604776) (lf 112710479126669) (lf 112710479126669)) (lf 106114751783081) (lf 1531274456545656852) (lf 17114833147)) (node (node (lf 32437673631771) (lf 14227767363) (lf 32437673631771) (lf 32437673631771)) (lf 138001528610971) (lf 121510330736797) (lf 3244301)) (node (lf 1351717) (lf 869299194305118384) (lf 61029808136231) (lf 3227975)) (node (lf 10994736881380184383522) (lf 1695949) (lf 16980484269) (lf 3416479)))) (node (node (node (node (lf 1089541) (lf 14227767303) (lf 1089541) (lf 1089541)) (lf 97318390292645) (lf 14832771277) (lf 16040960209)) (node (node (lf 10805715085) (lf 125355869110316) (lf 10805715085) (lf 10805715085)) (lf 12148170915) (lf 15101272277) (lf 139105000063196)) (node (node (lf 103914654638229) (lf 14227767375) (lf 103914654638229) (lf 103914654638229)) (lf 139101174472885) (lf 12986944728738600452128) (lf 3326235)) (node (lf 125906229436579) (lf 97926090784102505085681668) (lf 15638257893) (lf 3375445))) (node (node (node (lf 11074183301) (lf 1695768) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 1712209) (lf 1007667)) (node (node (lf 46730922074131) (lf 139650057355316) (lf 46730922074131) (lf 46730922074131)) (lf 846777897163571364) (lf 53332555817045) (lf 140204578693311)) (node (node (lf 53330676293663) (lf 139652204838996) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956079) (lf 6778806307) (lf 3309867)) (node (lf 10847144907794593103878) (lf 12027736546106338197510) (lf 7315742763) (lf 3408225))) (node (node (node (lf 110512261111941) (lf 13892812828) (lf 110512261111941) (lf 110512261111941)) (lf 16040452263) (lf 5704933395) (lf 1769656)) (node (node (lf 117110136283269) (lf 12885549120) (lf 117110136283269) (lf 117110136283269)) (lf 106115288703145) (lf 139103322218715) (lf 3350935)) (node (lf 123158188531856) (lf 1581121) (lf 13134568224772871192612) (lf 3277119)) (node (lf 10920940892388331929608) (lf 128107668971721) (lf 68726792233005) (lf 3162479))) (node (node (node (lf 647185) (lf 116559507521576) (lf 647185) (lf 647185)) (lf 97318390276241) (lf 119311307415701) (lf 17114816747)) (node (node (lf 10404368998033204142098) (lf 15301640259) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9224227824150620029082) (lf 9298167940976811278492) (lf 3244303)) (node (lf 29140078338083) (lf 869298094524989600) (lf 108203214755541699262988326) (lf 3424585)) (node (lf 102815948431523) (lf 1794255) (lf 130307497500845) (lf 3539325)))) (node (node (node (node (lf 4630585349) (lf 16912449543) (lf 4630585349) (lf 4630585349)) (lf 130304812884139) (lf 15906611405) (lf 15906709681)) (node (node (lf 11879587985) (lf 102266661453876) (lf 11879587985) (lf 11879587985)) (lf 1482805) (lf 6376104027) (lf 139104060407996)) (node (node (lf 8117414157133615939724) (lf 15301640271) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103915996946589) (lf 123710025212121) (lf 3522845)) (node (lf 125905424130181) (lf 125908377215173) (lf 15638257865) (lf 3490133))) (node (node (node (lf 319495) (lf 15435874328) (lf 319495) (lf 319495)) (lf 7449468971) (lf 12396644407632502292496) (lf 13651140118577370775602)) (node (node (lf 46731190542357) (lf 109963645616186) (lf 46731190542357) (lf 46731190542357)) (lf 846777897163456660) (lf 68725718605853) (lf 140204511576254)) (node (node (lf 53330676293661) (lf 139653010145376) (lf 53330676293661) (lf 53330676293661)) (lf 11732696719070832476190) (lf 15369789603) (lf 3522861)) (node (lf 15503515811) (lf 40136939708425) (lf 16846266603) (lf 3514795))) (node (node (node (lf 1155085) (lf 126454307012636) (lf 1155085) (lf 1155085)) (lf 35737416605737) (lf 1794259) (lf 8523849851)) (node (node (lf 116560313360516) (lf 125357211287616) (lf 116560313360516) (lf 116560313360516)) (lf 1531963) (lf 139103053766813) (lf 3482023)) (node (lf 11208532131) (lf 175926223028256) (lf 130307766132933) (lf 3440961)) (node (lf 8560118009301034123400) (lf 8560262142083443753096) (lf 16980484331) (lf 3359091))) (node (node (node (lf 9961593105864873607174) (lf 138549740404776) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879686289) (lf 990909030104334484) (lf 16846119099)) (node (node (lf 14631256219) (lf 16912449603) (lf 14631256219) (lf 14631256219)) (lf 106115557187765) (lf 69825498701855) (lf 3457297)) (node (lf 55528357437477) (lf 811075) (lf 131407277777095) (lf 3162443)) (node (lf 1053937981860438178) (lf 1925339) (lf 69826438324327) (lf 3473791))))) (node (node (node (node (node (lf 548869) (lf 11274616839) (lf 548869) (lf 548869)) (lf 26941055082509) (lf 7315529805) (lf 16040943847)) (node (node (lf 1187857) (lf 11543273516) (lf 1187857) (lf 1187857)) (lf 1466419) (lf 1777863) (lf 208915598884956)) (node (node (lf 10477894764999764770828) (lf 13893173320) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 103916399665309) (lf 17114603743) (lf 3424537)) (node (lf 55528894341157) (lf 1613893) (lf 1071984270166769830) (lf 3342667))) (node (node (node (lf 78582687194285503361908741) (lf 12080021528) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 6936768500368374268044) (lf 647239) (lf 129757943038128)) (node (node (lf 3422724115) (lf 12080242740) (lf 3422724115) (lf 3422724115)) (lf 1387137825643986964) (lf 104576584825608357357961242) (lf 14093884496544902529118)) (node (node (lf 4228112411) (lf 16913129596) (lf 4228112411) (lf 4228112411)) (lf 9298023808194401697948) (lf 1013431976714764448) (lf 3375401)) (node (lf 6641602578041397330052) (lf 125908377182341) (lf 128108474212521) (lf 3342685))) (node (node (node (lf 40134925950981) (lf 98966515908636) (lf 40134925950981) (lf 40134925950981)) (lf 11879702695) (lf 14027432081) (lf 1859763)) (node (node (lf 46731190509573) (lf 125356808634426) (lf 46731190509573) (lf 46731190509573)) (lf 104465954128038) (lf 68725987057693) (lf 3195139)) (node (node (lf 106113677893777) (lf 139653412798566) (lf 106113677893777) (lf 106113677893777)) (lf 17114341567) (lf 1876069) (lf 3391797)) (node (lf 26940786663433) (lf 12101532526851584983048) (lf 1941613) (lf 3457381))) (node (node (node (lf 9887797121271134789636) (lf 102265856147496) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 97318524526761) (lf 1531274456545771540) (lf 8523833403)) (node (node (lf 153933775577096) (lf 13423370312) (lf 153933775577096) (lf 153933775577096)) (lf 103916399648939) (lf 123709890863261) (lf 3326217)) (node (lf 15235080355) (lf 106115691421873) (lf 1062975421309026468) (lf 3178821)) (node (lf 58826892337187) (lf 876623) (lf 15906676941) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 12885426183) (lf 1597573) (lf 1597573)) (lf 11068532859376786292772) (lf 7315628109) (lf 140203773485231)) (node (node (lf 5435957257) (lf 13892943916) (lf 5435957257) (lf 5435957257)) (lf 3959840803) (lf 1777877) (lf 139105067180221)) (node (node (lf 121506840682651) (lf 126457259802696) (lf 121506840682651) (lf 121506840682651)) (lf 139100906021021) (lf 53332690051153) (lf 3195163)) (node (lf 99517145063587) (lf 55530236715013) (lf 57731273498665) (lf 3342673))) (node (node (node (lf 10000375941) (lf 1597464) (lf 10000375941) (lf 10000375941)) (lf 8707709974640019669132) (lf 1695943) (lf 974899)) (node (node (lf 1220629) (lf 125356405981236) (lf 1220629) (lf 1220629)) (lf 103916265447573) (lf 16846151899) (lf 14093884494345342271550)) (node (node (lf 18144022470681) (lf 125358553464916) (lf 18144022470681) (lf 18144022470681)) (lf 35738356244527) (lf 1859683) (lf 3506473)) (node (lf 56627600613411) (lf 8412670172895966150788) (lf 1925227) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 13087506460) (lf 40134926082057) (lf 40134926082057)) (lf 12819226795) (lf 8265082710607389065360) (lf 15638143161)) (node (node (lf 99516339626117) (lf 12885450816) (lf 99516339626117) (lf 99516339626117)) (lf 12953526441) (lf 105180088500219139439820828) (lf 3285391)) (node (lf 105563922071696) (lf 140200551866543) (lf 13134568226422340206660) (lf 3522869)) (node (lf 10920940892388331929636) (lf 119311039013063) (lf 68726792429645) (lf 3457383))) (node (node (node (lf 112711552868493) (lf 109962437656616) (lf 112711552868493) (lf 112711552868493)) (lf 11879702697) (lf 119311307530437) (lf 16980599019)) (node (node (lf 32437539397651) (lf 14228676692) (lf 32437539397651) (lf 32437539397651)) (lf 138001260044443) (lf 139103053717661) (lf 3326221)) (node (lf 24741763391523) (lf 869299194305118368) (lf 65427854647335) (lf 3342663)) (node (lf 10994736881380318601250) (lf 1679555) (lf 15906480301) (lf 3441021)))) (node (node (node (node (lf 872488965) (lf 15033171975) (lf 872488965) (lf 872488965)) (lf 130304007577771) (lf 14832738501) (lf 16040927441)) (node (node (lf 14026940557) (lf 126455380754476) (lf 14026940557) (lf 14026940557)) (lf 1532083) (lf 14564368585) (lf 139105000063164)) (node (node (lf 121508719730837) (lf 14228774996) (lf 121508719730837) (lf 121508719730837)) (lf 106115557073053) (lf 1585320401457348640) (lf 3391773)) (node (lf 99517413531813) (lf 117111747322053) (lf 15638257893) (lf 3391829))) (node (node (node (lf 13221666949) (lf 14227767320) (lf 13221666949) (lf 13221666949)) (lf 4228259887) (lf 53331750395977) (lf 811091)) (node (node (lf 29139004465171) (lf 105565599039546) (lf 29139004465171) (lf 29139004465171)) (lf 846777897163571348) (lf 68725987057755) (lf 140203773386943)) (node (node (lf 35736342732825) (lf 125359358771296) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956063) (lf 7181492323) (lf 3391789)) (node (lf 11342766243) (lf 15503794375) (lf 7449960491) (lf 3440993))) (node (node (node (lf 92368641532036) (lf 116558702215196) (lf 92368641532036) (lf 92368641532036)) (lf 1450033) (lf 12470404363979179180050) (lf 15571026104)) (node (node (lf 98966516703364) (lf 13893107776) (lf 98966516703364) (lf 98966516703364)) (lf 12953526453) (lf 123709890977949) (lf 3391749)) (node (lf 1335331) (lf 35738356162593) (lf 13134568226422339960868) (lf 3350935)) (node (lf 10920940892388331913224) (lf 8560262142083443769540) (lf 13429720636300764741676) (lf 3211631))) (node (node (node (lf 253959) (lf 123156577386536) (lf 253959) (lf 253959)) (lf 11879686313) (lf 990910679573217476) (lf 17114816731)) (node (node (lf 10404369013426501148690) (lf 15302418532) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9224227824150619963546) (lf 9298154428528259072156) (lf 3260687)) (node (lf 55528894275619) (lf 565315) (lf 108203214782563847118569510) (lf 3457353)) (node (lf 129205167038635) (lf 1925327) (lf 139104127393965) (lf 3359103)))) (node (node (node (node (lf 4630618117) (lf 17046683655) (lf 4630618117) (lf 4630618117)) (lf 103915728511141) (lf 14832738445) (lf 130857723298000)) (node (node (lf 14027071633) (lf 105565196386356) (lf 14027071633) (lf 14027071633)) (lf 29140480991253) (lf 6241869907) (lf 2089087)) (node (node (lf 8117414155484147122316) (lf 15302516836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 139100905971885) (lf 123710025212113) (lf 3359011)) (node (lf 99517413499013) (lf 117111478853765) (lf 15638257833) (lf 3539285))) (node (node (node (lf 581639) (lf 16912449560) (lf 581639) (lf 581639)) (lf 4228243495) (lf 123709085556937) (lf 2056419)) (node (node (lf 29138736029701) (lf 12482895930) (lf 29138736029701) (lf 29138736029701)) (lf 1515699) (lf 53332555767885) (lf 140203706269886)) (node (node (lf 35736342700049) (lf 126459138850916) (lf 35736342700049) (lf 35736342700049)) (lf 12953575611) (lf 15772475619) (lf 3457327)) (node (lf 1035923583082487970) (lf 44535120437257) (lf 16040943843) (lf 3539297))) (node (node (node (lf 24740957921293) (lf 138548935098396) (lf 24740957921293) (lf 24740957921293)) (lf 26941055115281) (lf 1744981) (lf 8389615723)) (node (node (lf 1261025489527668744) (lf 126456722931776) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 11585104751532957909034) (lf 123709890928845) (lf 3514795)) (node (lf 11476967587) (lf 1441187619047604256) (lf 130307766132901) (lf 3473729)) (node (lf 8560118009301034107016) (lf 647245) (lf 15906726061) (lf 3539315))) (node (node (node (lf 1433745) (lf 139649252048936) (lf 1433745) (lf 1433745)) (lf 106114751733905) (lf 990910679573102740) (lf 9372081034554964132026)) (node (node (lf 1286173) (lf 16913031292) (lf 1286173) (lf 1286173)) (lf 106115557187757) (lf 12913153249393756454942) (lf 3490067)) (node (lf 29139809902597) (lf 1614019) (lf 131407277777063) (lf 3195211)) (node (lf 1053944579064430763) (lf 1053962173398220994) (lf 69826438324271) (lf 3506559))))) (node (node (node (node (node (lf 548899) (lf 11543085063) (lf 548899) (lf 548899)) (lf 59926672416805) (lf 6241755205) (lf 17114718443)) (node (node (lf 1140957193) (lf 13087637548) (lf 1140957193) (lf 1140957193)) (lf 3959857203) (lf 122060287918278) (lf 1711436586065690716)) (node (node (lf 10478164982626875818004) (lf 116561655005256) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 139100906021045) (lf 17114587355) (lf 3473689)) (node (lf 55528894275589) (lf 46734412161093) (lf 1071983720075411622) (lf 3178833))) (node (node (node (lf 10000343173) (lf 12482723864) (lf 10000343173) (lf 10000343173)) (lf 8707709976289488486564) (lf 778319) (lf 1007735)) (node (node (lf 3422773267) (lf 13893009460) (lf 3422773267) (lf 3422773267)) (lf 1387137825643986964) (lf 14967087323) (lf 14093884496544902529086)) (node (node (lf 6375596059) (lf 17046683727) (lf 6375596059) (lf 6375596059)) (lf 9298023808194401632412) (lf 1013431976714698912) (lf 3408169)) (node (lf 8412490009117514285188) (lf 7822338331541218279556) (lf 1908937) (lf 3211615))) (node (node (node (lf 22541666230281) (lf 102265050841116) (lf 22541666230281) (lf 22541666230281)) (lf 12819243183) (lf 15101206729) (lf 1728691)) (node (node (lf 46732801187861) (lf 126456320278586) (lf 46732801187861) (lf 46732801187861)) (lf 12953526453) (lf 68725718556749) (lf 3227907)) (node (node (lf 123705863938193) (lf 139654889193596) (lf 123705863938193) (lf 123705863938193)) (lf 140200686117039) (lf 59930162520133) (lf 3424565)) (node (lf 26940786647049) (lf 12101532530700077023240) (lf 68726792478821) (lf 3506533))) (node (node (node (lf 95117487743109) (lf 105564391079976) (lf 95117487743109) (lf 95117487743109)) (lf 106114751783085) (lf 1531270608053633044) (lf 8255266875)) (node (node (lf 1261025489527668744) (lf 1597519) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 138001394393259) (lf 139103322218653) (lf 3178765)) (node (lf 15235113123) (lf 106115557171377) (lf 1062977070777794724) (lf 3227973)) (node (lf 58827831877675) (lf 876635) (lf 15906676909) (lf 3375485)))) (node (node (node (node (lf 1597603) (lf 1597447) (lf 1597603) (lf 1597603)) (lf 11068532857727317475340) (lf 7315496973) (lf 9372022478413690945710)) (node (node (lf 5436219409) (lf 116559775957036) (lf 5436219409) (lf 5436219409)) (lf 1482931) (lf 1843417) (lf 139105067049149)) (node (node (lf 86322065875085) (lf 138551887888456) (lf 86322065875085) (lf 86322065875085)) (lf 106115557138605) (lf 53332555735073) (lf 3244315)) (node (lf 99517413499043) (lf 55531042086981) (lf 57731273269289) (lf 3227987))) (node (node (node (lf 11074117765) (lf 13422362648) (lf 11074117765) (lf 11074117765)) (lf 8707709976289488437388) (lf 1827023) (lf 1007715)) (node (node (lf 15944596496403) (lf 126455917625396) (lf 15944596496403) (lf 15944596496403)) (lf 101716973625493) (lf 14967070875) (lf 140204578824415)) (node (node (lf 35736342749213) (lf 126458065109076) (lf 35736342749213) (lf 35736342749213)) (lf 35738356244511) (lf 6913040483) (lf 3522857)) (node (lf 56628003282983) (lf 1630279) (lf 7449976939) (lf 3342687))) (node (node (node (lf 79791760605864921497911300) (lf 109961632350236) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452267) (lf 1728595) (lf 1900760)) (node (node (lf 117108525670533) (lf 13087801408) (lf 117108525670533) (lf 117108525670533)) (lf 1581241) (lf 105181121531399715726917660) (lf 3293443)) (node (lf 123156108116112) (lf 17114325167) (lf 13134568226422340206628) (lf 3359035)) (node (lf 89464347790445215167578120) (lf 128107132035271) (lf 68726792429613) (lf 3309933))) (node (node (node (lf 95118293049477) (lf 11274936360) (lf 95118293049477) (lf 95118293049477)) (lf 12953460911) (lf 121510599237829) (lf 16980599003)) (node (node (lf 50031738724379) (lf 15033172035) (lf 50031738724379) (lf 50031738724379)) (lf 7010609527555859234970) (lf 139103053652125) (lf 3162383)) (node (lf 29139809902627) (lf 869299194305052832) (lf 108203214782563847118798918) (lf 3375433)) (node (lf 96218878664867) (lf 1794253) (lf 139104127590605) (lf 3473789)))) (node (node (node (node (lf 1409359877) (lf 15301640199) (lf 1409359877) (lf 1409359877)) (lf 103915460059301) (lf 15906480325) (lf 16040927409)) (node (node (lf 10805715081) (lf 138550008840236) (lf 10805715081) (lf 10805715081)) (lf 1466531) (lf 15101272265) (lf 139104999932092)) (node (node (lf 8117288054694580748428) (lf 15033172047) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139101174472877) (lf 1585320401457250336) (lf 3440925)) (node (lf 99517145063557) (lf 125907840344261) (lf 128108608659657) (lf 3424597))) (node (node (node (lf 13221798021) (lf 15033171992) (lf 13221798021) (lf 13221798021)) (lf 7449485359) (lf 53331750363153) (lf 811059)) (node (node (lf 46732801122323) (lf 12482797626) (lf 46732801122323) (lf 46732801122323)) (lf 828761849185206420) (lf 68725718605909) (lf 140204511707358)) (node (node (lf 53328528777241) (lf 126458870415456) (lf 53328528777241) (lf 53328528777241)) (lf 69823216705583) (lf 15504023779) (lf 3440941)) (node (lf 11745435815) (lf 1035941177416278210) (lf 16040960235) (lf 3473761))) (node (node (node (lf 109960827576452) (lf 123155772080156) (lf 109960827576452) (lf 109960827576452)) (lf 35737416622125) (lf 1745107) (lf 15571026104)) (node (node (lf 116558702747780) (lf 116561118134336) (lf 116558702747780) (lf 116558702747780)) (lf 12416622761) (lf 139103053766869) (lf 3416479)) (node (lf 2886000675) (lf 1441187619047604256) (lf 130307766132963) (lf 3375425)) (node (lf 8560118009301034123428) (lf 8560226109437932765320) (lf 13429788191944845393964) (lf 3285391))) (node (node (node (lf 647199) (lf 125355600674856) (lf 647199) (lf 647199)) (lf 106114751766673) (lf 990910679573217428) (lf 17114816699)) (node (node (lf 120409073885339) (lf 15435874371) (lf 120409073885339) (lf 120409073885339)) (lf 9224218816401005428890) (lf 1826911) (lf 3293455)) (node (lf 29140078370853) (lf 581699) (lf 128108608643271) (lf 3490121)) (node (lf 102816082649251) (lf 1794243) (lf 9298226494919463764140) (lf 3383707)))) (node (node (node (node (lf 2483200005) (lf 10469212184) (lf 2483200005) (lf 2483200005)) (lf 130304007577765) (lf 15906480269) (lf 130857723297968)) (node (node (lf 14027202705) (lf 12080144436) (lf 14027202705) (lf 14027202705)) (lf 1387137825643986964) (lf 6241869851) (lf 69826975227999)) (node (node (lf 8117414157133615890572) (lf 15435874383) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139100905971869) (lf 123710025179297) (lf 3178789)) (node (lf 125906229502117) (lf 125908377247941) (lf 1908965) (lf 3359067))) (node (node (node (lf 1122313) (lf 17046683672) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 14027432137) (lf 2056403)) (node (node (lf 46730922074117) (lf 13893058618) (lf 46730922074117) (lf 46730922074117)) (lf 12819308711) (lf 68725987057749) (lf 1148555359906676926)) (node (node (lf 53328528744465) (lf 138553766936676) (lf 53328528744465) (lf 53328528744465)) (lf 106115691405487) (lf 15504007331) (lf 3178801)) (node (lf 1384489) (lf 57729259970569) (lf 16846282987) (lf 3375461))) (node (node (node (lf 42334217805837) (lf 139648446742556) (lf 42334217805837) (lf 42334217805837)) (lf 35737416605713) (lf 46734814781461) (lf 8389615707)) (node (node (lf 1261025489527668744) (lf 138551351017536) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 11585104751532957909018) (lf 139103322218709) (lf 3547567)) (node (lf 12013838499) (lf 1441187619047604256) (lf 1062977070778040516) (lf 3506497)) (node (lf 1400875) (lf 630851) (lf 139104127639781) (lf 3252619))) (node (node (node (lf 1695889) (lf 98967589650476) (lf 1695889) (lf 1695889)) (lf 11879653521) (lf 1777875) (lf 2072701)) (node (node (lf 51129237069845) (lf 17046683715) (lf 51129237069845) (lf 51129237069845)) (lf 106115557187741) (lf 12913288357382577569822) (lf 3277077)) (node (lf 55528894308389) (lf 1630403) (lf 1071984270166999238) (lf 3244363)) (node (lf 1053944579064422562) (lf 1679437) (lf 69826438291503) (lf 3539327))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080021511) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 59926672416781) (lf 7315497029) (lf 17114718439)) (node (node (lf 5435957261) (lf 109962706092076) (lf 5435957261) (lf 5435957261)) (lf 3557187619) (lf 15101272277) (lf 208915598770268)) (node (node (lf 10478164982626875768844) (lf 123158724870216) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 103916399599773) (lf 1144037465621479630) (lf 3490073)) (node (lf 88255274378863047984037892) (lf 55530505183301) (lf 1908841) (lf 3211601))) (node (node (node (lf 11074084997) (lf 12885426200) (lf 11074084997) (lf 11074084997)) (lf 8707655931444491223180) (lf 909391) (lf 974947)) (node (node (lf 5570256915) (lf 116560312827956) (lf 5570256915) (lf 5570256915)) (lf 169328347742228) (lf 16846135515) (lf 14093884496544902398014)) (node (node (lf 6375858207) (lf 17047347326) (lf 6375858207) (lf 6375858207)) (lf 9298010295745849426076) (lf 1013431976446263456) (lf 3424553)) (node (lf 8412526037914533249156) (lf 8412634141899923931268) (lf 1908905) (lf 3244383))) (node (node (node (lf 40133852274697) (lf 105563585773596) (lf 40133852274697) (lf 40133852274697)) (lf 16040468655) (lf 14027399313) (lf 137454121795762)) (node (node (lf 46732801122309) (lf 138550948364346) (lf 46732801122309) (lf 46732801122309)) (lf 12416622761) (lf 68725718556701) (lf 3252619)) (node (lf 123708011454621) (lf 12819325103) (lf 59930162520101) (lf 3473717)) (node (lf 57727649128457) (lf 12101532530700077006856) (lf 59930565189677) (lf 3539301))) (node (node (node (lf 95118293082253) (lf 11274838056) (lf 95118293082253) (lf 95118293082253)) (lf 11879702701) (lf 12544200348022960848916) (lf 8255135803)) (node (node (lf 1269787) (lf 1695939) (lf 1269787) (lf 1269787)) (lf 105015911211163) (lf 139103053717709) (lf 3195149)) (node (lf 8338730055520019054755) (lf 106115557171361) (lf 1892455) (lf 3162439)) (node (lf 10994736874783114616866) (lf 12175328519692063703106) (lf 16980484301) (lf 3391869)))) (node (node (node (node (lf 13020446852) (lf 13422362631) (lf 13020446852) (lf 13020446852)) (lf 11068532859376786243596) (lf 14027432133) (lf 16040960233)) (node (node (lf 82209907429036952849055752) (lf 123156845821996) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12550840499) (lf 1777865) (lf 139104127525053)) (node (node (lf 121506572230805) (lf 139651399532616) (lf 121506572230805) (lf 121506572230805)) (lf 106115557138589) (lf 1585320401457348688) (lf 3277083)) (node (lf 125905692565667) (lf 55531042021381) (lf 57731139051561) (lf 3342675))) (node (node (node (lf 13221601413) (lf 647192) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 1958095) (lf 1007699)) (node (node (lf 29138736029715) (lf 138550545711156) (lf 29138736029715) (lf 29138736029715)) (lf 103915996881045) (lf 1810525) (lf 140204578824383)) (node (node (lf 35736342749209) (lf 138552693194836) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956091) (lf 7181475939) (lf 3195179)) (node (lf 10847144907794660253702) (lf 12027628456416746422278) (lf 7315742819) (lf 3375457))) (node (node (node (lf 92918464454789) (lf 10469629980) (lf 92918464454789) (lf 92918464454789)) (lf 12819226791) (lf 6107603027) (lf 1900728)) (node (node (lf 117110136348821) (lf 109964048269376) (lf 117110136348821) (lf 117110136348821)) (lf 1515689) (lf 123709890978005) (lf 3326211)) (node (lf 123158188531868) (lf 1144019871287689390) (lf 13134550210374361710628) (lf 3391803)) (node (lf 10920940888539839889416) (lf 119311039013061) (lf 59930162339885) (lf 3342701))) (node (node (node (lf 112711552966797) (lf 13892911144) (lf 112711552966797) (lf 112711552966797)) (lf 106114751766697) (lf 121510599237781) (lf 16980598971)) (node (node (lf 10404224882845128286226) (lf 15033983072) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9224227824150620029098) (lf 8265136760400524181660) (lf 3211535)) (node (lf 55528088969251) (lf 869299194036617376) (lf 108203214782563847118798886) (lf 3408201)) (node (lf 102816082665643) (lf 1925325) (lf 139104127590573) (lf 3506557)))) (node (node (node (node (lf 2483101701) (lf 15435874311) (lf 2483101701) (lf 2483101701)) (lf 130303739125925) (lf 13758931085) (lf 15906709713)) (node (node (lf 11879456905) (lf 139649520484396) (lf 11879456905) (lf 11879456905)) (lf 12550824099) (lf 1794139) (lf 1139548160517701820)) (node (node (lf 8117414157133615939732) (lf 15034081376) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472861) (lf 1585320401323032608) (lf 3490077)) (node (lf 125906229469349) (lf 112713432342661) (lf 1908967) (lf 3473749))) (node (node (node (lf 73735) (lf 15301640216) (lf 73735) (lf 73735)) (lf 4228243499) (lf 12396576851988690042896) (lf 679987)) (node (node (lf 29139004497941) (lf 13087752250) (lf 29139004497941) (lf 29139004497941)) (lf 846776247694688404) (lf 51133398294557) (lf 140204511707326)) (node (node (lf 35736342732817) (lf 138553498501216) (lf 35736342732817) (lf 35736342732817)) (lf 69823216705567) (lf 15772459235) (lf 3457325)) (node (lf 15503532199) (lf 1646665) (lf 15906726115) (lf 3490145))) (node (node (node (lf 109962438189188) (lf 125354795368476) (lf 109962438189188) (lf 109962438189188)) (lf 35737416622121) (lf 14698586323) (lf 2056315)) (node (node (lf 116560313417877) (lf 123158187999296) (lf 116560313417877) (lf 116560313417877)) (lf 12953526441) (lf 121510733455517) (lf 3449251)) (node (lf 87650737709102135901454371) (lf 175926223028272) (lf 128108474425541) (lf 3408193)) (node (lf 8560118005452542083208) (lf 8560262142083443769480) (lf 15906726117) (lf 3482023))) (node (node (node (lf 647215) (lf 126455112319016) (lf 647215) (lf 647215)) (lf 12953460909) (lf 972894631594852500) (lf 16846250171)) (node (node (lf 14631010459) (lf 15436636262) (lf 14631010459) (lf 14631010459)) (lf 9224227823600260169882) (lf 69825498701915) (lf 3326223)) (node (lf 24741763391493) (lf 680003) (lf 128108608643239) (lf 3539273)) (node (lf 129205167022243) (lf 1925315) (lf 1957999) (lf 3408255)))) (node (node (node (node (lf 4630683653) (lf 11274616856) (lf 4630683653) (lf 4630683653)) (lf 130304812916909) (lf 8707854109071898083468) (lf 130857723101360)) (node (node (lf 7674638256168252833928) (lf 13087703092) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 169328347856932) (lf 6376087579) (lf 69826975096895)) (node (node (lf 2214846491) (lf 15436734566) (lf 2214846491) (lf 2214846491)) (lf 139100905906333) (lf 123709890961569) (lf 3309863)) (node (lf 125905692565637) (lf 117111747289221) (lf 15638241481) (lf 3244381))) (node (node (node (lf 22541666164741) (lf 92369446043676) (lf 22541666164741) (lf 22541666164741)) (lf 7449600047) (lf 15101206733) (lf 2056371)) (node (node (lf 46732801155093) (lf 116560715481146) (lf 46732801155093) (lf 46732801155093)) (lf 1564857) (lf 53332555767837) (lf 3162371)) (node (node (lf 53330676293657) (lf 139653278580836) (lf 53330676293657) (lf 53330676293657)) (lf 140200686117051) (lf 15772442787) (lf 3309873)) (node (lf 26940786663461) (lf 12101532530700077023300) (lf 16040943787) (lf 3391845))) (node (node (node (lf 9887797112474236461060) (lf 94569274638376) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 35737416572945) (lf 51132995510293) (lf 8389615675)) (node (node (lf 153933775577108) (lf 139650862661696) (lf 153933775577108) (lf 153933775577108)) (lf 11585104751532957843482) (lf 123709890928797) (lf 3383707)) (node (lf 15235063971) (lf 175926222913568) (lf 1062977070778040484) (lf 3522881)) (node (lf 32438747504683) (lf 876621) (lf 139104127639725) (lf 3449251))) (node (node (node (lf 1695919) (lf 102266124582956) (lf 1695919) (lf 1695919)) (lf 12953460881) (lf 14967054535) (lf 1711436586065690716)) (node (node (lf 18143888187405) (lf 17047249022) (lf 18143888187405) (lf 18143888187405)) (lf 139101174472891) (lf 15101321435) (lf 3375385)) (node (lf 55528088969221) (lf 1728707) (lf 1071984270166999206) (lf 3260747)) (node (lf 1417261) (lf 5436448837) (lf 13503516619794991923246) (lf 196615))))))
set_option maxRecDepth 524288 in
private def p1724140 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d2436d87990e8e1b643e186df0712161c0be8acd8a9e18cc2324acb8c9a161c07d87470db21f0c21d85990b52250c43d852d02fa153c1c1841f00d6286a564c4bf155e2b1e4878ac58b4a2b0e247864c86cf19a4335866f119223fc4938a3311620a142b1885d018a0a843a186d50e0220f41b384e115890d9e334866b0cde232447f8927146622c41ca893f0ac62174062828505421d243dc8799107a1d1436b87150e861b54380869907a20d9c5618ac5927204d406f4ac3957e2b0621f8528957f192c55543d18ca2193c1e88abd891a24e21e8c4bf026a11a408383830712016420f83d1121d2abe1c484688ac7252418b8698872b19a44588aa10cd22ab449c88ff0cd6249c557885d129222c433788c9050a158c14f8a330d320c5c46f839510f62aee2d08ab9859e193a1cac63b0b3a157455b8395121d2ade3a186d50e022ad641e8ab3827e2aa2558c13515512abe33488b10cde23241428563053e03143a486db0f3218ec5568939097e16742ae838308d12ab62ce8aab891a1932552c4951527167c32646df859e21ea2b1c669116219bc464828511fe249c51986570c7605a42af85630b3e1684209890f10f605d444b8aa711be2a8415087410e861b7c36a874d0e021d5c552885d152620f4554c04b01c92a9e18a8698954b0c7c037822b045a077412982e106be039c0948118953f0c7c54f4aa3817e1192550c0bf10792a7e037811b0456039c0ee82e0953b17cc34c4a9b83660b0a3bfc7a10d970f9c365877e953301bc1164a978f721c1a54ac63b0a6e25643484a93826620f2548c2c306522a3e06f8a8d86aa2a2e4b3870295131d143a386d70db21fac3e186850c5a1532537c28513210666537819903ae157c2b0841500520e92543c6990d2619ac4ac45958a6a0ecc2ca8580950b161c2a585530a5a060c0be88930b36217a541c313131a0dc2540c54d0c5a1a023f9c6310c561fca518ca310d26104c5194a7f8b3a193a53ec13f13721a0253dc4dd092211ea53cc0bf054d29de149833b05e11d4625480f6867301e419c86f30faa1d4253ac19903ad29ce04c808094e30c4434a4a6f83320e8c2b04a6d8c0a176430d445989fe1164242426b84d60202535c5d70a6e1572534c34314cf15f431d86b6941f19a45074a6584fe09b404047798132091c04046c18d821de41f34a638a5a1532530c6590d01297e3ef87ea94631a6434a85d90bce28c252ec4ad0a0d1aae05f82a10c6e1192354c6ab0c4a1aa252dc66305b5296631586310d4d295e316863114ab153c529c963053d29463f587958fbe1e52527c6310d0529360408a4583de29121ccc3990ab9292e2e1820e949314e42af4a478ef60f9a522c34705dd1c5e36d871686970d2c0404a438bc22362520c5030d7128fe0f882f4947b13ac22a8474867b0cf40404a3b86161a520f5c209041e16c40f54a398b4a193251bc64108e928d6194835a946719ac518c66d07f528be27583170d2928b61a28080945714b44ff4a2993421192513c9e706bd289629a855c9447063450947138fd21c4a510c35f143f279c1534a1d8b8612bc3484a1b829614a250cc193142f09cc0ed4a15882a104c3484a1386360ac2508c6690d21283e30386b6941b19d417b4a0b8cb217343404a098cbe1a0a503c62f0d0528163eb87ec94070d0c35b4a01854627fe4b1854e93fb1f0c3eb879693f71ee43f74245848a02024fcc6d90e8d27de214842b07ad1c6636e87188e6f1f5c39b426984d202023dfc7e90f7d27d60c582b093e70cfc17849f185220ac24f7c5e90d2527b634986990cd625724f5c4c70d091c2e3f1870a8e671fa439949e986aa0a744f3c94f0ead1cbe3f1872e91d723ac00749e59226020239ac7350f831f7c3e048b7916e003a4f1c63f0d25278633486b48fe71fcc1ab49df859219424eec5930c99276e3ac86d70e06037a4ecc6a313af26d43d749d5851a0ac24e9c4130d31274603c83e70dde1f8c3bd49cf85922736245865093971d7c1af49c988aa271e1c18476938b137c23a49c38b3a19324e0c4eb0d2926fe3348692937b137423a49bb8b26193a4dcc97706bd26de289875d0f6f1ee43db49ab8a261f9e3f387e90f611fce35289ab0fe526d63fa87f2936719bc32347c98f9215ba4d8c5350afd26be2458652935b115c32349ab8fea1d523a5c6dd0e9526a622a8484934f03844d2c74313471fa438049a193061d224cfc4c70d0526760b481da8fb31f6431c499b82d2157a4ccc03d01c5265e06782b6932b0c0c15b476b80ce08b237bc76b0da301e436886f69327130c289499182ea0a7a4c7c183053d26360a18080931716742f2855e931302ac1594987850a1a14150898592a61faa4c1c6db0f3125c62d3897093030a14150497f845a08a40ad81fc92fb04fc4bc497b92ee0d624bcc3590d0625de3ab89758fd21f9a4b9c2c90c9d25c616a864e92df1ef44b6c7f50f9125ae0af854092d3169c32749678fbe1d624b2c00700f21b0c3f186ee8d8f001c362c6c70d89258e3a389618fae1f0a4afc285053d1d7e36e875e92bb135427383fa92b71fa43c9495989a213841fd4957800e0f9c36287dd0ef9255626e869092a71b5c3a249518cbe1a024a7c7e90e850b9e18382e7045125360a2808092970e2423043f787ee003a4a4c4d909da0fea4a3c39908e5) (q (ReplayFast.packedGroup 6 0xec21d7c03b075d10e62108438964710bc59146bd86921af2590c2d712d11de6217877894470a4451143a586f60e92225c4290895141e2168506874f0dec1d343a986f60ea24b5c38112d515061c085408c1b10bc30643b586fa0ed23a8c24d1641043e087875094bb10b452e4b6b86860dba5b4c9f90d052d9e28185228de71bcc03c4b27898e2c9a35ec6750d792d96144828702f61b1a5b1c0bf13011b0e361800696c30e241e14b5f92c2154a5aec2dd0e821d363fa874c848b02641224b5b8bd608a23ecc7f50fb12d6607882e08ef707c4177470d8cee0bba362c0f1000e1b1438645ff87ce17fc3bd87e30fa52d5e38080de96ab129c25286b8929325241504b538832106c1144b51930a0a9a3e1c7c30d052d36149830716992d3e1498b4d8cee07cc1774b4b8c0a1ada5a4c81f02fa20da138c4110832187a131c26304e202025a3c27904ce02025a2c383168717942b24b4188ba1182593c0c5164d299e32c868289e70fa41f884f28de71f5437942f38c0e299a176c2f30c7e0bb259fc17d11212cf625384a905e12cde2f5861e965f2cbc59b43ab86f60eaa3e4c7f50f912cee151872903951176319845d0a9d2ce6217842b0b051d1632c8744966f188431184190b6a0fea59ac5f70d492cce1a080809663060c0ba8874965f0dec1be83d2965b1fac341434d869a0202595c42f0852188253ac6830c5e1182028c05114e92ca63158629161d2c9e3a282a0962f14d458b4a5f8cea29023a2c74514be1a0a592c3490d712c8e29a85370c192c862df81f8963f06240f88222963b0a141524b1b8fd619fa58cc6590d4d1afe3f086bf000d1d963ee87648dc31f743704b178c0e15f258ac5e70d212c4e16a82b8962309bc1b44b0f85422c364d084629617169c32a4b098cbe2c1e2618682960b02dc57947838f060f9a581c0bf15e52c061478301056d2bfe2d2865295f3038c545835e95e703944d282a095af10d41e24a5194a21a0a550c7b30a2d2a1e18782b8946718c431a868514371bbc2a64a0586060ac24fdc4bd08c527e631784628f271e4c1e187e90edd27b61c48aa092bb0a8c4a4c63708c51ca64fc87288f8729442314743891a1942132c27504ca0202383c1350a2d1c0e33f86ef940a1f0a36ec9fb0e0d0abe3ef8702853b19a414e8939124e19ac47f82a91262257431e82af090e11d2157c66911fe249c15489310dba27b4157829d127219ac4ae8a330c7a1bbc2398367073e1c2608880d28dbb19a433588ff124e28cc14e8939055224c44ae863d0db90abe334829d1272249c33588ff055224c44ae8a330cde18fc31e863b0bce10fc5438311063a0c6c377847308ea0d9c50d839f055e01ec04c800f03f6188c30f81670af61832377c669055224c414e8af28dbb1054243847288e31b74384429d8cd20a7443d89270cd623fc154893112ba18f458084710db3122c23a447188e2158e167865087271bbc03c429d8cd2249c33588ff055224c44ae8a330c7a0a7420a8afe853b2be4334883d12920aa449888ff124e28cc33788c913da2c041c9839d121e24fc025829d0ac622c4188831b11be225c12c81790dab074c39486d90e0a038a2b1c0ab0cd223fc49382a9126227b441e866b12ba28cc33788c90cae05f405b874310ba1b542b1831f0e4a237c56b8896960319a447f8927055224c4335895d0c7a2bfe245847295fb253c3b7429d80960a744588311063a0c6c46f885d112e096455881791596074a14ec28502fa0a7457dc9a501c92be62c38669055224c457bc48b0c992bd62078622929319a44a4883c95e3033c15949498cd219ac336866f11fe249c51982a9126225744a4893902522bc24a4c129124e23fc09a813f10ba237c2b18317083a03e408c4743850a1d0c3a782a1053e02dc0b4818312912bce243893895e3121c1b3c63d0a52103c23942a98cd20aa4487836715df0b2456d4aed8b321932115c06f04552bae36c872895d316a4573c48f0ca52b960db82c295c70b141584ae18062035256fc32906d52b761698adb891e194256cc96703a51c9e3ef872695af09640e94a9f8b22157a4e9c0b915610aa63348a9f127e23fc4938a3306ce16742f6863b0abe157432782a913a52a7e54f897306cd2b560e98ad386ba259e4b3872695a3012c0e9477d8efa0f9a567c13306b12b2e39487d70e092a7e1b382c9153d2b2607289a393461e4a55fc7bf0e492a7e33488ff124e28cc2f3865107120d9c334863f153e1f0c36c8797157e02ac159831d10ba02e441e4abf88d2123425789390d3212fc18e885c953f0d9c334863f153e05a4509889702f22ade4b8887a954314b42a54a9f8cd2161c1c4854f0a5a165c4a143678cd223fc4938a330bce0d9a4acc03d03a5252644b8a9f10b91e6605f86db827e037a1e8c0c5072b12fc55743678cd222c4550866906ce237c335866f119223fc49388b1072a24fc1e8885d12921a6418f88970db6193436b88970db6193456786508db7060c14282a10e921b6c3cc87470db21f0c246893912b2193c247890f156e1b7a4acc587159a0e2436bc5a5121d0f46334866b0cde232447f8927146622c414282a10e921b6c3cc87450dae1c541b38395127e03ec564893912b22a1c1908abf07a220f255fc28505421d2436d8799159224e455f864d1596243c567c2850542) (ReplayFast.packedGroup 6 0x1944327858715220c4418e8881108e16742cb80b911b2236c296817917992f3e3df876e979b123424788d7119e12fc55783890f2e2f2e4b0854e95230b24327828d043a1a6434a89d5056618642ec85e70cda156c0188371034a234c0064a3580860b24328864f091a123c548831b063a2efc51a8259111e221c420859d13a602e425f889117931c044ad8aae946b161c14682c906be1d6415787271776012c2ce8a3495230b24328848d0c9e0a3434c869513aa0acc335866d0ab602ac01885e90bce2e540d2825902b20034548813f122d2f1e396847117752f1609f835e971f22945c74b6d96da0ad25e1c1790a992eee14681d302d20ad405580e0946b213451a813301722eea5ccc48d17312f061af8357027e0ca419788a911620aa45204bbf827e04cc42a4bbd891a14a25ddc1cb03522a425dcc50709092ede05c84bf08c52ed602588ce953f14d454f4bb38592194a5d8c35f175f1d6415786da96db002406a4adf8582160251ac16911422424164828d02f2284c443459597520b042ca49d58592275208bc3830a9d010e4128043050a0a6451a882716da0b3441086510c9e05d42478587105a2e1441b83890b2e20e4296854f0f7a1f1c3a6874b054a031440e831715be045a5c2c2cd14fd28d651a88371692257c3a48747130625845c288f70c9a20e45d6c5870b4a14b44168bab8712153a5c2c82f0ffe20a4246848f106a20b41c4858f0a9e2b34319852f0a6202d406384610d9e12c425d8782946b0a142f0859d16f61a64348863b053a157c2ae832f006a2e141d2821b15e9010e41288230592193c2c38651051a12342478835105a165c2ce8839106e0e242968bab0a9e1ef43e387c5136a1d7c37c89830f6e010c41383110d3218641b840438b0e208c41787ff1052010c41e82a90d2a1a4418d831d0c1e208440e86b704b204e451a40438cc60cbc32486a70d4a17f42fc80430dfb10d4064c4331741010e27c8389078e012402186f317421bf425d8aaf08c2145c228813901912eae0b48179142620825d4c48f174f166432945718a5a15c25bdc48f15252a1e2c78389159900b605580b910b60c3c5bd811d005a2a1a531c00b14c52e9618a8ba38bd21a625d0c4f709f227425cfc045027a039212dc25b00b6083a5cec48f120d2e6e47b89349733185c3264b9792260c54523cb77148d2e5644585e716e7002c5b94b9388a2118a5c8c8a50d321a542ec85e70cda2e3e006800b0f712e3624788ce9717003400587ca9713226c4528315154e1a545bb85df0be619b400687b8843b0c6c34c86950c7e2e1c1698371043a284a5c3c6950cda1a642f985df11a62ddc00687ca822f0c5c34a865705ba039c08b8119005603625b6c831062a2db2550c8bd15412e164108b710eae253c4c84b83817e0a825c0c59915852dfe31d86b496fb0a440c682b096f70acc14887d495432ddc5504b6d96ee2db25b0c58f16c12de6003873103cd2dde34a86990cd619b42f9800a8c2f185c2944b758b2e193a5b9c00d0f012afe55f81d28df709641ab82dd0df61d5a5b8c25906ad2dbe247884c96db1a5434c866b0cda17cc597c00d0fa12a8634a86990cd619b42f98a63801a22da526c00d0f39291e34a86990cd619b42f98a0d801a23aa4f9c17914c523fe1578aa08def108c37b83b091f72a2c07248f78b2e1932479c17903a523be18888e785a60aca472c4c302720412471c86d10ce2592111c30700ce088a466c63d08e9227e4768915102625923b5c3070ed51c360f8870d0019221629b864690d30a4c1a48a0c90970a5c1fa482b850e0a24363480d8cea0bba3fac04f013d1fa633a89f28fc70a5c17a47e18c7a11da3efc83f02fa215a3eec91303e207cc00588ea8e3b0dec23c41878d7e1b1c38e877d0b96061a3edc2290446176c2f2800d0016069a3ebc8d303e6002c0f887ca87f70c1c52643b588560ed21d8c42307610ebe21183ae87630dd41d843af86ea0eba006c00d07f5002e00583fa801f23bc00747d591f6003a3e8c82b001d1f2e466800e8f73227c00747ab91ee003a3cec84b001d1e3e479800e8f1b23fc007478990d2003a3c0c885001d1dd6471800e8ee7239c007477191ca003a3a9c80d001d0fd61fa800e86fb0df4007437f86fe003a1f5c3eb001d0dee1bd800e87030e0400746cf8ea61b3a390c7530e411c463a987108dd71d4c37546e38ea61b8a1f3c7ab07cd01e63d58078800f1eac00346c98faa1b223b4c7d50f11114e3ee84528ecf1f743b447618fc6291a361c7e30d851b9e3f186e68da71f84369474f8fc21f4239dc7e10ecd1cb63b0872c8e731d8439c471b8fbe1dc2011c7e900451bee3f4874e81531ee405446f98f721dd2120c7d70481023e3eb808e8deb1f5c3e546f18fae1dca251c7f50945055e3fa81568c731f6c31c44a38f3a128a229c78d08a51bb63c7845287cf1e041f342418e7609020abc71b02ad02a637d80a8811f1be404740798dea01e2369c6ed00f11b36378807880471b4c01140078d9a001a364c6c9000d1b3e3678006952b2cac597419980160662526c293149917fe21385fe94630dec518436789b60d9a522c381152906c61498a44807300e40d841af807206ba229c37708a518062138600886f108421b44fd884a13f227dc42509f50e461b98390809b00dc02643b18076))) (q (q (ReplayFast.packedGroup 6 0x29fc2d2859710ea2cc44358877071228ac1524965891a21ca021c31517c500b6021892f1076231c52388af059200b446e8adb121a193c32885870b3a165c49e89410a5a2e9c1c4804b051a248447c8819146a216c4b280ab056a0acc0b483190a9e22543e38259178d259609f8389009603943808705152e256c3df86f10eba119454383c706be0d64228816f02fe10d412b832d12c92fa609f8a9186b214363ac82af01c500b6164802d154e29fc32885870b4a165c49e890d12822a441c4804b0a5a153c3e387c508e21be44c183c708d2123449b850d01b9291e05f89810e922a5c5628a4697cf02fc0be8a8697af2b6c4864ba7891a24da5cbc495174d2e2e0c687d4959f0acc0ac80310fa92a460b4817913aa0c3444a4a4797ce243237dc44f0962118a19bc3370d4d039e05c80de81530e0c20f4043808622fc41980a9114e0a1407388d5154e2e5c1668587111a05d453f85a50b2e24ac482892d053e012c29687410e8e1d34575896103a6153412985c304020dbc34883290cae0b6a073c8bf114e0a1441980e712561bec0be8a0d93ce0a7a37dc9130df6223412c8b7106be0ca4197813f053a24c449486910d7217642f385010f3b002c50646fb9226291c2f4831f0d22214c14e8115865e2b3a073c351117e229c14289130b3a178434c86910c76195c335866d053a157c2ae832f006a1e74446832103461bec00680e701b2105c08a479d806a063c47540a9906622fc164864f0b0e02a444685a50b3a2414495804b02f21e7446a899b86222a423cec0a9111a09640e98aeb0eb60d7c1ab8133065e214c14e821d863a1a52054c9130636291a021c043043a1e744cd8b8b17ae02a42ce8af48153161c05f80a90b4a16742cb88b9118623141c4852d1677153c3e387c50e96260c1518637154502a65f0828517061d043a68749152e1d1c2ce8961017e02a45f38253050a161c44389090b2e0b34485836f16d614b4194890f0a9a080452d40a9850a2e0c3a3896115d61d043a6874b0e92161c05f81d3167600dc01f804b0352221c484890111c2165c166890b0a5a153c2a6838d0b861a6434883170c7e195c14e884d05861924194863905b6113c0544be7809603825ebc0bf1166220453781750b4a16743a48747119e2f9c46c4b8b93360a645ef8b8b154e05d453c874712c21d244c180bf11b22a1c5eb41e5841e082c02f81e50d821b925c5caa70bc21a6434883210c7619ac336855f0aba2e2c01a841701b203e408a499b817e266c2ce8ba511662364142817d0b4a0a8c46787490e8e2f9e4c18961150d2f961668be384ca0dc25cccb990ca12f861668ada97af2b0c5eb40a9817e0a140f081e50efa1b1c22880eb01512f7e553888097af2a9c4674b8b8cda193c1668b8791a62e2a59fc9a71705266e05f899b167e0c5445988d9050a05f43268b830e921d1c4c18961150e2e3259fcb87154f0b34327499b817e17bc34c8691154e0c7c31d88b3108e1574326828507062e0c3a4898308d212fc24688d68f3b02fc3ce8b3f0b3a2bd453c87490e8e260c4b0899b04b222442d28a87110d266e05f859d15ea29e44a787570e8e2bac2c38bd703a60d5c09f804b0652266c1978bdd8b4a22e24cdcaf514f21d1c575858703a6012c15485a515ea29e43a38aeb121e29044cd4b3f817e167459f85e90d220a745b988c30b4a05f445c89a594f226945544b7393020cbc5ea4b3f8b0e02fc09985e90d320c7c42b87df0b4a29e442687490e8e0e244c1896115991e7605f879d167e094c12c8b7310fe2bd444889810e921d1c326898312c22a1c5ccc48f110d2dce3ce80bf16e62e6445e88c30bd205f4348862314f219ac336874914c62a5c21e8aa911712e6605f8981129e1d5c1ac832f055217a43484b73826617a434c8691063e19ac3368bbf10a2188c21f8a4d8016293259fc79d017e2f5c09f8b3f118623040be864d092a29e445c87470096163c57581d2967f02fc4c08747129e2bac3ab8357065e0aa434885e90c9a123c5cc899a95eb05d459f499b911e24cc48381750096163c0e9479d9336094c12c8b730bde1a4431d866b0cda157c2ae816914f2253c3ab879d117a2bd45314b739116178431186910c7619ac336855d081e2dca3cec5ef0d321a4418f863b053a157c197819f031e2b3c3ce499b817e266c09f8bdd155623025eec0bf1302253c3ab8357065e0aa45edc5e10d212f6601b80e097af289c461817d14412f2639481d295430c7c550499b944e2f242f78691144218ec4cd4a27944e26025eac9e706b12f4e3a48bd1952e037a5e4c87f178305d45104b8986620ccc36647f385461d2454b86da843b010c10e889917221fcc44d8b89059a29fc18b887d0ca2193c455884302f2161c2d285970172228445683890a5a153c3e2898308d212fc24688a8977b14b42c5854c8fe72e443f985870b4a167445088ab00962f0443e85e9063e1a44421866b0cda28d45c788a9087e2ef23f9cb910c9a123424788a9114204fc02587f31156163c51a8843063e21f45e0c25902f22b645e04a35817212fc5e489d28fe70d445c888a3113a201c2f086910c76195c335866d053a15742af8b8f065e0ff420783590c36188c3aa85f704a6086c123874d136a1fcc354887d05020b6c27c84f70106077c0f289d0843b010c51a821d0592) (ReplayFast.packedGroup 6 0x22f434986990cda19ac2708a629a1f19b4686c66b14c5342e2ce8972928f12244a34d0989221942683c4f519c5341634986990cd633b2681c4950c99340624588be99ff00cc1c04ced917a13546764cfd8cd2191a518c5e10d2628c467dc63b0ab933e60b48c9099ef168432746d58b1e012c36a4cf58de21ed2679c48b08ed177645e85dd0bda298a678c96703a12b6656c835e99df0a745ed4ced89ce298a675c3a306f533a6098835899cf04fc5814ce598ae2202671c48b1351338616a8cd299bf10f420f4cdd8712163c55789fd0aa5005e05d8a2106be005c47d427d849209f2667c0bb199e0394380894f12b60a8c0108aa2999f005c00c8cce99b71f543bdc2970ef509f60b081f884d709f41354cd98c9a165c2d283b499af0b343284cd5817204cc6688b5699a7064c1478301056133464a7895b0d552cee0be8b3b0c6a18cc667ca2905453336082810702461b9e03086e70725332e4ef88ae999333242c385970b4e16942ce894110f2243449e852d071202e43a182c9115e2cee0be8b3a999333242d38878999324dc2ce893d146a16944864c07980e1e6a663c44507b131fe2398475158300cc1d347e189b62b022e3c7e1082623322dec5c718fd16e62de85b90c3d331614a837a966f09e42218b369987140c4d44cc18c8211da305c60b0d6d32fe1648742997b0abc3d94c23851a2754159818d184532ee14682c906320acc4ea818d18f932e665885cd196f25843f6868099532c5c3038ca8996b261414f4ca78632275222ec4690df60e144e84043897a1a0c3f587c10f2a1f941c4858f155e329c64e84610b96171431b862908a211743c1804302fe1b3a659c985141132c62e68bc2995f0c3c1594cad88ca268c0704cab833a2d0a654c47f0d75329e1c4858f194b152c319846099470a341648c65111e2754159818d18c1328622284950a511c4616d82dd0b6203c43888782993f02e40998aa8993b113c25a8c850d052d9e2468b6699370b343a149d993b2143a64cc843062621f264bc743111d325642c80cb0f55324e065877499230b2414682b48f270dd41bb8373113a1e4c5514c8f8de21e5a62bc31918ad04ae074812b0209323625e867f0fd61e543e08c8c98af0b2414689d5056600c462b4c8d85920a344ea82b302d202ac2a6863313f5322e166834306d525f625e897c937326e43414c898706170c2ae4c878bee186a642c7eb0f2a1182634c91518d1320e1d989069903096453e4c7798ce31da63fc52f1785047e196811f06b131f606588ea847b08f411a81ca823f047c16e40398072073a63dc6050ce21ad2298c77d0a621b1a5acc63708a22d6263cc259178931de63a89d1025e0ccc1ac4c7584ae0cc41ab4c738a7a06e42bf4c7185620ae41488c2298df1efc4ad838f02fe2b32636c11d00da1f42635c25f13a11f362e983e787ce1f322fdc5fb0d4931a640988ed13a1319e12f813b06bd319642a8319111d1dfe3bf84ca98c70c3c186884098c32154065800e98bf012c1e24c5d834206740c8878098b71084212850e98b30ddc1b98460984f14c46134c57831a1f2a62acbd917f62742629c889100a220c4e84c51862229c434c85e70bb219b45154c4f858a29941b84c4d82761b32625c03f02fe074a624c1c501c5311e1c685d4988b01bc20f4c4382d2074a620c28d058a0d0c1614c3f9246003400587d4987b19b434a4c3b827e0d623cec9130f3930e62f38b2f8cda19ac418800b165d30de2f38698986b19ac3368c338bc230ca5c3c5e7170d30ce48d85e7001a002c3c74c318bc222aa617c5e1112130b62f08856985719ac3368b8e985320ac3be4c2782de1532612c28d15c5308e06588b698430a1c144817b0d8e2e2260fc0450276039260ec0fb01a92cbe418866b0cda2cba60dc31111cd306609c835897e710145f94c1781961f4260ac19b001d304e1978b7081f319b407c4c118962144a607c03701c53036188831d108d302e036878c91cf0a344734c0988020ffc2344c0788e2037a602c31b063a2102601c6db152e1d741ac4c0186fe0e043234bff8842109428a440588c610142324bf38d961e8426644b7889e03b425b8bf309452ff614682c505662b841584bfb86ee0dcc2324bf9825e0cb41ac4bf784ae0cac1ab4bf5825e037a5f9c44f0932118a5f8c393027b011409e80e297df109c21286a297db0ddc1bc87d897c70a2c02143378cc613e419b404382de14c422e87d8805b00b40218878945721bc5154a478bee15fa4cdc0cb03360ae24b2c0bf16e5010e4378871103e218c021886105920a34523864f0ca2266c2c385a50b3a165c435887510ee0e24296896517d60c7441f8bed0f2e2f8c4b0832f0a960aa42e1869097db11a424684bf10e52fae164864f0b3a0a3434c89d50d2a0acc2f485d90bce19b4018800d03492f8e3cd87970ebe25841ad854b0a9e08145f14965827e25925f1c85f02d2284a4cdc99b10c9291e05580b905660c7441f404390e2207c05f804310ca26043a087490e8e26d44c18961158a21ac52388f70c9a21dc1da85870b3a21d41c4852d1546152c22686290c5e170c3488485053a13d419786a6948f259440f8871017e26044a7875710de04fc5b9835910f60aa419486910d7217642f385051457002c006878880870a1405f886f059a2a9c2c3804310be)) (q (ReplayFast.packedGroup 6 0xed44d485031a8a23026a5c0b702662bee57d82a69a930b3c4b44d4596be22fc69f88b91a6e22cc09f804b1a8a165c2ce83b5118605f42458455135213d40718701055e253c3d982a70a26351e05584af08e935165af8af7117d350e153829f1a8302ec4154d3f892628e269ec3930d9a1b0c41580af054134ee5af8d39939a22fa69bcb5f117e34d616689cc84cb050c59982649a6712f45864d2d859e34525afc82516be09ec4638d2d161b02fc58687f10fd61d2c3ca8948961b02fc5278683170618bc5864d318b8a1df2697c27b118e11a4696c4bd091a2302695c34317cf120435c4b5f96be19325eec2bf14812d7e3288825059e218c5af817d14f21d243a3898312c22f9c5ee4d2982fa154c52b8cb69a4f05f41534a2994520a9a692c0ab054d32be05580bf01722264422828d195d348e198833313a134862498652935726ac3414c23936a2c623f3c7e70d05264e012803103ad22d609a89929013166c2c143c1908a308c43f40c9918204fc46486591a4222fc22a804b117a202445a88bb015602dc23a8477108a12bc20984d707061a0c5dc8a630fe21fac3f783ad0b561d7c38d87b7078231d463380c90a25348625e80bf1a3b1a0c68dcbd10fdd323e64783c69a330fb41f7853d0cf6191a682cd050f61345e05f8b2896cb0a845b282a698470c646114d0f97120d62686c6ef0d0d340e2d28d029a0314b465c4cfd859a0d0c132c26506d133b631d855e98e3343461d4abf9a321572550c6d30dca017a53dc4830b0126961df856d12da1db2466c38b1055185e0a0835e8ab705a44ea443d88aa11ca13dc6171182209446688bf0ab622cc21e864f12d226942c3859d0b4a165c4318845118622e446283890a5a012c68b8899063a29ec13d8c7110fe170c0b48259157e15324d2c64f12d216744d24a7b8bd2233445f8825087a185c460831b0d2609ec31f8845056225c4327819d134b218c2d288c3146a22e2466c9cd087b0b3c21e45dd8c66154221ecd1b104a156c4598617118204fc43182c9113210f4464829d0bba1674461817d0d1a22fc22a82bf057633f435b85bb0c1e33b434845dd8ab622cc30b88c1104a04fc326848b117e02fc554868d0e0205a40be8cd111860e0c2f0856488d7181c35b86b5057a11fc2c1443d85922264431855b1166185c4608825027e22f421e88c50b2e23dc2ee88c30bc229ec29a8a9f0aba00d46628b7b11721a3445f839d08d6343c323468d817e26922eec5dd170222e22eec8f7104a272c680443d8c2e1a6c164889910c622f42b388cd0c7618f4336866b14c6179c2ee868d118605f42c5843d0c96169447fc3b5177110f62f385670ab622cc30b88c10d36218c412813f0cfa1934123843d1172012c56c825910fe2a840a7848b00591a362ce855d081e091e311861b048e18322eec8bd0cda19ac53185e7104a1a346768411117e02fc2ee88c30b3a28c22eec55b1166185c4608825027e05f42ee8a211172094c2d28622919b156c459861711820b2444c8863104a04fc466835f04a6096443f85e90d261a4418f84af108a02dc47f88c302fa0a9c3a48a971562346e56288b891ff16745bd8623117210c447f8ab0919b0b2444c8863104a185c46087570eb2253c3df82af1a3623343498d1d02fa05d4461887f16f60c7c45c88451a3f02dc5584b238c46186c1238b229a3b0a9c53c80b7117e13ac42248cd8bb217a42f08ced10fe230c46688be9a372f6c34888c30b862ef60be8bbc8bbb209430b88c10bba09ec45f8a351089346601a83a49a2b166c3274d118b522b0a686c9e705412bb62498aec9a0b256c2314c3d816e0a9a5f5c47101c52cee09f835c916f012c07145dd917a34142ec85e719da30f4531455b904a156c590886284f722f434c869309b213b4686426984f62ccc134836884f7050c13d83708ab7335c247848b117222fc2ad80bf116e22622adc1bd154e161c45e8d11108a0c5c2ee88c307122cec44c8c250ab62faa2eecd150d2a1a6433685dc9a2b22f426c84ed0bba298c33586929a232a9c30b88c1146a2d7e2ce88c28ab705a455388bd095e13642768a630cd61a4c2e1855b19ba230a45bc2d3062222f405580b90566211431f829114e21a4c45b84d909da17640054a7b82d205d454f85ef10fd185e3a182cd0c2d27ce2488cd68c2f185c55549cb8b1e0e2468b46178c2e1d0a384c9fd08c1185e384864b0c2e17742c9859f076a116230bc7090bd2185c45f88c30e12170c43f89cb0f8e1d2c4668d18939721fc2c389cb071222e42d4859910c627cc46249cb90fe161c2a98a8502f2226416a8862919b209405f8183054d185e167882509ba1c2432588cd0d2a0b2430b48cd917a18f4336866b08e61054531461790c6230c44c817d09ba192c2c387090b8622f430b85f30bbe0c7c531884508ae02dc23982a707062d7c3a34617918622640be84dd0c96161c38488b310fe0c8412c86170e12170c4598129022229ec1c1855313961f1a384c8bd1a22345445f849109ba1a4431e866d0cd62334239865114c60aac1cf870906cd345655688c315561d0c68a8d198592226268ac5871a2a23142cc859b1172218c1c488251a2f02fc59d4d159a2a0b3c4314d158a5a161c0be85a511720e242a787c70f8a1d2c4c186ab1049301e0998c0708c5344e3ec87409a23) (ReplayFast.packedGroup 6 0x11544d48cd70b720afc46e86130f6a25842a7838308e6146c2528411177230fc33886b68f6b10c427a84550f6a25640558475095e146c49b813f0a2116e632685a710f2167449e817d0b2e25042d283b5121a161c41d89cb00960afc15d892f08aa26a451b85b90e8e25644af80ab0192171c12745b9895605f42968aeb12c2074c5de854f04a6170c1c1861f0b7211cc3568c3f09b6141a51bc93d1076272c49789a908aa012c0be8299128214b43238a3712b22bac4b081d3177a153c12985c30706187c23b84730b7612942a08c3f001213a40694a379352115405580b7198228dc42d8413094a137c61f8bb90b761ada4acc747054d0f662c5852d02fa2bac4b08bbd0a9e170c1c1862307b2094c4ac4dcf8c1218726d1c5eb0bb630fa6bec0f5023517060f985db0c0617026b7c29d09aa1a42603c0b9180d2d662278b588907166c24149bd88aa26f26b1c6750ce219cc531445d9afa1172152cc0d0549355e5ff8d6296b318bc5ac4d0d86e6368a37ec4250df933fe2c48d0c84cb0c4c13244b78cce12da5d0c42517410b2e3208cfe84d30b2c1344cfd862633f2654c5911951336e1838cda91c706f4016470d9006238a0ccc2970e190146028819889070b3c2414d518bd6354204ac5a50129327632e8c9c93db16244f64029805227da37bc2cf1add00ee01d86f6972b17a45ca4c998bc2355a631cc63193131f60678c7c985f17a46174a63917a298a127c677049d302e1838c0b02392f4e493800b17a537360b081ba9597038c56581c8980f131c60347298e520a7a6e5c1a90ae1372639681ca9b8f1f643de4dc58156271a6e1c5df0d2537062ce893e9b7f133c26d800c9b7b0e2c0c2854e97a7249c006878c842b2f4c5b1410b8a5a16242a6406580ca00d401382150422085c178809f083e042c07b4dbb851a0b141888bcf056536e605f838908c9168e19d8293058501462d180509b6f026c20f4db58cfa00b419d82ff06d5075e2578aae812f07f41134055812e01540eb41b5852606d41a382c299ff11cc67f8474991f323c2304db38916229a6d8c31709da1a62588c315162136be02781da98ff338c5dc83ed094a31fa6d6c0b9072915c62c485709b5700940ed4da98b1214b45d544838906194a21ac4350282145a6d3c48b106536966b288b89b470e1c1c589569b431964351496f92de15b26cfc85701961e3a6cec67506921ada6c5c3031b150a9644d8847054a060c18f88809b3712043284d99844e0c9a652c6850fd61e543e08ca49b2f060c1524d0d897a34344f64a7592b625d453a4d9589d2135c0054d8b9b161a026c9c47708ea104c1d34d918b1214b41c487950f822abc2a780ab02d20ad254dc5bb0c8d0a5614a8a9a9b1f0e0c4ad8aa28bfb192419885fd0d49341609c84bf1a0936360c581950fa1362e32f80c893eb0a444fa4b13819606545894d89895e26aa6c3c4c31039239e18788e69b0b0cec1b44d83868a360630486b69a0b34142894d7f891e0f4a36ec42f085a1ad206ec6dd01b900a61f48429085600a41e94d7d86ee0dcc23349bd890e26f26bdc5010ce61ae21d5c4bd0d0500a601483aa9af31d244a989830fd62da24bcc13912f12f565ea82a69aef320c41a892910e6272c499409783aa025c0eb4d75818a02dc4194a4d898626aa404c659160d120e0db8483101121464288a4c9ae72f6c6b8c4af161d35be2cd86529adb115424384dd18fd093e3378679187d059e125824f02cd27c60c889f09ad7002c0694d6986860da24cbc319132d359e0be8289015e0a8a6b2c65b0b8a1a02698c4650c66152a298c52f0a61230e25c88c281670a9c14f80b3018218c41438a4f0d8e1a0425c84c91a6127fe23a847301560e0c4ff82a69ac708cc28b8513011a049c3664d618a0612126afc235046215ba6aec0b30541356e14f86350a9d35660b986c69aaf16445124d5589da179c34b4d538c0614ec2bf4d5184e62a623bcc34306d61de41b44b178b222c5a6a7c5030d69076612981d88db3115436c4d4d8cb617243404d478f5213f26a2c6ef14c1281e4ba895b097a281c4fd4d3b896613043b04cbd997a038a69cc2a11a8e1a0a69bc2d30ca134be09f83d7897a144a04ac495088a0f4c1eb802900a6025404b8ca10a4e129454a49d78d4e275c2894cf98b8a05bc4ab4caf816202f436140ad81b602b43634bcf8156036a1dfc54b179e0efa5afc4b31187197434148b98d061a04205884589661df230bc58f02fa0e2452b80428783164c329427b84be185a064c825078222cc42283c11166032444c82c914fe230c4b98597118a14b42d288b912e2218c2c3865104f6231c24588bf071232bc25e8aaf0f2e2584658854f10fe05a418689d48783032444c82c91a7220940648899059229fc46189730b4a22e41c48597118a14b42c3865107821e6c3e38d2f0a9e02ac67c43c1819222644b8886312e6169445c804b0592161c2388bc7193e09641e0484599362302064c0c910c60b3c69d40c996be22fc2458b5f117e34fc45c8825108a230469b88b3027e012c13d88c71a8a19342ce88c302fa032457d484596be22fc69f88b9104a012c69b88b3092219342ce88c302fa11546a68afb015602dc4e288449a9b04a409987e1108a137c4e28473019a0e9a6a2cb5f117e209469d82cf10c6122c3268d3f0b2e)))) (q (q (ReplayFast.packedGroup 6 0x1fc03e8429085e187c140831b044115f616488a487ab10bc21480270b3a186a17ac175054d09f60ad82b6843f0c1415942138b5a07e627d86a282c310b4217858480a70c445fe402784fa009c48d85e50b3a014a013c27d037a05842e1807f07e60fa42a18027111617d402985870c32165c2d2891f1206084c10f82c9051a19440fc82f506221a2c1a782c30376058c1cdc47d0c8d0bd6164828d0a8606f4215807f085a27541598031034a0564161834f06e220c4094804b19c636ec48987010f7e27b20fcc66f060a1a540fc82f4843f247c0bc88a5177a1f1c3a5872d14de032410f833b11a609640e9804b1061087e149866f07e20bbc17b830b01ed014e0de807f00fa10a42178621154e0a02013c27d037a170c21583f1085e17a46d1821f0d7a1a6c029891f0b2e15f4295853d16720e6c0b48543037a10ac21481a714c2009c01a87eb07aa1f04481858f0a990e6e4ea819b0701014e2e1858b0d7a19640de86dd114a164448185a51a06245c0298c8d1225014e215807d0852124c1e989f70736014a2c8c6bd0cb210ac2168591085210b44f68a530f82245c3f5867f095e12342904a53897a1dce38189ec8dbb265c35ec3e9124e1b746b186bd123e088452946bd924e1b7431d842b085e165c2be422193aa066c0c68772843f0fc46d185c307e610a41f4842f0442087c35e89270dba18846b185970b4a247c4818b2b122e38144528319061a214446984c319221a1c05587f108e22acc4184b2b89e6294e70288a489e701f4214842d06320c340a58c910a4a149c23784f28d7b29843f587c10d7a2caa39ac32f06b11af6215842d0b2e169448f890313da1646671891284330fc41f9842d07d210bc32f86590432298a2c2c3430d7509f66a4886e842f09744e842138cd21b720fdca530a9907e608782b282c30fc403f83f303ba05842f48b95186607ec0fc827d02b605946a4886f0b86161448f82131bfa1f1c10b826311a5085e39c817904b2082a109c2ff060a234c4528bbd0e6a16420b0c3f307d2058410985f507e609f4131859d042d164612c81750415085e03f807d165635241404213842e084c59542198d7a249a014c48f0051085e49185e50432085c0b085910b8610b421786bd124e196448d85a710de27544528cb71779164648f859107e60fa42fa82130b2e2caa59cc9270cb210ac214886f13aa22940be86810fd61f042a685510b1e0e0c6bf89028b230fcc2f2859104fa2ce20b0c07f07e607f40fd815b02c2059410982190bca246c45e85c30b0a247c4ea88a51c0a380c4374e0582fa2ef44b1895e9c07169c0eac2cf03a938060be8a53177937f65de89d511491616215842f0b09351627684d900190b4616889f496b712443264b1f86ae25dc505484b85aa27d20c4c30703e2062455a884a95af24ac05f8836956b2d1c5ad49979a8a2ef2425c30703e206246fe80091096176c00645a3927605f445642e98e8e254c4b087eb1501088e0c481f10012212c18382231bf9098e16685a2848b272c48742238fb6368a0ccc3b115ad059e5a383070012212c0b3819900de07c41118297132e08a2111c263163d059e14b89970312059c11182e91569059e1838009109607c40c48297132e09140b34dff8cde270255ac29703e20c1c17781890012212c5a3816782ce08a23f1c90f156a21ea111c1f10012212c18381190fc613a400641898012212c0378067001a19dc1fd416783e200244258307052e062458f822300de003429f816701011f6e2f985df001908a611485eb0fb5265e0c689969bfb2d1c1144dfb92c60a9a6fcc39b019a11da6fbc0b7026628826fac66908331a4c20c869495af012456b4df38d2a1a442f78320947f253c4ba8a4f05410306060882a90970c1c07a8679109628fa6f8c08901c937be05f846298df02f46374ded81622e4a406c33f101937ae323844d08c537a62ce85650c46193420783cf0895379e0c0882a847f1a9c11f86a29bcb18ec35c4de38b9a0e246524b4b8ce22d2a4aec95b12b91f8e33b87e29bc3175c2af4ddf8cbe2c744c286849bbb19e46edc0f505e1308e2ec869294bb30ec611875485070a4c22a8ce31772297433c89ad094a0bdc0b282ca80cb23a4488881102fa01946a082830eae0cc41998c670d9a375c3f88dd98e96350a032c17d027e23a448888110c62195c32f865b0cba0a7c45f874912a61c5c3ac87eb178a319c129825704b2223403289d10fbb172c260868680cb0ca409182930fba214c1838b4d05de0bc407a879d00ca17ac54c406583e2019447547dd898635d4082406583de27940f980650f390a0e498817d065223a44898911102235043ab8bc518ce094c12b8259111a0a0c4a987eb1aca1a0434185c30b96130c259885313a20cb445f82930cea0c1c17883fb05de03d43b581f10fba01944754283926205f41948913054e257c14f8d75117e0a0c4298675060e0bc41fd82ef01ea07c43ee88eb0bd62a64032c44300c9375e32c8d6514c21a0c6eac5cb096627426a0c94f12ea0a9c14f8d411b49374e3af8c3a9ba330041fb83f50cf536560bd816d0d8d332e2f185d7187d330614682b2946f27d458987d492b3332442d48f388ea36546c947b58b1e23ca2dccccb0c9a167449e8597128214b42d388790b4a0ed4486858702fa20ec4e5892f139a) (q (ReplayFast.packedGroup 6 0x1d244c189fa83d324b466b82cd14fe123c49d89cb121504f62cb8aa68053009c120813d0c9218ac1e983b700960fe422d81e9123a205c49a83b5091a115422c80290a8615f427983f1087a0a845798033073a0dec4a9813b025e331429c800d0eb21fac32385ab0cee31d45308a6701921b442058c130f9e174a2bec649027a07a449a83f907a6012c31584df10b215a60998b048053192422a82990c4e18ac2d1893b053e163c4a989ff0fd600a20f4c59707f22d6c0f4453d88aa27fa0f4c3f907a6090409e86270c4a18ac22a848b03d224cc0be858f053e27fc21dc953095e2cb20f4c13d0c5610ec4a9829f132205a40f4888e887714d412083f9027a245447688130eb21fac5308a670b8612bc2058a9f0aba1b64018839d087631dc2e4888f031e003a21dc027092e0dec0dc8d5300190fe61e98241027a0fe429e8929139610ec499453d8ad214f221dc5350b2610ea2b4c3f907a6012c120862b02fa272c2c7829f05d2244440888e90506254c2e185c50b96165c129875918ee187431184970c0610fc3ce453d891a14f41e9804b0c562b5c59f892a8a7b27741fc443b8c5218ac05f8b830e92254c4c187eb08ca322453043f987a604f43248935125a272c556893a87a704f432483d307f224d21e9c13d0ad215f4246839713ba24221cbc599091a194c1608027091a0ecc22c85990b0616042dd853d0702002c1cb843b07a515f64838595126515a6120813d0d3618ac0be829f12a61d643f58a6114ce35942e5842b102623b448a8907190631dc2478497096a2ee422a89288857165c5554241827a0904200cba70b710d3e05580bf069d0906120813d0c9210ac49a8aab0802167449d44018c9210ac279813d126a2aac2c3848d0c4e18ac0be82a30e8e25842a78383087a24b44e5840089e702ac05f83f0885710ac09e88f7085b1234245848f1252241c4e58c99126510ae09e86290c560e0c47b848d091624a41efcaa306cf1e6c3a58b82850326f46b68033082a28541b380d302221a62120c281095e04f4314862b091a122c1204281850216e425784dd0c920f7a200c8f707f3340c48543df91ee345c49642838c561ca40e94281827a19245cd4241925202fc58741c587f213541f441c18db203341be8282827b04fc32486250c5610040b4817d027a07040e2824114fa0d7c2e18757129e0a8405583df153e0fc2120c1c1027a10040ba817d027e1924120894111260fc40558b7301920c241404241838210040be8241091224aa120c17502fa05a454f8221985e179444a41c5838204f4200817502fa05a432481c5048202ac1ef83f104422a7c617834e844310040be813d0382071412080ab0c920f7c11083f18db224b21efc0ab0db22b5a110c17502d22a7c2e185e514c22224441880504421fc2120c13f0c562bca0f4c5e5153d0706200862b0382071467341c1827e02fc5d8413d880204fc31484af038204f405f8def0f361e543af84710f66039428981c508550706200813f0c5602dc0e0413d827e12bc09e862513561a0c34f897a827b12bc200813f0c5604f40e0caf305420714216413d880205ec0b684f3027e02ac05783f1027a30ec1af869f038a32f4289413d82da05ec0ba87570eb21d6c3ae894f055e1edc6078bff0a2e144c35f80070d3e1a7427c87850e6204f40718d3d009607040e2843704820f7c0f444f3827e18943158b73065e1cd405580af0eaa1d643ae83f10e9a0abc3db82dd181e144c24f86c909f21c3c0784401827e10042144489891623da217c9ef111910b63a489530f6e1d64289842b8d3e0d72214c62b141a0d7a200c429027e18ac14f874912a61edc3ac8c3b0d3e144c20085148853097c12b813f0c560a7c3a48953152e1edc3ac8c0f17fe30ec199869f0da614543c283f3916e10da1f8c84911d223e42458a3c87d324bc42d84e909ae30fa1eac4eb09aa139c428434f8db224ba140c66f185e1a5a110c74b0ebe18ac61d829f18ce31d4199817b02da34f20ecc4710ebe0b0c19480e306ba00f40ec421b8a7a19041d9848913522ee425282ca84330b3c55d85a9139a24ec4858db912590736167865282c30bfc34940c18802274203fc0c1054d01f66ca882b016a0a82014c4af14cd009e4188027085210bc30d85a51206169c437802907aa246c215842d19c6244c4e5857c805310bc21480270052234c30d85a710de0f5448d861f04ee222c0bc8597123e14b42d2890304a6161c215842d1062012c67189130712272c2a788a50f7a1f1c3e289b50e5a1be40e683c3035215ac2b48161051a098c49382c3117a0ca433186a48053009c214842f0052169c30d402986a221bc01489230b22229403e891710620f5448d817d085e10a4013861b0b4a240c30f82530b0e01fa014c86f07aa246c0138429085e00a4452817d0c36187c2c385a504a6240c03e8917106201fe025813f15b101f62178429004e186c2d2890307aa246c6848913139620c2014c027085210bc014890300fa165c30d402987aa1694690802880fb0f5448d8429004e10bc30f821900fa01fc1a8828104a621bc48f858b051a20c4025821b0602088210dc92706a201fc45e834f065e0b0c1ab81a919e1086603e807f06a20a0410c867d07e20fcc21683e9085e1aec194822104360c642798851122e130c4bc4591804e) (ReplayFast.packedGroup 6 0x4fc5e28ad90eb205a4393871b168607441c18922941b05d412c828293ef123448349bd8c5218ac486898d8cd235ca2e0c53507a6192c1fc86070afe0af465443d38c9a045c16683d311aa21942e088d91396169446745c18c56045c16688d517061d244c18a97017e0fe454989dd076a25e435e8aa90b82249c0948135095e12f4471884711ba19d451d43d38c9a045c314862b07a621c45c187491306167443a8db90b4a21aa4a6c62b17061b9e3a48a970f310f4e326811707f2165c1e9867d0b3a1b9c69985a5076a1af4120c24112651b9e315892b0b4a05f41da829f0dce1c5e4a9813f00ca1d641ac46e792521af628184850c7a2f721e9c64d0b2e0fe4314862b13861af45c187490e8e260c4b085b907a619a42c386271422170c30785d90bd21ad42f885050a9a30ca35ec64d0b0e045c1fc86270c5624bc4888811147224ac482892d0cd205f40258e01053e0a0c2e187490e8e097c12c825714221a4c38b8961111a12bc18f83091b7a153c42980c9080e02dc099810702561b9a2b4c62b0ad10f4e2578dee822f0b3c24586bd129a1af422a864d0b0e189c3158d3f0b3a25e416688d902fa0f4c14f80ab0e8e11dc4b0811692f30b34467494d859a21924a3c4dd0431249e16688d6917b22f43a446bd89161af204bc76b012d248e2b583c28d7b0b3c35e83f911ee34fc1da892708aa121449184f50a061c043d88873027e037c2898429815610a2493cd3f076a270c32685870d7a0fe422a84851246140c380821b1212012c499843b827e038a10dc6250c5605f414f843b0435248e312862b129e25d469c491f923621ac2c488769237163c2c5890a922f11b42b2855d02be190c29b800b180122f654b80e28d7b1af424583f900520a64334864d0b3a1a2e34582bf0d6d1af624585b885e70bcc30382bd0b051a7608588768d1719343348d3f0c0a183c3488d6f09ce13ac45e800b001a0dfc6c946198cd20c7c4e045f196622bd442f45598ab21a42214c4af0db10fe6014862b07f2225c2148939059e21ec0ba89910be21d1c4a28aeb12c20b3446f82590c32161c55546198c4e32c40e9893f00962a9448745f1805210a449c83f9112e18ac4c887490e8e260c4b085f112621864345893e8c3300a430c468b80520a742e084af17b517c614e862712aa124426e85c30c9a161c5e18bdb127d10a6167802907f2225c0148429059a237a214c02910f605d412c813f08510fe616782cd005221ec46f83f90be22aac34580291556161c46f862b155a24fc0be821b09be217468180b702661a722f8c029053a251449288fd1036189449c813f1a6624c42f8893f02fa35043808d3f116e243a2f8c029053a251449c8d331262155e2ce8af687f300a446f887b0c5617c44a283f910ba02dc09982a112a61fac2ab89391a061a76487804b15e5155e3128b0687f300a446f83f91556155c345c9310b3a24fc30cc9cb1a06243a2abc587091a137c22a843d0b2233143238557127e05f410d43f9805224e4699893107f2122c326869d0d7a03243458dc087f300a449c8d3312622bb4487804b027e249447e881b0c4a0fe430c491388aa251a013c0271a89062601381889207009c55a48f3804e23ca3edc0270fb508a6013822891ff009c6df4223804e088a0b3c02702cd234e0138a72917b009c6b54269804e09a2132c02704c922960138cfc9117009c4c6486f804e2f92428c027146109ae013826a9093009c627400b804e002a418c02716ed0036013800c8fc7009c599434d804e0d321a5c02706951d160138a2c8e53009c5a346dd804e299236bc02714891b260138a8287f7009c1fd433d804e0cf2040c02701011afe013894c8d7b009c149818918011a7622a85911bf2135c47f468b827e00a449288fd10361894315817d12be3504214874112a61d5c12b825f0e9a1fac08f86810d0635946ea4619927e05f46a0870101c517c601488df10f618ac2f8894313de0c2418f885d016e0a843a48a971306186434589390d3a24fc70085c312aa24c464f86d68d3b00a414c85ef1be6255425785c112611a2e05b80290b4a1f8a30ccaab15861f8c49c45f1805227bc18f885d026623dc31580b705421d244c180290c522bcc025890f15da12544988bb712710e862f883a088f703341cf847a87430e842b24603804e2cf40058c008beb112429445bb861637fa2c8c473006611d210cc47308ea285456040298c9216ec2c8848b125a00a443b86290c5617d41b382188beb19242dd8029157221da2ddc591091a34b42dd8591005218a4312887310f2122c43880bf097a1f0a2ddcd2d0b75174e4c18db88b77164401486290c5621cc245848f10e221ac05f8597154e219409f896510c619bc6b985ba8b8318a46f745bb90ea16561b38db88b2300a432488f70ac621da2c0cbd10e920a821e9c04b07a515f6315853b8e8a0a7a244c53b0cee170210dc48b08aa189c31586d908e602ac1c18a0083d3086c1d98ade805307a40148649091215f2140c4dd050211ca2becd3511b513ce315855d0abe0e0c0b483c715fa0a7a1fcc48b13b90f7e120893c83d300a432486290c5607a446d88d511ee123424788d7119e272c46c83f111ba32641c183de87e302fc25e8b2883d3192409e81e887a718ac4d382a2848305f4314862b017e272c151890d120e))) (q (q (ReplayFast.packedGroup 6 0xc7c41089910e92260c23083830aba159429b853913ed2ad625e8b2c8507165c1418963805218ac561864d0916207c41b8b49105a20cc14f8963072d0a0e04b86070c9e2c5c326847f05052956313862b14a9252e314894a812f2ad404b41cd8b3612340e64ab5805234b454143978c4e0e5a2bec13916e50e5e2c78baa812f2ad404b80290c4e18ac40f8a8310760e5c246882d13ba20dc5a4858f053e086c419874707122f2a04bcab50052207c41a883d150620ec2cb8097169215f425e8af71065025e01489dd012e122c54f883302d212f42be4ab58052189c315881f107a209c5418b81105a23dc2458833157a20dc5a48ab4957b23dc2458b810cfa18ac2f08c99153e05a401a829f074a254c50a84130eb219bc06488e302521cd255ccc8514cd2ad61c4858f14a92a0e41e86491071025e014862b0b8617945308821012e1fc2539c39d144929960978d3c86fb133c1be4a53824e0ce2134c31704d1160605b8580948b19c44424a3d89ce27f21eac45b07aa0fa2518c04701c528b66628a0f8c8e14e41bd48ff89b21a521bec4db090e23fc005837d13512836243839d087917b627085ec9407131c58749fd8016003400741a3801a068a4fbc00b034526f621b850e873b0e8c1ce800d06f5268622a8620933300344c6c00b0f5525e627385ed8bda284223dc4e908f52536314862b1ae233ba437c2e9053d188633a86208ef300343ba4717819a11e2310c2930c8d174e341856b97d61fc21f8c5d9170d0f7e2468d6086cf0d3435b8609010109162b5890c81271884487402980520a64049864f0ca209141f883df157a122c2e9874311ae02642e08cf706cd170669586690e2d15ae49e89cb125d0fc62b583df048a024c328864f053227342e083f1013225a438bc3431a5618fc33a82c309021aec12880810376373413f81590c1e2dac0a180911b310fc646e83f111a91706014894507e224c22b5c0930ca200a414e87171a5621bc38b8779012633dc122862911b2273446a85c10ad521be38b87790126193c2d482450ca2233c245886e8ef31de438b8029053a024c491cd2b0ca121be48280bf165212fc04c831710991de6014829d0cfa091404986510c5621944e6848f11aa233c05f8b29009612bc25f8b030d2a211c094830b11c51c5e01482450126194446f89cd091e243c4b48029126202fc315887b00962ca458184af025236d204cc34319160da404c87170c7e0b0c12180808e2f1de4501426584ca21ba373c9ed13fa36e2310c87b127e272c49843f9853a2702122c0930ca2091424585d307f212341b345c1934236e21b3c6290c5624a41b385c08ba7123c4fb45c1925236e44994595926627b449a4245812625a4122456b8cd218ac5c182a1053e24ac05b818310a6223418f86931bea15a634a85df09b21e72216c34917cd0f4e19486b8848b0f7c09f80930c9e18941fc8245085a0f4c2b48d3310e224444748811125601940be83591a821d5a2b4c6290c5615ac2b488750b2a21c22b4c13f0b0e18ac0258b030ad22834497888d10a619a418f84f28ad718a4315886b120a2424485890d017e2c3c70083cb895e0f2a279c6930d2a183c2ec8b95094a1ad2235c90d13de221a216c09315b509160498651005221ec49f89cd091e091449843f9812629fa1efc09316e90f4e04989cc848326640ed41e58b4e26ba08bc6e70541024e1678092812f1d2c4c8409387a6192c08b86290c56024c04b887110ea2e0c56187490ba621aa04bc093059a0f4c3258117012e235446c8ac3139625e204bc09307a6192c04b867d03ca34cc2478aab0481079608b862b125605f4555829f0e2e24a204bc09701260f4c24681e507be123c49989cb120d0f7e31481e50c562e0c3a48a97017e2c3c25783f91566123c48583df121238041e5c5c314210796325811707f218ac495892d125e162c7008ac30cd2170c4828693009615a45068853063e223204bc093059a0f4c08b86290c56025c432887110ea2e0c3a489831b7221ac24a894d10e5025e04982cd07a6025c0f288d913962e320f2c09707a618a405f862b161e024c325811707f2079425e82f3091a35da141c6b50d7618ec15e857e83cb0f4c24686290c56025c1e98b830e92260c55183830126192c1fc81e5085a24da0f2c0bf0c562e0c3a48a97183e18a44c1840517f6254c3ac87470e6e04fc5db86fb199e0bcc30381e507960f7c23f89e083cb181c30d86210b86094c1aa8329141e1adc490893d0cea19cc0be80c91b46079444a409781260b341e981170c562354495817d053e254c3ac8097091a24a409f806506b1025e08b83d30c960fe4497866908d5024e1e9864b022e00a4314862b012621c405f8b0f155612bc4398d3319de21e2049c5c1059a0f4c3258117005218a4315809311aa02fc5c18b0f15561d2425788d7130633bc4fd88dc8127192c314862b012602fc5c18b0f0e92260c5518383012e12f4247848d126a241c2c6804b141a223c2f28b4302d20a0c2b582530862188a04bc62b01262e0c3a48a970c5202fc32583f9158626f4559898d174d024e325811707f224b45558ac312522414025858d0ad2214c506888d0bca248c129861d0c461814304843109e614e42b581691bd2024c04b456b8b1a18ac14f87490e8e1be457583c50ad6073a491c58d0096) (ReplayFast.packedGroup 6 0x324331832f050a1cd43aa87570eba1d344da894f0f6e296c35282390b6617dc50f859d0bc22dec30d861d0862027428b844b095e103c67d8bda943f23a4408892b1302257c0b98185015e060c5bc468d925204fc2668853016e287c184868c943f133442980b70cde04fc4f7868d911a2bf42becd4910e11336337830b1a2d118e2be88351aee118c5a28309177e23046bf883516c61d2454b80bf15521332231c835111e118c5df8d4910e605d434684cc874b2f6c1d28c988f4709640ba8a1f06a9118e41a80bf01f60c2c4608b630cc60cbc14287410e92254c3a68a9713061d6452d82dd03be19f440989151a9221cc12c8c1f06aa04bc36886f30f461c3c6cc840508c53666227845101e135de2be8cbd1aed35fe6a488729aef20d44998d4910e6272c266cac5120d1016202849d09992d063378b4098072e0c6f38a788afb15f405f813f12ca03243378c0306120c2c6b880bf129e252453c84af097e21045ed818310ad300e2be813f12ca032433780bf1ae612bc34a459b827e02fc601438d871a11a20eac59b036e07522bec57d065e03246bb8309061635fc4104d77865e032433789ef104235dc6bfc81d1aea04e457e8d929aef0cbc6bb80c88afb36646bf831f061220742be88249aff36646bf88250afa20744f785e90d3213b4597457d9aea15f26dac4ed09b227da6ccc8211b3220746dc830b1b6936e64108d7f1b6b20945608d929b3335d45e08d939a92207a6bfcd77103a35d425f8c1912921d5a6bbc66f1aab355434a869309b217644fb469789da17cc34b495d929e25726b9c9491ae31c0436d46a985121aa26b6c4990d4d35ae5fa84fa9ac70ddc1b988e9154620a2321c64305692d061858695184610645a04d61931e26145054d5d8302354e0b886c2982b1fac2eec7c10f2a17742304a9f95d2228239fc4f9153d1aa605a873e828305041ae808d0a2d191621384250d5111ee3df854e8573318460a82b882cf059c18386450c7a115c1bf82ef08f607cc0054d459832210a69dc139098625ea1f3c40307cd349634984d907e132de25f813913ae18bc65b4b93816a2e4a690c31f1745345e34a84190d2613642ec879c991b33f443e89ef172332345c84d0591ee22b267ec31d063e21f2678cd550d2a1a4c26c85d9171d333e07a800a80fb196425e86830fe21d7c63a874b0d9a01f4051473f88a22c3a03cc0790e7e09822eac19b056d022e045851687cf0f9c2ea4a3d89aa28f207ec0fd08c132f62ce8850996f198c68280c9015632a24bdc97b14cd00be01783a69963096458f4ca9851e087a646c4ed1855322e0d0800e99131a5420c869309b2176451545ef8bde18aa641c8910712221a63bcd3b0725313e32f8b46942f169c50b4c2f8b2e194a609c8551823131c5d587f114cd2d1e1428b4683f718c431681fa97fb06346e84bfb927a246440a88f11796215a5f5c30910f929661ac87550eae26d44a78a59053d2f964158da497bb1d2c6928476979720245e1c7f117571d7c3a58baa978305d450f8b70976324bc5d887f110112ec63a5875f122220444748bab965601fe03f82891ab92cae63a8b2b06b22cb41af4ba78a5a162c6584b9b860a0ac259ccb2918ea19645338681098212cc3e689d102822ce25c6c4f71821279e4f38734970f09ac0ed4b8181560ad238ec37f0e392dde35285fd0bf22e82384c52d07121c242a74ad7898e2b5a5a3cd1312bd2d1618f89ef0bd219ac336869909da27f25a0c4d913f918ae337862a9293253c4ad8948849309246e64b3f89da2f4a59ec5e7171d293609c8a4c967309641af4b33863e0fe2596c25f17112cae09681370d9901fe6ca807e96530ccc674407f80fe0a7a1d2c41307492c9e1c487bf12b62d045574a9f8262144a1d2cc990bc20e9401a8a9e962f1bbc2a94a2982fa0e24514423d8bfe31d44b3823c847f08fc2ff86a2960f1ff43fb874b0f7e356a4f3c9e712bd2c160ba858f160732e42e6863510dd2bf612c8bc095af031432c8b270c6e1f0a560c1751581028e32c84bd0d061fc43a587e5136a0a7c15380a3050e031c36186c707262e2427c8b189583257c4f38c12957b165c5d9469f827e189425e897d0d3e26aa55ac4d709d22e3a52ac59712e529460c1888e9437139c4fbc00b001a1f422e0c4af13fd0f3625e8a08812f286c34040298052025a09ec3cd076900a6014813d059a2a0c14c8cd70132193c4b485c092c710c41e3494d928a19244a046bd801600343c7468b89ae0e72315c3090d250eae31283aa879719a435b421b86ce186c04e861c812f025c10d82cf139a2aec014862b106e20cc32785870b5220b43a18389106a1a2c41d86690796295415081831aea208440e831f0d2a37d434984d90bbe1f6c00587d0879718a431387490e8e260c4b084610796152a345c625097a29444a5421b812e086c141c743091a336435e421b812e0a0c345894d00521894315881f106a20e441d88371692162c14f821b12a62ad4419494d8d1600a431486250c56207c41a883b0b3a19342458833097a1a0c3f887eb0e961e5414f899108c205a45a288208d1700a414c881f1072253441b8b4912c6162c52a85a5105a0e24419848b0cd21a6c3458650929b1a6c01489c3091620cc677894d095e35d440e84d909da16742f08029103e0a64314862b10a2)) (q (ReplayFast.packedGroup 6 0x100c2ee45fb886e1e1c3c287610da619842fd455d84b21ed20e4c03f039215266a488608813374c3dd4273849a18320e4c05b007e22a4139813f1146201c0e483cf908612fc1558c9f05450aae05c8701055e1c4c4ad8759020e11a41af835918ea319c00d840904b233320e4c30b19fa032412c8663065e2dc43aa8759136a1c9c35285f7158a228402581d30f6a07242c3858d115606a44d888ac84e7016c01f88a904e6210c65e88ab146a0a8e56288a084e700fc10fcb9119e1016e01f882300b601764b8881e80b720d4151881d097e04e410f87ff10520f3c055854906360c141558273104203245ba8cb70eaa1d5c3318839136a1c4c35285fd020e17e402e805b1741152625f8cbd106e2b14416858f164e1d5c60c450b958a20b2151c31d05450f3e10f88350ffe20a433e81d5063a0c14139814f103a032447187550eba04e4331868f136a1edc4eb86a50a2e2b142fb8431105a186c21a84330b2e2ddc41c42a39aaa2cbc2768c3684e70c6c1ab82591041087e194832f01920a3416482c3060a087c158815900621f420eac28d05920aca032c1910fa100fe01f882711ae23540328d3311b906063688ba10f1626f2032c03f11ae235441380bf030200fc0b8803f11ae235441380bf00ca211c0ea88b3050a0a8c3a48a97017e03845628bb480cb02fc25f895d0e022ac403241d58cde00fc1858d25013906060ea84af097e211c04e88b316c61d2454b818083ab02fc4a48701030305c40b4817d02ea23645218881197a167418f85650abe19344238b2315620f3c46741719a92219204ec66f1475023e4e58065958a233a01fc09d007e20cc494881111d22444497813f03aa0ca4197833306620324047816900ca21c416781b50a1622340b8818104e62e2469e86c70e9202bc5e8450b859e285c01e850b10a602dc06ec0dd1011142e1498b4d060e35446ee879c80cb05a419780c9125e2ec4032817510a624ac1d0888c811f20cc494892f03aa0cbc0648331066624444748811011e21c416781b50a16254c3ac87eb178a299c26084b30a92085e6a682168a932444408827300f1142e419891111d220446a18b8904e7020c040408f925e196409f891111d220445d8806500c61d043a48953152e1d643f5827b14c2299c59c8b89096616bc06f80bb015e20ac22987d880c7196409f8d43054e1ba45c480bb18ce097c02287550eae1d6c53e89b512ea299c45c84c11a9a16b403186a30a16023a109c9530fd6375a0eac659122223a44088c3b14ba1d543ab84f7136a253c4ba86a514c2299c2d6840b0f061df46a1821302e206040ea86ce842701f43be87cd02e606140c381d5905602bc638407d82fa05d43e6403f813a01f405f803f122a23b4409893703aa0ca419783330662032413981690a9221cc2ae888f02e2060458684c50d1a1c0406f813b042634f2346c9751a9a112a2aec2cf017e285c01e855d10aa2efc263861d81b628fc380455d85260c1c5a68d511bba27f22a4c169102623b448a817d02ea24cc447859d0bca157c31d8221182509ce05f8a790e922a5c109813b1be22882109c9530fd6299c25a8a6108161d044da83310666196440989150da231a43d6821283ab196440988ed122a02fc1c7855d10e6169c30e8b6314f22e0c06481690c6a1a34447827303aa24d439e835906ae04ec09780790bfa1fdc3fc89750dea29846af85c30a92088467689328e7b19643aa8757136a25d451f86a514c212d426285f90f9a0614225468d817e18745c1828714f2196440988ed122a300c0c08b0d096a13143be8d4d0fca1fc44da875f08e21a941ac835717ea08d409d8d3c8c3b19643a08953136a1d643f586a506b20d5c5308a67046a04ec097840b0b5a12d4634455d871e204c4768915017e2f0408b888f16c629e4064816902fa24cc1d0c59d0bca157c31d8220871f21545df8245898e25ea110c3fb04f21daa08bc6590e82254c4da87590fd61a941ac8c7518ce2984533812f0726102c2d684b50ec100fe04e807d1a6604fc4b280c90b360ca401f88790b4e0b3c0da82950f321c04157894f0eb229e41af816904a602046d787d4807f34cc05f803f10b612fc6b940a38e021e6201fcd33017e04fc57e889506522594064892110320c1c051825f171200fc08b40a3865204fc4b280c91a662d3c14980a302d205f449e82210b3a157c31d8cdb05e20e8466740a39a6604fc4b280c9017e028c0418b9f008a0fec38087050c76093c4a7895b12ba2bac2f5806f054612bc0e986370b0e2a8c1c1855d19be0912051cd33065204fc4b280c9124220645c4838f007f206447c80bf0c6e028c415893d0442004401f859d19b6039431d87011b1e15721c7c0bf0fe5098601f80e4814702fc31b882b007e0e3c07289a3154501f641a883b04c20ca4199833100fa169c16780a3065e0322051c2950ffe20a441781b5010209ac3e88083009e2674051407d897a299c3f8875f0ffe20a4417881f04f601f2130c4bd14ce1fbc3db87eb0f2a1fc43af87e5136a19643ff8829105e2c6435284f90c3a06f41ab8b93028208d405183930da61cf46ae82608c3b12f453387e5136a2c6427c87ef0f6e1fc43af87ff105220bc40f8c75028201f2231c7eb14cd112e4a78a3f054212d4614407d814605ec03e409d88c620cc494813f0d1a) (ReplayFast.packedGroup 6 0xfc02d8823009e0b3c045886080b7016434d835108b600fc411805b0d360d4422d803f00b20cbc44c829306520b0c0278823011621840db88ad035204fc0b4815f115614b425e865914ce26ac54f87e50d4216243e4415f827e168425e8a670fe211c41358240811704fc25e8a670fe21d7c2388c49178901661648659009e05a402c897d065e032414782b501560ffa02cc4bd009e05a43ff882914ce1f943f587ef15b626d43ca87b7105a10d464880ab0df60164064832f163212f453387e5136a196419786a509ee1fbc3db84350fd61e543a689fb08d218dc1c28a5b16ee08e42d985fe80b312f453387ef0f6e1cfc3f587950fe21c643af882f0ffe05a416c828f056a0ac40558301060627ec410881d08a204e447280f3020e1c3c10186f306620d6a027c69b06a2116c01f802702be0b2434d835108b6009c01f815f051a1a6c1a8845b004e013c0458879107601640648663065e30ec3aa8759136a0abc56d890d036a12ec35285f70d4e04fc47c8819090625045188b76836b0cbc3318c3b0eaa26d435285f7027e1d743db86a711f2206428b843508662ddc241894080b31a6c1a8845b004e013c0458879007e057c41d81b510b626f425f8058836b0c0c51b4059809e1a6c1a8845b004e022c43c803f02be20ec09f8329036a0b0c14a81e3029e216c05c86db0e020abc38987590f66041c1af851700b2094c21880810fea1f520edc31905620ae4159408b8d360d4422d8027009e20ec01f815f04460324045885b03b62b6c486804b08ba225418c82350522266c3ea445d827e10262868b70846b0c6415882b300622ff2111c69b06a2116c013803f02be013c41d81db027e0a3c11a84bf10b60c0c15882b3006202ac3ea82230d1a225211ac69b06a2116c01f802702be013c41d81db081208d215cc031171508d634d835108b600fc013815f051e013c41d81db027e2e3439f851715b6243411a8895137a096442d8b3b060626242fd4235851e0674180893d0566177405587011551076e194832f118e0a3c16181e310b612fc0ed41e3851e0c0c56782b083b70cbc463828f06520b0c0d4813f15b6243402580e315961c0412c85dd112a067449e41c9851a0ad40d081911ba10676180819d0561013e25e86590d360d4422d803f004e057c11a8329065e032414781c905720b5416181b5052a2a3c341881d0fe204e43af80811b1a1f441af804f04a6169c0ed41c98d360d4422d8235097a196401f802702be04fc1648a8d0a2e0724046845c839334bc25e813f0a2e2ffc19983310cb2072434187f10fd61d7c23887390f2a2f146078c5904b22e241c986e10db6038c05c80bd195e013421986fd0c1a17240f1820c83930cbc06483290392174c42f81b5052a02043c08195009e169c5c345d3851e0c0466982b1056600c41bbc18d0f11072609f84bd0cb2072456d88870096174a0e4c32f01920a3c25e865906020acc05581c906ee1f0a0e4c32f01920a3c18082b1031a06741598031027e2ffc19983310ea607243c7445d8d0625dc5e24235897a196434d835108b600fc013815f00b61ffc15c882f05aa1a0c3f287f10fd61fbc57489b50ebe1e543db882d0d4a05041ab8b290bee08d41468483107217e46c68b8108b9098605e82608bf71d64157875712b61d544da813f12f617ea15cc03f004e057c41d881f097a1fcc194832f01920a3416482c314ce1fc43af8a8f103a04e41af825910420c0415c4a8f860607544ea8159182d1fce013883b097a00fc0af8d3b103a2a3c1648d3b0fe62072547c83b0632299c41089750eae2dc23f9c28d0562075460b818d03222084658883682bf1fcc6a4815f115e2a3625e86590fcd057e41188af027e12f428b886106620ccc451889d100e299c3f8875f08e209ec0e4815f115610cc52ecb7b114128ee2ce88aa8fe722bc32c897d104519fe06587d487ff281c6b841c98da21e2c25e8659171a145c0e489d1086e17141f9c389182a19fa0e4c5cb07fe2c6a0afc33106661b443c583f280b719644be402780b607243f98027143e25c40af4a1f86520cbc064828d0cde0c144ce497f96a6106c138824d12fd057e43980b9026603ec0af825913470d543ac82af15522bbc48342b983aa2b844ea415f85920a34447831b14262b840ea40278fe6072442a831d02be009c4258b13001d057e18e89a2804f1fcc0e4805b0572215418e828d03aa2754630815f015621cc12c8b4116e21d5c4ad867d151e04a401684af004e19ac6f542b990aa0c7444782c9057127e6099847101cd27d614682c713ea318415949d797e627e215cca2305711fce0e4805b0fe60c1406489d7011712fc05c832f0115275e09f830501920cbc1ac8759055e25c4164831d107e038c0258b6f0ca126f625f80b9011704fc04547f380b607244d187f28117306404586608fe704fc3f983588d1b096454746618eba1edc09f868d0cc126c6644883e93470ca419780c9051e19bc4cec2ef03aa2754018815b180125ee09f8b9f04be2a323f9c759055e186c06f476b907e217c0c480cb0f11022e3ac875d055e1edc04580e48eb7032c3a9468d89f21cfc4eb87b112b627e2330c517171a1d543ab8759136a256c15785fb981e1914072846918120dcc2fd461b81560752306c013154117ee1dd85fa8bbb163c59343ff87fe))))) (q (q (q (ReplayFast.packedGroup 6 0x169405f886d10ce200c43b8247048a20fc16f8757129e25d453c8a0b0e79091e32c869b06520cbc198833301920ae43f8899f14c2282c41f85c310be2d3412342b9817e21b443388030ebe1d2c2388b8314f20a1c144818510561c341c28df106bd08fe0138aad10d62c3425a84c5017e21b443388030cb2009c28488750712334438087f70572159c1d486ab12a61fac6b286cb047e1ea46b543a98f361e543a587eb170629e45308a0b1aca0a1c1448185030d0ae64358875071233443fb8757161a12bc56b883f10da200c32c802708b621dc1da82b90bfa217c246845907520d641ab812f027601e21d4c329065e03241838b4d145617ac21f806f083e0ea401a8729153102d640f80a5814a340c01340a5818202d41ff80a4822f012c05f80ef934e29e2052c0ef12022384407890b0896238440789011822213405f8909014a045c5e08b6314f2221c06481690741112e58684b5098a02fc0be891f14f21d2408b82e9152e260c19883330b8a307c62a40ef8532112c4e58027155a2464077444b809623d42c6879281df02fc49d881501dd02d606080271556161c2cb859d016a20b2063c6590a761a0c31a87eb0f82153a05ac65910722d2441b852d0712153c3e3874b053e18dc41788290ffe2d2441b858f071228a46948c9d018e02d42e585c50a621df42a7882b1b8d030606083af10c1030606083ff8b2e2aac01340c1804e03041e7c49519b2025216fc35905be04a42698ca085bf111424a85a506ae0d641298129152a32820f3c329065e03241838ddd079d03060138aad076a0e3c1ff83af114222ac45682b910fa091442188a3100e2274013848d01820324225874281830e2464e804b0572162c060858b0a5a079c05e8c6f05171c0407040c180961d543b687e518ce2fe463a83c714ce359406041e7993a196401385090e9a26d458c86a50bfa13d42fc8485089a32b43ec80b105161b0c00387a50e6213ec0f3812505bd112e22c82bf079d0aae155875887ff0ed40138329065e03241d788ad100e228c45588a1057221f42468459079e093c42143cf969a0c1c5c7843f09c601bc29486bf03de240a02dc13300b50ebe65f8026871f009c65f8822870b04bc62642ab855e1c9c5dd424f8266131c0fcc2ab193d013e027885f0ed62c020e8c04b03a105ee1278ddb187d011609d8c67008a23ea077c0a5022e2f045c18a79050e05ec39e835918ea319c53240a58cb2009c2848331066603bc26284b5014a097c5c48d230da217e429987ad075e02fc32c81f8814b03bc25a84c506660cc432c80a5070a04ec5c48d230da214cc3d6838f075f05ec0b68d95105634f42288d12871f02fc32c80270a1207e61538741136a07e21c2c0ef096a0ccc05f8659004e14241af8a210eaa1d5c0bd89b5129e1a8c5c1882b0f4e13ea052c0ef098a17e435080a481df02fc32c8683147e1fc43ab874b18ce2e0c6108a78814b0ccc198832f017e304432c83850276348c1c984b5089e1c2c34187e50fe2128c3a580ef014a2e0a1c2c35f14421d5c0bd844a848b04cc122437781d6255a1adc99300a908d632c823481fb152c69886350c6603f416e42b9941617343f587c113d90a565cb87748483282c2e68179162d08d62638c85133d085e1d7856c840712d434141b590c60c0c41f418b904a0c04410404f809e064c0c581950f01013e42f819b06ed009e027869b06a2116c01f88a9004e06464b8887282ef095410b405b898e02e468e4027809e0d4434d883508b600fc454805b004e0174447825902ee24dc18e8855177e02e44d141778d360d4422d803f009e22a441a805b004e01744478259071e0d5c58f80fb0eae24cc4ba8d8b0b8616740a78c61191632420b5c13b0725017618d8319071e24da013c04f0d360d4422d803f1152156c34d835108b600fc02788a900b620d401389370cb20e3c07d816b009e1a6c1a8845b004e24dc41a805b071e03ec01f88a900ba013c447869b06a2116c01f88a9031a27520b5c25916e22c7c3ab893312ea1a042e1859d00ba053e0c88a4880bb31840ea405b86a21a6c027883508b600fc454832f118201741828301060624dc4478855177e196402d405d8d360d4422d803f009e22a419788c1051e0ca402c405b84b2131c4dc4059859227540ea82c300620564007404f86a21a6c22d803f00b615241a8869b08b600fc027805b00b222bc02e8823027e228c44e8807029e210c0da8cfd061605dc0bc816b1876032445587550eb21d74331874d136a0abc3db86a5066e2e341018aa914b9080e0588caf0d8a0b7c11c8bf0836b016c34d835108b600fc02c88af1046013c02e814f043e210a0a7c0fb017212fc6a2897b0cc101764118549065e226409f88a3100e017418583ce80bb01740bc8cbd1155017619788990cde27bc43e405b8592013c0b4805b029e017464880ab175e30ea0a7c1b5029e080a111c67f10b5053e02d8059009e05a41a8845b13aa32440558c3b12f6198425788e30222053a101c0591076013c0b4828d142620840bc8a7f106d06d602d8059009e05a4147808b056220ec18189bd10b5016e027805900b5057e3db8bfe81170a3c5cd405b865e0324164828f02d20ad415880ab060a0c04181883b112a2efc42d84bf0db61c0415787130eb2041c101835e80b3016434d835108b6) (q (ReplayFast.packedGroup 6 0x12f463281d48483189412088870732241a120c6250712163c120888f110620144448042879f03fc1658027114e24bc4958871125219641adc39906b622321ccc5cd19010d6e07f890510e2012c65d8853022a066c0c688ea85970b2c3248cbf085622b2165c027197e229a08ac0ff0266275464883010156032408a80e484b714dc6f0402f805e0e9c20a8226826f097c1ad40558cb200a45d587f10ffa298434188c30d4a102c2d6877d00fe254c3ac80548093163c1988333175612e426487f11aca31ac46189d1009204dc56c423d887e321a107c285019107a633184b683630e74239418188aa08620a0c17d0cb200a45d587f10ffa298446186a50b96359411e40ff8aa6198407f8563103d03fe4118661028220ec4e188f7036200a401388330d3620e407f84d51a7e0ed40c040ff906e162c014802701fe20ca0d8c64d0b0e270c01480271066137407f88f7107103fe41b81bd169217fc41788290ffe14b44ff863d0d22170c5de8e050f8e20943af874b0e7216ec18482a7103a208403f825904b6083c5c480ff06a9050633088230052009c419869b0ca606c40a082cb105a16640f442cb93ba0edc3ff8829105e06c441a8bcb103a196433e81bd0052009c419869b106e2d242c78b0510420b2c25784e909ae14ec4fb82850bf50b2e22a883713fe1b6421e85910a56183466283a70c8e06241f683ef0cf505063ff8829105e06c441a8bcb103a00a4013883302820b2c416859f122613a426b89f70a6e175c1cc42cb8052009c41981b102821a6c1db83b508aa26a45dc84ab0576191c25285390595060622a8bb8828320e43ff8829105e20d45e5881d0cb206f441b8b490b1614b42d98821079e134c29e84af09d2135c29d868313ee28cc3f287f10fde16ac2e589b50ebe1edc0a0873f0bfa0602269c35106520cbc41286330c850f3e41c88370a5a162c0de8b490d360edc1da868c8363270c0148027106619fc32c81bd105e20a43ff883716920f3c41688f70b1e2c1441c88210a5a27fc226863d09f6209431c881d060e06240d8860d09a518e62c7865900522eac3e387f10c7215346de88c31aca172c614467f8cb220bc41487ff095e137c3418bc31039194e4118661037a00a401388330d36194c2c3867f185e2bfc41c83b50b3a20dc5a4852d0d1b11544d48bb9094a27fa33fc8230052009c68488328cc3208c01480271b4d190e1498307169a37744fb46338312183418385eb09d201bc08e87d1073e36dc0a8460d819a1f422a9c2c90aa517fe34a86990c7a2cbc20a84728bf7122441245f9863627ba2a9c2990aa6273441945d388161c422e7c58b0a5a153c37786828b67162c6804553804e208c34d8a55150514c6005800d180113fe18583091081134e35f818909a513ee0148c4e89ef162438444f38cd213ca04cc2cd0131021601b8084833b0a3c0ce418198b606020e0c48b0381134e1838c6c899b060c58144b780522d1a217c42f125d0216042860c89470de429844838312302a235c5bb09990166146805888bb0c7c34b444b8cd21a5221cc4dd1479071622d81c485a30c4416841618cde058220bc5e91b4510062f08cca87ff123466c402f882e00ba1f3c30517d50ebe14482a086b704dc1af42df8266039a123c62f13ad01565b887cc80a3168416a819700aa0d6c3218050847f065c4ea41cd8bd218aa0b5c5b70a8103f635f84ff01022e3c22484e30a5102962d38973039a22b2013cd49004d00b6097816a804f009c556802d004e029443a823f075e218405f80fd0e921d1c4c18961079e21ac1c48469095e2aac2c38d31159a170c2f88cd50d320c7c41f40fd96c629e406480fd0be108fe016881e81fb19bc184862b05be177c34a84d1145500b601383cf004e2ab40168027014a03f411f83ff0192091c4268401110e0c7c1f34401804e24240be8a790e821d34331832f050a0b6c16e880f120202fc3d181df025e04ec379870f1b322d1c296842b1215091e01380a501fa08fc016890902fa29e43a0874d07fe0324331832f050a0b6c16e874712c2203c48080bf0cfa04cc074824713d2095c12f86d10f9e10ac0be890b123e14b4702854f0b62311a1ffc02d004e029411f867d0cde03044268133048e11ac1848886848f08fc07e80bf15f900b611f8027014a03f405f804b1396116c556824701920a1457981290cfa04cc42b84e50059091e33780c1048e215c18485f11a9503f60138aad047e009c07e8cbf11410f9e33e846b110e19ac33682df0753002c3bc40fd804e029465f88ab004e0e3c064832f0cc6228c403889d0cfa0ea4646887d108603f44f782df18550ea619786630712163c02580270a1209640bc87b50e461c94395872712b61efc37c8759150e154c1e3835517c632bc2e7813b0f0e10e207ec3890b1e012c1a880fb0172327c19086ff0e021c140ff874d12b61efc3788465096e03f41e3863707ce16c416d438f8712163c33780c1108602e464f870112b61efc2348a1d1a610b7e2708a9c8573327c08aca8b022908fe013838f155a20b401380a508b620dc5a4858f071208fc3a389610a9e14b42158838847f0a9c4af8d75047e0322123c6930d2a10642ec84d10d7908fe40e80c189ca0272052c027014a02d62848400814b009c06080a5016a08fc04a83b3004e08fc5528875088a) (ReplayFast.packedGroup 6 0x203c2158906800f1a6c10980fd03ce0ed42b380ff02fa0e2c658848b08aa1964014804b0b1e0dcc5f4881310aa06dc0038597019212bc4af86d90e8208ac4da8b3518e506de44788550912062411588f281fb03fc0be838b08aa122c0db884d015a137c48d80fd121506de07f817d0716115424586590052163c0db8bef109e2c1c26f8383087906de07f817d0b1e0dcc02e850907161964014845b03b206dc064828503d214ec437852f0a8a1dfc5838d6c842705f424584550cb203fc014869b065e0ccc19880c906f2079c1d683b50ace088448088e1101e241c6a08bcb0eae018c6338212844300a40af817d00960cc419983291a96122c22a817d0b1e0dcc0258659160a1a6c110813f05962b643f5825f0d06375c2578805100206240e04379865e032407f8379015a0e5a1bcc32902fa19640148b050b1e0dcc24b8bef11121ff4130874b187a213a1b9c37306f217040634497809605f46a581d886eb02dc57d41d98b1e1964582817d015a0dd440088590a5a17040ec447b8bd6188a230cbed0e81057e32c8bef122a1fec09f815e8857350420ac7571875102e4398935059e2b921c2c38510d50fee2488d4910be1f7c13084df068e1afc2fa808087df05cc0c28183026602dc1ac8757030f253c4ba82a114c235944618289030d0f3e1c28866878702b46a488768763200c1c2c2cf1a110bae56c81d3070a1c944a78d4284c3059c130422b819a003a110c2930b1e1964582817d037a0a6440988ed111e21540038b4d060e06242578ddd13fa01bc2f581a78442069c01a83b1083e18f422183fa844317ac0378307044208b411582eb04a604640948ad88763069c01a8716872f242c4cb85c50b96196448d84cd110e203c470890102fa03fc194832f01920e5c426816706e90e5e6fb8bab04be1fc44618d22871704cc05b8bd486eb137c4ff85910a5a0d6e3d58189112503f629689fe805f00e401780fd115d0b2e02582af0e362acc6e283c281fb1a6c05a80fc83db096456c402f805e07b445541e5859e0792130c189014908d628a8cf50789029626f804988e616441bd403b807a2862017c02f00721a6c245803b009203f445686f710c1012605680a510ed00ee2b38549076a1a6c024402f805e00ec48588a100721a6c05680fc807703fc0178039007607b411a88ac847b115426f843d0b220dec1d38cc50312346211ac84301fe012c32c80ad115204fc1cc887d152202b434d8329065e03242448189156a07020f6c0390d3607b201dc04b0d3607b4403889d114600ea0f6c0fd0592342207ec48b03ce2af41da40ad892223da017c567076a00e434d802f114201261648d0903cd00be07f8039009205bc0bf81690ace0ed432c85b30d36012c245845519c6079c32882c9100e2274451887d0e5202b442184df087a16443dc83a7005e0fbc0f680fc815b1154245865901f602b40a0c7f102821a0a056c1330ebe11c40568b2a807704cc32c8a9115f2038c12f870112ea00ec34040498ace0ed434d804903cf122c22a8c7e8093159c1da86490b1619642d9852d0922194416488a110fa012c67182bb09ea012442184df03ce10f458c838308f61fda024c45501f604cc0248141895e1b642c880d2809319642e78a6707061fc423b8471179d00ee6b288c30b96348a01cc03b0052009c49780390052009c2be40398052009c495817d120a163c07f804b11d224444088261125a165c00380390092050201cc05d02fa1964582888d11d22444014869b06a200fc28480ff007216ac244877f01921274197828516ba257a01cc0290d360d4401f8509122223a40be858f00ba06dc32c8b05111a00e46948b070b8617143bf849709321e7411e86a28073214c25788e9122220442848383071600e411a84970f3908d63bf84cb0a5e08d43cf4039887e17ac62240078b1e05f429d80c714ce0a1c144838b0fe2001c3af872d0e3e31d401c42618052009c408891111d2241449581d9095e265c2e2852d00ba1a6c1a8803f02fa163c02586590a12352c0db848d0efe12641308d43046a1d1c4b08dbc84c3244440880290d360d4401f824102520e14294822f08922792120cad9165a296211ac0291a8620ac68941d98b1e05f432c853b018e299c143828907161f943f886c30d8e26d43af85fd18ce00b468741b78c6e21bc29d85c509361dfa02ec58f070e172c694403b81fe0b2c01d88a7115e22a434f8026807700ec16580ff00ba19240db8d2d125906de32481151a5a250208ac6490d3e34b449a405d80760b2c07f8027120a24bc4958929027e169c07f802705aa01744468193142e32ec01e811510a5017616a828d004e173450587e50fe21fac4b6847103b21f040d481b7125a14b42c485710a960ee4071403b859603fc1e786270c5200ec4538807113a228c45588af11422184454804b0712163c25e813f1296323c3cd87970f2a10cc23889610f662acc13083970a962e340588cf88077189407f803b125e24ac438835b125100ee324803b14aa250201dc0ff0c5200ec43a886b10e60e2425e8ab8807700ec34f89328077090401d869f120d00ee0ff82c90c9218a4313862500960e242c7823508161e6c3cb8795178e1bc44b087eb04ae097c1e183970a960dd421183b1007605a42e287670666275445c805c881718a423284610156))) (q (q (ReplayFast.packedGroup 6 0x1d64157861b1565057e18d8039111905560258027057219240aa813f0592295449d891f10b2057c18e8a23192a07520e0c905004e192452a890a82f719bc18289ef038205ec01341c1809624ac494888d027e04520bdc04b0cde0c144f7864902aa04fc4b9858702bf0b2452a815f02f5055652a89348183001c2468aab11ee161c65f81b9004e06cc07f80fd000e06dc02580c10192198c49588a710222444496817d032e0a142968e0503d21d043a3874d15d6258452d82dd039e153c2d880a70942055468641b98052192468240c1809619f433780c1037200a4013892b10a604cc08a888d061210ba0dcc8ab071e229a0dbc8a1120a00a401341b388aa0a020d8c63d0cd619b40d841a782ea2bea063c0c7030d068e34d803f114d06760be858f1792065e0be895e830f3234421417b85560d720afc2591125050618d8ba2822b096456987b481fb352407f8007065e032408a869b143e0504033c455091619bc14989b30a6a0ed407e84dd00cd05063378141005219241d288ac8283009c34d835110e2229c01f80c10bde214c4468125826602dc57e41159a921a6c50f8125114200a401381151209049650f80a50d360456337848b08aa251c326829303ce26cc2ba83b4814b19bc34d8351014a00a401f802701822aac495887110a6161c02581330072223418489ee814b19bc052887d07ce27ba052c0a5027e031e43088ab0b1e012c01c40a590c222ac454858f009600e40608133108501be259803a80ab0a4c0cb82c7140900ee2e885c90f0500e60bc81ec800f001c55d803b0072001c07f887900aa0324197890d00962fa449b405590f224dc486829300aa164c29a806f125e115432386770cf21004539406f8a6a164c09f88191242009c01488af05922ecc53d81e310b612fc0fc40558d362534013892f091603f201dc03b03ca015401d800701fe031c08a80c90d36046c1da8535157a1154197812500520a140af806f18760d5c4398259028101be0528285005219643aa8bed00dd0506447898b02d2063c29d84af009104961978861114222a40258be8823711546718bb9094a12ac21e85911459045634d829308aa03f42c98535157a191c33b8679073a289423b85610bc6179401881a281fb115414983b519c62ee42528679087a164450740c7891600ea052c133016e2dca037c285065e00a432c87550eae1d344da894f12ea0b7458c898114c22824092849f015e174a033c45508b2221450640558076001c028c491138500ee34d8351007200ec020c029007d00ee01c800701fe0d4402085a100aa229c4948051032e0b5409f806701920cbc1ac8759055e08fc0d98c9118fa02ac192803b01c9019e0cb85a105aa0a3c1588303056a0b541358dab01a9015608a8026808300e400380ff0d360104064832f00aa2414453892910e204fc1ac8759055e2acc05580638592072202ac0270c92196434d824512fa22a449a82c90b3a14d455e81c914f606e463040418082015448288a7125221c4025813f05920674204888c80ab1964122897d11522154164830313aa27c4645404180822414453892910e2012c164813f033a223412c8af880830ca4013869f1026245448388a910e6093c02c830310a900e65568006805f350c6ca80af16c9001e01c8007005e079443c402f805e001c49e890d01fe00e40be804b016a24dc09f89e71a960324245885b127a24342c7817d037a0a640208329068e2b54040825304b222540c4830700ce015402484570faa105c06682e70235015642d830708b607141f481f30451010649e890d0b1e05f414c829310b606f422d8ad904b222540c48307169a37741f4817b082e01bc0d340078072001c02081e510e90106017803901fe001c484891911e22054014869b009601044998bfb17962fa4194832f01920a4c02a806315ea2d340c483070382377427486bc80ab04fc02588bc808300bc01c848b000e2464478881508aa010402a885709be02944e2843d0b2202ac1d38bc1112206240648b73008f04a43f0404181fe122c48c88f1102a115432c829906520cbc064804115ea098442b8bab02810106056833106522424025891911e22054245893b076a163467182eb09ea09641a982411122350c130874910ae2a5c05b80da800f00e424584550cb200bc07f869b000e011c06381e7076a1bdc436880310ce21ac4398c3b17d21d5c020894f12ea2f9469c40c7807200bc0038455091603f4063838481fb00e40178047000e11542458659005203fc34d80fd0d4e13d467183b50dee200c43385f1047a20fc32283ee81fb060c32c80ff0ffa1fdc3af874b12ea0d6469c8133050a0fec0644047800e03fc245869b06520cbc199833101920a4c02381e7076a159c37b840b10d604fc07e883f030e17c45a68189060e07046ee84e91455061e09f80fd107e219c401886d0cb21a6c6a087570f622f140c3885f00f2062421a84af0381061e505825d0fe2376436640fd816e346c4044047870a0a4c194848b0cb200a41e7804708462fbc43687f9059e1bdc37a82c31b962472023c48b08aa031c0c183fb016e04cc2458455018e060c1988333076203f43ab870106be036c023807881fb05cc0c28183030d031e1e1852d0b1227fc25780c714ce0e0c5ee87f0800f196407f817d042603f4003890111c2) (ReplayFast.packedGroup 6 0x19cc338808d1a6627f422d8d49158a21cc483807502be178c2af8169022d023600d80690cea19c4339865700e6228c40388a911322e3c09f84bd06560cb41fe89ab0d061fc43f7875f08e21edc28b813f000e0d7c04686f30da61ea43c280e309fa32741dd843680d301cc00d8329021201a45b1874715d62584699845b0d6e181c30286b906ce352449a850510e627f403a809f00b609640ba8ba712662dec483858d15a1027e221827908f501d62ce85a502be241a034c073021234cc1948d4910e60d9c35b86050d7214144fe84430106181c49a80c91026245405f8007161a12bc263885500d202a43ab870100ea0ce411d823306be04a404f888f03120c1c2f5811d083e00cc007409f9a6601cc04f81751266045c5bd890681532c3425780bf129e256c4ba8b830c6218dc34084650b8602a2084c01b06521ae435b83670a0a18145c7844300360ca435b8607115a17dc35c84f500e622a469787b112ea1eec238875f0f5e25b425e813f00362f144d583ab0d0e094c31685c300e2188c430858701c6070c2b740bd8a06123455583df0d7614842bc813c80eb048406f407380e618f41ff83de80e309ac031c5a70c45006e003801b00e2195c03a88c906560cb40038062814b1ca430f40778a0610fc2718076813f162c5d381791b921f1a03ac97100e219c4339863f0652116c16482c300af25cc4ef848f09021aec128857b037602040048159001a110c30a805713aa324406a811100e901de35d85250c121afa03ac069013d01ce1948a4080e3006c064832b065a015400380c90cbe018e65f8939027e12f434189ab0fd61fbc3ca87b7127212f41648925103619f456d890f086a1b443d684fd0df63274055838900c624fa02ac329009f1ae424089de809b13d435c401b8652006c212804d122a04fc027884f0172078a027c04d122a001c492867507c60f841ed807700ea01c4147830305de013c629877b007a3002027c13f17fe1ec44ba84bd084a078c34380ab0b9a0adc48c815b03423002026c00714be2492022c4ad01ed00f606585d48077032c60040238196068415b401b803604fc09980070652008c147867510ba0b24161830313aa0acc01881590f19008e1478329007500863b4870e8037013c00d835f0eae25d40d9875d0f6e001c010801b06be1d5c4ba8045051e0ca40038023007702944ce40238cae19d434089390b9a2ab449f4021897a0f5c0dc81271a8d006e02282590466097412981ff05b2001c00d8021004606cc6a683ab0d061a1c0bb862d0ba2081403981271a5e078c3d787bb0f6202c405e896d08e2256c53a80e318b200ec3b086e30e421f4c0268601077a0ee42b68201035e055a011c7f10fde11c43db8c0f14a60f5a010c1b5051e0ca422d81c5156e016417882ef03b202ac08781c9001207d40fb80d5010203d40868109001a110404f803d01b61c044ad89750d061a1c31785c30152119a00dc1b503fe0ca425784bd096a13140e281c1156e06dc0ec81e900b2353414782f101560bbc0ee825303fe116c06f87010e66256c00d85c3040a081c02a8751049a16fc0048153010203546ee810d02120034220841f013e0e0c01e8465004611444ab401b9a9a02ac340862f08ca07e400d8021041907e63c186eb00be156c10641e983fe2adc0ec80ab1a35076614781b5038a0bbc13e828f036a071417781c98ea21ada0bbc1b302ee174434341b585b225c40da41c58cea2ada0bbc259038a05dc4b88802838b25c4433405580aa353c43940558b9a353c42a8055126506de4768a4111f90296181885d14822152022c04f0089016e520888e809f016c3178c06808b02941478329008a08bc119835f0eae1d6415781d9009e07140558a0715520b244ea82c300b200c40ac82950375011619480070392011409381e3038a02940db89d5055a06343a18c6083c7281c3d883d6808b001c0ec804f0392029416c804503aa0ce4402880103121d6a0ecc0a519c2212c3c08b131081072605581c482af06cc527815712ad071605281d48383206c52f8812837325d40d9895b0d061a1c53a8c590cb6101c36541b7912e297c44741b38cba080a0d1c4a30a9d05ee12580808113022403c4141957e157a08dc66b0d7903f661c8698818f031415340c18172276c1ac4007800e03f41a880c1091e031c69f817a81ff202405b8b5081fb001c2d28bb3091e001a060cd03000d029618183011081019e0258114800f35240034027863a2c4c42588ea800f03f400380ff0d3602940d1802710e2122c0d98873027e0304430802900ce046c06483b50cc61cd42c9853507821d544da86a50582291a013c027028200a443041a3814a155c0d141b389162aac26e843d036215620d1c0a501fa03fc1a880c1036e2ab40bd804b004e00a45f488a8818f06e401340c19a160296003869b06a2029406081a310c200a4063803e834702940a089cf10e10506013864914aa21da060c48d197e21840148027036621c2052c69b01820294063c48b11ee0ed40f340a58282030400380ff06a206dc0af813f014a0324063817b914e00a40d140c78572259406340a5814a06da0afc9331252272c4544155946a210a0a0c9cf018203f400380ff038205ec06481c10096055449589290b1e04fc0af8115111a05044f784a70cd61e7427688531832)) (q (ReplayFast.packedGroup 6 0x15044b5806b03e2089a09ec557024d022609f828513022bcc3a48953006e1edc3ac8bff01120d6209dc4d71af904be23b868b08e904360c98c9081130cb41958285144e02245794027824e2734167802710f219a44e682cf08aa122c69f89c30432139c26a82bf145618141e54027804e049c4e682cf107e0b2443080b70916217c4e188750be217346fd810c824f006c2be4115941226144c04111890e140c29085230136052a087c9790cd21a6c2f080b51ade245a060c48b1251009e00d80c10cd2015c01380c91a9221c443084eb050a1a442e180b510ea17c414f874712c2043669f886b0216015443b40c1818204266a4885e8183006c6a4887110f221b44338803021221d42e6810d10c217c41418873027e03040648d3f0cea0a4c1a4848b08aa015432386b9123e14ac27a81fb1b1227fa086c10910ea173400d887105920a340678af1056a05a46c587eb1a7e193c3e0886b0b2e1a72084c01b0aae21c2070c4e909ae27f206fc77d0cba22e2060c2850cbe1a0453e87e50fe2097412a874d0ebe1d2c08f898112be0e4c05d80af1aa502f624584551a220862013c21d09d6009c43840b58cd22f6a054c5cd0306042a049c487198502360c28d5880e7032c3c04069897612c422f81a2805b17645ca401b800e00b40398939027e006c22d8d4910f6023445880bf1a661e8c4a28897158a01a4487862b009623241428ce6811b001c0168073127204fc00d82c906b22b6c3ac890f055e22da039c02d000e32fc03988b0810b02041a58d8080ab165c04288f700aa181c327847f057a1aea026c9b706b100b6016813300360302016c04d005a02340498855177e006c05f80070552352441f87a3108217a40864093805a001c1548057011a01340648b630e92260c54b87410e9a02fc33e801b08b62f646b1879901be24545a2888f025e04ec049405786160d241498056814724cc48389cb10e50236046804d005a116c6a48d03107e21344e58c2d10ae1b5c2f6859d0281024e142809305b60b740ef86f30e1e1e846cc8405161d0236046802c812719943338246811b140c4f084e5011a2842033c4bb071901360268093115204fc421802d003602546a4818710c209641aa875d0f6e028c25784d9171e31ec27a851108622b1453688a10b3a019c45540a39a92218400d8a111862019c1514093809a210c01684e5142202542ec8b8f0a022784046c6090c221afc292404d997e013400d8bbf005a25c41648973107e29fc56d8857109a012c08a8c0509e501d62ec8c32809b00b4146831d000e0aa410e8693083213642ec8530805b006c016804d115e02d42cd8936809b00b4141804d1a663524439845b00ea19345ce845b009a34cc03a80bf0096057c145894f19a229e41c1816901522d0c447404d803622a409f897d06b2195c32f875d01921edc1a4804d1a5d02162cb82f30c9d015647b85970c0e160c2bf847f16fd00b600d802d10b60a3416481db112a015412c8cbf126e04fc1aa8759055e038c0258bd680ab00b44b88878805b00b465f805480770a3433a834906060bbc4ea81d502b600ea02ac2c90036193c53f85970b0e169402d80c90cbe25f44998935120e012c02a8ca280b719d41a4804e80ab09645d38bc70f8d00b60168971107d00b600d802d0606032432f897d197e0642016c01b03aa32fc055802d140e1052016c9f510e5006e0168007003625141548055116202fc02d80a3129e25245b184af097e232434a830b10b901a66a48ac50bc2024a02dc007005a015404688b080ab001c016801b128a0aa4194828d13be25cc164847d0586191c2bb816300aa15540b54055805a001c00d8945055232fc4ef848f121e25cc49c8693063a217405c89f90f360e546e0402d865201a402a80bd01920cac196810906a604fc09d813316c61d1c39b874913062a5c3a0874d0796001c15486b9148214144098915177e043c016831f0e16016c0548915050a02fc04289fd0b6a1a4407084af0d522c3c2348b590032078444f4085810a0382084c055017a0424064408581f60ff4276808514962842087cdf50d2616d44fe40bd8652015403480bd000e0aa435c850505260f2c05f86050a62179c086c691095e35ca05ec007065201a41548a410526015c184805b065201a400382a90526015c02a80a914f21d2454b830b05be2152054c18302ea24cc55d887280d302a4339801b0ce230fc31e8329017a04fc03440bd926e2aac05e8cc909c6216a034c01b00aa02fc054821500d102a6194801b0151042605f821481532f9c2dc40958bce13b450840578d6e1a545aa84190d2616d4298405580aa025402b8329000e0aa452088a905b20d441b386b90d6e14143028b8f0886179c56280711bea2844450886109da210c1908a351476027a02bc329000e0aa40274055803622bc02a86710ce60ca422d828d05920b0c4b8805680ab006c02a88ae812b0ca400d80950151041625f81048153006c03483290192013c56286b90d6e352445788a911421414303860510c2012c4568b8f0b1a37d42f38a1506160f9c421825913a628d438288ab15d616746218564812b2904034c6690cea231a00dc0690036001c4588d33011b24e4039c48d017e001c22d8aad127e158c43d80931a4e111404a85a507661d1c1ec894280d3006c03980690c76) (ReplayFast.packedGroup 6 0x27ba056c67115361ada04bc503148210f4338837c811f19c43054041801a002c1bd837f08e500fe00d806b1262079443d403384b200ac00d81c10e8e2584575874112da060c14280290a5a162c700854f0b7a312c0e58407035a0e443b1873b0e9e180410b402b80960672012c86f03f618d404b400981ae0024164889a8013002446c859d0c9a009424588d4804b002446c80d910ca167401f8aad11ad002606c8865104e002404788d48013036443280251a7e233c0198d3f119e03644328025008222cc142829f0e8e25842c7800911ee00aa020c0d910ca00940048041108e209c05b82a7158a1d243a388cf152e258455888d7155a23642c789cb11aa1244056802b91b614b44e4854e804b05f446c859d0056009429a88da8083036443280d70082209c06c8865001219342ce85970b4a23641da88cf1396235422a88f3138a079c3028d9c8083192c01288db01da122c246804081db181c6ce40d9859e035e4b48ac5119e0364326859d11b2277c06b40d9919e2dd446d886501da167446c80f5139a123446b88cf11aa0e24413852d0b1a002464881d502d203642a788dd0f8a30344c18dac81eb03b42ce80d711b103b65ba88db004a219206cc8d5097a209c467852d0712163c2a784f70f8a18bc4c18dad108e315c6f1888081af273446a886501ea226a068c59d021e270a058c50318f501a62c78c6f0f7e256c2ee8a87016201a201fc02511b6142422d8973113601540204025807e0092023c58d03a100fe01f817d11b200ac31d816902ea22040b783830bca19342468ac50916233c46a8041104e16341b3804b19a209e43b789630c4500fe3268ac3119e00ce24588d5022e209a015c16902ea262c4404011805214b42c5896f1779002600888cf0b4a0024012c9731135002614c8011119e002469f80d88023004446c859d15ee004446c859d001225cc06c4011804a23541c485430022235c00480ab104e00ac4b989710b0e165c43288db146a14b406a8c5702d603b42a788dd0f8a30344c181d7032500ae00480d8804b02ac6a4882710ca012c24589df113605f44d382a6802332fc00480d9155a23640048491015a342446d852d0b120b246a4889b10ca05f422a89ff09be034a004c01111ae002455688d88013002401f889a80130a6406888dd0a860094019801111ae035c467802b00620024055811311aa124406680ad104e236c2c48b5b0b4e21940be804b054e1d243a38a9715d625840e98bbd174e094c2e18881045a089c19182e305ca07cc2a089ad01b6011c3eb40d7892a035a089c01111ae12342b1886501eb272c41340d18022235c01980310156049c01f80d11135035e2d28cc681a33524681882710ca233c0be89cb054e23543a38191015a25842e18bbd11b500fe0088cbf11ad004601980310156004446e8127007e0344065884711aa150c4b989d51a92277c52a85870636236c0b5852d179900fe00888dd113600c401981270a86142405580d701f6033401f804107e21364225809d00aa059206bc847113602ac41380d7026a03d201fc0cd007e1a4c0898690824f2364521859d0ac90046055801111aa0344066889b108e209c09a855711b203d66a48d3f10ca233c0be81b8802302ac00880ed12e602ac0088881113603d455d88d90b9a060c15384bd0e92254c4c187eb0d0a18bc4fd40f58a12116c44d8041015600440768881097a00cc018886502ea077446c825b0aca15842e185e30c7619046ef800b01ae22cc07a812683bb21940ee889a81db220425e85a70b3a169443288d902d6233c2e68cdc8083010446f4011806200cc0b788d90022226c01280ed10ca0776047882682df16745a140ed859e285a008c4bd006600c400880ab1016234446580cb104e211c09a81dd11b2277c4b98d4913aa0a3416485870b2e1694432830111b6233c4598d910a5a0e2432f8715179a3294082816f0b961714076837683bb167465541db8a72262a0ecca0b0dde2e9a073c0b9098e076409a870101cd07664ad897516d1072626a8a1a838b0c4461241c38b9a0fca0e0c285131d05c609c835e82cb22cc46d88d911360a14152874712c228442e18bbd02e1049e1498869069218841788165060e049a01fc029053a19a401f41b980962bea0dbc007036b24c40d9c01b107906be2498a92834b0cd416d82390d49068e34c86950cda1f6a0d0c48b0879064e34c86950cda0fc20c8c49109ba255431e8472830f353445c40f98cde03e20bbc5cd150105ae46c888102f2219201ac0cf006a1b620b1c1790b9a0e6463c862d0eae1efc2a8415d9aca3534448403588aa00d2097c28d180100d60ae831909d2135c067812f051a058c33886470a7e0e04648803519e5058e005800d192225c40d2412f851a033c522848b025d057606781d482af05640ae82c282a705f40e941218242038a09ec165008a0bda093c675039221a2035cd49004e01ac00d8871024e0c6c430830901920a1434d8b33107e04cc2c041278cd237d434986950bbe13545154089863e11742b4869280d7352443c8127091601ac064865f004e07fc562805513be0ed4430809319c621cc27a813f011210a44d5406b9a92049c013848b08aa188409e806a82970a4c0c48307169a0124274860280d70d2433a836700aa193435c86b704f21414302860f1456)))) (q (q (q (ReplayFast.packedGroup 6 0x235a07cc937004e22a407c811985a6273402940f9804e22a449b83110346087434c866d0cd627f420e8059068203e408c41a3926e13b426c89fd004e22a4188866b0d2616dc4ef828d073504b60e586b481630cb40968358808b02c44944027804e24a402280b1803620d2022c937004e24a402288350162241c4938ada816302fc49988d7076e0e2405182d7041a14b42c481a3095e11a43cb896103ee153c2e1816903060584447831504de2c44349822d044a19b4335841b049602c20d1c5890a5a0e2407f80c9050a06bc34c85c313da068c3e3888f0e96365a0d7c31514a22802013c1af004d068e18a81a31062003a109c0c103b906be22d81ae841b0b5c0f141af800e081c46b4045924e29fa013c93712720a7441a80450192009c69f820d11ae06bc035420d862a05dc21c844a835f186442a80b7177e241c025828515e5009e49c8937008a032441a888f041a235c013821303ca06bc019893284270964483802b01a224ca106c45b040f030466b415385ae33da022c9390b76081c0a9833f05fe01120a9c15311ad081e184862b0896177c21c4153927220d403585bb10aa02dc0e68d3f01a2223c483893304b20bd4025858f0e8e2bac0a9414b82ce052a101c7431151069e19d8d8506d6090c469411991160462097c28f15c5045618b84eb145e30d434c40d38fa2010600d88eb00821f541bf837b000e1e3408a81a709d6034c6794115800e1e34020812f0fa90106003878d003623ac02087b90cfa0fac1bd83f5059200d468484f10341010600d88eb0916001c3c6801b11d60dfc1c083eb06f60fd41fb8477008202ac2578115040504be334812e8407188453141a78cd20fac1fa83f7034e0a3429841a78cfa0fac1fa83f70f7208143e5801b00d623ac10180410e3a124c24880d30eea003c30c804b027e069c3c042058cd2061a101c3f7015602dc1ea871c83fb18241a286ba81db159c139407781da01da07ac0f500ed015602a807683f72b7c03b41f996ea01da0fbc5670b2907d62b3891e83e3159c12441e9975201da0f2caed00ed078e68a807683bb23dc03b41d1876601da0e7c59900ed06ee2b381ba8397181c03b41b98ace15020ccc5670769064e2cb8076828b26ec03b4111851e0be43f440b1801a07f2022c6750d6e1ae40588751008a0bb2058c297008a0bc2042c2671b9d01de03b8085193624d203bc839010a24d446d801b000e24b44a1807709b6133c058899880ef236c0038943010a24d40c98111028a0d346bd86bf011e01dc4cc4111810a24d441c88db003624b400381111285064e46d8007128602145b3893483230d0c35c41879a56335a0bbc3151b8505ae196832b18ee2822093c37106d609d419e411d859a099207fc66f05fe1a52042c085158a242a042c16b115a04746a4887702fa03fc4628285010a216414f8749152e049a042c08511b605dc4a0831703c6072c0c3869482ef05dc496816b115a03fc4628285023a352443b817d097a32cc14f4177810a236c0c881771281064618b84eb03a227020bbc1771a7e242a0bbc0ff118a05ac456865f023a352443b817d050a0a7c3a4874712c2254c3f581771126163c57586f90e8226d4014891d11ea205c41c804b02a6073c118819112860cdc6d28dd70ece06620c8c085114a236a0bbc11d1a9221dc2c7816b115a05f40bb414385fa06440a1888b067a06e20c8c36b03220dc207fc08511b603fc0c9833d05fa077413682cd06d1078e2f38db083bb021446d80ff0102064e17e827f02860cec1b6419184fe0cf207fc08511b6216407f82ff05f62504449811d0b9a130c0b588ad1a9221dc0be8191123e28cc544899083232b6c04282cd11b503fe07f80850dba236a07fc8590322250c41c816b115a04746a4887702fa021446d80ff128219bc34a84190d2617644cc84a914ed064642c808511b60cfc1b68129158a242c41c816b115a04746a4887702fa045a0c3c69309b2064a0b2c28505c1047608e893a824f347c41c411d810a2e1446d408582d622b40038943010a216409c8165125a34fc093890b10ee047449d80d1128220e4261804b016e187208ec00712860594496812710ee34fc485808510b204e40b588ad02fa20e408bc04b06e902160c880071286049c43b8117112605ac4568d3f1216021446288390096026c537411782d622b40038943024e21dc69f890b010a231414288390096026c14f81690b46076c4c5816f07460e0204dc13f1179021600389430322049c43b816b115a16ec4a0891d11ea205c41c8085112631e43ab894f12ea26440178631030d02160ff818903ba1eac08b80cd060e19d427485eb073e047420f809b0109049e0de812680f301e401786cc83bb224c036835a83af0a3c40641d1986e072e336866b133106e61368368833b12fc38341938bb226620b5c9cf125a05ac4e782c9051a064c15882b3006230740c982c9051a0acc1588859192a055c3f181431091064e16486510326123449a4193939e24b40b582f9061e0c4418688c510b22504449865f059212fc53f8aa71276161c2d28de3121506460b2892c82d7236c0b2c01b1071049e0358838822f0624183834905262d346ee898c80df1a0c0378680811b02346a14113826a0dd2087c0af075d036606c8ba681eb165c3038a6881b3173438140d7862a) (ReplayFast.packedGroup 6 0x446d240b3802202ca108c011117108360088aa0808700440214207802227420fdc0110f9907ce00886c083db00443c141e980221b420f3c0110725078e00886d283af00443be418d80221b320acc0110671034e09a895d16ad00360ac81ba8017003400580d2814701440c680cb01461f2a0c6c0510196006c3e880a3831a329a028c82100362202008c1ed03ce161c0f1890103d22444008892108461084051886d00a212f462d87b30e36075a028c051013907b6028809d0c4a004449081e9122212f43f38c5a83cf014432741e38b4a2b9c028c05103cd028e02888a303d2244416a80a303c507a602889cf114507660cc89a8835f045463d419585a6027601c8650802306bc00888a3013a076446882d10ee206bc00888a303b22344188809d032a30920ecc09d000e249407c882e813b21b40ec809c83cf0b24451409d835e004445182c9035e00444518ac51202108c2108a7f139a246441789110a5a0e2400d809d077e234432485c306220a7434941d9835e1634562890083af317c41741af835e015449241af80a2228c00381af11a107460288616834b198c0d2403f81a200fa0e0c2cd16d50536284814c8363142427741a98a12141a007c527001d059e292800e82930524007415b89a2003a0a9c51f001d054628e800e828f112400741458a36003a09dc501001d0456281800e820310fc00740ff89c2003a076c4df001d038628c800e81b7137400740c18922003a04bc147001d01460088193105e0144468801b15ee2442028c2cd00a2193a049c495001d0146028886d0022051448c882f039e24044e589cd12210146167801103c500e6246800e802320bc028800f0022234401c801b027e01ac48880931a7e2402049c425084610842c6804b046900464178011084a109c21184210052024c4368be11202163402583c50eda25b44da85731b4206a4060892481270b5c2d3809315ce2402049c5a70126244416b89ae81270b5c014809d19ee2462028c48d19ae20bc468801b000e2444492864d1a12024c0cc83c9057e025a008c0111222014443680db0b5220bc00d8aa711a1036e008891100a221b401489010147027448c882f0036054c468409d884e108c210852d0b120e244d24051813a2f84028409d8846108401489010b1a20bc02583c50eda1ddc4b6874b014618d45c1405181b62342008c921084e108c04e800f0922137407089251422170c02889190022158c43640e1800e27cc468409d924200a4284809d0f5e25b44da80e101da1a6c5f780390cc603fc06440ed805203b2070c09d0f5e25b44908029095e0384076c48b124a19342c380a30a5a034448c40e18a121094213842100521a6c4ec80390c5a028c2c38aa6813b248421284210a1e2ffc25780ed01c20a14064809d01fe213c09c88d081db2ffc014874112da03b4051852d0aae2462076c9210b0e1934249882f120204d409f8589109e045446840e1884a10842878bff01da2464070884f026a20ba076c4af01da213c08082a081db027445d81c11a422222070c4250842143c2578bff01c2234409f882e81c328bc24581b081b7006c41740c1859a0d0c66b82c30c7e34aa056c88d1a7e221a051c423084e15b204dcbff1aae1304422406d8916115c1f6843d0b220e9c0e781e903a207ea01cc0390012009c0db40498312059c02440458866130428b40398012001c0db80390aae24fa020c17503d900fe4e18cef0b3a139c26a846d14d62f4a01cc009000e20f401f8009000e003c0db883d1a7e243c2c4813f053206f40be804b1a96217457d8ad9007202ac1298897013603240c48307008201b409d822903e603b40058b3704e2011204dc09b12bd01160a88482801f003c051845b0425009e24581dc801f003c051845b0182270a007c0a3015a0834499845b004e19f406d800f1182056c1a486750d72030422a86d90a0a075a007c04510e6003c454817d0052028c296858b004e116c32f828512be1d043a387d912c211342a78383018211da06dc19903ce028a056c1d9015608340cc8907126614b402288730b16028c22d817d054e1d243a38a9712c2153c1c18835040e012c46b8455139a079c0d082bb057e036c05680e1177d083669f80a282b70d2433a80a302b6122c0a540a383b224a441a820d008a16942ce80a2841b24a441a801b154e235a022c0451642235a022c045106907de1878af083af075c23b415b82b6076600788a883af104c278415f8dba2daa0adc88f106a056c0af8a7f124e006c060415f906a056c24788351afe241c14c848b02bd068e39287bf174d056e01389c30c9a24cc2d381930b4a21cc5d389070f8e012c39687b504b2335c46b40c5818a280a007c835001e24cc4e789290036235c02cc2d314fd003e4e789290036235c0d181f7004e016432c815b13aa273c494801b11ae0b4c0d181f7004e016432c815b03ae223c0cd8b7d001d075e0d181f7004e076402c415b82b6009a02cc1f70346273c494801b11ae009c49c812f00b2056e187830d10aa223c26380d880b3273c494801b11ae24e41a18058825f0b4c32b865f01920be4097833f03ae0da435b815b04221d420fbc9cf1252006c46b81af85a607e20d1c873139e24a400d88d705a625a2022c00701f224e2013c0271152273c02240f9837a01aa022c0f9008a)) (q (ReplayFast.packedGroup 6 0x17c4036c0e302661c02016c02d00a202b4075887d104200b444080b710be001c44b8051111a012c01f85f11a9621041fc84eb00da2842075c02d00a2273c44640cb862236b43cb89611b5227b40b485c313c62b8a016c02d0322046443e402d832221f418882d3170a22440d0888701d602ac06780cb111a1e0414882b102d207e46d487c513062abc25786950d3219b401640eb832221f418882d3056618fc34980eb005906860c88add10f906461668b991642217c66b8b85112220844e58190819b03341f5419189162232039c87d108201cc473418185ae2c2a0bfc17f059a325a0afc2cd02bd05fe4408051000e223444b80c10c9a064c2d280b1833202c2084c4d50cda115c10c406d80da042205bc00701f2225a036c8910d1e170c0bf8181016e1d1c4b0806d06a206441c18bdf039e320c0d0888c83230d443a38961150a2f7a036caf500d906060bf8af511221a3c27f884110fe0c5c0cb874712c201b644885c300a222340f288870b1e1534016852b00d905fe44885c3177a1f1c3a580b709fe381443f40b795ea0a9c05b882082f705241b74153830628020a2c389140104ee0a9836e81bb04d406e40b181821154058406583fe0c82011c02300c9036e4a2829d076e150c06d4133804a17144a787bf12ea0a7c6ad88cd0021049e0d5821681b7030406d40bd89d2135c5e9402b805602f446f402b8056176414e83170d2502f605e84eb036902f601585d9053a1a42015c02b017a21ea015c127053a08744588d21112e00ac41e40bd817a09a446f40bd824e0a7467781b3017a24c2093c4d9167d036e06d81808247036c348411d8966081a085c11500721212081c6b7028e0d3207bc605014903ae26c821c807b25cc2ce803c808f259c023403d807a223400788d5000e25c44388259125605e441980eb158a2414025855d0e4a1efc5d3892f053a21c441980f7023a0c7442981330da903de09f86d481d70b240fc4061865a33a201ec00f11aa00f445f80610b86001c498811112e221c465d897310a6169448289df125e20cc099804b01c61c044ba8b09007102c608a8484814303dc1b8406180c224c400388d504ee0184498800711aa0b4c1868b7d01420da41b8819101ed018603088d5061a0b4c0a24061807a22fc0508111125e197c0ff881111d232ec4b988530b0e35242d281930b3a21c4482892b0a5a1a043f887eb0ebe1c643e080b1026e2fdc613810b0a96078c0f3816902fe0e1c3728c910d86018405580eb020604cc4194111863626fa07bc22d044a02440bd40a1814217a449740a1807a22fc32f8123001e32ec4b988d510a6183c0038931014213d4526813a807b00f446a833b06020b1413b8368807b03dc33a803d164903de0038930807b00f407b8931000e235201ec03d051e0c04088833b05e219e40d4803d06020cec17681ef024e05260a48080824f0c04162812681ef367435980f68323066c47540f7860219d414782f1007b12b401e80f6823b1a4c34a84190bb208ba007c2cd03f2003c59088710652023c5c2892b023a214c0a188bf050a02a44468e010b9a24bc18b86dd06d10476110808f164221c45c2892b02fa20cc09a864f0b4a045c482400f801e2c8443840a986260472007cadb1066023c007893106a224140548b851256069c45f8663040206444294201850a012c132888d14de38043a087470e9a2bac16d82010f6902a6047819110a6050c18b8313117e24bc4468a6f0e8e2e144b080a912550646419804b011e29fc328892b007205f4089408f801e24c445382d303f2023c2c385a70b3a21c4495852d032222fc331823d061a0c444468cb9125d08f645382d30dba0da41b881c1868227540ea888b15c1064645382d30dba0be46c2408f914e0b4c327400f859a193c16688330322003c0c985a710e21694482859d1256023c44681c1010209fc0bc8d2b16d634dc094888b114e08ee08b88528383195c334892f01b2130c429888b02bd06466cd81fc811f167449585a5120a169c438800f04ee0514189808f00f605340e0414584ee35a2047c6c910a60c34453817d038204a408b8832801f064433986710f3a040411d8aa7028a223413b808f0c3e052435686af001e192c1b7423b832219cc091888d028a2a9a0c8c115032108e636e8081029207020a2c239125e19a40a2860f0bce176435a813b0f3908e62ce892b0b4a24142d388710326173411c8195114d05163348693142203fc0ad879d0c0a31ec35b814506c6187a11cc17902161f1c3a5823914de22fa11cc675067e01f20b2c65f130d023e3a2808104ee18240fe813b0246187c080808f0f39048e2f585db0f39028635d834d0d6a31ec59b86730f3901f608a86b8803b00740b6807d0b62059416d812301421b12044c88d0112214a118c2fb024e0da40a4833c834f235416681a704c500f60c48307051e00f4475422f82b61e72015c02b04622b1a015c17508b600fc69f893f121e012c11782590056232423582359a962172117cd3f121e012c14e817511be08bc51780c102262172118c931036e272c46f8b85127d08be66b88de8457030432642298d8e063206fcb8501bd088601c8cd681bf0a7400380088023004406f406f802201ba03cc01100f105ae008816a80d3004403442178022255a03ec01100f908560088d408427) (ReplayFast.packedGroup 6 0x296538831101f9020e5538b850b4a20dc6d4882c80e3034433480ff022a1ad43078a10806b184c3028587069a020c1a4882506521ffc414859d00e220dc40f803500c600b45088179095e36d40e4881d10660e246d487bd0f8a13dc3a689830c6e18bc22882db05ba11a40ef81e101d2030c1144035906e207c2fb8349104a0ca43ff88291076197c05288230592194401a8833008600e201ac2c90686209c0998035009a2072052c81f106e14b432f87ff105200a41428b491c02065c27d85cb0b8a1d043a3874d12da258416e856f1b7a12840538126803b130400e4063869a09e433485e90262051c09180f7014a20cc0e5811100c602d40ad80de80c70d340a386230692209403188371046207c5a481970e8e25845d64131806e20dc2f48669069a09e41a488250bf227bc0288a111a920c7c40f8b49103a065c3a487471306258409885a5105a0f440c88832826319a408f8623043614b42c584470c0a153c41681c9071220ca01bc59d006d03fe0ad80ff035e27da08ec50513ed03d6142815281bf03fc4fb40b38896308c6da404d86a2122c026405f8aae017a039c25304b2188c037c5e50059017e6c98833104e130c09c87ff1052017c6ba8a3f1af22d943ab87b106be355c60c405f8b3a25cc028404d904e013419484c30272001c41e87ff1052270c2b1864d03ba20dc40f85870a5a017c27a8a4d0a26189432b87af0f761ec435b896d0ebe1d2c4ba85f70ade0d7c0df89df0166014202fc007107a158c40f832909861ffc41486b90cae19d44ef8683104a01cc028404d898604e402684f5147207640ee4037857e193a00ac64d01be10b2009c93f000e2362002c18f0059000e00d8836800309ec0ba8259000a00044af8ac1130a000a002c03704b22f1413d835702e205d411b80050fda1d1c6a682f5053e00541448287149e12cc2608829042d001601b81750e6e08241058013081a172402f86e90dca1bac414882b196a07cc32e806e800300dc12c835f026209ec1ab817102ea03d40f3818d0e6e1cbc000800510560a7c4a987eb000e000a07ac27b04b20d7c098803702ea0d5c3a3895f000e0562001c35706be04c401b8d4d00060562002c1e70e5e00141ee820d03d5000e014895f0cbe0a14230816a800300dc0018001002a004c153874712a61cdc3f581eb1a9a05aa058c0290cbe2fb40b540a9920a12f448640a180d6207a028c0471162001c44d805100d3064c553405180d201441014069808e22c4003889b059a208c07a85a710c202c445582a3008e22c4003889b100e273445380690e02028401680a913a6210a07cc9611b51028641180f50b4e218405888ab0546011c4588007113605240bc81a9115d01a64ad87bf00d236b44f6816902f2170c0168c6304ee02841b440f5808e22c40038aa71135034601c864c8163011c4588007170a226a03dc0a90059014602388b1000e0682023c07b1046011c0c080f8808f01ec328807b1386034445580b102ce208c430804b03ba0b3444d80e1005a03d402884c1008d014644d801b114e04fc34d8807023a03241a481570d72210c27a88b5009a1eec3af847100a22f1208ec13f0cbe26ac34184f50fe21ae43af83291875011e03d8167138622ac411804b01a202c40ee82cd113603d40aa80e1005a006c45384b30986210c0ab8899113a201c08e80470299055e1a4814a82ab020c1b3414d829a081a023c257035a011c5fb414d827e012c2b58d64823b04fc025850d17f103d600d88a7113a201c32b86750ce219cc44c8b8f07fa171c0558ab30e020abc4ba87590d0635945fb8bf904f60472068c07b10460344328407b834629fc45581571136123c450807b115e19a44118d8301ea08e203dcdb31046069c24788a10346055c44d81f914fe22ac01c8969097a218436e836f06d2055403d8d83029a195c07d80d918c50556430836f111605520d3c1570686226a0d1c2cd02ae226a0b7c16f0059055e2458157114d02c601c8823034e02c2081c277005902c60b383b7114e02c40ee40f78c0a040c07b40e183461572068c8af0cd203442a180e1034e229c0608d3f024604242ec8b3c834f006c0d0c2cd1135038607a82a281a319a44558c310b3a270c0688851016a229c00d889b06c20d9418b86b916aa188c0708411036103d64578669100e069c430804b0342229c00d889b01ae00b40bc80690ede2d841d680f5035336a43e289831b5a210c18b821e834f2c8407cc0f91135068645786690a86069c0d084e71629069e1db848b021106865c786050d6e064615f89cc82ff029c22940f78bb603da0b3ca391141055e00d8822813f027c01641498cb212f40bc81c2826f00e432a413381821942090c451089e085a08fc1cb043503961668008803f21ac700890880330e4400f801901c903ae32d865d03ad025e04b8370815b101c20183c680ff07f40a4816680e70a143f287f10e9a1d7c3a5811f17ee04dc03f818c80a308cc025825f02420562016c02d112a05fc41080ad00a234cc43e405192e2217c41080ad00a20b4c0bf8ac514fe221c448804b00e604d405c8ac91b5901ce056805105a60a3414c845b00e6318c15880e3909202de0e08156815b2234016889502fe20844418805158a2734245864d110e270c2c385a71122217c16682c90096220443e813f00ba))) (q (q (ReplayFast.packedGroup 6 0x33fc0014027939e3524013803301920034004801508b62b1403e8047050a028401a87ff105a20a441d858d007600f44af8169169200fe0b7814919d500f632f828500521d044a9874d0eb21fac0308bf704f628244a8818d03d2130425981ed0a6616c43ec817f05c100ee0ba8259053e1d1c4a98aeb0eb2000600081d2806b155c56280270332341c00a804700fa00340048d49014200cc0648027158a04fc142848b0b72197c01a804b135610a457940358cbe04fc142880f11c2242400f817d032e171410a89530eae1fac633816b06b100ce22d8015158a01f400680090cea35241a4807705262d2c35c80350aae016c01d803300fe2682019c3490cea00ca01dc06b008e04fc598803b121a012c08b8afb07d20d3a01dc13f00d631e457e8757017602bc4a787bf12ea26445d38147050e293c40a88f109821b1c008403580ee352400a8ac500fa0034004882d0aae207c2c6883b106e00d45d381790b6617343e0863105d21fac4c88687008e00ec0a64035869219d4026881d0067122c0a54015958a0034004869b0066032401a803f002900d6334830b08d6006c0594015801a00540018009158a024c01980c9028a01f401e82c9006900f60068015000600245628093006603240a2807d12d201940238183007a0282032c08b15c232a201ac047030600f40358034807b00d409f801b0475005601980c90b3a0052019c669158a0034004869b05b2352401a801b016a024c0548871007a012c0198a7f0b3a2f6c42885e104360d9c30280890f3a027c04a806481130afc5aa40338036015c001817d0066352c04440b5958a1a6c01fc03f0cd2273422a848b0212086415d82bf09ce2d2c29840a98cd200340048193023e04b42ec85e70a0a002a04cc83b003624ba048c83b079a20ca03ec091013201f415f809c813300e40ee407d8332042c31e807c812720b400d890480ff04f40dc40598b3a169c43a400d801a061c31f86570cd22c8404980a305a6016456e81f9121221ac48680d900fe243405484c303ee2132049c1870cd200341a8869b008e01fc05a8be1121901fe0c386730ce2003404883a902020b341a18cd70dba04ec03f4091812628e2006c091008e06540c386690122011c16981f900b225c41db8099139a003c063800c813320ec048804705a6193c4e6800f12b20c3c04c407f80fe1ac40a8836e801b1b740064091859a2c8414c89230cd20242063c1f5014604bc25e80d91bc621aa006c3431642031c02382d306d20c3c620828d05a607e44e680e70c1206ec0068b6c818f031c102893c818f335c1a8869b016a0b340af80c702a207f2063c34306a21a6c0bd80b58532002433e80b5018e0374048caa703262a9c16686dd16d635a407386090c1e0204445809101bd039e1668d9b0b09037e1a182cd124618fc33a82c3022a07c4006811c81bb0b3443d893f15b60b340fc890f107a05f4166804b0226217403d81430b9a381446440c79642002205acb850011028e05180c705a6273c424810303820da2051c0dd000e028c06f829d024d028e4e7803d0036039c05180b5103a12fc41d82c912e2207c41487ff139e00f405a8a7f15b607e441b882d008618bc32f84f7019205a407f40dd81ce273c05a882711aa339406e89d501fa035207fc28f01fe0ac2073c0e705a6031c66040e781ce273c0aa8003800624aa02fc83b00be2072073c0e7139e00f2073c0e7021a006c05a87ff10520b2401a81d51076062c32f804315b620b2086c0e70036043440f40e7939e02d441388d503aa037606f80dd11ba039c423415598ba32420a6cd871075000e00188d8809f19ac0a6402d809e00b20a9c23100590126024802c8297052c016414d82ee00b2042c085005905260ed802c828f07fc0ae40d781ae00b2086c10d005905160e6802c82730e840164131931600b2093c9ef0059048e0c4802c82432d34016411d844e00b208ac1ff064d04462f4802c81ff0c0401640fd833600b207cc19f005903de189802c81d30c1c01640dd863200b2063c30d0059030e02580dc814b0a3c4ca40718cbe131c234879b0f2a1d2c3f580711639020e33688fe80e301c42a389ea80e31e543f5879102e60614014865f050a27ac3ec85c50b960482034c135022d018e01a883a80af00f4453405383d21e2a027c5f3062a09dc4bf8ba4806b00d40348035104e001c02a883c806b352401a8827059a19445538b850b0e169441b80c3105a14b4027866f165e20942f38db1103a014c411828500ae20cc6ba814480af00d469a882680a72cbc2f38db1183602942378052809f00d44138aa70b4a20b46a48b85018620dc1668071139a20cc04187c51306013c40e811907a2208a027c3171aa900d6003883d053a015c411897313be1694416804f09021ad4307803480af03a441b8007053a20f46a48b4900c60d246ce86b90c0a015c0e486910bce047202bc007053a20f402b881d1066031c562874701f220b2031c0e9106e35245a48299103e162c2968007053a0d444128e05032e170c3a386930d2225842a78063064213ac07b4063800e20f403183cb0c0a072407bc8330712142a074c007053a20f41a88cbd0b3a270c2f08cef12e6086c3028db5002a0c840318be681bf0c6c01640c382d22d240e28822816b00e44ef407180e220f40038221104d) (ReplayFast.packedGroup 6 0xa4c090813901d2377400580bd01f20e74066837f08f1004600280210012001c00086de801b003c01080090002001c01580050dbe06dc003848b08aa251441e8011001a014405180cf138e058a006c94511fa206c0064011836e001c4a2883d0eae1c043d88c791876319c008400b824203a46ee800a80230ca4003881b11fa028c028817d0022122c09f845b0876012c0e380250b96171404d87651a8600644a98a570fd61a0c0b584af00920322006c94f1ace0032008c13f178a28843ab80af001b253c4ba808d0019003e01080150146014400d800f0002002400381b7002221ec49f80c1003e34fc2c5817d0a5a243c025845513fe03b411a40158002005400b80210012004c00381b701b634fc4874021859a001200bc0050002005c00f81b701c9007e06081dc802f005c00dc0050002169c16b8009045606da00bc015001e001400082cd0012004c00381b710f634fc487804b01c100562ce80d0802300040db80c11385003e0028001107a001c0724005813a0044002800914fe20dc4e6800f10521ffc00a80210cb2007c5908043103d00460028009002207e400a801b0042005c32c801f097a008c02880a30b9a1dca011c4bd017e2abc3ca84628037007c00b8021002a00140048b85003627340078d3300a2009c42b88e7061e008c6cf40278172030a00dc0590c9d005e0028009002204dc00f8005001216742d3802710ea012c00b802d017e2cc40774017803e169c2ce802710ea012c4788587002a008400280090146040c00b801b00a2054c42b80bf0192131c062894917062bcc0b2844f0ede1d0409480ad03f61d341b785b10652296a013c1930b4e161c00f8015000a00241c48027139602fc43388030062040c00d8153107e01c40644031817e14b41c481830b9a280431b86e6804f001401680088043007c0028009000220f453f893f004204cc00780270b4e21ec4e5802d832a0142013c1370043193c00a80050012273400784bd000229fc49f883d003e169c43d89cb00a2028c2e6817919ba02ac05c88e710b9007e56d801f14fe242200fc001121e005404e882d000a002400f884d028603240108051050a358403d4021802a0014004882d0002243c04e801f109a028c18781f914161fac3e08ba710d62c4c4258774803f007c26181350cb21a0c3f887eb0fde273438c87950f6e003c05c80671bda0f5c0ce8b8d020a041c27c8087086e0084079401f898604d44078b090fca1fc43f587ef0e9a26d438c87950f6e27340078bb70172019c0ce86370c5204ac0838087086e0694029401b800a002408180f7012d005e00280090146040c0a9820f00a100563288039002a29fc00b896910e9005e00a89cd004e29fc00280090062215c41b800f15b6242400f81110036005c028401f906e012c018885702c2007c335866d0d7a00b400b805102ea044a018c317010601d43498db10235009e0028009002a2e1449e401f81ae1a4c1888051003705d40344015800a00240088015003625a443c401b92d2001400480150036007c028831108b6314401380171361009e188863f0cd619b434488ef056228ac0188db101a9007e0028009003e051406b804f164219b40168a2a803f02fc0fc852d000a00240c18adb0c9e25a42c3886b071236a407a87c50192260c0a18dad107d006e00a8969103d005603181bd0a8600140048015139a2b6c48681f9003621340a18317010603240138285003e170c6d886930cd60ea2013c0050012213418b8051038a306c42480b71925006e0028009001e03ec00d811900a1006e05c84bf02fa034a00bc0fb154e04646644015802a005c02880a302f2001400481f9009627340478da90f8e11c400d885b11ce0c3c111802381c6309200dc00500120c4442481291b75005e0028009002a07e402880fb139a193c04780cb12b100560028009139600464e6800e801b084c3ee80ea800b00044e681b6800700140a44001958a01f40068009002a009c049809900aa3524000883300ae20444748871027e012c2c68011002e000c02e806c802f0034004807d002a009c04c800100ae35244388833027e2b14049804b00aa16340208011022e214c40888e9002e0324091813901f223aa00bc03d12bd0046008800d001201f4013800100ae35244388833027e2b14049804b00aa1634020816902fa000c53f859d00de159412d8073081e0afc01a4011801a002403e8015004e026400080571a9221c4419813f158a024c02580550b1a010401488e910222f1400b8ad90eaa1d5c3ac875d02d205f40b6894f12ea0abc3db8003005e043c5548045026203ac367829b002214ac3ec83e50dd90006006800900fa00540138099097a352400d881f00aa2b14049858d006e000402380330076024434380c90b9a0a3c001859d029e017c60b83030046029201dc00d001201f400a8027013212f46a4801b103e015456280930b1a00dc00080470fd61f045d38d0b0005000612c81750076293c3f8875f0e5a000201bc00d0012005401380990066352400d881f10521ffc562807d0126028c02381d1000616740428037169600d404f8080806b002c0a085051bc900ce2e18d49001a002400d881f002a009c04c807d097a01545628093006633fc343825900061fc42f185d70ebe002c1ab86730a0a0f4a019c5c300de)) (q (ReplayFast.packedGroup 3 0x3600080210012001c001885d107a002c092805080170b240024003800a0b2400080210012001c00286df00161d5c4ba894f00020084004800700562514028800f107a23f440d802f000626446a686310421000e002800f004200240008007103623f407d802b128a014400587550e9a1d5c4a78975001a032415f8002801b2d7c142865f12be2604504801d12a1002e00080210012001c015894500a200a400780fb107a04fc47e881b18760d7c1948233002231e4633800301920a1432f8bf900f2079c3a089530e161d343f58b5f016225442d885af05c21f6405380f080070004010800d0026000c00481b7000e) (ReplayFast.packedGroup 1 0x1000a008400480070dbe00040108009000e000c42e800f107a04fc0db800b00a20034562890f022e05a40be803f0025))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724140 : (runProg 6 (evenMask 217) (s1724140,get4 s1724140 0) p1724140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h30 h44 h56 h58 h60 h64 h75 h91 h107 h120 h122 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s1724140 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3897,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1080,(R u37 Z1907 37),(R Z2830 u56 56)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4002,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,Z1229,(R u107 (R u75 Z2203 75) 107),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z665,Z4103,Z665,Z665⟩,Z1531,Z2411,Z3433⟩,⟨Z881,(R u101 (R u65 Z1704 65) 101),(R Z2644 u123 123),Z3668⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3941 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1120,(R u37 (R u7 Z1962 7) 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u1 Z392 1),Z4022,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u37 Z2294 37),Z3231⟩,⟨⟨(R u7 Z713 7),Z4128,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1547,(R Z2482 u128 128),Z3506⟩,⟨Z910,Z1757,(R u124 Z2688 124),Z3746⟩⟩,⟨⟨⟨Z156,Z3961,Z156,Z156⟩,Z1151,Z2052,(R u121 Z2942 121)⟩,⟨⟨Z457,Z4058,Z457,Z457⟩,(R u91 (R u75 Z1375 75) 91),Z2343,Z3318⟩,⟨⟨Z778,Z4160,Z778,Z778⟩,(R u91 Z1584 91),Z2537,Z3563⟩,⟨Z973,(R Z1840 u44 44),Z2748,Z3778⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3981,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1205 u56 56),(R (R Z2138 u44 44) u58 58),(R u57 Z3116 57)⟩,⟨⟨(R (R (R Z570 u11 11) u28 28) u44 44),Z4079,(R (R (R Z570 u11 11) u28 28) u44 44),(R (R (R Z570 u11 11) u28 28) u44 44)⟩,(R Z1472 u30 30),Z2369,Z3353⟩,⟨(R u65 Z849 65),Z1633,(R Z2591 u122 122),Z3620⟩,⟨Z1028,(R u37 Z1879 37),(R u120 Z2790 120),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3907,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1097 u30 30),(R u37 Z1912 37),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z340 7),Z4006,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1245 57),(R u107 Z2251 107),Z3192⟩,⟨⟨Z679,Z4108,Z679,Z679⟩,Z1535,Z2435,Z3439⟩,⟨Z891,Z1726,Z2650,Z3692⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3946 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1126,(R u101 (R u71 Z1988 71) 101),(R u57 Z2921 57)⟩,⟨⟨(R Z410 u11 11),Z4027,(R Z410 u11 11),(R Z410 u11 11)⟩,Z1325,(R u101 Z2311 101),(R Z3235 u64 64)⟩,⟨⟨Z758,Z4133,Z758,Z758⟩,Z1553,(R Z2487 u128 128),Z3512⟩,⟨Z917,Z1762,(R u124 Z2693 124),Z3754⟩⟩,⟨⟨⟨Z160,Z3966,Z160,Z160⟩,(R u71 Z1167 71),(R u120 Z2057 120),(R u57 Z3010 57)⟩,⟨⟨Z461,Z4064,Z461,Z461⟩,(R u124 (R u91 Z1424 91) 124),Z2349,Z3323⟩,⟨Z804,(R u91 Z1592 91),Z2554,Z3569⟩,⟨(R Z991 u28 28),Z1847,Z2762,Z3784⟩⟩,⟨⟨⟨Z288,Z3986,Z288,Z288⟩,Z1213,(R (R Z2143 u44 44) u58 58),(R u121 Z3132 121)⟩,⟨⟨Z602,Z4085,Z602,Z602⟩,Z1489,Z2373,Z3375⟩,⟨Z864,(R Z1654 u128 128),Z2613,Z3645⟩,⟨(R Z1048 u5 5),(R u101 Z1889 101),(R u120 Z2794 120),Z3875⟩⟩⟩,⟨⟨⟨⟨Z35,Z3921,Z35,Z35⟩,Z1103,(R u101 Z1933 101),(R u120 Z2888 120)⟩,⟨⟨(R u71 Z362 71),Z4011,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 Z1270 121),(R u124 Z2261 124),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z690,Z4114,Z690,Z690⟩,Z1539,(R Z2457 u44 44),Z3449⟩,⟨Z899,Z1734,(R u120 Z2674 120),Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3950 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1135 7),Z2011,(R u57 Z2925 57)⟩,⟨⟨Z444,Z4033,Z444,Z444⟩,(R Z1336 u122 122),Z2330,Z3253⟩,⟨⟨Z768,Z4139,Z768,Z768⟩,Z1562,(R u57 Z2497 57),Z3524⟩,⟨(R Z943 u27 27),(R Z1791 u43 43),(R u37 Z2710 37),Z3759⟩⟩,⟨⟨⟨Z183,Z3970,Z183,Z183⟩,(R u71 Z1174 71),(R u57 Z2074 57),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z486,Z4068,Z486,Z486⟩,Z1431,Z2358,Z3328⟩,⟨(R (R Z809 u76 76) u79 79),Z1606,(R Z2566 u58 58),Z3610⟩,⟨(R Z995 u28 28),Z1861,Z2773,Z3818⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3990,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1220,Z2158,(R u121 Z3142 121)⟩,⟨⟨(R Z621 u5 5),Z4091,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1496,Z2379,Z3385⟩,⟨Z869,(R Z1658 u128 128),Z2618,Z3654⟩,⟨Z1054,(R u101 Z1895 101),Z2798,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3935,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1111,(R u101 Z1939 101),(R u120 Z2898 120)⟩,⟨⟨(R u71 Z368 71),Z4018,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1288,(R u37 Z2278 37),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z702,Z4120,Z702,Z702⟩,Z1543,Z2462,Z3458⟩,⟨Z906,Z1752,(R u124 Z2681 124),Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3955 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1145 7),(R Z2035 u56 56),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z453,Z4053,Z453,Z453⟩,(R Z1340 u122 122),Z2339,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z774,Z4152,Z774,Z774⟩,(R Z1579 u27 27),(R u121 Z2523 121),Z3534⟩,⟨(R u91 Z958 91),Z1822,(R u101 Z2734 101),Z3763⟩⟩,⟨⟨⟨Z247,Z3975,Z247,Z247⟩,Z1193,(R u121 (R u107 Z2102 107) 121),(R u57 Z3106 57)⟩,⟨⟨(R (R Z490 u73 73) u76 76),Z4073,(R (R Z490 u73 73) u76 76),(R (R Z490 u73 73) u76 76)⟩,Z1447,Z2365,Z3335⟩,⟨(R u65 Z840 65),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2579,Z3616⟩,⟨Z1021,Z1870,(R u120 Z2781 120),Z3833⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3997,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u120 Z1224 120),(R Z2168 u122 122),(R u121 Z3150 121)⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z4099,(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,Z1527,Z2392,Z3395⟩,⟨Z877,(R u37 (R u1 Z1678 1) 37),Z2626,Z3661⟩,⟨(R Z1072 u69 69),(R u101 Z1901 101),Z2817,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3899,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1088,(R u37 Z1908 37),(R u120 Z2833 120)⟩,⟨⟨Z334,Z4003,Z334,Z334⟩,Z1235,(R u107 (R u75 Z2205 75) 107),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z673 u30 30),Z4104,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1532,(R u107 Z2414 107),Z3434⟩,⟨Z882,Z1712,(R Z2645 u123 123),Z3670⟩⟩,⟨⟨⟨Z61,(R Z3942 u76 76),Z61,Z61⟩,Z1123,(R u37 (R u7 Z1971 7) 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u1 Z395 1),Z4023,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R Z1312 u28 28) u58 58),Z2299,(R Z3232 u64 64)⟩,⟨⟨(R u7 Z719 7),Z4129,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1549,(R Z2484 u128 128),Z3508⟩,⟨Z911,Z1758,Z2689,Z3749⟩⟩,⟨⟨⟨Z157,Z3962,Z157,Z157⟩,(R u71 Z1161 71),(R u120 Z2053 120),(R u121 Z2943 121)⟩,⟨⟨Z458,Z4059,Z458,Z458⟩,(R (R u91 Z1389 91) u123 123),Z2345,Z3319⟩,⟨⟨Z798,Z4161,Z798,Z798⟩,(R u91 Z1586 91),Z2541,Z3564⟩,⟨Z976,(R Z1842 u44 44),Z2753,Z3780⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3983,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1209,(R (R Z2140 u44 44) u58 58),(R u57 Z3118 57)⟩,⟨⟨(R (R (R Z571 u11 11) u28 28) u44 44),Z4080,(R (R (R Z571 u11 11) u28 28) u44 44),(R (R (R Z571 u11 11) u28 28) u44 44)⟩,Z1478,Z2370,Z3359⟩,⟨(R u65 Z853 65),Z1634,(R Z2592 u122 122),Z3632⟩,⟨Z1030,(R u37 Z1880 37),(R u120 Z2791 120),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3909,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1098 u30 30),(R u37 Z1913 37),Z2847⟩,⟨⟨(R u7 Z341 7),Z4007,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1253 57),(R u124 (R u107 Z2252 107) 124),Z3193⟩,⟨⟨Z682,Z4109,Z682,Z682⟩,Z1536,Z2437,Z3443⟩,⟨Z892,Z1728,Z2651,Z3696⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3947 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1127,(R u101 (R u71 Z1997 71) 101),(R u57 Z2922 57)⟩,⟨⟨Z440,Z4028,Z440,Z440⟩,Z1326,(R u101 Z2316 101),(R Z3236 u64 64)⟩,⟨⟨Z759,Z4134,Z759,Z759⟩,Z1555,Z2488,Z3514⟩,⟨Z921,Z1763,Z2700,Z3756⟩⟩,⟨⟨⟨Z161,Z3967,Z161,Z161⟩,(R u71 Z1169 71),Z2059,(R u124 Z3098 124)⟩,⟨⟨Z483,Z4065,Z483,Z483⟩,(R u91 Z1425 91),Z2351,Z3324⟩,⟨(R (R Z805 u76 76) u79 79),Z1594,(R Z2562 u58 58),Z3570⟩,⟨(R Z992 u28 28),Z1849,Z2770,Z3789⟩⟩,⟨⟨⟨Z289,Z3987,Z289,Z289⟩,(R u120 Z1215 120),Z2145,(R u121 Z3136 121)⟩,⟨⟨Z605,Z4086,Z605,Z605⟩,Z1493,Z2374,Z3380⟩,⟨Z865,(R Z1655 u128 128),Z2614,Z3651⟩,⟨(R Z1049 u5 5),(R u101 Z1890 101),(R u120 Z2795 120),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3925,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1106,(R u101 Z1936 101),(R u120 Z2891 120)⟩,⟨⟨(R u71 Z364 71),Z4012,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u121 (R u91 Z1274 91) 121),(R u124 Z2263 124),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z697,Z4115,Z697,Z697⟩,Z1540,(R (R Z2458 u44 44) u64 64),Z3452⟩,⟨Z901,Z1749,(R u124 Z2675 124),Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3951 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1137 7),Z2022,(R u57 Z2926 57)⟩,⟨⟨Z446,Z4050,Z446,Z446⟩,(R Z1337 u122 122),Z2332,Z3257⟩,⟨⟨Z770,Z4147,Z770,Z770⟩,Z1563,(R u57 Z2499 57),Z3528⟩,⟨(R u91 Z945 91),(R u107 Z1799 107),(R u37 Z2716 37),Z3760⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z3971,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,Z1182,(R Z2086 u43 43),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨(R (R Z487 u73 73) u76 76),Z4069,(R (R Z487 u73 73) u76 76),(R (R Z487 u73 73) u76 76)⟩,(R u124 Z1433 124),Z2359,Z3330⟩,⟨Z811,Z1614,(R Z2567 u58 58),Z3613⟩,⟨(R Z996 u28 28),Z1865,(R Z2776 u56 56),Z3820⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3992,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u120 Z1221 120),(R Z2164 u122 122),(R u121 Z3143 121)⟩,⟨⟨(R Z625 u5 5),Z4092,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1497,Z2380,Z3386⟩,⟨Z873,(R u37 (R u1 Z1666 1) 37),Z2619,Z3656⟩,⟨Z1058,(R u101 Z1896 101),Z2799,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3937,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1113,(R u101 Z1940 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u71 Z369 71),Z4019,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1296,(R u37 Z2281 37),Z3211⟩,⟨⟨Z703,Z4121,Z703,Z703⟩,Z1544,Z2463,Z3477⟩,⟨Z907,Z1753,(R u124 Z2682 124),Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3958 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1146 7),Z2048,(R u121 Z2939 121)⟩,⟨⟨Z454,Z4054,Z454,Z454⟩,(R u91 (R u75 Z1370 75) 91),Z2340,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z775,Z4153,Z775,Z775⟩,(R u91 Z1580 91),(R u121 Z2525 121),Z3540⟩,⟨(R Z966 u67 67),Z1831,(R u101 Z2738 101),Z3764⟩⟩,⟨⟨⟨Z261,Z3978,Z261,Z261⟩,Z1194,Z2117,(R u57 Z3110 57)⟩,⟨⟨(R (R Z567 u11 11) u28 28),Z4074,(R (R Z567 u11 11) u28 28),(R (R Z567 u11 11) u28 28)⟩,(R Z1469 u30 30),Z2366,Z3337⟩,⟨(R u65 Z843 65),(R (R Z1630 u30 30) u64 64),Z2580,Z3617⟩,⟨Z1022,(R u37 Z1873 37),(R u120 Z2783 120),Z3841⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3998,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1225,(R Z2169 u122 122),Z3155⟩,⟨⟨Z652,Z4100,Z652,Z652⟩,Z1528,(R Z2404 u43 43),Z3408⟩,⟨Z878,(R u101 (R u65 Z1692 65) 101),Z2627,Z3663⟩,⟨(R Z1073 u69 69),(R u101 (R Z1904 u69 69) 101),Z2821,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3901,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1089,(R u37 Z1910 37),(R u120 Z2834 120)⟩,⟨⟨(R u7 Z335 7),Z4004,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z1242 57),(R (R u107 Z2217 107) u123 123),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R Z675 u30 30),Z4105,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1533,(R u107 Z2420 107),Z3436⟩,⟨Z884,Z1723,(R Z2646 u123 123),Z3689⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3944 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1124,(R u37 (R u7 Z1973 7) 37),(R u57 Z2919 57)⟩,⟨⟨(R u1 Z404 1),Z4024,(R u1 Z404 1),(R u1 Z404 1)⟩,(R (R Z1313 u30 30) u58 58),(R u101 Z2304 101),(R Z3233 u64 64)⟩,⟨⟨(R u7 Z720 7),Z4130,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1550,(R Z2485 u128 128),Z3509⟩,⟨Z913,Z1760,(R u124 (R u120 Z2690 120) 124),Z3752⟩⟩,⟨⟨⟨Z158,Z3964,Z158,Z158⟩,(R u71 Z1163 71),(R u120 Z2054 120),(R u121 Z2944 121)⟩,⟨⟨Z459,Z4060,Z459,Z459⟩,(R u91 Z1421 91),Z2346,Z3321⟩,⟨⟨Z799,Z4167,Z799,Z799⟩,Z1588,Z2547,Z3566⟩,⟨Z982,(R Z1843 u44 44),Z2758,Z3782⟩⟩,⟨⟨⟨Z285,Z3984,Z285,Z285⟩,Z1210,(R (R Z2141 u44 44) u58 58),(R u57 Z3123 57)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4083,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1482,Z2371,Z3372⟩,⟨(R u65 Z856 65),Z1643,(R Z2593 u122 122),Z3635⟩,⟨Z1032,(R u37 Z1885 37),(R u120 Z2792 120),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3912,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1101 u30 30),(R u37 Z1915 37),Z2858⟩,⟨⟨(R u7 Z344 7),Z4008,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 (R u91 Z1265 91) 121),(R u124 (R u107 Z2255 107) 124),Z3194⟩,⟨⟨Z683,Z4112,Z683,Z683⟩,Z1537,Z2450,Z3445⟩,⟨Z895,Z1729,Z2657,Z3701⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3948 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1128,(R u101 (R u71 Z1999 71) 101),(R u57 Z2923 57)⟩,⟨⟨Z441,Z4029,Z441,Z441⟩,Z1328,(R u101 Z2317 101),Z3251⟩,⟨⟨Z761,Z4135,Z761,Z761⟩,Z1556,(R u57 Z2490 57),Z3515⟩,⟨Z924,Z1765,(R u37 Z2703 37),Z3757⟩⟩,⟨⟨⟨Z164,Z3968,Z164,Z164⟩,(R u71 Z1171 71),Z2064,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z484,Z4066,Z484,Z484⟩,(R u124 (R u91 Z1427 91) 124),Z2353,Z3325⟩,⟨(R (R Z806 u76 76) u79 79),(R u91 Z1597 91),(R Z2563 u58 58),Z3589⟩,⟨Z993,Z1850,Z2771,Z3816⟩⟩,⟨⟨⟨Z290,Z3988,Z290,Z290⟩,(R u120 Z1217 120),Z2154,(R u121 Z3137 121)⟩,⟨⟨Z609,Z4089,Z609,Z609⟩,Z1494,Z2375,Z3382⟩,⟨Z866,(R Z1656 u128 128),Z2615,Z3652⟩,⟨Z1050,(R u101 Z1891 101),Z2796,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3927,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1107,(R u101 Z1937 101),(R u120 Z2892 120)⟩,⟨⟨(R u71 Z365 71),Z4015,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 (R u91 Z1276 91) 121),(R u124 Z2266 124),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z700,Z4118,Z700,Z700⟩,Z1541,(R (R Z2460 u44 44) u64 64),Z3454⟩,⟨Z904,Z1750,Z2676,Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3953 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1139 7),Z2029,(R u57 Z2927 57)⟩,⟨⟨Z450,Z4051,Z450,Z450⟩,(R Z1338 u122 122),Z2335,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z771,Z4148,Z771,Z771⟩,Z1568,(R u121 Z2516 121),Z3530⟩,⟨(R u91 Z948 91),(R Z1814 u67 67),(R u101 Z2729 101),Z3761⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z3973,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,Z1184,(R u121 (R u107 Z2093 107) 121),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨⟨(R (R Z488 u73 73) u76 76),Z4070,(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,(R u124 Z1435 124),Z2361,Z3331⟩,⟨(R u1 Z823 1),(R (R Z1627 u28 28) u30 30),Z2568,Z3614⟩,⟨Z1018,Z1867,(R Z2777 u56 56),Z3823⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3993,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1222,(R Z2166 u122 122),(R u121 Z3144 121)⟩,⟨⟨Z635,Z4093,Z635,Z635⟩,Z1498,Z2382,Z3388⟩,⟨Z875,(R u37 (R u1 Z1672 1) 37),Z2623,Z3658⟩,⟨Z1060,(R u101 Z1898 101),Z2804,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3939 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1115,(R u101 Z1941 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u71 Z370 71),Z4020,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1309 u28 28) u30 30),(R u37 Z2285 37),Z3228⟩,⟨⟨Z704,Z4122,Z704,Z704⟩,Z1545,Z2468,Z3488⟩,⟨Z908,Z1755,(R u124 (R u120 Z2684 120) 124),Z3733⟩⟩,⟨⟨⟨Z141,(R Z3959 u76 76),Z141,Z141⟩,(R u7 Z1148 7),(R u120 Z2049 120),(R u121 Z2940 121)⟩,⟨⟨Z455,Z4055,Z455,Z455⟩,(R u91 Z1372 91),Z2341,(R Z3263 u123 123)⟩,⟨⟨Z776,Z4156,Z776,Z776⟩,Z1581,(R u121 Z2529 121),Z3545⟩,⟨Z970,Z1834,(R u101 Z2740 101),Z3775⟩⟩,⟨⟨⟨Z267,Z3979,Z267,Z267⟩,Z1196,Z2126,(R u57 Z3111 57)⟩,⟨⟨(R (R Z568 u11 11) u44 44),Z4077,(R (R Z568 u11 11) u44 44),(R (R Z568 u11 11) u44 44)⟩,(R Z1470 u30 30),Z2367,Z3339⟩,⟨(R u65 Z845 65),(R (R Z1631 u28 28) u64 64),(R Z2588 u122 122),Z3618⟩,⟨Z1023,(R u37 Z1874 37),Z2784,Z3854⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3999,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u120 Z1227 120),(R u107 (R u75 Z2200 75) 107),Z3158⟩,⟨⟨Z659,Z4101,Z659,Z659⟩,Z1529,(R Z2408 u43 43),Z3417⟩,⟨Z879,(R u101 (R u65 Z1698 65) 101),(R Z2641 u123 123),Z3665⟩,⟨(R Z1075 u69 69),Z1905,Z2824,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3903,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1092,(R u37 Z1911 37),(R u120 Z2837 120)⟩,⟨⟨(R u7 Z338 7),Z4005,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u57 Z1244 57),(R u107 Z2250 107),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z678 u30 30),Z4107,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1534,(R Z2432 u79 79),Z3437⟩,⟨Z887,Z1724,Z2647,Z3690⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3945 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1125,(R u37 (R u7 Z1974 7) 37),(R u57 Z2920 57)⟩,⟨⟨(R u1 Z405 1),Z4025,(R u1 Z405 1),(R u1 Z405 1)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u101 Z2310 101),(R Z3234 u64 64)⟩,⟨⟨(R u7 Z725 7),Z4131,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1551,(R Z2486 u128 128),Z3510⟩,⟨Z914,Z1761,(R u124 (R u120 Z2691 120) 124),Z3753⟩⟩,⟨⟨⟨Z159,Z3965,Z159,Z159⟩,(R u71 Z1165 71),(R u120 Z2056 120),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z460,Z4063,Z460,Z460⟩,(R u91 Z1422 91),Z2348,Z3322⟩,⟨Z800,(R u91 Z1590 91),Z2548,Z3568⟩,⟨Z989,(R Z1844 u44 44),Z2760,Z3783⟩⟩,⟨⟨⟨Z287,Z3985,Z287,Z287⟩,(R u120 Z1212 120),(R Z2142 u58 58),(R u57 Z3124 57)⟩,⟨⟨Z599,Z4084,Z599,Z599⟩,Z1487,Z2372,Z3373⟩,⟨Z859,Z1644,Z2594,Z3642⟩,⟨(R Z1046 u5 5),(R u37 (R Z1888 u5 5) 37),(R u120 Z2793 120),Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z3915,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R Z1102 u30 30),(R u101 Z1932 101),(R u120 Z2886 120)⟩,⟨⟨Z360,Z4010,Z360,Z360⟩,(R u121 Z1268 121),(R u124 (R u107 Z2257 107) 124),Z3204⟩,⟨⟨Z685,Z4113,Z685,Z685⟩,Z1538,(R (R Z2456 u44 44) u64 64),Z3446⟩,⟨Z897,Z1732,Z2663,Z3706⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3949 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,(R u101 (R u71 Z2000 71) 101),(R u57 Z2924 57)⟩,⟨⟨Z443,Z4032,Z443,Z443⟩,Z1331,Z2329,Z3252⟩,⟨⟨Z764,Z4138,Z764,Z764⟩,Z1557,(R u57 Z2493 57),Z3519⟩,⟨(R Z942 u27 27),(R Z1787 u43 43),(R u37 Z2706 37),Z3758⟩⟩,⟨⟨⟨Z179,Z3969,Z179,Z179⟩,(R u71 Z1172 71),(R u57 Z2070 57),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨⟨Z485,Z4067,Z485,Z485⟩,(R u124 (R u91 Z1429 91) 124),Z2356,Z3327⟩,⟨(R (R Z807 u76 76) u79 79),(R Z1603 u79 79),(R Z2565 u58 58),Z3591⟩,⟨(R Z994 u28 28),Z1855,Z2772,Z3817⟩⟩,⟨⟨⟨Z293,Z3989,Z293,Z293⟩,Z1219,Z2156,(R u121 Z3138 121)⟩,⟨⟨(R Z620 u5 5),Z4090,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1495,Z2377,Z3384⟩,⟨Z868,(R Z1657 u128 128),Z2616,Z3653⟩,⟨Z1051,(R u101 Z1892 101),Z2797,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3929,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1109,(R u101 Z1938 101),(R u120 Z2897 120)⟩,⟨⟨(R u71 Z366 71),Z4016,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1279 121),Z2276,(R Z3209 u122 122)⟩,⟨⟨Z701,Z4119,Z701,Z701⟩,Z1542,(R (R Z2461 u44 44) u64 64),Z3456⟩,⟨Z905,Z1751,(R u124 (R u120 Z2678 120) 124),Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3954 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1143 7),(R Z2034 u56 56),(R u57 Z2928 57)⟩,⟨⟨Z452,Z4052,Z452,Z452⟩,(R Z1339 u122 122),Z2336,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z772,Z4151,Z772,Z772⟩,Z1569,(R u121 Z2519 121),Z3531⟩,⟨(R u91 Z952 91),Z1818,(R u101 Z2732 101),Z3762⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u76 76),Z3974,(R (R Z191 u67 67) u76 76),(R (R Z191 u67 67) u76 76)⟩,Z1187,(R u121 Z2096 121),Z3105⟩,⟨⟨(R (R Z489 u73 73) u76 76),Z4072,(R (R Z489 u73 73) u76 76),(R (R Z489 u73 73) u76 76)⟩,(R u124 Z1438 124),Z2362,Z3333⟩,⟨Z833,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2570,Z3615⟩,⟨Z1020,Z1869,(R u120 Z2780 120),Z3830⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3994,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u120 Z1223 120),(R Z2167 u122 122),(R u121 Z3149 121)⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z4094,(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,Z1499,Z2385,Z3390⟩,⟨Z876,(R u37 (R u1 Z1677 1) 37),Z2624,Z3660⟩,⟨Z1067,(R u101 Z1899 101),Z2806,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3940 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1117,Z1957,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z386,Z4021,Z386,Z386⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u37 Z2291 37),Z3230⟩,⟨⟨(R u7 Z707 7),Z4123,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1546,Z2474,Z3505⟩,⟨Z909,Z1756,(R u124 Z2687 124),Z3745⟩⟩,⟨⟨⟨Z155,Z3960,Z155,Z155⟩,(R u7 Z1149 7),(R u120 Z2051 120),(R u121 Z2941 121)⟩,⟨⟨Z456,Z4056,Z456,Z456⟩,(R u91 (R u75 Z1373 75) 91),Z2342,Z3317⟩,⟨⟨Z777,Z4157,Z777,Z777⟩,Z1583,(R u121 Z2532 121),Z3550⟩,⟨Z971,(R Z1839 u44 44),(R u101 Z2742 101),Z3776⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3980,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1199,Z2135,(R u57 Z3112 57)⟩,⟨⟨(R (R (R Z569 u11 11) u28 28) u44 44),Z4078,(R (R (R Z569 u11 11) u28 28) u44 44),(R (R (R Z569 u11 11) u28 28) u44 44)⟩,(R Z1471 u30 30),Z2368,Z3341⟩,⟨(R u65 Z847 65),(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2589 u122 122),Z3619⟩,⟨Z1025,(R u37 Z1876 37),Z2788,Z3861⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4001,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u120 Z1228 120),(R u107 Z2201 107),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z663,Z4102,Z663,Z663⟩,Z1530,(R u107 Z2409 107),Z3432⟩,⟨Z880,(R u101 (R u65 Z1703 65) 101),(R Z2642 u123 123),Z3666⟩,⟨Z1076,(R u37 Z1906 37),(R Z2829 u56 56),(R Z3895 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724140 ok1724140)
