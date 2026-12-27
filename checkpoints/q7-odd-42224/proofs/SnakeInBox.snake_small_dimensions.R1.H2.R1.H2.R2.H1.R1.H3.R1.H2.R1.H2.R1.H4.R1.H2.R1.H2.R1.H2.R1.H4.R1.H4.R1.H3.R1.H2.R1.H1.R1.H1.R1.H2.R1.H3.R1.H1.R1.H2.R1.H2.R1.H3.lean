import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2291764 : Store4 := (node (node (node (node (node (lf 286739) (lf 35737416572945) (lf 131407277777095) (lf 10469998620)) (node (lf 10403111059) (lf 106115691372719) (lf 140203907735783) (lf 17046683720)) (node (lf 6375858207) (lf 14832771277) (lf 140754603065534) (lf 6375858207)) (node (lf 100616656707747) (lf 122060556427418) (lf 3227987) (lf 100616656707747))) (node (node (lf 1368199) (lf 106114751766673) (lf 62129454227529) (lf 13087637548)) (node (lf 100615985504407) (lf 106115691421873) (lf 141303419314353) (lf 131955757547606)) (node (lf 35736342732817) (lf 53331750395921) (lf 3285391) (lf 35736342732817)) (node (lf 1044936279962468488) (lf 69825498701915) (lf 3309935) (lf 1044936279962468488))) (node (node (lf 95118293082253) (lf 104465954168982) (lf 7449960491) (lf 126456051843126)) (node (lf 119307280507017) (lf 1613893) (lf 974903) (lf 139654083887216)) (node (lf 123705863938201) (lf 47834326425623) (lf 3227927) (lf 123705863938201)) (node (lf 846773498580123788) (lf 53332689952801) (lf 15436144742) (lf 846773498580123788))) (node (node (lf 5435957257) (lf 1564735) (lf 110016382146554406048989228) (lf 1597519)) (node (lf 51129505521691) (lf 876621) (lf 68727732019293) (lf 51129505521691)) (node (lf 368675) (lf 5973401625) (lf 3178801) (lf 368675)) (node (lf 11745452199) (lf 7181475939) (lf 126454038577176) (lf 11745452199)))) (node (node (node (lf 1597573) (lf 91880723694654925561987088) (lf 1071984270166769830) (lf 13087604776)) (node (lf 237593) (lf 140200686117023) (lf 140203773485231) (lf 819279)) (node (lf 10671579287) (lf 13758931085) (lf 141304358904033) (lf 10671579287)) (node (lf 127005875314855) (lf 68725987057741) (lf 3277149) (lf 127005875314855))) (node (node (lf 40133852274697) (lf 132504104607913) (lf 7584161833) (lf 11543543852)) (node (lf 118209782145171) (lf 106115557171361) (lf 9445818464107209818288) (lf 126458870415456)) (node (lf 53328528744465) (lf 62128917192721) (lf 3178761) (lf 53328528744465)) (node (lf 3020251171) (lf 105785658228184424664121374) (lf 3219847) (lf 3020251171))) (node (node (lf 918820095555379332) (lf 106115288719529) (lf 62129722712165) (lf 13087801408)) (node (lf 972878685320454294) (lf 112163408068740) (lf 7986798679) (lf 972878685320454294)) (node (lf 106113677861009) (lf 4353827965996922093590) (lf 3277083) (lf 106113677861009)) (node (lf 1433647) (lf 436900846807679008) (lf 85772107743256) (lf 1433647))) (node (node (lf 14026940557) (lf 8523358271) (lf 1957999) (lf 15436636262)) (node (lf 990895282853224602) (lf 1925325) (lf 68727664902236) (lf 990895282853224602)) (node (lf 827433) (lf 5973286937) (lf 3178821) (lf 827433)) (node (lf 16040583343) (lf 13060772241828668530722) (lf 92369446043676) (lf 16040583343)))) (node (node (node (lf 1597587) (lf 106114751783085) (lf 62129454243941) (lf 117659019165736)) (node (lf 30238650343447) (lf 1144019871287591070) (lf 62129856716849) (lf 16107044943)) (node (lf 14966841503) (lf 647239) (lf 141304291786976) (lf 14966841503)) (node (lf 3288670217) (lf 12839366271999406604316) (lf 3318163) (lf 3288670217))) (node (node (lf 1188989885655154697) (lf 34638307581975) (lf 16108036326) (lf 139649520484396)) (node (lf 2214797335) (lf 7121298999747529801888) (lf 974947) (lf 15435874404)) (node (lf 88521357631641) (lf 1008921229322190992) (lf 3211535) (lf 88521357631641)) (node (lf 128654538793122) (lf 140202833862871) (lf 11543830572) (lf 128654538793122))) (node (node (lf 1302673) (lf 101717040758936) (lf 68727060930661) (lf 117660629778496)) (node (lf 1269787) (lf 1468229558850879559) (lf 8389615723) (lf 1269787)) (node (lf 8265006124671624773776) (lf 999917878962077846) (lf 3227941) (lf 8265006124671624773776)) (node (lf 7449485359) (lf 123710025113761) (lf 105563317338136) (lf 7449485359))) (node (node (lf 14027071633) (lf 69823350956079) (lf 62129856897071) (lf 647240)) (node (lf 2214846487) (lf 1053962173398220994) (lf 572024230805094494) (lf 2214846487)) (node (lf 30239321546787) (lf 15101272217) (lf 3227975) (lf 30239321546787)) (node (lf 35737416622125) (lf 486445941139456068) (lf 10469572636) (lf 35737416622125)))) (node (node (node (lf 13221601413) (lf 132504104607919) (lf 7047274569) (lf 131952670539816)) (node (lf 10256632915856673923090) (lf 4362584112) (lf 4169459615997977296944) (lf 17046683727)) (node (lf 35736342749209) (lf 1695943) (lf 3195139) (lf 35736342749209)) (node (lf 128105521160329) (lf 15101305037) (lf 3309933) (lf 128105521160329))) (node (node (lf 92919001391241) (lf 105015777091735) (lf 7315742819) (lf 13893025846)) (node (lf 2214797321) (lf 9445602264933327044768) (lf 67078128943186) (lf 131956831289446)) (node (lf 123705863954585) (lf 1522266157846519826) (lf 3326223) (lf 123705863954585)) (node (lf 7315234859) (lf 9371950412022486253726) (lf 1105999) (lf 7315234859))) (node (node (lf 927837191354318982) (lf 8187625498) (lf 68727060930605) (lf 131954281152576)) (node (lf 119857371906203) (lf 3837319128084159971396) (lf 8523833435) (lf 119857371906203)) (node (lf 2886000675) (lf 1777753) (lf 3309863) (lf 2886000675)) (node (lf 4228243495) (lf 9445746397716005126304) (lf 13892780056) (lf 4228243495))) (node (node (lf 221203) (lf 8523341879) (lf 110621361578709332567638062) (lf 819272)) (node (lf 4228112411) (lf 6241755205) (lf 572022031244836926) (lf 4228112411)) (node (lf 56628540203047) (lf 6241869851) (lf 3244363) (lf 56628540203047)) (node (lf 26941055115281) (lf 4353927054535982596166) (lf 123155772080156) (lf 26941055115281))))) (node (node (node (node (lf 17314365458) (lf 62126769446953) (lf 131407143297191) (lf 139648446742556)) (node (lf 10335994003) (lf 106115691372703) (lf 132507192058031) (lf 14362992726)) (node (lf 10805829783) (lf 15906513101) (lf 140754602934462) (lf 10805829783)) (node (lf 127004935774371) (lf 1810525) (lf 3277139) (lf 127004935774371))) (node (node (lf 1630343) (lf 132504104607917) (lf 7047258185) (lf 11543314476)) (node (lf 118208171548823) (lf 141300197744829) (lf 9445818464107210014928) (lf 14362312790)) (node (lf 53328528777233) (lf 62128917192777) (lf 3293443) (lf 53328528777233)) (node (lf 8560118009301034123400) (lf 69825498701911) (lf 3342703) (lf 8560118009301034123400))) (node (node (lf 112711552868493) (lf 101167352037526) (lf 15906726059) (lf 131953610063926)) (node (lf 119307817394313) (lf 55530505183301) (lf 8523800679) (lf 17046683772)) (node (lf 106113677893777) (lf 52232641372183) (lf 3277079) (lf 106113677893777)) (node (lf 1062952877965025450) (lf 53332555735073) (lf 16107233392) (lf 1062952877965025450))) (node (node (lf 3288604689) (lf 4362592311) (lf 110016824881924623630434348) (lf 14362894422)) (node (lf 6241361947) (lf 876635) (lf 68727664902236) (lf 6241361947)) (node (lf 827427) (lf 6510288969) (lf 3309873) (lf 827427)) (node (lf 12819226795) (lf 6778806307) (lf 131951596797976) (lf 12819226795)))) (node (node (node (lf 1204359) (lf 91882494582086001678942224) (lf 127558852591782) (lf 11274879016)) (node (lf 151734483877906) (lf 140200551833775) (lf 140203773452463) (lf 1695844)) (node (lf 12819095707) (lf 15906611405) (lf 141304358904001) (lf 12819095707)) (node (lf 127005875298467) (lf 53332555702301) (lf 3342685) (lf 127005875298467))) (node (node (lf 40134926016521) (lf 132503030800529) (lf 62129453998121) (lf 126455380754476)) (node (lf 118209782210711) (lf 141300197728433) (lf 9445818464106941382832) (lf 131956428636256)) (node (lf 53330676293657) (lf 132506252353741) (lf 3211529) (lf 53330676293657)) (node (lf 7181017131) (lf 105785658223678075989245982) (lf 10201653272) (lf 7181017131))) (node (node (lf 253969) (lf 106115288719513) (lf 68727060930667) (lf 12885491776)) (node (lf 972878684850667656) (lf 1630279) (lf 7986798647) (lf 972878684850667656)) (node (lf 123705863905425) (lf 4353854988144777674774) (lf 3326235) (lf 123705863905425)) (node (lf 3288719403) (lf 436899747296051232) (lf 92369177608216) (lf 3288719403))) (node (node (lf 11879456905) (lf 35738356211759) (lf 62129856929895) (lf 16107724912)) (node (lf 8117414157133615939724) (lf 1794255) (lf 8389492828) (lf 8117414157133615939724)) (node (lf 827437) (lf 15101272279) (lf 3227973) (lf 827437)) (node (lf 8781505959783715651750) (lf 7315693667) (lf 100066027552796) (lf 8781505959783715651750)))) (node (node (node (lf 1597603) (lf 132503030849709) (lf 7047274597) (lf 123156577386536)) (node (lf 47832447000599) (lf 1144019320927797406) (lf 62129722499121) (lf 16107823216)) (node (lf 1318945) (lf 778319) (lf 141303352131776) (lf 1318945)) (node (lf 468400752277372936) (lf 12839492372788972978204) (lf 3309923) (lf 468400752277372936))) (node (node (lf 1188989886728896521) (lf 64875347238950) (lf 15638249640) (lf 105565330604086)) (node (lf 1677910025) (lf 9445602264933595545776) (lf 1007715) (lf 16107044964)) (node (lf 106113677910173) (lf 1080978823360118928) (lf 3244303) (lf 106113677910173)) (node (lf 1417261) (lf 140202833862815) (lf 12214919222) (lf 1417261))) (node (node (lf 1302663) (lf 4161093658) (lf 62129722662989) (lf 123158187999296)) (node (lf 10404368998033204142098) (lf 1468229559387799623) (lf 8389615707) (lf 10404368998033204142098)) (node (lf 319523) (lf 122060287959190) (lf 3309861) (lf 319523)) (node (lf 3154468903) (lf 9445746397716005191888) (lf 13087473688) (lf 3154468903))) (node (node (lf 7674638256168252833928) (lf 69823350956063) (lf 69826438324327) (lf 1695816)) (node (lf 4228128799) (lf 1679437) (lf 572024230805094462) (lf 4228128799)) (node (lf 30239724216359) (lf 123159866687640) (lf 3342663) (lf 30239724216359)) (node (lf 35737416622121) (lf 1892455) (lf 10469629980) (lf 35737416622121)))) (node (node (node (lf 107761535877253) (lf 106114751766697) (lf 7047274537) (lf 11275305000)) (node (lf 10256777031044749778962) (lf 4362584096) (lf 508967238012370992) (lf 17047347326)) (node (lf 53328528793625) (lf 1827023) (lf 3227907) (lf 53328528793625)) (node (lf 828759099802173576) (lf 15101304989) (lf 3211631) (lf 828759099802173576))) (node (node (lf 756683911430455428) (lf 105015642742935) (lf 7315742763) (lf 117659958689846)) (node (lf 396334361072549896) (lf 9445602263833815416992) (lf 1040503) (lf 15436054630)) (node (lf 123708011454623) (lf 14765719748) (lf 3178773) (lf 123708011454623)) (node (lf 7315267629) (lf 1843297) (lf 14362402902) (lf 7315267629))) (node (node (lf 1187857) (lf 106115557073053) (lf 68726792429645) (lf 12885917760)) (node (lf 119857371898002) (lf 3837319124235667931144) (lf 1040507) (lf 119857371898002)) (node (lf 11476983971) (lf 53332287348809) (lf 3326247) (lf 11476983971)) (node (lf 7449468967) (lf 9445746397715736690848) (lf 117657945423896) (lf 7449468967))) (node (node (lf 679955) (lf 8523341871) (lf 110621361574202983892762670) (lf 15435874376)) (node (lf 6375596059) (lf 7315497029) (lf 141304358756543) (lf 6375596059)) (node (lf 10846928735012546469922) (lf 6376087579) (lf 3260747) (lf 10846928735012546469922)) (node (lf 62125695672361) (lf 4353927054535982596134) (lf 10469802012) (lf 62125695672361))))) (node (node (node (node (lf 1106053) (lf 62125695639569) (lf 130857454854342) (lf 100066832859176)) (node (lf 204819) (lf 140200686117047) (lf 140203907735727) (lf 15033172047)) (node (lf 12819112095) (lf 14027432077) (lf 1153061708313116862) (lf 12819112095)) (node (lf 100617059377319) (lf 68725987057755) (lf 3178845) (lf 100617059377319))) (node (node (lf 1122313) (lf 132503030833297) (lf 7047258153) (lf 13892943916)) (node (lf 118209782161559) (lf 106115691389089) (lf 9445818464107210014896) (lf 139652339056726)) (node (lf 53330676293661) (lf 53331750363153) (lf 3326211) (lf 53330676293661)) (node (lf 1044936280432255112) (lf 53332690001951) (lf 3252619) (lf 1044936280432255112))) (node (node (lf 95118293049477) (lf 855785096552431766) (lf 130857723322538) (lf 12214829110)) (node (lf 828750302635278472) (lf 178125984563269) (lf 8523800663) (lf 828750302635278472)) (node (lf 123705863938193) (lf 4353854988144777773126) (lf 3195163) (lf 123705863938193)) (node (lf 1062946280693907596) (lf 436900847076180048) (lf 1106044) (lf 1062946280693907596))) (node (node (lf 5436088337) (lf 4362592303) (lf 132507057873069) (lf 15033983072)) (node (lf 846764701413228684) (lf 1486246157188972620) (lf 8389607532) (lf 846764701413228684)) (node (lf 368681) (lf 53332287234073) (lf 3326257) (lf 368681)) (node (lf 16040452267) (lf 7181492323) (lf 10201563160) (lf 16040452267)))) (node (node (node (lf 1335431) (lf 91882494649641645491191824) (lf 130857387475110) (lf 11274936360)) (node (lf 1237015) (lf 140200551833759) (lf 1974385) (lf 15435874383)) (node (lf 14966579355) (lf 1695823) (lf 141304358772929) (lf 14966579355)) (node (lf 127005875364007) (lf 68725987057693) (lf 3211615) (lf 127005875364007))) (node (node (lf 40134926082057) (lf 132504104607889) (lf 7047028777) (lf 131952938975276)) (node (lf 7896026205551422750854) (lf 141300197695649) (lf 9445818463007429755056) (lf 15033401440)) (node (lf 53330676293649) (lf 132505178579089) (lf 3227913) (lf 53330676293649)) (node (lf 10994736874783114616866) (lf 123710025195735) (lf 10470088732) (lf 10994736874783114616866))) (node (node (lf 1216014783430770704) (lf 101717107875993) (lf 68726792478821) (lf 12885549120)) (node (lf 7969822190145161576584) (lf 56630687899719) (lf 7986667575) (lf 7969822190145161576584)) (node (lf 123708011454617) (lf 122609976533143) (lf 3178785) (lf 123708011454617)) (node (lf 3288719399) (lf 123710025212113) (lf 94568200896536) (lf 3288719399))) (node (node (lf 14026940553) (lf 35738356211743) (lf 69826572574827) (lf 1597564)) (node (lf 990895282853224588) (lf 1925327) (lf 2089087) (lf 990895282853224588)) (node (lf 1315106069726691362) (lf 14564384921) (lf 3342661) (lf 1315106069726691362)) (node (lf 1450033) (lf 7315726437) (lf 105563585773596) (lf 1450033)))) (node (node (node (lf 873787397950718084) (lf 106114751783081) (lf 57731273498697) (lf 11275108392)) (node (lf 47832446984211) (lf 1581121) (lf 508967238281003088) (lf 1015887)) (node (lf 35736342749213) (lf 909391) (lf 3162371) (lf 35736342749213)) (node (lf 97318121824393) (lf 15101305051) (lf 3342691) (lf 97318121824393))) (node (node (lf 92918464454789) (lf 64875347238934) (lf 1925227) (lf 13087719478)) (node (lf 5972893719) (lf 9445602264933595545760) (lf 1007699) (lf 1015908)) (node (lf 123705863954589) (lf 6107619411) (lf 3260687) (lf 123705863954589)) (node (lf 3288703019) (lf 140202699612375) (lf 12886007872) (lf 3288703019))) (node (node (lf 1433759) (lf 8187789354) (lf 62129722662957) (lf 12885721152)) (node (lf 87421711769747) (lf 963883583311200390) (lf 1024123) (lf 87421711769747)) (node (lf 352291) (lf 118761685827734) (lf 3211559) (lf 352291)) (node (lf 4228243499) (lf 8302034753247350751392) (lf 10201137176) (lf 4228243499))) (node (node (lf 1204243) (lf 4228309039) (lf 69826438291503) (lf 14362001480)) (node (lf 6375612447) (lf 6241787981) (lf 572024230804963390) (lf 6375612447)) (node (lf 56628540153895) (lf 6376104027) (lf 3162443) (lf 56628540153895)) (node (lf 62125695688745) (lf 61029808365607) (lf 13892812828) (lf 62125695688745)))) (node (node (node (lf 1122439) (lf 97318390276241) (lf 57731273269289) (lf 139649252048936)) (node (lf 10256777044239291965458) (lf 4362469408) (lf 508966138500743216) (lf 14362116182)) (node (lf 53330676293663) (lf 1958095) (lf 3252619) (lf 53330676293663)) (node (lf 1044936280432255142) (lf 14832738461) (lf 3244399) (lf 1044936280432255142))) (node (node (lf 86321394720901) (lf 855785096552431766) (lf 7449960547) (lf 123157516910646)) (node (lf 88520954929289) (lf 1614019) (lf 974951) (lf 139653412798566)) (node (lf 88521223381137) (lf 1761367) (lf 3227925) (lf 88521223381137)) (node (lf 130304812884139) (lf 53332690051153) (lf 15033491552) (lf 130304812884139))) (node (node (lf 2214731785) (lf 12886450348) (lf 68726792429613) (lf 139650862661696)) (node (lf 1286173) (lf 3837319128084159971336) (lf 1007723) (lf 1286173)) (node (lf 3020234787) (lf 6510288983) (lf 3309867) (lf 3020234787)) (node (lf 7449600047) (lf 9445746396616225063072) (lf 123155503644696) (lf 7449600047))) (node (node (lf 1812127763) (lf 8523341855) (lf 132507192090855) (lf 16107044936)) (node (lf 4228112407) (lf 7315628109) (lf 140203773386943) (lf 4228112407)) (node (lf 10847144907794660253730) (lf 14967087323) (lf 3293515) (lf 10847144907794660253730)) (node (lf 35737416605713) (lf 4353900032388126785574) (lf 126454307012636) (lf 35737416605713))))) (node (node (node (node (lf 1204357) (lf 62126769446929) (lf 130857454854310) (lf 105564391079976)) (node (lf 237587) (lf 140200686117039) (lf 140203773485287) (lf 15034081376)) (node (lf 14966595743) (lf 15906480325) (lf 140203706269886) (lf 14966595743)) (node (lf 127005338443943) (lf 68725718605853) (lf 3244381) (lf 127005338443943))) (node (node (lf 22541666230281) (lf 106114751733905) (lf 7584161865) (lf 117659287601196)) (node (lf 100615985488019) (lf 141300197744817) (lf 8892402629997261095088) (lf 15033204832)) (node (lf 35736342700049) (lf 62127843385361) (lf 3350935) (lf 35736342700049)) (node (lf 1400875) (lf 69825498701855) (lf 3187075) (lf 1400875))) (node (node (lf 112711552966797) (lf 104465886920854) (lf 1941613) (lf 139650191573046)) (node (lf 972865490711134344) (lf 178127595208773) (lf 8523800631) (lf 972865490711134344)) (node (lf 123708011454621) (lf 4353854988144777773078) (lf 3244315) (lf 123708011454621)) (node (lf 1062952877965025420) (lf 436900847076180000) (lf 17046757502) (lf 1062952877965025420))) (node (node (lf 5436219409) (lf 4362592287) (lf 132507057627309) (lf 1597540)) (node (lf 990879889489084556) (lf 1695949) (lf 8389607516) (lf 990879889489084556)) (node (lf 6778363945) (lf 6510288921) (lf 3350935) (lf 6778363945)) (node (lf 12819226791) (lf 6913024035) (lf 139648178307096) (lf 12819226791)))) (node (node (node (lf 1335443) (lf 97318524526761) (lf 1908841) (lf 13892911144)) (node (lf 30238247673875) (lf 864796144030826654) (lf 62129856946225) (lf 15436734566)) (node (lf 12819095703) (lf 663631) (lf 141303419248833) (lf 12819095703)) (node (lf 1384489) (lf 68725718491165) (lf 3244383) (lf 1384489))) (node (node (lf 1188972293469110281) (lf 1499191) (lf 132506789404841) (lf 11543740460)) (node (lf 1253401) (lf 141300197630113) (lf 1007735) (lf 139653010145376)) (node (lf 87046200935750735069642768) (lf 132506252353681) (lf 3162383) (lf 87046200935750735069642768)) (node (lf 129204361732267) (lf 140202833862875) (lf 11275395112) (lf 129204361732267))) (node (node (lf 1187975) (lf 106115288604825) (lf 68726792478765) (lf 13893107776)) (node (lf 972878685320454280) (lf 1468220762757857351) (lf 8523849851) (lf 972878685320454280)) (node (lf 123708011454609) (lf 122060287959238) (lf 3178789) (lf 123708011454609)) (node (lf 4228259887) (lf 123710025179345) (lf 100065759117336) (lf 4228259887))) (node (node (lf 11879587985) (lf 69823350956087) (lf 69826572574823) (lf 17047249022)) (node (lf 2214846491) (lf 1925339) (lf 69826438225983) (lf 2214846491)) (node (lf 1368103) (lf 123709622509721) (lf 3211591) (lf 1368103)) (node (lf 26941189365801) (lf 7315693637) (lf 13087506460) (lf 26941189365801)))) (node (node (node (lf 13221568645) (lf 132503030849705) (lf 57731273498665) (lf 126455112319016)) (node (lf 47832447049751) (lf 35738356162593) (lf 508967238281003056) (lf 1695868)) (node (lf 53328528793629) (lf 1712335) (lf 3187075) (lf 53328528793629)) (node (lf 101716168335497) (lf 14832853149) (lf 3244397) (lf 101716168335497))) (node (node (lf 92919001325701) (lf 64874877337622) (lf 7449976939) (lf 12214460470)) (node (lf 18143619768329) (lf 9445602264933595480224) (lf 811091) (lf 17046683748)) (node (lf 106113677910169) (lf 5839151123) (lf 3293455) (lf 106113677910169)) (node (lf 59926672416811) (lf 140202699612319) (lf 1105992) (lf 59926672416811))) (node (node (lf 1695903) (lf 8187789338) (lf 68727060930637) (lf 126456722931776)) (node (lf 120407194837147) (lf 1035941177349128326) (lf 8523833451) (lf 120407194837147)) (node (lf 811043) (lf 122060220711062) (lf 3227943) (lf 811043)) (node (lf 7449468971) (lf 9445746397716005191840) (lf 10201194520) (lf 7449468971))) (node (node (lf 188435) (lf 4228309023) (lf 110620845065368920025317422) (lf 15033172040)) (node (lf 2080595991) (lf 7315529805) (lf 572024230268092478) (lf 2080595991)) (node (lf 56628540137507) (lf 6241869907) (lf 3195211) (lf 56628540137507)) (node (lf 62126769446959) (lf 61029808136231) (lf 117658213859356) (lf 62126769446959)))) (node (node (node (lf 1237127) (lf 132503030833321) (lf 7584161893) (lf 100067101294636)) (node (lf 100615582834835) (lf 106115691421881) (lf 141303419314385) (lf 126458199326806)) (node (lf 35736342732825) (lf 62128917192781) (lf 3260675) (lf 35736342732825)) (node (lf 1044931881915957384) (lf 1826911) (lf 3285391) (lf 1044931881915957384))) (node (node (lf 95117487743109) (lf 104465954168998) (lf 8255299691) (lf 12214632502)) (node (lf 119307817394327) (lf 1630403) (lf 974935) (lf 16107143280)) (node (lf 106113677893785) (lf 52232641470487) (lf 3211543) (lf 106113677893785)) (node (lf 130304812884109) (lf 53332690051105) (lf 1106020) (lf 130304812884109))) (node (node (lf 3288473609) (lf 12684984476) (lf 68726792233005) (lf 1597512)) (node (lf 2214830107) (lf 3837319128084159954952) (lf 1007707) (lf 2214830107)) (node (lf 335907) (lf 5973401673) (lf 3326251) (lf 335907)) (node (lf 12819243183) (lf 6913040483) (lf 10201366552) (lf 12819243183))) (node (node (lf 5570224147) (lf 69823216672815) (lf 140203907735787) (lf 1015880)) (node (lf 6375596055) (lf 14027432133) (lf 140754603065566) (lf 6375596055)) (node (lf 10847144912193109418018) (lf 14967070875) (lf 3342667) (lf 10847144912193109418018)) (node (lf 62126769446957) (lf 4353927054535982366758) (lf 131951865233436) (lf 62126769446957))))))
set_option maxRecDepth 524288 in
private def p2291764 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8d23dac59b08f51ece34b8013001200442d845cd82ca17323d8c12b05391ebe101829c8f5b080c14c47ab87ce0ff23d4c30f062a126a3d3c30f06260f223d2c5190aa91e8e08c87a184ce0a6a3cfc1f304ca0a62389c713013903d607980f509e91e7618a831309e11e5e26d83a70f2d160e30785828f37114c2bc479984d213d22c1c009002600442c1470984d21c223cbc27d09e919ae004866a8edf05943b7479584e209cc29145a98c72004c00480110b511e1e26d87048e13136c3844705898a1c12384c4c30f0d1b86291857105a119de046870a863f0c7c373466f88821576001855d035919b601687268cd7004c00885948cd305cc0b887448a730c4429c82d28ccf07fc24e4109898e08ca040c109010202b2332c1f708961b9a0cbc0c7032e0322331c2f10da9198610d824f0561197e343835d0d0519262f3863586d21a02310c6210dc21752310c35f06d2176a2eec6210bba0da433b462186ce0d8c2ea453387c212e2290c3a1074615fc29085330a4a0f8c25c460989d613941c3838f09a215e22f7c0cf018a0db405645d38bd2170e0b485fa8a9f1d3c28e854f0af2116c0b640158b8600522dec5bd0c4116c62e286088b5b16ac2e945a98b6617ba2d3c5b50b5116962dd85a68b3f17042d245958b5a167a2c9c5bf0b2916462e385928b0716bc2c845818b62160a2b3c5b70b010bc62dc8566857f008c15f42d586320b5216bc31905ad0b4e18882d285a30c4416842cf86220b3a009c01305e1002600482f08023004417840158cd60052310c6650029182633680148ba7174c00a45ef8c6a00522d4c6490029169e33180148b4b19a400a459f8bde00522cac6670029164e33780148b23182400a45838c4200522c0c65f0029159e3308014857f0afc00a42bd857a00522b2c5670ac9157e2b3855e8ab7159c2ad454b8ace152a172c59105c901362c8804c80071644001451f8b3e147a19cc5a50671155e2d285568aa316942a845418b4a150229ec5a50a7915c62d285708afb16a438445198b521462297c5a70a5d0fa62c983e88a6f16541f443398b020ce2299c58306710b962be82e4809b14dc026452f8a5e0132291c5330099000e29180028a3f147c0014701849a1c022bbc3150aed11c6265847088f30c5423c4477862a11da23dc31508f50eae18983aa87530c4c1d44755885e1d5201dc01d00750cce18b833286630c5c19840ad803e02b2164c2bd05910ee618d83b885ab0afc16a42d7857e0b5a3c9c2850a160ae23c8c46f0f1f0f7c1fd478d8a1a0ec41eb45358a6a0132389c0030e2614fa28cc51900051e2e01a819a8f13111c0e1478788de13ca212c42508521aca3c2c6e501d1041626a825680df01bc08247838152090228ac00302da14542d3854e8427089410980588f03034c12c451b81a6000c28d85468aef0b9423b85770b52166a3bfc01f0042091a1a8c0a506a11df62e581690bbd0c06180830b09511dee0b486b28ef31ca406347758eea08d23bbc50b090212922a6c04d0a5e169c2a64775811a032229ac59f0a691dce11883488ee30944158473389761cca3b7c1690c5118ee25f84c10c751db623384a88ed7093c15d4769888e0e0c275476787061be2380c241047e0284380472d89761cb23b2c283050201623b1c16b0ec3059430a46ef844e1bba3afc28b051a01623aec03900e5117622e84590d651d6e191849c8eb3133c2734757811a0e7c1a94755830e120c2034753899e13d23a8c041027a03b23a7c5a70a2a000a2b5c5a50ad514b62d2852c8e9b120420241df8492077a3a5c4d50e930e34273457f8afe0b923a3c32505b91d0601287408e8b024404786d48e870e7c1ab474182de064a39fc0930443133411a4211859a0ff2104c221042201620a2c209028a0132298c53100991cf61ef83f88e7705a435b4739831208fa39bc12505391cd605482428e67130432345798af20b92398c11f05351ca604087288e5f0294120472d897a1af22c4c0bd033515ee2c4852185ca14842bd472b808e071a0f0c17304ea08ca0adc1e102b606c2394c10901b51c9e215832305b91c9622c86ce8e47114427247218006022c28a85a70a751c7e05080588e3b143c0a683dc8e37044c14d47198706139a10bc21700b11c5e26784e2881706242054715890215d60c48406843308b410c80588a2f145c2ba82e48e2716a428c4711899e1392387c437087a0fc227cc2db00c20b6227bc4f9095e13da386c4db04a91c2e263827904691c262bb82e48e0f0ec4281465d84f21972382c3a309e91c0e143828900b11c060c280588dff06240d046fd899e1bee22e84e48df3135427346f78302090a37ac2850a011bce260823283bf0614378410583be041402c46f1850208f2377c21500b11bb629f85458b521512375c655029a1a9a374c22909491b9e02682e50a6216a42bb46e581a2095a371c17507f51b861b086748dbf01b40cf45398ae6149e02685270a711b7609d814f00b11b6e01c81a48d93132c36446d982560a6a36bc12505351b56001804d0a3216a4298451d8006146e28e851a8da7000c172851b0b4a15e2368c44709c9149600185270a491b3e26a84e48d9b013410581458a5e169c2b04135828a04d402c46cb885e06240d146c982ea08ca238c17908e20fea363c31f07160f2a362c1ff0531) (ReplayFast.packedGroup 6 0x1a1c34b84cf0eb212861c283df097a0c340b5883f09ca12e40b1807b0a9d0d5e32788810d260c5c18e835711261a1a1abc4a10c9e1a4c31c83570d36142c421435786320c6c13c870b0f0e02341ab86828943193c349830d0942176444a86870fa21a0c25f880f0d360e8c34b84d510a6021438884370a9a2042407c31b063a142c44747d1881e193c25085d9112a1a1c446864f11021a4c18c830d062e0c6c18e8357011a19cc016869709aa21ac05d811b010a203c254850b0d3612ec0b287d110fe0efc3ac488d86320c6c1ac83611119225644a86929127143c44944a18d26128444ac50f112912864408693062e0c742508892912b1a4c18b8881063a224e254880f8446220a250c3510d0e092c17582ed05ce1284285869b0d2e224c341880f0eb20e342fa825b11070594312480f899e1c14130880f11060ac2449c3190e9d203e1d18705101e0f1a1a8c31906360d641a848918976210c34d465f82d21a2a147c28f0a0d0d461a8865e911f0a14282488d869e1a0a445c077046d22260fe86e6910f15f40f881fd0a612216047823691070bac17682e7029a04fc343838d0be92206395869690f307b443c487d82d21ac2258c4b104651d5e3ab84f490f3098414c477b8ef61862428c39b07a920c626787048fe312bc272474780561d1a084c27902111e2617f833a8da31b4443e472b888e1b3a368c78910a20ab40a3813f0c7216cc0998219028620c432287f104a21cac36881c303ca21e2428c789028e18f409f86390b6604cc10c80dd10a2191c322873309b6173c31b8759010a0e143cb8711088e22040e1861f1046058428e88109103069c12c80d30a8e14740b1863e90f712ac18184a48f1321ec07480d1110219143f8822304b213940d38788910321ec07486450fe2034430f81b984b206e4272487d8c3e05ac31f48518a16214443e8133043121fe27a81dd09e1168602685a090fb0aec15a822d0e0521ee3b3864490f30cc4254487782d2153a43ac45b10e70e24275454d82be1472097c54d025d21c62658175046d21be23384650f6521b61278039018921ae013881a90d300a4434452186261482401c207100520f63d3883c90d30d943a3480184b6200218fc30f063d1fde26487f690cf1a6437345f38be61b9a20ac24908291cae233872a8f1708743c542d780460b5a432c299053a0994096852290b71a6c004885a90c7137c25c486184c60a6a42fc08702be080436a485d872a0e64009485b8d36004c00885908fef1fdc1a44415830a08540ce42d580460b520c1c183080d02a60548356842310541ef821090b320fc408485785861b4a42ac243021e08fa429c4cf09e1214615d82b3050e20c2427c5eb04b6187a426c01f0042090a425c21d006a06923eec7dd069121260b0851c908f130c138847509e5211632a81ff0c511046261841090870c7418d84fe852f04b414b825502aa072c36a48418316090a035c19d00d60682335c4cf0e9117d62fa866a907f134422684e487c70e0c1e543e187c20f8a409c24f044e08543b28059048b0284122474f814a0db41aa4387870e204a2b4c74f0ad20b1237fc24d0dfd040e0678103019520f60e783cb078e019c08085229077155c291483983a207341fd483582c620d2105c169041520de0b1851c841705ac1054835810e14620d8c1c7038211940d84831828620c2419c47d080d1cae10f872a906304cc02c406180be018424e482f827e1daa404c80909c920b61d8850909fd205e411882d09ce13ac268845f102d20b61c28389101920ae24084ff02221402414c06100ba0f22413c7dd0689035e06b8380904b087c252466582c2201a2b0c26b04da149c29785610cca0e141c488030afe082c411c4d1089e1392332c52f0ac2139c27584d109a61994373845f0415199622b866490430b341a543a98b1a0ea240fc093017603cc39f481d870a0e242be481b825202ea40cc17302e21b523ecc7d90175205e409880c902b0e14409c4d309cd204627384e505fa0e142bc480f84c2044c158480d85320a743f7826b025a1b9a405c201025a0a72404c4b307e1201e29880850a3120060a181330eca2002402c27104e61b9a3c8c44b0f21200e0fb86650dce1e4626884e48887110c0d8409980ee0262208c4110f21200610482b28fff0c8c1e447fd859a0ffa3fdc4d70ff51e6e224879a8ff7136437347f9804a0b723fbc4b707f10c7e194831e8feb0b341fc442b864610ac24d47f3844e0aea3f8c4d50c891fbe1368543823a0a6a28fc2370466147c07e85430135131e26387ee842f08ac10b47ef84de08d23b6c39906560f7238fc24b0eca08fc120818d0e3d0cb619a83370da50896112832d0ed91fb61b887eb87620d3a3f4c22304b60ada262c4c5074613c23f3c25504ae10ec069854b0afd10f621e84b88fcb09dc13a85228fc70b4c16e40ef84ce0a6c07782568fc307442bb47df87c20fc23dbc0910f6d1f7625b83fc8fb711fc27f43e38af20f8c28e47d98462064a3ebc1f304e20a623eac5310fa7057c28c47d18a62013428c8563041a1ee23e7c27909e51f36230859985ca16623e5c25904aa03e406947c984021f1e093829c8f8b1acc35385090d6d15ee2bd83908f8700b416e47c188ae138a3dfc30f062a12523dec15d0a391eee09385228f73054c0c947b784ee)) (q (ReplayFast.packedGroup 6 0xfbc16585dc826b0dac38f83b106d60d3c0c4835301561004283828b0d0608e409a821d10a201b40cd44018916100402c8135043a1b7c42840f781ee13c20f9c1f3017212bc249860f097a1304320828504921ac435d86ed0e461ae4285822905661dee12d873a8d5f12f425f869e8c1f130424981f3095e1abc044860f0bd618fc39187c68c1f183c05c46af89821abc3224715811217aa357c0b903e6183c24946ab8ae61f8a329c189033918de31d860f83120a14124823e892702e40c784af0d5e124c32686530caa05ac27284e7107e02140b183850a9d15d6391865889271abc25e84af09261aa434680850ebe1ac2249c6af098212bc249863d0c6e02143af863e892707cc2498481017210bc2ba45dd833e009416d44938d5e144c0f980b9031e02bc25785dd010a139427384930ef61aaa249c45d02561ec41c2829b0f4e0984281839f0792124c30786b28e031a7439186a1085e120438046af8cb612f435787150d751cee0b5862a8e2b130432280b903e61c1e21787148e030b5420446af8d5a04ac1b3829d0536073c09587a70d7e1ad433f820702c61c0234bc6970d66108c33e4697884e107c33c461d8876096230cc18500b107ce25d86af03e612ec35b8699095e203a0f9c4bb0d8502e625d81f30c3a02e42608605097a185c34b86150bea189430c46978c3607ce05c81f30e7614343e984bd09821c1c142863b0c820ec41ca8697090e13fa34bc39906d61a5c0048011057e0d3a3e9c0b903e61cec28687d3050a0a1c260863b0b660ec431c836b07ad1f4e05c81f30e761c1e286870702fd19b60048011002616920f9c66d03e51dee39186a68cdb205c25e887d01ba1cec26080b90cda1dec31f87c78c861b440b5884e8ef702e4312877a8deb12fc31d86250d4119b61b384bf097a05a433c866d05a602143e9856e8c4b142c24086f483e702242e140b983e61f1c25f80b90c2212f430b86250f521862312c0b90c3612bc3918614817318941b480b90c9518960f987c7017212fc32883b106d60d3c165864b005a10b404485ed0736189416d40b983e61f1c05c877b02fe20061d8836b069e0b5c3d4c481105905fe25f88008173130425e820308521ea43d6829d0f9203cc05c815f032607640bf41f3895e07cc306861b0c261854407c0850ebf20dc42c41f39026205c1b3812b101e00b414e820103e60a6c05d87a70ebd210e0b486b49077004c2b3481782d21a9a409c1690ca9203e0b48678900305a434e47c789761d9630e873b89761cea3afc15f01fa201a38fc01f00460d52381c01f004208f2380c80702021ffa377c16f04c208f2376c0890bf91b761e5837507551a6e257874880af015c377469780ae2172349c05710251a3e02b88008d17015c38f421780ae085a004c0570011004602b80108413015c104401380ae004a343c0570ec901be02b806e8d07015c3af467380ae1c0a327c0570e01084e02b82128433015c10c463980ae1b7202cc05700b104d602b81348c4b0b0419d460f907e058c2a74017802e0b22278c07d01a61bb404e42ef85de13c22fac4af0e4517661e382f5079113c6300839d072e1eca251c2690535128610387c6880b04b41dfc2070539015e02b869686af0214292435189aa1c8a02bc05709aa1c8c345431d859a0d1218dc1530da90c6622b8872862f115c1c784ea861b05542ae42ed849604fc158417f907605fa173c0870a9a15e212ec0850a99047e046834a80af015c2ec831d062e22043498357094e047c34382e70c4a0974327822909410b9e34385d903da088c3d8864e84bb07b43d8411f80ae176434b831d062e220434983570946129c0f6830d0a1e210c284864f0d36133c1738625111a1d6414e811f024e046414c871104e2117c12e42e780ae176444688810d260c5c18e8357094e087c30786970946142434d84cf0a1e193c42180570bb207b41868759053a1f5c38887c905fa047c07a825d8a4e162c2d183bb0722203c171837706ea1a0c33984f1068a0b3423b4057863a0c5c440869306ae128c25380570a1e14241b886970d36193c0f6831706361d6414e838302260f5202bc697063a0c5c440869306ae128c25380570c720974173864f0452220a173c6250d0e07b4186881684bb1a4c1ab8881062e0c7425384a300ae18e40f682230c9e0266131829880af1a1c057869703da0c64186822f09aa0d4417380570556193c12e821f053a183c08e874f10ca139c34185410a9a0efc04c807b068d0bae04f824280af224402b42e786320c7425e84050d1d015e307869709aa1a1c0f6830d05d6015c17682e709ce0e0c1c685f51106088c327829d02260474074886501b601d42a648839106183a448c69709aa1a1c0f682eb05da0b9c114821f0c9e189414e81b90226049406885f509ce0e0c074488f89660fea1abc3570d2d1f4613186d686af0d5c312816b0d1512860b2860e86af0d5c34986f90942210c3e8480f86320c6c1b5834e8fa31f4434d8711077606cc407886b86ea09a43a9480f85fa0c34407857b0f9a021c32fc1630da5128626a86930d0e1be432f860f085e1a2c250868e908712ec44885090d35203e226868a8fa32204349831706360c7428484a910f214123c3c12d0a4d0d5e4408693062e0c7432783570c1e10bc114868b0d1e12a4285850f0d36) (ReplayFast.packedGroup 6 0x1c443ac82fd06ea02e23d4c3850f43117c227857e8f3310dc1f283f88643136c190479586120cea3c6c375066a0d12100c20102411e260b086d28f0f0bf43f345a38832104c33c415982121c3427981db0882056423b855b0b451df622d83f08edb1a8c05285e482b3136c0ac81088e0307c438046c586261b120dcc4d50371105e26584168d5f0094190431f862a0c7a1adc4c906b5166618786ae85ef0c3c17b44a3800a128a20bc4170b31184600686108ecb009411b4211899208423abc14910d91b7e012823486130c2436f47498072066a263c42903250486090829c81ab131c06a829a8e2b083c02c411982321c5239ec011001220ea399c1190f75056612a815902f91cb6016819281ab03c418d40a7814e035404147278072033a38dc05f05b91c5609385308e0707641fd47019046222237ac33909711bc60b481650f991bbe26c83a109e91bb63f788871019199e3f78263063515de3f788231112203218dc23500ee0c6a015c02b10310c6e14c829b0466018c0e6831a8a4f217c14e4455906a14c2210c42108aa0c8c333446388261cf21adc35b083a0b3441343218eae08d218fc31f08ee15dc2d183210a4d0bde17b84628b3305d43c744638b32118a370c11d0f0d1b7e00c82c88d8b0bf41ba83e08d5f0194097461f80c6187a34dc81d0a611a4e1fb849a8cb30614107819a8c7b1e7c3ea463b823a1e8231cc71b019917d600e80ca823f1064166811f0be918de07e83468c63021c2a646258cd617da30fc067079118662cd84788c270cdc03b83488c23066c107821d00b1182e28c855502f5102e26d826904ae09540aa840a8beb0d1425a84b709ea1bbc1fe44a3806e1774062813100b105fe13484db04ae128c0bf82988bc7044c25145dd807204f40624415826210522a1c7030c3208f229cc71b018913e626d8798895f19ac30d44a7874a0d2a139c0870a9a1f5c139405d80ba04ba215c2cd0be1101e0fe829c87df136c13484a301be095a16dc261047d09ce139829d053608043ca4273822a0484291424384e6150a0f9c3110dc102ae26d826904ad009625e84c1004a190405585e10d5e065e16b874e804b13042ee8197004a18ec3d48643004a13041f74025804a06240f982430bba065c0f987a90156178c05585df0bea1792012c197004a177425f80ab0b96184405283b106de0d4a0cbc0250bba130405582db0b9e18140cb824f080e190c2858481045210bc43d84ab066201b40d2440789820b6c1f7c63f0bea19120cbc4c105b618fc26082db0c7a177431d80ab0b9e00943028645095e1c8c0b586430c3e0db4240842f043e1a6c27287550bd6111c3a68407032e129a16dc2db031207cc1f78243814a093412143ef85b606242ee80ab095e17942ef87230bc61204217840685b707cc012861b0c26009430680ab0b9612bc30583630c2a108c3a782cb09ca21641f7852d05b613e401741f3897e009430881890d4617742578700831b05ac313417f80f207ca012c4c1085605fc01285dd050a092c3818539014a0634278461d8c5e096c3004539897e1a8c25780250bba1bd4391869c89e302941b680c882ff02ac2ee80250982173c2f284af0c4a178c39185de826b002400984f0804b05fc012836d0c6100960128631098210ac2ee817f076202941a94025902605fc31884c10856205c0c784af004a174c3a48842804b03740528025015612bc421816509ca139c0b4815f070a0e2434487210f9a01e430e4025897e12f40128134885705a431f402586c6080c14e8113023a04b43d6842b018e077401285390e4d18c60c780ab0ef918b601b819a831b092c1a6818d0de1183e052824b0191177625d84bf0d4a02ac2f387330eca02941268189048515d612680c8880709340c4823c873b0624349434d829204dc02c428f885e20920cbc19706620e743c4419780a200e409e828f069a065a147c21d033e100c14744f1802216b2051c0c9019e028c01c8058892709ac0fb8298882b04f402c440b80f21c82200c0090022004c2c94297849a2134341864e83e7047414b41358cf217d433f40b9886e1f82055c1f3026a12f426080ab0a1a02e435786410762100205cc4c1017204d405581f30a1a18dc1d8840108161c52055c4bf026a07cc05c84bb095e171c399872d0d4a062424986b706d61b0c39186c1085e20cc20a863901561db41d6885a815710bc124818906a602ac02b819c892712bc28786c10d861c8c35b440b86d6051c1cd878c88030a142814135826a07cc39686af07620dac16b834e826b04d439981f3095e130431d86450c7e1c8c3d48642826b102c05c84af026a196c32a84930e46120432c4135881602e40c481f309e20ec41b58353069e1c7c05585750902177420085f50269100624081f3017202242fd87f10802117431445dd83e602e435a80890c0210040b5862e8aeb02e4205818909e207cc41685750d6604d60b5862d011204d42ff4575881602e40c484f103e620b41d8850704c215d4257872303e6102c05c818909e20ec42838261011217ec14c8135108915d605c81f30d7e022430086c5026a18ba278c4bf095e1a8c34e840d09021c8c350440d85aa1032249c189095e101c32a842f0ae9102e25d86c3097602e405786810c92062425786b708461c8c0b586c10c6210bc10f87f10816))) (q (q (ReplayFast.packedGroup 6 0x16e41234023823600343e9804f0b76001400585bd0b8a05440bf80d50046007c3a183c682ff16e4270880f0b7d054604285b90f52139427584d1071205fc2bc411b801a1f4c058800d000a002c2de87d30042130411a823703b2046c094808502a6198a027c04f067a0dca027c00d009e1f4c002800b0b7a1c7c2dd80210982024c2e285bf046e16e426a81531069013e00e801f018e17d4029804f06aa0544293c24f0b5e0f0e0b485be86ab008400e801f018e0034002800b0b7a16e409f82478cce169a06ac023001a001400f800b06b203542de835d048d035600680d50fa60da42db40d58042130401185b9001a001400583550b4e03542c887ed0b760d7c2db435586b2007400f814d018d091e1aa85ba836b12ec13484db0e1a0a640da882082ff20dc2df40218b8a05fc2da84d50b6600840068005003e002c123884d04c20a9414f82850496171c3e9875901120e0c3c2859482ff17140bf800d0fa6002c00285b3078616f436c82610efd0f0e04485b90776065e42d85be82ff171401085b3003e135400e800d000a002c0bf85bd09ca139c17e8385032e16bc126819b10f208f20cbc0ef004a16e4405819d0f3e1b9c03d885c82ff171401085b3003e065c2d7824d047a09840bf419786e2135400e85b9001a001400f800b018e044c0a080ef0f3e149c2ca417f803a007c1b8863882b30f0c2cf86b90bc205fc35481970cae143c34d867b0e3a0cbc35d822909aa05622cfc59f0d751706012866e82b305fc35485e1032e195c0a680250b82063c12782b904c21a1c339864102b21af2346c195047919ee2f0817f06e21aa20cbc6b10cf61aec26a85e1004a1a3436a84230c8213940cb844d0d3e058c1f580fc85cf0e1c3c882e68e7709843f846fb89b6009441046f581261c2a173c31705cd178635d817f0bc21a34044885b0d611b16134862a8d370e0c37c86ba8cdf136c337468f84960ac40f68209014203143a0823c8c57136c41045fd80720a5a0bfc6bb02fe1ae42cfc3510d610bb63d487910e2213ac1c4857d0f6906ee13382650d361be205fc34d017e077a0bfc3c30d761ac4346817f0bc2058c042851d10b220fc3f386f882ff1d2c2fe81bb02fe195c11486b1105e096c26a86fb0c5506ee0dd8641031e05fc32b848d004a142c35d86bd099e09e40ac41bb82fe195c358868d05da17840dd850b0d761af4267880e837705fc32b824904521ac42cf82bb03761dec2fe459f82fe195c358859f0bfa06ee17681ba8b3f09242e0868f0e750bb6439817f0cae092411486b1027e1e4c35e84db05ae0bb4124802504c20a0438284f50d3e0e7c05280a90dee167a176c2ed04b61aec37e862a8c7b00dc0d24547804a1bd20fec7eb104d06ee04485e0833b202c31e417f8d1a05fc42f848d004a1a3443681bb0bc204ac042829b053a073c3d186bb09aa07f437c84e507120e1412e861f00be02ec0ce833f097210e436287cc837721cc06e80af004a1a340dd829d05320474096826510ca013429e808b000201ec35d84d509ca20cc25c843907d106ee2a3811d0375151e14d8267037721cc06e80af091a009434686bb09aa139c272883307120e140dd87cd087210ec25c825900f6034c045853d0a8d21ce2fe874b0d7521b61b1867a90bf1a3433347a989a60e142714717888e1c5a3c3c2bb056a0a0c02b459f8946167a3afc24d03021d2414b4667804a199a36ac68d01c3135413184c1046a095c077829b09ca139c03e837901c21e1a30bc27904ad0f0e43e861685eb11643c884e509d6127426983c305e912c627387a909c90ffe267875e86b710b425f8175059a0d6c1fe83ff074a0f9c258823703ba025436a485d887212e242dc4d5004a1be441f84e505fa15ec1f5885186ee12e23a3c02509b612e2329c42f0ca51b563a386d48efb052415d40fd89720cdc19a832d10ae1df204dc237046603f404d482183ae1c3412b84f30882055403c855c8cdf075c13c870b02121c34279807702a619ba249c493062e200c136883a90071e441c383170dce200c090481b8ab205f23e7c20503250c8613c83208f33136c3e7472d873e2082014c0291035107620e872c8ea709a405cc4cf09761d4c27982990e22123c05c40d584de035202ec0f300b909f627284e705fa1e643e640fb84fa095c07d84f4909f208c2758845871215e241dc38705320a6c08a8802906b2164272882d0a3920ce01284d50e9613940b18721105b0fac38a41d784f609540eb84f283e70d1c1a2809703e5209e41188108c23060430845f5803e17d2412c2630d9106de26a84e504aa03bc14c81cb036e1b3240ec0ff0dbd0ff625f82cd08320ff23c4c2f907e1168618a85a108f1101e09384068e2b01ec25c466584d607c60f8829883fb0d9c095829d03fa07c436c88230cca04ac08085d9078e02141c2878887571ffc33f419d80ce02d404e861f079615041ba858f075501ae03587150339205e046839f06951fc604686de8fdf15e4269881085eb0bd42bd47eb810a21223f3c4d307121b4a1dbc36b0fd5035e1db80d6806b00d400d425d8a46097436647e384c619123d3c12b0f4d1f8622f84ea8fab116c275479d8f3a133c34a41a983521c323e9c00b000a16b23e3c7590d691eee119823502f205dc3a2438b8a3614741c585788f63058429287a08173) (ReplayFast.packedGroup 6 0xe24162c2c50ad6144217ac29d01e6116424b82f503ba195a16cc2d90fdd090e16c82428b130b642c442e785b20b9a005c2d90015103616c840c8b730b642dc411585b20452258c2d90961097616c825c89270b6424942ed85b20bb2070c2d901c10cce16c833283fb0b640fe41f185b207c217ac2d905e90ede16c83b683770b640dd419d85b206721adc2d906b5199e16c884e8cc70b643cd40fd85b203f213ec2d904f9197e16c885a80bb0b6402e41b785b206da32bc2d91005194e16c883a87170b641c5464f85b21e82326c2d90da50fe616c83f88c870b64402402b85b200aa08cc2d90231190616c873288ab0b6422a463985b21b32319c2d90dd9183616c86f08aef0b642bb460985b21fea139c2d904e50f8616c83e08bf30b64370412f85b204ba0a2c2d9028917d616c88648bdf0b6442c45e185b2215a2ebc2d91021171e16c88188b770b6440345b785b220322b0c2d90ac10cb616c832c8aff0b643f2457d85b21f322bdc2d90af515e616c86e685cb0b64172451785b2145a2a7c2d90af914d616c857e8a630b6429a452f85b214c2026c2d90099148e16c852e8a270b64334451185b215e2287c2d90a45143616c854e8a130b643a2436586560f32116c3650459132e15a82bb05060822245c14d01910f46195837107a101c61e9807107a110261cc87da85b30b643384197873213fa083c3d1079a041c0a780590432065c25543f989961eea08fc4c3023d07ce26681f283af136c0eb40fb89b603ea18ec4c90639077e12781de86cb092c245402986ca00a2113c24f0b6d05260a48226800b092400243dd8a1610221ddc3bb0a210f6e1dd851286630eec19843d987b616ea1eac3d50b750f5e1ec85ba87a70f5c2dd43d187a616ea1e6c3dd0b75052e0a585ba829f053c2dd4139827216ea09dc13b0b750eb61d685ba872b0e542dd414d829a16ea1b5c36b0b750dbe1b785ba865f0cbc2dd43b387a216ea1d8c3cd0b750ebe1d985ba87370ebc2dd4399876216ea195c32b0b750dc61cc85ba862b14242dd4313873616ea0a0c1410b750c4628785ba861f0dc42dd43058a1a16ea0a3c1470b750b6616c84270f7e0c4c34442d985b216ec2f7860d07f21a4407885c70d3220042fa42d9804a1e7416c84230d110b6618282c106c60c4418782d8860b1a2418a830f08460c1434884950627114434a430586c60fe42f7860d01e21a64182864d0bc2175c18985f585aa091a182c3f901e208a4182872b0d2917be0b4868886270c4c187836d078a0e0c19d45c7804a1e72216c42d0b8d0fe61fc83df0d110fe601283f9083219c22f0c3670f4d171e1b487c2863b0d7c18e43f986220c541fc45c58d6a16fe0b4861a84871d641c2838904861c022c4c65f0f99083e10e820f00b1077e1a681850b12077a2dec23304aa05bc0d381ea8017009400545bb8d5a1a142dd80dd10b61a9a2ddc5bb0d4d056e0ad81c48b771ab42fc838709aa139c27282fd0d0a20fc2bc85f9010e20da206c41f08a213940b184b307e2021420682f90ad116e63de8193004e148a2dbc1490e4d16d60ee84788b67008c280448b891604de09b82188b5f008c27f45ab81e2014a2cfc0a10d1a03122cac03901991606084870b02fa023c3d24527803e1d3a08ac3df004a045422a826510720a6208ac267022a0a6a245c22d05660a041a64487885e0ae2241c24b0f2508b612582b5057608b421742a7849e0a9c1228056890300943cc447d894610ce0508058844f089c3ae4005800a1e1a218c0050d1d02fe00280be882b001420a406b800a01aa1cec00507390d36002834c814700140514057800a015a18dc0050635085e00282168413001410442bd800a0af2217c0050d0d01be002806e880f001434143ff800a19ca1e7c0050c9d084e00282128433001410c4059800a01621dbc609010e21221d3c2cf0f5507c620381f08667135427286f903720de43d041f182c21e8c403826503e10bc631985eb0da2190a07ac3a701ea0f1a00ac5b10df2001415e8383002a0d6419d4015800a00941c182bd057e0ffc2c8833b0b2605ac2c082f109a60e1427287230b7a111c00a83b70a1216942b3878d059a008c19984ff04260f3c25442f1810a164c41b883f05e221142c9883f05e2159c04484230af60b0c22d8808881b20fc042816b09ce13ac269816310ed0ffe25d82f10b62164c3888089107e116c3ac808507fe21ac2bd41fd899e07f2204c485050e14120acc65302b1100e38381588307060c0ac43f38e7205621e1c84102b10e761ce8158851f0a3c0ac438d880605621b9c40d02b10d5637f8158866720ac0ac431b8d160562182c77702b10b5e3aa8158848f1d340ac4187830e05620c5c18b02b1065e24181588313122c0ac417f890e05620a8c47d02b1046e0c4815881e310bc0ac40d587e610ca029c40902b1008e240815880430fcc218401f87e60b5a00ec6cb02b1003615b82b504360942005c31b0dbe03c414d4005800a008c1dd85b9032e1712002c021004600740068005003e002c04485ab06e2031c089814d10c2169a027c3050665008e2e2804f0042008c0068005001608bc029801d01aa165409f85270bdd03560068005001616f406a81630b7d03561c38087071a13ac06a84e709a216e41e1854e81ab16e43d8404f80420034002800b0b7a)) (q (ReplayFast.packedGroup 6 0x24c19c403d860a00f2021c311007b04ec15c403585720acc0a3825e803b153c1d4401b8396094a00cc01906da00d400e811304c20a6c00d4035803202942ba40218072052c066401d80320294293838c8037006412680a50dee001400e85a70e6a1e0c0c2811b003e006a00ec0a5049a00dc1b680ca8037093405280a7010602a4085837f01b1006634e80190302077c0c640198d3a05ac00d811f049a189c00c82eb052e087400e80070591007617483070086056a00cc6270036047c12685fd057a00640cd878b041e101c12240198c4e047c2fe8019049a196408d801d0bee0684010884a803b189c08f85fd00321a8408d869d000a194408a82070242045200cc01b00321a7408f80050ca2093410f801d0336168c1ef84bd02de0fec2348195043e09340cd81a50cb210540d084a300e608ec24f8500803700f40d186a101e208ac313811f0142047c27680050ca2093400d80c10bfa16942fb8659008a00d40d041a384de068c08d81df823e093417585fd052e21543c586110b49068e2468021007b047c27680050ca2093414b80510072068c01e86111096077a01ec11f052e014434e8627007a1a8410b8039049a069201ec0390cea0014328824d0842052c01e41a3823e0a5c01c869d049a046c0f981a284df189c115c16b0d3907ce10e818c83bf006c2d241a1849a11f20cac0c10bed047e08f80050ca21a94057840a823f001432883ef0d490306293829700b6045434e40ab897a0b341af8349066e12f43ee87f703b6027e0a9860a8037006c05582970182027c03a8005049a08bc0c7852701061a94081816f02a608f4305810b03920a42081c3fd04220f9c28a40c181560a5c0b586b6815700e404f824d0182090200dc01b000a192c04f824d01561a0414b82410072030613085388157027c04180d1000a00fe055864a803700fc34085fd007e1a0400d824d020606042b38297004219e442580c08207006c1268021034100fe002864b00361c2433e401b800a192c25e86790036159c01f80a18ebe08ac14b401b800a192c33c84bd003600fe340816b0d89006e126803702d6188c10f819b030a12f42d181030a4e05bc1ef83fb015e063c00d80cb061e20cc33f401b8cea11a431183df011a028411d8059007e006c16083f10e1e058c283839f068e0cdc19a850d0cfd040e01b824d0206149c33a410386b20d74081826f019d03060b58622817f053401ec30f019d001605f803d049a001417082b9085e08ec3ab4005807a02fc002824d00ae0a842cf40bf83e6077a01ec03d017e06141a6824d044e10cc06440bf849a0a9c0cd8039085e0f3a01ec0bf049a00f402b82a701420654062403d807a02fc12682b1085e00e40cd823b018900f612682a30e5e0aac17d80bf06b202bc1a2809f014203040cd81a502de06140c0831b00420164241849f0eba0c9c01e803f063e0e7408f86790d021bf4311411f8422047c35b439d8c4a1a921a2c2a3049a0902193c5a50ace047c2c8431f811a12f43b6867f059a0ff425b834886370b1c01042fb849a046c1ce819b00720c6a170c24d0336077c01c848684d3136c134869884431afc26a82210d660b7e272844d0ce2175a168c36b0d1104e60a5813900b10886359869702d6197c0b1822084df052c02c42218b121782106c26f0171081611482b083e708541a6415d87061c5a04ac2790055019603283c680a708340ae851880571cfc1d1835d0982088438284f7012e025425a84d909ae11a4119834502de076c16583f700a60c7c20783c5040a148c0f986090a520be416f802b005d08161d184c106ba1c1426c84f709ae088404b823303b612d41a283f7063e0f141e4816f08d20b2c029840f10620814414812305be0be42c2406580ca0f12102c04b07460d7438284f7040a12d426c84d7068a0c7c16883c50ade15c42a7859d05fa127423b42c78622053415c42058746187a0fac26f001505ce124822902e60c44159417386221a2a0b8c3110dd100b63238681085200b40ba841d0eca1a7c0fa402d885202bc3248681005a05a40b9402d885202bc3248681005a05c41938513032607d60af81f50a1105c601680bb0dbe1d9404280f302e2171c1ab80650d5505ce0168093103e02ec3b2808502e605c428e85250b8e16742b6820500ca0b7c16382e105f611ec24c43a78126024428785090ae20e9a193c093011e10a401382050d3e1ee40ba85250ae61a04169832708591a7e01387ce8bc3139425984d109a60fc4275808705f217842b4469b8d8605ac34d858988b611342288387010e162234dc6c302c61a0421184e50966134426983f1010e178221cc439086e106230cc469083117762a78618814f027c2ee80a700b119061c28578877f20dc32083bf0a1d1a6612a8299053602140e581550a3a190220cc4190fe91a56131800a822b104c08a42f585ea0a62348c39b0b5d1a3e36d80588d1b016c1fc411f86be0e8c08f468b885e053c002468987320d3a109c213095104ee09d814f00b116161c985170b091a1e19783d883df05d420e815d03de07e428441b7828e0ada04cc0990536018c0db468582de1fe40cd46838732140a07bc33f01ed19ee0af860d0876096412a80f900f2146a339c217095519c6012882d106d19a601283e985ca19341f487148caf0bf421b857c8ad7) (ReplayFast.packedGroup 6 0x17ea017c5ed0b8617a430085fb01fe058c2f5802f0bfe100c3a9860281ff17b42e18025041a002c30185fb04c209ac0b1802f0bfe0a4401d8557106e05f4445402f804a1144391883f032213ac25a84d305f219342bd854f058a0214137840503960d8c176832301fe00ba15ec6cf0c010a4618a85b2848f137429940ff853a0a6c0e782470a5d007607f801c851f055c1f085148347139c27584d10c1905c60a881708327068c41188490326175a13cc147038203b213bc31106d60e541d683d302760d3c00f82d6848b2054115c4d50df20af436740d9810a20dc01dc5ef10ea0362003c0070076033a105c22b0c6501be03784a880c7009420983df05320a6c41c8063041506ce2da81a907f50056009801481fb17c42fb85eb07be104c012824501f900560088009002a16b201ac1b30069020e32c80828427084c041420f841e020a12fc4cb0105096e1478082801b003404142378862020a035c06b0105087e4378082836306c4041421b83661dba104c661010507ee104808283f31d4404140418082020a0d7c1af010506fe0df8082837b06f404141ef8436020a0e2c1c50105011e02380828387070c04141c7838e020a0f0c1b304bd077e232808283bb119c04141db843e020a0e0c25b0105064e22f884901b105e626a86cf09ce113c22f81b906f215ea0bac81502c202141ab864f0345032e199816106ad02ce164833a80fb09e403e405383b60774379404d82022072022c36308260f7c41f804509d60fc43d4856a808b00941b18367107e058c1ae845108b61c840ca82d9111615c43388179059e134c2ee82a2805b07040414027804e00b40578052805b1304016874b004e02bc0ba80cb06ba0d6c33f40278982106c0ba802d0d9209dc11b810903c202cc0fc804d0bce22141b386c309aa02c40c98045077a07bc27184370b42009c03387d8808b024c05a83cb03b2163c2c68389008a077a0f7c1750d3e0c8c1d3404d83f20134029c4c102ea07ba026c1f90982106c0ba802d0d9209dc13082370212078441280b308d222141b380530a0a0e7c026819384ee064c148852f0b42151417184dd08821e02029c6c904c202cc2348053073e141a029c02d098205d444281f90d9209dc130823703c22094409850b009a106c364802d06ce064c2ec83c7098205d411b8093110a078405982910d7e0e140294193804e187c3ec405384ee15fc2bc8339030101364098367016605d420d822f022604a405b804d0a5e064c2b1805303da063c23581fb0922123c04183c505f6096c3b842fb8c021ea41c485f2852305d434f87ff074d07e6016874b036f02242f2402d908613040ba80b3005a02bc08481e1036e07be0af82fa836f0b9c190402d89821b2413b826102ea08dc08481e10166106c0db85e7052200b4301838706421e4434f831710cd00b611781ef005a1b020f7c14706221a043f481ef010506de0ba8237011a1b2413b8261021207844128469063e0c84193888501260c6c0db8083104616e40fc85a0864f17440db85cc864313541c384e509ce10dc1c785dc863f11a40ba846b0e4a020c18f85d105ce06da18fc72501060234049869f063606dc1c383170af10c6e328830786d60e641a941b7860a14141cc83af04120ba412d81b685d3172404985f68523098c32e40cb82be0ba2059c291016602bc0ba84c101960f9c17442918982106c0ba87fd082e19e205ac6dd079102ce05984170d6902ce1838175083605a436488710122023c05980b1016a1f64065829102ca139c0e7854d07ca139417e850f0b2e1a7c2304307882e177a17dc88b0e410ba6445851e805f125424d86630ae214b416982dd00be00ba170c4050c760b7e2fa81f70a1d0b5621782b28133098c04c42bd871219ea155c2cd05450a9e14283df0c321402112c225010509c618a83990b5d090e13884cf048612c42fc829c84e3133c4238271017109d63c8857884a71c4414e8457089604b408e87d70c821d620e9c2750de6074c129426f88a2107c191826f03a21252151c4bd08c50a86009800900220afa14bc459092d09561278254852312f4447426f884e1d6a12ac14d060a0ae2123c3a50c6d0916166835f098212cc25a877307f908ee40a86650aee08ae1c487e084470e243e0406590fe019429742178446020a10ac24f042e0d341438215056508762fd83510c01085e15a82bb0512015a103c4c1034907ce1b5834e83bf06042a741d987960dd41e441cb823a04b429741ab83ba1c0a0d4c1d902f506961b5832083472124333418b83160dca0d0c4db0c2d01f626d80250e16095c0d484f50f2e01f41bd851a81f30b8c0d584dd04b2095407c851a832b133c388844d08b61d6433883eb10a214420c8c451083e20220c6c3150811060621f843c806300c4263415b800e036a0a2c17f0a0d03163f880c4824f12e41bb84e680c30c8c24a81d105ba01840c8802f0a52148c04b84a682430fc43ef83df08f5047e18a802301e21414123839905a9045626a82de821707640be40d989a2134c28840c1892e030424a40cd81261d92065c4c108361b8a060c067028902a63e485ba814f05bc3c7811a814311e40ee81d10531027e042809e810718bc31484d505be197c2c484e480371e8c04287310d32137c14d8299024e16ec28d801a80ff0c3c245404580fe)))) (q (q (q (ReplayFast.packedGroup 6 0x160c0a485a5084613a425984b509a2134c1f8801d00460a320f9c447070605ac27586b4803b12fc1af82cd0586007418e4149842a07ca045c08b02ae037419781bf0291055e0b6815700b10a36078820503e20ec4088867285170c440a680fd085e0a0c19783d906fa183c123428981fa07fa143c24f027e0aea142c2490452056213cc0230b5509c61b5821506a503ae02080ea84df0104076426b825e0cea0e6c1cd0935061e235849480d705ac035820f030e1a3a134c6710a2107860ef821281cb11a4155802280df03cc22281f103c60164197806f07990186266806081bb03740f0404981ba0122017c0e5005d03ae075802e81cf039c01740e981d200ba098c131005d04ce099802e808301040174143828600ba09ec13d005d04fe09f802e808f011c017426389da0eea12ec4ed0525091e27683b8824f141c093420589fe049a0ffc503024d07c62808126839f141409341cb875e049a0c4c305024d05fe0bf812682f71224093416d8512049a0abc287024d0516145812682570a34093411f876a049a08cc189024d03f6142812681ef13ec09340f5890a049a079c47f024d008e011812681b313f409340d78a16049a032c0f500c9034e1bc838a815312fc21c40a189921062034c24d01f9013e034804e813b0054170853d0aa207fa033c2050df1017e1cd812680371acc34b81ca802b07c404480150d6a006c04284d50f4602a437c86cf0a2a0bf40aa825906f20e44069854b0b15006e01280150d6a0d9c042812b053a1b640e78815011200bc26a863b0152098c0b6851501e605540ab805f0c3e096425c80f70175005612e8089005e006c00a839701ae0d9c095829d0536073c13080850c76058c1df85bb0442016c30f8059073e1214283401586ce009406c812b053a0a6c0e78261010a13b4057863b02c60efc41b85bb0b0e163c2ce883d00ce017c30f80b503b202ec1cf8343067e0e4c12382f30142005415181448037097401f80d9010a1e8c05485c502c6146400d853f0aaa0984131826502f604642dd83bf053a017c11080bb013a19fc081811e84bb09a4093423b83b603c431e40ff862a049a079c0ff04b9036606c80f301ba197a11bc30d04b100fe1b4803e842b0e6409341c18abe14da0b6c16d01ba13540f881c1010a14520e0c26504ce00040aa81c104b1081636782fd0af507060698549094214c20b6c4d50d3101e622e83b68057001431f8079049e0a54015802f0cd61bac04586b30e22116403f873b0411022e1148311046d00ae03c813f099e001431f824f01161acc1148205105e0984188802b0d3a0db4357408b800a18fc38884590b8101e60c780af024e085435a850b060a1acc0e080dd102a1e4418c82e50a2e154c29d808b000201e40dc816c8383085418286b50e9600ba031c0050c2a1be43a58383005e0704031402d805a110c0e340818102031a076c0ed005d065e01781c101d1063640a86570e21051e26784c480e30e5c017403f807e0e0c37c867e807f01c433c803f0e7a06340a38126831b19fc057862106ce0634206867c828f19e401d867e807f0d6419d8309015e19e4310867f06ce0eb41c081f301a2007c044802f09aa1c8c33e8271024e05ac13c803e80e319fc038864b032e0d641b3867906e2103433e832b07a20f5418a85e30c6901c61ac836700e2049c33f8371099e19e4391867d06560c441e6814701e5065e1b380af0c420e6409384bb047501c61b4836706b20c14135839905a2007c0cb8071072a0dc439e4071860a01c41e983ff02760624282419782fe065a135c0af0c41095634e86f50c7d08ee1cf84f8846f05343b5421d82d61ad2106c23b0d6907e610c82c683670e542c141a38d22049a0cec43b0ab905060a0802e832b00dc15f4139838200ba062c0390189049e35b8127022a1b0a097c313005d049e36186b70d36197a07ec139019e032401c843281e7022401740318f3e1eb4079812f00620672031c13f03f210bc11b4045828e00be017821d0bfd00f60298497039a073c379402f8c0200bc30185fb007712ec0ca402f8bf600bc08a8600805f00bc01e85eb0982170c2f4803b04c20a1c1ff813b046a0234022830705d10116187824f0b2900ee01785c30bd208a401e85eb098209542e4803b073e0e642fb82e906c20d2c215811e807700bc28585fb0a0a11a401182a3007610ac2fb403d807a0e642fb84bf005e0a1428585fb0be20a9c148403d808a00bc14283dd007a09242e94045805e17ec10b822902ce17a201dc01f05a100be2fd802f07be104c25e85ed0c0220fc07e803b102a21d42ab85350a9e15942cd81270eb213ac228816902c6018c0d581b30bf216dc02283cb00ce1582093c5fb01b2172401d8383024e138433841278bf600bc1ef841307e2139441b82c1096a01dc19d836d041903f62fd8601107e00bc1ef8413024e03f41f884eb05f215ea07ec601024e17ec2f6883f005e0f7c20984bd08a2116c2ff857b0a6a153c3ac81a30ab615942cd860300c60c540b1826103661a0c11780fc824f17ec01783df097a134c093420d8bee12f42f8842b06be0d22018c50f0a5a01ec03b841b097a1ebc101812f06ba184c1a382cd07821a4c01840a982be1e7c3d180a883ff05b4000808a839707fc17a401d803a0d2207fc7eb0a1d00be01782bd07da) (ReplayFast.packedGroup 6 0xc435a802500b601740fa863f00c61a741b680a506a60e7c38888530eb2205432b4063899e051c0c684e680bb1ad426780150bbe07d431f805d0c2a00640a3846f08da139c40a80b907121014321405d8d6a080c129405b80b6009c00a85df00c604f409880590062017408b81450d6a091430a8543017a020a031c027002a177c02d811700c6009c018805d022e1acc02d86b509aa091427388150c2a0e240ed81590d9e19e4054857c80bb009c018805d0d69018e278869c80bb13542738815013a0e2407784050f3e09d202dc027002a177c01886b500b6045c12682450c29016e35a84d5004e00542ef803100b6093430a82030f5a139414e844b025a06ea02dc117004f1ad402d84cf0caa00c4012802700ba04fc15682af028604cc2ef80590392098c24684e7102a0e24337808504561b3c31f8615013e0a3c32b81590b460fea02ec6b50062195402d87c7070a0e0c0138263091a04e407680e9008203440d0863f085e04341158614804f016c32a813900621ad40128027027e177c3ac8815010a19bc1c4863f030e092430a815f04561e4432640278d6a016c26786550272009401385df0eb20e0c04281d70e2203a4068805d04b1009e02d8655027200c40128027045a19bc31f405b8caa016c06b86b300621ad4031813f0bbe13541118815010a1e44326853502aa152c3e540638caa016c06b86b3027200c435a84d5004e177c04284e7102a0e0c1c480e901a21e4412c81550c99009e35a84d50d6600ac30a842500c6139431f84570896009c40a815f0cd1016e32a805b028604cc02c81fb02ae1ad409c86cf088e070c0f281f080b71ad426a86550272016c2ef84e70706021407480d10d9e095c12c81d500bb05540ce405b8d6a135432a813900620094015861500b60adc15a821704961acc31f84e5004e112c22b881502be0fa202dc6b50caa135438c80ea809f05b40fd4031809e06d402780150bbe04bc18786b509aa050401880250f8a03fc02d811700da185421282030f5a139414e826704ca01742258599098e1ee437c806709360de41bb8259097206b41fa81c080db093439383ce80b700542ef814101ee0f5408b812b028a016403680c70472033a027c0310caa04e40228189062204bc02785df01c209ec02d8104821b07bc12482b0820b1ad435984cf0e220214225823681c31ad4082805b81a203a2027c655008a04e40244031809e00542ef8141025e0c3c13583d3079a0bfc08680e10c7e06d400a85df0396085402f869d080207c4079817f02f61acc02c806900b6185401887ae821b013c00a85df028204bc18783d3079a038431f81b50222050402f814500b20104036877901cd038635a80e1009f195409c8045025e069415b821703f603a4076810d009e0f5a0d2c655008a04bc09c81a50c7e09bc21741a58caa011409780eb04c204e401280490bbe1cfc0d2869c809304bc187804881d7098435a84d50272055c37280ea838b02242ef41ab84321df200ec01d079900261eb80090951069e15b83b30951068e01184ab065e04020c9c22f040e09520c3c25f0266050c0fd82d482a3053c3f9410f828a08fa008c10f036a03fc0a88205034600440e58401044a01620bbc0150bbe008c3b180f1030605dc18780ff01c218fc008806882ef208c00a85df102a064c03a8593006e0d54105863e82a3054421a848d03be111437c86cf09aa069c17e825906f215f2080c1570201049e25f84c100321912057c0af002a1792057c413097a0f7c0d58363036a186c13080af030e0844166816f054611a4093864504da08c40bb8349066e20dc390850f0e6e0c9438d4127849a08f440b8126830f186c00c87e282bb03fc10a8149039e0b2c23482a30045049607981f0822f1ad4087c0e10c7d040601180d703e103ee07e81890571037e33f832306c6037c087865b080a049439b86d7079207dc080815c81bf191433f818f01120874043802501f6045c09180df03a6115428785150a820f9c0bb81c481f70c8c1b180fb03b21b1c35a8163106e19343318186838b0ff404d415d88aa1ad2087c005036d03ee213867e815b19fc056815d067a1ad408785e5010a058c292857305a605ac0da865b011218740648869004a075c07d85ba82bb02b408785e5004a1ad40c781b50cb61a8c0ae864502d60924315826107e50576042873f0126058c13f87650006206a087c0250d6a06d432d8005021d02b601286b5015a043e322816b0cdd0326097836b008a1e5407640ad804a1ad40c781b50cb608bc00285e5010a02b4044816b03ae03ec30e809f02c6104438985bb0d7e00a40b940ad87be08440508475013d0126135830901d9001e187814d0622093c11482b90092001c08780c880930534188824f04520ae40248111021e0d4a024c005029a0c4412782290572004c02483b1065e01640f484a501e2007c1a7404983f208640a6831100260f64254821503d20972003c14d0622086415c801d000e0a2c322401d80260f64254837d048e0362003c22f029a0cbc00e80c9000e02b200ec21900260c440a682b9065e01640f181e706560aec316821d0c3a01240e24013872a002435a816b043d00260ae8008802305140f84009872a00243b4821f02ce1ad2004c39501fe0c2c223838303e6077c10f84010542002400980110e7a)) (q (ReplayFast.packedGroup 6 0x5440b5861c8027005c32280110036002412785e5002602240c4816b03de018a009c01b04c2005c004824f0bca130439f86a3002608d200bc0090036004400b801d0492009c07d81ef04520124110401d802e002400d8189003a0884114803100860b1c15c805501ea01140e783b3006a062411484a9039e017c0f0806680630044004801d0442005c0b5801b049e08a40c48063006204ec15480f5039e069c02f81df00cf077404481348063006c00884d500ce057400d82290312018c127803100fa073a018c01b006212f40088229049e06240068063073e01cc07a80890bb6173c2ea85bd059a0844118834a80e7072c00d824f0452062402c832f00e601f600880890bb603942ea4073842612ac0df819900e5019e1278031003e0524310401d802e002400d801101020072024c189083e07b4024401d883e062400e81ed03de012602b81cb039e11a414b401d82d6018a00bc067002205ac00d818902ae00740a78261002e0cbc09783d6802f00441108451002d007600d815700120624024815100fa037400e406f829e01ba00ec07d0036055c0c4800901b2017c10a816d01fa0984008808301020884197801d044a078439f866c8107006c0088083013101be187806e810705b402b815703120cbc254822503c2022c09a406780ce004203ec01b02ae0624004804902a200440b581388093006c004801100920224008801b053e055c0a7816b025e09ba024c29f049e03640ab814f09aa1c8c110816b009101be1278726802f135412b84e901a2038c1c18196801300242e24013811a09c2004c01102d6005c00d8189005601a4110821700de01f400d818902ae053c19783d70012004c01180d5095901be00d80690442085c0c4806f00fb0224031406f80be072c0c4815701b20cbc11281e10b0501a61a88010803b0cbc02f80d9044a07842d4401780d2004400b81670b95005e034801d00360624037860500fa005a037c21b00d3007400d802b031218142e5824b029a01a2031c04502720ada00ec05d002200742df4049842e062415b816d0106055a00ec04900360624008802b0b9602040a6830f0442085c00e809f00c6073c1e980f30365018e00d8189013e072c02f858300c6077c037409f86e20d9200ec14d031205b40ab832f013e085400e4083865e08940f0800900be04d2024c22f009101f60c4814d049603f406e82b480d303ec0fd804f83960a2200bc12f008a0c3c125826b079a02fc17f80168093006c022813903120124128800d009e0aea024c01b008a012201bc24b030d006e04180150022006c03e85e4803700dc054801b0c8a0934187807f00d102a634a808280370044033801a814b008c07884aa813f052c343409d8e92016204cc0810441020e32d801100fb019c03e408188a2107c0b185e080ff0614087407d8cbe004203cc0250e7e0334049826102de073c39685aa80db008c12d40378056186c008803700cf019c0438837070e20fc2884067871e1f52031c0f303960ec40f04037806e00ac30380150b9501760b58010806f006c2e2402b82d2004200dc011061e09ac160801b0322088200dc30f04d604bc0a080ff06ca0f4c18482c90396017c0ad80e680231ad400d874b0056006c01b80110caa00140e24011836a004201bc61502ca006c0e286b50036004430a82730caa00ac12582e70d66085c16382610df500ae00d81c50d6a18fc00d801100c600dc02e80dd005501763b080378022170431f402781fa092409d8185047d004602e802700221954002803680231ad400d80110df2038c0dc4011804e017435a801b002a177c00c80250cf2019c24683870022168c16684d504f9019e35a8679002a177c00c824d045e063c00d86b30d2e0c5c329826107e6090404680aa80bb18fc036805d0caa009c03c822900cd01e600d80790d6901b602e8655004e07bc033c6550312009c00d80890bbe093c375830f0572089c0ab405d8d6a009c0c7805d091a026202ec6b50036124c35940378bbe022400d4027803602242ef86150d6a0c3c01382950dd6006c17386b30ece0172013c6150caa1ad400d82010c621354077879f0a1d004635a80230021006e00d80270d6a00dc033807d00fe1954002806c80ff01f401b802704861ad203ec02702f21ad2036c1fd0bbd00de00d80270d6a019c01b80050196177a01bc06700da006c35a8027004a195400a85df00320d74411803702ee19e416686f909aa03bc0dc861302c2034a036c01b00ce01f432a80150bbe05041878069028a01b203ec189008a03f412482b900ae072c0ff40678ec6009a00dc0270c7e006c03e801b0c7e019c0c985de80cf006c31f80270ec2018c127867700fd018e0fa8654803718fc35a80270036177c0ba85df002a19540138761006e12341148679007e018c0b08085109203e4018859d003e019c0a4869c80cf024c39f82cd0b6a1fda018c22901e200c2031c40f0b4600c202ec189079a0f4c1b2832f00be10040ab8124806f1acc35a8725004d00c60c481a2803718fc01380310caa006c106863e8037009c0a0830f025e09ac0b2861500361acc3e2836507a60c24164821501ce00dc040401b804e18fc01886550d6a123400d4031804e04fc01886b301ae059430a824f04520ae402dc261018a055a018c7250d69009e01380150bbe) (ReplayFast.packedGroup 5 0xc191809b05a61a1200bc24f01e201ac0288100802b186c2f28163000a191401280df0cfe088404385190a7e00540b7810301350056127801503de066c01c815705720d3406180f503d606f4254833105fe0c0419d400d802205a402e800b0272186c006864501fa09240868133028601fc02c400d8022002401885e506ce003400580d70d2e1afc00b867f064602140b185190aaa00643b2810b0dbd006604881630126023c41b85190b1e15bc05a82d3016e0b7200bc011006217940048367001a002c06b86970d7e0f7c238801b02c6021400b8837005200642dd804d0ffd006e1ef836708e2058c04288370a3214ac00b8019004602ec0258032803304a400c4017812202c4011400d8016017430d81ef0062179400483670272004400b8249003e006c35f800d022604cc0a182a500b204640e7839f075500362f286450272003413081570dbe010433f832306ce02c41f180ec8037186c0f78139014a01b4181821f00360cc4177826e803f07bc09c8017049219142f2802507be104c013800d022604cc0a1805903921edc00f86bf00470d9c0b1808506ae14742dd858b065207641e586630f120e4a00fc13903de179400b82490c8a009c0068143026601641b380f5039e19fc00f80790d46047c01140318022002c02e85bf027e04e4002824f0412016c322402784c21a340ab40238272087c0e381c30082011c0ab87b3001a06bc0998058804304e401b401d827207bc143401b8286040200cc57f07f1005e15982bb0286055a00ac015056604dc15a401582da06ac0ab400b80ba002a001c35d083e021c0b18837000616742ac8017007a00540be87650466025c2bf80c1024604843638568802f112422983eb0cc60cb44314015864600f424e849502fa018423d876506820602005c01b002a006c00b818f0012004401385e5003a088400586450032008433f83df015e028414d829903a204b408e86388043006419e824d0046062c08d823b05d616c2005c2210fa2076c0c78021001602bc33f40218bca049c0788163004100762f2848d07b61a54322801906ba007433f82cd0061007600c835d080a0934093811b003a01ec03b8347073e08140ff81e90256083c04e4031804a1014309801c804f004c00440218e42008c0c18075111605bc13c8195033d007631d883705bd006e0048011022a196a00bc0090056186c009c1150021002600d81890012004c124802701f6013c02b4013802205ac00e80130036002400b818903de018c15c814d036d0076008801b0012005c009801d02ae09843228031036e0dbc3f8802080631914351873f00de179200ec18902ae))) (q (q (ReplayFast.packedGroup 4 0x4c01d85e48027005400184c300ba04e4003813f0056004c04a80050c361a8c127820906da09843ba401380ba04e414a80070026000a00ac015001a017409c80070006008409f824b04c6085c1588281085e0104076802f00e21ca41e181b0802b0034001805d005604e414a8007002a004e17880130c09005609f805d000e000c04a80050c361a8c127801d06da098c16b80a2802700742468262801b00142f24009808210ba003c02b0012001c001861b099e1c8c008400b800606d432d400980120044003841f015a000a004c069000f0014110805d000606d432d861b042e0c44004830f029a093c003809f07a60ae41e68111065e01640f3862d0165002600185e500161914004800d0dea1a8a006c0f100ba0dac0098277001a087c0b8401386220dc41958106801b09dc3d9400980ba00442f28645000612ec33f8009007e0f7c00686a301260b34050873f09de0d2a006c0890191002e02e81730013022409c4005800600ec00840038012004c0088169001a0224005805d0c3600340088025052a00242f280050c8a058c00a80d70d7e1a5c00b867f0646021c28c853f0aaa0064001809a803305f402981cc802f002435f80df001900560b1861b0bca0014322824f03de009414a80150cfe108c1b180870a3215bc29f80170d7e) (ReplayFast.packedGroup 3 0x240e3401b884619fa00cc05d0272003c00184bb000e00341b380050c360004009801109b6153c03280850a4100060088005001e000c003861b09b612ec117801507be104c3a3837700320e4c2c2858708e6155c1fd84f3098a06a4000854680330bf43c44017800e0e241c28003099e00442268268802b000c003805d027209240c3828504c5004e003805d00060e8437783c704c2044c086400f802205a400880050006186c00784130159003e00680050c8a000c240810900a6054c2c0400d801a004c02e8139000e000c010813f0496098c10b82b1050210bc141804101da00bc03880db001e00b2009c0030022)) (q (ReplayFast.packedGroup 2 0x1b3c00540058002002c00180170eb1000600881690006001400784bb0022186c12484db00360054000847309e6029c16d40018022003400780050c3600541ef80070006017409c8249030e098c00d8367000212ec009848d003200241f882c30cfd002602e81ef001a001c1b38139088e0bdc1e58113021a) (ReplayFast.packedGroup 1 0x881690006001c00084af000e000c0008011000a108c33580ac800b000400380030cd619fa000c0050002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2291764 : (runProg 6 (evenMask 217) (s2291764,get4 s2291764 0) p2291764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h26 h28 h29 h30 h33 h58 h60 h64 h90 h93 h100 h106 h122 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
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
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u74 := (R u10 Z440 10)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2291764 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1199,Z2626,(R Z3978 u126 126)⟩,⟨(R u65 Z424 65),Z1584,Z2837,(R Z4113 u100 100)⟩,⟨(R u7 Z725 7),(R u101 Z1933 101),(R (R Z3259 u123 123) u125 125),(R u7 Z725 7)⟩,⟨Z945,(R (R Z2325 u105 105) u125 125),Z3701,Z945⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1222,Z2659,Z4004⟩,⟨Z525,Z1634,Z2903,Z4143⟩,⟨Z772,Z2026,Z3324,Z772⟩,⟨(R Z1020 u82 82),Z2385,Z3824,(R Z1020 u82 82)⟩⟩,⟨⟨Z287,(R (R Z1390 u89 89) u123 123),(R u37 Z2716 37),Z4045⟩,⟨Z581,Z1712,(R u60 (R u57 Z3003 57) 60),Z4164⟩,⟨Z797,Z2185,Z3425,Z797⟩,⟨(R Z1123 u82 82),Z2444,Z3930,(R Z1123 u82 82)⟩⟩,⟨⟨(R u7 Z341 7),Z1553,Z2776,Z4083⟩,⟨Z656,(R u37 Z1876 37),Z3166,Z656⟩,⟨(R u26 (R u18 Z869 18) 26),(R u60 Z2233 60),Z3545,(R u26 (R u18 Z869 18) 26)⟩,⟨(R u71 Z1167 71),(R u57 Z2493 57),Z3955,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1203,(R Z2643 u113 113),Z3986⟩,⟨(R u26 (R u10 Z452 10) 26),Z1589,Z2847,(R Z4120 u114 114)⟩,⟨(R u71 Z742 71),(R u101 Z1938 101),Z3298,(R u71 Z742 71)⟩,⟨Z952,Z2343,Z3746,Z952⟩⟩,⟨⟨Z159,Z1226,(R u60 Z2665 60),(R Z4011 u114 114)⟩,⟨Z535,Z1644,Z2909,Z4148⟩,⟨Z776,Z2031,Z3351,Z776⟩,⟨(R u29 Z1028 29),Z2406,Z3868,(R u29 Z1028 29)⟩⟩,⟨⟨(R Z295 u69 69),Z1425,Z2754,Z4066⟩,⟨(R Z595 u74 74),(R (R Z1761 u100 100) u114 114),(R u57 Z3013 57),(R Z595 u74 74)⟩,⟨Z801,(R Z2194 u171 171),Z3446,Z801⟩,⟨Z1129,(R (R Z2460 u64 64) u176 176),Z3939,Z1129⟩⟩,⟨⟨(R u71 Z364 71),(R u29 Z1557 29),Z2806,Z4094⟩,⟨(R Z701 u74 74),(R u101 Z1892 101),(R (R (R Z3183 u30 30) u58 58) u190 190),(R Z701 u74 74)⟩,⟨(R u26 (R u18 Z879 18) 26),(R u60 Z2243 60),Z3632,(R u26 (R u18 Z879 18) 26)⟩,⟨(R u71 Z1175 71),(R Z2511 u33 33),Z3960,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1210,Z2648,Z3991⟩,⟨Z499,(R Z1603 u93 93),Z2869,Z4124⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1971 7) 37),(R (R Z3311 u124 124) u126 126),(R u71 Z751 71)⟩,⟨(R u18 Z982 18),(R Z2351 u42 42),Z3756,(R u18 Z982 18)⟩⟩,⟨⟨(R (R Z163 u2 2) u3 3),Z1358,(R (R (R Z2694 u100 100) u114 114) u124 124),Z4016⟩,⟨(R u10 Z547 10),Z1653,(R u57 Z2920 57),(R Z4153 u114 114)⟩,⟨Z785,(R Z2059 u100 100),Z3384,Z785⟩,⟨(R (R Z1075 u69 69) u93 93),Z2414,Z3902,(R (R Z1075 u69 69) u93 93)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1444 u90 90) u124 124),Z2764,Z4071⟩,⟨Z599,(R (R Z1788 u3 3) u33 33),(R u57 Z3110 57),Z599⟩,⟨Z808,(R Z2218 u105 105),Z3491,Z808⟩,⟨(R u7 Z1139 7),Z2470,Z3945,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z369 71),Z1562,Z2813,(R Z4103 u100 100)⟩,⟨(R u7 Z710 7),(R u101 (R Z1904 u69 69) 101),(R (R Z3232 u64 64) u191 191),(R u7 Z710 7)⟩,⟨Z919,(R u106 Z2262 106),Z3645,Z919⟩,⟨Z1184,(R (R Z2562 u58 58) u178 178),(R Z3968 u100 100),Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1217,(R u60 Z2655 60),Z3995⟩,⟨(R Z514 u3 3),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2882 u184 184),Z4130⟩,⟨Z764,(R u101 (R u71 Z1997 71) 101),Z3319,Z764⟩,⟨Z1016,(R u106 Z2366 106),Z3816,Z1016⟩⟩,⟨⟨Z184,Z1373,(R u37 Z2706 37),Z4040⟩,⟨(R u10 Z557 10),Z1657,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u185 185),Z4158⟩,⟨Z791,(R (R Z2086 u33 33) u42 42),Z3390,Z791⟩,⟨(R u18 Z1083 18),Z2434,Z3919,(R u18 Z1083 18)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u157 157),Z2768,Z4075⟩,⟨(R (R Z649 u69 69) u93 93),(R Z1839 u164 164),(R u57 Z3117 57),(R (R Z649 u69 69) u93 93)⟩,⟨(R u1 Z823 1),Z2223,Z3505,(R u1 Z823 1)⟩,⟨(R u7 Z1146 7),Z2485,Z3950,(R u7 Z1146 7)⟩⟩,⟨⟨(R u10 (R u1 Z392 1) 10),(R u29 Z1566 29),Z2830,(R (R Z4108 u100 100) u114 114)⟩,⟨(R u7 Z719 7),(R u37 Z1910 37),(R (R Z3236 u64 64) u191 191),(R u7 Z719 7)⟩,⟨Z935,(R u37 Z2285 37),Z3665,Z935⟩,⟨Z1194,(R Z2615 u179 179),Z3973,Z1194⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),Z1200,Z2639,Z3979⟩,⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z1585,Z2839,Z4117⟩,⟨(R u71 Z736 71),(R u101 Z1934 101),(R (R Z3260 u123 123) u125 125),(R u71 Z736 71)⟩,⟨Z947,Z2329,Z3703,Z947⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1223,(R u60 Z2661 60),(R Z4005 u100 100)⟩,⟨Z526,Z1636,Z2906,(R Z4145 u126 126)⟩,⟨Z773,Z2028,Z3325,Z773⟩,⟨Z1021,Z2388,Z3825,Z1021⟩⟩,⟨⟨Z289,(R (R Z1391 u89 89) u123 123),(R u101 Z2736 101),Z4046⟩,⟨Z590,Z1724,(R u57 Z3010 57),(R Z4167 u126 126)⟩,⟨Z798,Z2188,Z3427,Z798⟩,⟨(R Z1124 u82 82),Z2450,Z3932,(R Z1124 u82 82)⟩⟩,⟨⟨(R u7 Z342 7),(R u29 Z1554 29),Z2777,Z4088⟩,⟨(R u10 Z659 10),(R u37 Z1885 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u10 Z659 10)⟩,⟨(R u26 (R u18 Z873 18) 26),(R u60 Z2240 60),Z3550,(R u26 (R u18 Z873 18) 26)⟩,⟨(R u71 Z1169 71),(R u57 Z2497 57),Z3956,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1205,(R (R Z2644 u113 113) u123 123),(R Z3987 u100 100)⟩,⟨(R (R u10 (R Z462 u2 2) 10) u42 42),Z1597,Z2850,(R Z4121 u114 114)⟩,⟨(R u71 Z745 71),(R u101 Z1939 101),Z3299,(R u71 Z745 71)⟩,⟨Z958,Z2344,Z3749,Z958⟩⟩,⟨⟨Z160,Z1227,Z2666,Z4012⟩,⟨Z538,Z1647,Z2910,Z4149⟩,⟨Z777,Z2051,Z3352,Z777⟩,⟨(R u29 Z1032 29),Z2408,Z3896,(R u29 Z1032 29)⟩⟩,⟨⟨(R u7 Z304 7),Z1426,Z2755,(R Z4067 u100 100)⟩,⟨(R Z596 u74 74),Z1765,(R u57 Z3014 57),(R Z596 u74 74)⟩,⟨Z802,(R Z2195 u171 171),Z3449,Z802⟩,⟨(R u7 Z1132 7),(R (R Z2461 u64 64) u176 176),Z3940,(R u7 Z1132 7)⟩⟩,⟨⟨(R u71 Z366 71),Z1558,Z2807,Z4096⟩,⟨Z702,(R u101 Z1895 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z702⟩,⟨(R u26 (R u18 Z882 18) 26),(R u106 Z2250 106),Z3635,(R u26 (R u18 Z882 18) 26)⟩,⟨Z1177,(R u18 Z2548 18),Z3963,Z1177⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1212,(R u60 Z2649 60),Z3992⟩,⟨Z503,(R Z1605 u93 93),Z2875,Z4125⟩,⟨Z758,(R u37 (R u7 Z1973 7) 37),(R (R Z3316 u124 124) u126 126),Z758⟩,⟨(R (R Z995 u28 28) u148 148),(R Z2354 u42 42),Z3773,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R (R Z164 u2 2) u3 3),(R (R (R Z1363 u25 25) u28 28) u155 155),(R (R (R Z2697 u100 100) u114 114) u124 124),Z4035⟩,⟨(R u10 Z548 10),Z1654,(R u57 Z2923 57),(R Z4154 u114 114)⟩,⟨Z787,(R Z2060 u100 100),Z3385,Z787⟩,⟨Z1076,Z2418,Z3906,Z1076⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R u29 (R Z1468 u25 25) 29) u30 30) u157 157),Z2765,Z4072⟩,⟨(R Z621 u5 5),(R (R Z1791 u3 3) u33 33),(R u57 Z3111 57),(R Z621 u5 5)⟩,⟨(R u18 (R u1 Z814 1) 18),(R (R Z2219 u105 105) u123 123),Z3495,(R u18 (R u1 Z814 1) 18)⟩,⟨(R u7 Z1141 7),Z2482,Z3947,(R u7 Z1141 7)⟩⟩,⟨⟨Z386,Z1563,Z2817,(R Z4104 u100 100)⟩,⟨(R u7 Z713 7),Z1905,(R (R Z3233 u64 64) u191 191),(R u7 Z713 7)⟩,⟨Z922,(R (R Z2274 u100 100) u124 124),Z3651,Z922⟩,⟨Z1187,Z2594,Z3969,Z1187⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z1219,(R u60 Z2656 60),(R Z3997 u126 126)⟩,⟨(R Z515 u3 3),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2884 u64 64) u184 184),Z4131⟩,⟨Z765,(R u101 (R u71 Z1999 71) 101),Z3321,Z765⟩,⟨(R Z1017 u82 82),(R u106 Z2368 106),Z3820,(R Z1017 u82 82)⟩⟩,⟨⟨(R Z190 u100 100),Z1384,(R u37 Z2710 37),Z4042⟩,⟨(R (R Z571 u28 28) u140 140),Z1658,(R u60 (R u57 Z3000 57) 60),(R Z4160 u126 126)⟩,⟨Z794,(R u106 (R (R Z2165 u74 74) u105 105) 106),Z3412,Z794⟩,⟨(R u18 Z1089 18),Z2435,Z3924,(R u18 Z1089 18)⟩⟩,⟨⟨Z334,Z1540,Z2770,(R Z4077 u126 126)⟩,⟨(R (R Z651 u69 69) u93 93),(R Z1842 u164 164),(R u57 (R u29 Z3118 29) 57),(R (R Z651 u69 69) u93 93)⟩,⟨(R u65 Z849 65),Z2228,Z3506,(R u65 Z849 65)⟩,⟨(R u7 Z1148 7),Z2486,Z3952,(R u7 Z1148 7)⟩⟩,⟨⟨(R u10 (R u1 Z396 1) 10),(R u29 Z1568 29),Z2832,(R Z4109 u100 100)⟩,⟨(R u7 Z720 7),(R u37 Z1911 37),Z3247,(R u7 Z720 7)⟩,⟨(R Z938 u3 3),(R u37 Z2291 37),Z3666,(R Z938 u3 3)⟩,⟨Z1195,(R Z2616 u179 179),(R Z3974 u114 114),Z1195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1201,(R (R Z2641 u113 113) u123 123),Z3982⟩,⟨(R u26 (R u10 Z443 10) 26),Z1586,Z2841,Z4118⟩,⟨(R u71 Z739 71),(R u101 Z1935 101),(R Z3262 u123 123),(R u71 Z739 71)⟩,⟨Z948,Z2332,Z3742,Z948⟩⟩,⟨⟨Z141,Z1224,(R u60 Z2662 60),Z4007⟩,⟨Z529,Z1638,Z2907,Z4146⟩,⟨Z774,Z2029,Z3327,Z774⟩,⟨(R Z1022 u82 82),Z2389,Z3854,(R Z1022 u82 82)⟩⟩,⟨⟨Z290,(R Z1392 u123 123),(R (R Z2748 u113 113) u125 125),(R Z4048 u126 126)⟩,⟨(R Z593 u74 74),(R (R (R Z1734 u2 2) u33 33) u42 42),(R u57 Z3011 57),(R Z593 u74 74)⟩,⟨Z799,(R Z2191 u171 171),Z3443,Z799⟩,⟨(R Z1125 u82 82),(R (R Z2456 u64 64) u176 176),(R Z3936 u126 126),(R Z1125 u82 82)⟩⟩,⟨⟨(R u7 Z343 7),(R u29 Z1555 29),Z2783,Z4090⟩,⟨(R Z699 u74 74),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R Z699 u74 74)⟩,⟨(R u26 (R u18 Z875 18) 26),Z2241,Z3551,(R u26 (R u18 Z875 18) 26)⟩,⟨(R u71 Z1171 71),(R u57 Z2499 57),(R Z3958 u126 126),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1206,(R (R Z2646 u113 113) u123 123),Z3988⟩,⟨Z493,Z1598,Z2859,Z4122⟩,⟨(R u71 Z746 71),Z1958,Z3300,(R u71 Z746 71)⟩,⟨Z961,Z2345,Z3752,Z961⟩⟩,⟨⟨Z161,Z1228,(R u60 Z2667 60),Z4013⟩,⟨Z545,Z1651,Z2911,(R Z4151 u126 126)⟩,⟨Z778,Z2053,Z3353,Z778⟩,⟨(R Z1046 u5 5),Z2409,Z3898,(R Z1046 u5 5)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1428,Z2758,Z4068⟩,⟨Z597,Z1773,(R u57 Z3015 57),Z597⟩,⟨Z803,Z2214,Z3469,Z803⟩,⟨(R u7 Z1135 7),Z2463,Z3941,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z367 71),Z1559,Z2808,(R Z4100 u126 126)⟩,⟨(R Z704 u74 74),(R u101 Z1896 101),Z3211,(R Z704 u74 74)⟩,⟨(R u18 (R Z887 u2 2) 18),(R u106 Z2253 106),Z3641,(R u18 (R Z887 u2 2) 18)⟩,⟨Z1182,(R u18 Z2554 18),Z3965,Z1182⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1213,Z2650,(R Z3993 u114 114)⟩,⟨Z509,Z1606,(R (R Z2880 u64 64) u184 184),(R Z4128 u126 126)⟩,⟨Z761,(R u37 (R u7 Z1974 7) 37),Z3317,Z761⟩,⟨Z1002,(R u106 Z2356 106),Z3774,Z1002⟩⟩,⟨⟨Z179,(R (R (R Z1364 u25 25) u28 28) u155 155),Z2700,Z4037⟩,⟨(R u10 Z550 10),Z1655,(R u57 Z2924 57),(R (R Z4156 u114 114) u126 126)⟩,⟨Z788,(R u57 Z2076 57),Z3386,Z788⟩,⟨(R u18 Z1077 18),Z2420,Z3910,(R u18 Z1077 18)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u157 157),Z2766,(R Z4073 u114 114)⟩,⟨Z626,(R Z1813 u100 100),(R u57 (R u29 Z3112 29) 57),Z626⟩,⟨(R u18 (R u1 Z817 1) 18),(R (R Z2220 u105 105) u123 123),Z3500,(R u18 (R u1 Z817 1) 18)⟩,⟨(R u7 Z1143 7),Z2483,(R Z3948 u100 100),(R u7 Z1143 7)⟩⟩,⟨⟨Z387,(R u29 Z1564 29),Z2824,(R Z4106 u100 100)⟩,⟨(R u7 Z714 7),(R u37 Z1907 37),(R (R Z3234 u64 64) u191 191),(R u7 Z714 7)⟩,⟨Z926,(R u37 Z2278 37),Z3661,Z926⟩,⟨Z1189,Z2607,Z3970,Z1189⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1220,Z2657,Z3998⟩,⟨(R Z519 u3 3),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2885 u64 64) u184 184),(R Z4141 u114 114)⟩,⟨Z768,(R u101 (R u71 Z2000 71) 101),Z3322,Z768⟩,⟨(R Z1018 u82 82),(R u106 Z2373 106),Z3821,(R Z1018 u82 82)⟩⟩,⟨⟨Z284,(R Z1388 u89 89),(R u37 Z2712 37),Z4043⟩,⟨Z577,(R u101 (R u65 Z1692 65) 101),(R u60 (R u57 Z3001 57) 60),Z4161⟩,⟨Z795,Z2170,Z3415,Z795⟩,⟨Z1111,Z2437,Z3926,Z1111⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z1548 u90 90) u93 93) u126 126),Z2771,Z4078⟩,⟨Z652,(R Z1843 u164 164),(R u57 (R u29 Z3123 29) 57),Z652⟩,⟨(R u18 Z865 18),(R u60 Z2229 60),Z3524,(R u18 Z865 18)⟩,⟨(R u7 Z1149 7),Z2487,Z3953,(R u7 Z1149 7)⟩⟩,⟨⟨(R u1 Z398 1),(R u29 Z1569 29),Z2833,(R Z4110 u100 100)⟩,⟨(R u7 Z722 7),(R u37 Z1913 37),Z3257,(R u7 Z722 7)⟩,⟨(R Z940 u3 3),(R u101 Z2304 101),Z3668,(R Z940 u3 3)⟩,⟨Z1196,(R Z2618 u179 179),Z3975,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1202,(R (R Z2642 u113 113) u123 123),Z3984⟩,⟨(R u26 (R u10 Z446 10) 26),Z1588,Z2843,Z4119⟩,⟨(R u71 Z740 71),(R u101 Z1937 101),(R (R Z3263 u123 123) u125 125),(R u71 Z740 71)⟩,⟨Z950,Z2339,Z3745,Z950⟩⟩,⟨⟨Z158,Z1225,(R u60 Z2664 60),Z4009⟩,⟨Z531,Z1641,Z2908,(R Z4147 u114 114)⟩,⟨Z775,Z2030,Z3328,Z775⟩,⟨Z1023,Z2392,Z3866,Z1023⟩⟩,⟨⟨Z293,(R (R Z1393 u89 89) u123 123),Z2753,Z4049⟩,⟨(R Z594 u74 74),(R (R (R Z1737 u2 2) u33 33) u42 42),(R u57 Z3012 57),(R Z594 u74 74)⟩,⟨Z800,(R Z2193 u171 171),Z3445,Z800⟩,⟨(R Z1128 u82 82),(R (R Z2458 u64 64) u176 176),Z3938,(R Z1128 u82 82)⟩⟩,⟨⟨(R u7 Z344 7),(R u29 Z1556 29),Z2795,(R Z4092 u114 114)⟩,⟨(R Z700 u74 74),(R u101 Z1889 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R Z700 u74 74)⟩,⟨(R u18 Z877 18),(R u60 Z2242 60),Z3613,(R u18 Z877 18)⟩,⟨(R u71 Z1172 71),(R u57 Z2503 57),Z3959,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1209,Z2647,Z3989⟩,⟨Z496,(R Z1600 u93 93),Z2863,Z4123⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1962 7) 37),Z3310,(R u71 Z748 71)⟩,⟨Z970,Z2349,Z3753,Z970⟩⟩,⟨⟨(R (R Z162 u2 2) u3 3),Z1341,Z2680,(R Z4015 u126 126)⟩,⟨Z546,Z1652,(R u57 Z2919 57),Z4152⟩,⟨Z780,Z2057,Z3382,Z780⟩,⟨Z1053,Z2411,Z3900,Z1053⟩⟩,⟨⟨(R u71 Z319 71),Z1437,Z2762,Z4069⟩,⟨(R Z598 u74 74),(R (R Z1787 u3 3) u33 33),(R u57 Z3106 57),(R Z598 u74 74)⟩,⟨Z804,(R (R Z2217 u105 105) u123 123),Z3488,Z804⟩,⟨(R u7 Z1137 7),Z2466,Z3943,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z368 71),Z1560,Z2811,Z4102⟩,⟨(R u7 Z707 7),(R u101 Z1901 101),Z3231,(R u7 Z707 7)⟩,⟨Z917,Z2256,Z3644,Z917⟩,⟨Z1183,(R u18 Z2560 18),Z3967,Z1183⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1215,Z2651,Z3994⟩,⟨Z512,Z1614,(R (R Z2881 u64 64) u184 184),(R Z4129 u126 126)⟩,⟨Z762,(R u101 (R u71 Z1988 71) 101),Z3318,Z762⟩,⟨Z1004,(R u106 Z2362 106),Z3813,Z1004⟩⟩,⟨⟨Z181,(R (R (R Z1365 u25 25) u28 28) u155 155),(R u37 Z2703 37),Z4039⟩,⟨Z551,Z1656,(R u57 Z2926 57),(R Z4157 u114 114)⟩,⟨Z790,(R u57 Z2080 57),Z3388,Z790⟩,⟨Z1080,Z2424,(R Z3916 u100 100),Z1080⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u157 157),Z2767,Z4074⟩,⟨Z629,(R Z1814 u100 100),(R u57 Z3116 57),Z629⟩,⟨(R u18 (R u1 Z821 1) 18),(R (R Z2222 u105 105) u123 123),Z3501,(R u18 (R u1 Z821 1) 18)⟩,⟨(R u7 Z1145 7),Z2484,Z3949,(R u7 Z1145 7)⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),(R u29 Z1565 29),Z2829,(R Z4107 u100 100)⟩,⟨(R u7 Z716 7),(R u37 Z1908 37),(R (R Z3235 u64 64) u191 191),(R u7 Z716 7)⟩,⟨Z932,(R u37 Z2281 37),Z3663,Z932⟩,⟨Z1191,Z2613,Z3972,Z1191⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1221,(R u60 Z2658 60),Z4000⟩,⟨Z522,Z1633,Z2902,Z4142⟩,⟨Z770,Z2025,Z3323,Z770⟩,⟨(R Z1019 u82 82),Z2382,Z3823,(R Z1019 u82 82)⟩⟩,⟨⟨Z285,(R (R Z1389 u89 89) u123 123),(R u37 Z2714 37),(R Z4044 u114 114)⟩,⟨Z579,(R u101 (R u65 Z1698 65) 101),(R u60 (R u57 Z3002 57) 60),(R Z4163 u126 126)⟩,⟨Z796,Z2183,Z3424,Z796⟩,⟨Z1122,Z2439,(R Z3928 u114 114),Z1122⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z1551 u90 90) u93 93) u126 126),Z2773,(R Z4080 u100 100)⟩,⟨(R u10 Z653 10),(R Z1844 u164 164),(R u57 (R u29 Z3124 29) 57),(R u10 Z653 10)⟩,⟨(R u26 (R u18 Z866 18) 26),(R u60 Z2231 60),Z3525,(R u26 (R u18 Z866 18) 26)⟩,⟨(R u71 Z1163 71),(R u57 Z2490 57),(R Z3954 u114 114),(R u71 Z1163 71)⟩⟩,⟨⟨(R u1 Z402 1),Z1571,Z2834,(R (R Z4112 u100 100) u126 126)⟩,⟨(R u7 Z723 7),(R u101 Z1932 101),(R (R Z3258 u123 123) u125 125),(R u7 Z723 7)⟩,⟨(R Z943 u3 3),(R u101 Z2317 101),Z3670,(R Z943 u3 3)⟩,⟨Z1197,(R Z2619 u179 179),Z3976,Z1197⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2291764 ok2291764)
