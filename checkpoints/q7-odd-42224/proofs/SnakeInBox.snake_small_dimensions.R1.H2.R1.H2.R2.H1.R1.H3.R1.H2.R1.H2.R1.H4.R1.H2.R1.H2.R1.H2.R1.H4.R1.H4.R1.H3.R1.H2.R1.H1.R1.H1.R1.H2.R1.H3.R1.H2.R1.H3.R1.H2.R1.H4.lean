import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2292856 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117660629778496) (lf 155653) (lf 155653)) (lf 24741763391493) (lf 972891882010476680) (lf 17248886961)) (node (lf 647215) (lf 486415151055323172) (lf 14698569875) (lf 2056427)) (node (lf 100615582834835) (lf 1499315) (lf 69825364451415) (lf 3178773)) (node (lf 6375596055) (lf 69823350956063) (lf 131407143297191) (lf 1695879))) (node (node (node (lf 1409392645) (lf 15435874383) (lf 1409392645) (lf 1409392645)) (lf 56628540153895) (lf 1794243) (lf 549504032302579762)) (node (lf 3288604689) (lf 3288719399) (lf 4353827965996922093590) (lf 1153060609204256956)) (node (lf 144128933447761928) (lf 531458844581576726) (lf 53332690051105) (lf 3326257)) (node (lf 35736342749209) (lf 12819292319) (lf 1925227) (lf 126454038577176))) (node (node (lf 1630343) (lf 8486322024707295297670) (lf 15906480269) (lf 9224480056518695862450)) (node (lf 10134659219) (lf 8781505959783715651750) (lf 1777879) (lf 9408965512754617893054)) (node (lf 7969822190145161576584) (lf 106115288719513) (lf 9445746397715736690848) (lf 3178833)) (node (lf 106113677910169) (lf 106115557105825) (lf 8389500973) (lf 100066832859176))) (node (node (lf 9887797112474236461060) (lf 8560081976655523119240) (lf 14027432081) (lf 16577781975)) (node (lf 10537345173) (lf 97318390276241) (lf 68725987057755) (lf 3252619)) (node (lf 414348759850500116) (lf 1126004372394033306) (lf 59380608024612) (lf 3211631)) (node (lf 1335331) (lf 178125984538628) (lf 13503584176538449985582) (lf 123156845821996)))) (node (node (node (node (lf 1204357) (lf 139650862661696) (lf 1204357) (lf 1204357)) (lf 2751766533) (lf 1044953874766004360) (lf 1071986469257216176)) (node (lf 1433745) (lf 130303739125925) (lf 118761350267028) (lf 68727664902236)) (node (lf 118209782161559) (lf 1466515) (lf 140202833862875) (lf 3227927)) (node (lf 12819112095) (lf 11732696719620923834398) (lf 9076843046387410583718) (lf 16912539772))) (node (node (node (lf 10000343173) (lf 17046683727) (lf 10000343173) (lf 10000343173)) (lf 10847144907794660253730) (lf 5436448837) (lf 2007251)) (node (lf 10805715085) (lf 4228243495) (lf 9076798002144061571270) (lf 572024230805094494)) (node (lf 396334361072533512) (lf 135802505339063) (lf 436900847076180000) (lf 3350935)) (node (lf 53328528777241) (lf 140200551833775) (lf 8255299691) (lf 94568469331996))) (node (node (lf 1188963496839159812) (lf 468400752277372964) (lf 647239) (lf 974951)) (node (lf 1220629) (lf 35737416605737) (lf 1843417) (lf 17249067233)) (node (lf 87421711769747) (lf 105565532897432) (lf 876643) (lf 3227987)) (node (lf 106113677893785) (lf 141300197630113) (lf 16980484331) (lf 13892911144))) (node (node (lf 95118293082253) (lf 1400875) (lf 15101206673) (lf 8523849851)) (node (lf 1237015) (lf 11879686289) (lf 53332555702301) (lf 3350935)) (node (lf 86322065875085) (lf 12684992669) (lf 1892455) (lf 3342703)) (node (lf 11476967587) (lf 13758931077) (lf 17114718439) (lf 105565330604086)))) (node (node (node (node (lf 1335431) (lf 15033983072) (lf 1335431) (lf 1335431)) (lf 95119098552483) (lf 876635) (lf 1007735)) (node (lf 1433759) (lf 103915460010125) (lf 134154915709076) (lf 8389492828)) (node (lf 7895918115861830975622) (lf 3355738132) (lf 140202699612319) (lf 3178785)) (node (lf 14966579355) (lf 12953575583) (lf 860263) (lf 94568200896536))) (node (node (node (lf 13221601413) (lf 138552827412566) (lf 13221601413) (lf 13221601413)) (lf 127005338443943) (lf 6241755205) (lf 2023635)) (node (lf 14027071633) (lf 11879702695) (lf 9076798002144061472918) (lf 572022031244836926)) (node (lf 88520954929289) (lf 135801968320663) (lf 123710025113761) (lf 3227975)) (node (lf 53328528744465) (lf 35738356162593) (lf 16040943787) (lf 10469629980))) (node (node (lf 9731907717) (lf 92919941079177) (lf 1695943) (lf 8523800663)) (node (lf 1946361877) (lf 11215908654132681342992) (lf 1794139) (lf 17249050817)) (node (lf 120407060603027) (lf 16845889691) (lf 15772475619) (lf 3277149)) (node (lf 123708011454621) (lf 9445602264933595480224) (lf 16980484269) (lf 138549740404776))) (node (node (lf 112710479093893) (lf 15772000427) (lf 6107619411) (lf 8523833435)) (node (lf 47830836387863) (lf 12953460881) (lf 12839492372788972978204) (lf 3178765)) (node (lf 846764701413228684) (lf 139101174472877) (lf 61029808365639) (lf 10201653272)) (node (lf 15235113123) (lf 15503909063) (lf 140203773452463) (lf 117659958689846)))) (node (node (node (node (lf 873787397950718084) (lf 14362001487) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 1794253) (lf 1007667)) (node (lf 1187857) (lf 8707655931444491223180) (lf 47834326425623) (lf 9445872513900345131196)) (node (lf 13745439023113) (lf 34638307680279) (lf 9371954918370892693662) (lf 3195179)) (node (lf 8191210140627843104918) (lf 140200686117047) (lf 1908967) (lf 10201194520))) (node (node (node (lf 7231862348606289805445) (lf 139653010145376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875364007) (lf 14027432133) (lf 2056371)) (node (lf 1543675923) (lf 16040452267) (lf 53332287348761) (lf 9445881521099734106302)) (node (lf 6789122479188201341064) (lf 9076626847213796245654) (lf 1153045214564909264) (lf 3244363)) (node (lf 87046200935750735069642768) (lf 4362469408) (lf 8389501035) (lf 126454307012636))) (node (node (lf 92919001391241) (lf 128105521160357) (lf 53331750395921) (lf 7986667575)) (node (lf 86321931657363) (lf 106114751783081) (lf 16846151899) (lf 3162371)) (node (lf 14698143899) (lf 1126004373065187498) (lf 7315677221) (lf 3318163)) (node (lf 123708011454609) (lf 1630403) (lf 1957999) (lf 13087637548))) (node (node (lf 918828891648401540) (lf 1053937981860438178) (lf 1794259) (lf 2072827)) (node (lf 10256632915856673923090) (lf 417827) (lf 53332690034719) (lf 3244303)) (node (lf 2214846487) (lf 35738356211759) (lf 4353927054535982596134) (lf 12214919222)) (node (lf 2751766563) (lf 15638143175) (lf 17248936145) (lf 139650191573046))))) (node (node (node (node (node (lf 286725) (lf 123158187999296) (lf 286725) (lf 286725)) (lf 3020234789) (lf 1044949476048404616) (lf 15638077617)) (node (lf 1216014783430770704) (lf 103915728511147) (lf 16443449541) (lf 2056411)) (node (lf 118207768879251) (lf 12282388643) (lf 105784551419033653416149022) (lf 3227925)) (node (lf 6375858207) (lf 69823216672815) (lf 9076870068535266394310) (lf 14362402902))) (node (node (node (lf 2483200005) (lf 15436734566) (lf 2483200005) (lf 2483200005)) (lf 56628540137507) (lf 1925315) (lf 2023669)) (node (lf 5436088337) (lf 4228259887) (lf 4353854988144777674774) (lf 2089087)) (node (lf 396334361072549908) (lf 531454995955236886) (lf 53332690018337) (lf 3211583)) (node (lf 53328528793625) (lf 17114325175) (lf 7449976939) (lf 138548666662936))) (node (node (lf 1122313) (lf 1384489) (lf 1062963875027648652) (lf 2072821)) (node (lf 12013707411) (lf 1450033) (lf 14564384921) (lf 17249067261)) (node (lf 7969822190145161560200) (lf 101717107875993) (lf 1153045214162190496) (lf 3211601)) (node (lf 123705863954585) (lf 141300197728433) (lf 7315497005) (lf 105564391079976))) (node (node (lf 9887797121270329483268) (lf 8560118005452542083208) (lf 15101206733) (lf 16577781943)) (node (lf 10268876933) (lf 11879686313) (lf 53332555816989) (lf 3260675)) (node (lf 414348759850500108) (lf 12953559213) (lf 57181181870116) (lf 3244399)) (node (lf 2617548835) (lf 1679557) (lf 16040943847) (lf 126455380754476)))) (node (node (node (node (lf 1335429) (lf 1597519) (lf 1335429) (lf 1335429)) (lf 3020201989) (lf 647245) (lf 1153052362329948336)) (node (lf 1695889) (lf 103915460059277) (lf 134154915823764) (lf 8389607532)) (node (lf 118209782145171) (lf 3422855189) (lf 140202833862871) (lf 3277079)) (node (lf 14966595743) (lf 11732696719070564040734) (lf 9076870068535266164902) (lf 17046757502))) (node (node (node (lf 11074084997) (lf 17047347326) (lf 11074084997) (lf 11074084997)) (lf 100616656707747) (lf 6241787981) (lf 2007219)) (node (lf 10805715081) (lf 7449468967) (lf 8191327264458147414166) (lf 572024230805094462)) (node (lf 84122774184073) (lf 135802102669463) (lf 436900846807679008) (lf 3178821)) (node (lf 35736342732817) (lf 140200551833759) (lf 16040960235) (lf 100066027552796))) (node (node (lf 1188972292932182020) (lf 468396903785332744) (lf 778319) (lf 974935)) (node (lf 1677893651) (lf 35737416605713) (lf 15101272217) (lf 17249067201)) (node (lf 10671595675) (lf 101717040758936) (lf 811043) (lf 3277139)) (node (lf 123705863938201) (lf 7121298999747529801888) (lf 15906726061) (lf 117659019165736))) (node (node (lf 112710479126669) (lf 1342130966160048171) (lf 1712273) (lf 8389615723)) (node (lf 30238247673875) (lf 106114751733905) (lf 68725987057693) (lf 3178761)) (node (lf 103914386186389) (lf 16980091053) (lf 61029942616135) (lf 3252619)) (node (lf 11476983971) (lf 1630279) (lf 16040911023) (lf 13087719478)))) (node (node (node (node (lf 1335443) (lf 15436636262) (lf 1335443) (lf 1335443)) (lf 95119098552453) (lf 1486246157188972620) (lf 974899)) (node (lf 1695903) (lf 130303739076749) (lf 1761367) (lf 141304224768237)) (node (lf 7896026205551422750854) (lf 294932) (lf 140202699579551) (lf 3211559)) (node (lf 12819095703) (lf 17114341567) (lf 7047274537) (lf 100065759117336))) (node (node (node (lf 11074183301) (lf 139652339056726) (lf 11074183301) (lf 11074183301)) (lf 127005875314855) (lf 7315497029) (lf 2023603)) (node (lf 14027202705) (lf 12819243183) (lf 9076798001593970114710) (lf 140204578824415)) (node (lf 101715631349911) (lf 7010591510958326464662) (lf 141302345490593) (lf 3342663)) (node (lf 53330676293657) (lf 4362584112) (lf 15772442795) (lf 13892812828))) (node (node (lf 92919001325701) (lf 128104447402149) (lf 1827023) (lf 8523800631)) (node (lf 1677893637) (lf 97318524526761) (lf 6376104027) (lf 141304224555201)) (node (lf 14698127515) (lf 12013887643) (lf 15504007331) (lf 3342685)) (node (lf 106113677861009) (lf 9445602264933327044768) (lf 15906480301) (lf 139649252048936))) (node (node (lf 112711552835717) (lf 11745452195) (lf 5839151123) (lf 17114833147)) (node (lf 47832447000599) (lf 7084346957107568115856) (lf 1826911) (lf 3244301)) (node (lf 846763051944411276) (lf 139101174472861) (lf 61029808365607) (lf 10470088732)) (node (lf 8338730055520019054755) (lf 8486466157489704943750) (lf 9372022478413690945710) (lf 123157516910646)))) (node (node (node (node (lf 1089541) (lf 14362992726) (lf 1089541) (lf 1089541)) (lf 30239321546787) (lf 1925325) (lf 811091)) (node (lf 2214731785) (lf 8707709976289488486540) (lf 52232641372183) (lf 1153060609606975676)) (node (lf 48929945346069) (lf 34638307581975) (lf 9371950412022486253726) (lf 3178801)) (node (lf 1318945) (lf 140200686117039) (lf 15638257833) (lf 13892780056))) (node (node (node (lf 1122439) (lf 138553901154406) (lf 1122439) (lf 1122439)) (lf 6715398561535624495238) (lf 15906513101) (lf 1859795)) (node (lf 5570207763) (lf 12819226791) (lf 5973401625) (lf 9445881521099733975230)) (node (lf 7969714099905612644488) (lf 9076653869361651826838) (lf 1013431976446263456) (lf 3260747)) (node (lf 88521357631641) (lf 106115691421873) (lf 7315742765) (lf 138548935098396))) (node (node (lf 10268844169) (lf 128104447385737) (lf 1513254010252525584) (lf 17114783975)) (node (lf 10268876947) (lf 11879702697) (lf 14967070875) (lf 3187075)) (node (lf 14698111123) (lf 1126004373065187482) (lf 7315726373) (lf 3342687)) (node (lf 8264866511433774596240) (lf 1728707) (lf 69826438324327) (lf 11543371820))) (node (node (lf 253969) (lf 1417261) (lf 1728659) (lf 17114816747)) (node (lf 10256777031044749778962) (lf 417811) (lf 69825498701911) (lf 3260687)) (node (lf 4228128799) (lf 35738356211743) (lf 4353900032388126785574) (lf 12886007872)) (node (lf 3020202019) (lf 14564335813) (lf 16040730801) (lf 13087801408))))) (node (node (node (node (node (lf 141839281831940) (lf 126456722931776) (lf 141839281831940) (lf 141839281831940)) (lf 2751766533) (lf 1044953874094915720) (lf 1153052362330144976)) (node (lf 1187975) (lf 97318390292621) (lf 16443449493) (lf 2072701)) (node (lf 100615985504407) (lf 12282388627) (lf 105785658228184424664121374) (lf 3326229)) (node (lf 10805829787) (lf 69823216672799) (lf 9076870068535266394278) (lf 15033491552))) (node (node (node (lf 4630683653) (lf 16912449615) (lf 4630683653) (lf 4630683653)) (lf 56628540203047) (lf 1925339) (lf 2056437)) (node (lf 5436219409) (lf 7449485359) (lf 122610110881991) (lf 69827243663423)) (node (lf 396330512580509704) (lf 531458844581478422) (lf 53332555800609) (lf 3244351)) (node (lf 53330676293663) (lf 17114325167) (lf 7315742819) (lf 139648178307096))) (node (node (lf 22541666164741) (lf 26940786663461) (lf 1695823) (lf 2023543)) (node (lf 10403111059) (lf 35737416622125) (lf 15101272279) (lf 141304359002337)) (node (lf 1270064574955225115) (lf 106115288604825) (lf 1859683) (lf 3244369)) (node (lf 123708011454623) (lf 141300197695665) (lf 68726792233005) (lf 13087604776))) (node (node (lf 86321394720901) (lf 8560118009301034123400) (lf 14027432081) (lf 16577650871)) (node (lf 10537312389) (lf 106114751766673) (lf 68725718605853) (lf 3285391)) (node (lf 88521223397525) (lf 12953559197) (lf 59380205125668) (lf 3285391)) (node (lf 3615787041520735256611) (lf 13758931077) (lf 17114718443) (lf 138550008840236)))) (node (node (node (node (lf 1597573) (lf 1695939) (lf 1597573) (lf 1597573)) (lf 368677) (lf 745551) (lf 1153052362061512880)) (node (lf 1302663) (lf 130304812884139) (lf 1098997070428668052) (lf 8389607516)) (node (lf 118209782210711) (lf 409636) (lf 140202833862815) (lf 3195163)) (node (lf 10671579287) (lf 12953575607) (lf 9076870067985174806694) (lf 85772107743256))) (node (node (node (lf 13221568645) (lf 123159664394326) (lf 13221568645) (lf 13221568645)) (lf 127004935774371) (lf 7315529805) (lf 2056439)) (node (lf 14026940553) (lf 7449600047) (lf 9076798002144061571222) (lf 572024230804963390)) (node (lf 101715094462613) (lf 100617327796375) (lf 436899747296051232) (lf 3227973)) (node (lf 53330676293661) (lf 9371810785588483047582) (lf 16846266603) (lf 105563585773596))) (node (node (lf 84122371432581) (lf 468400752277372936) (lf 909391) (lf 974903)) (node (lf 1946329107) (lf 35737416572945) (lf 1777817) (lf 141304358772929)) (node (lf 120407194837147) (lf 105565532782744) (lf 7181492323) (lf 3178845)) (node (lf 106113677893777) (lf 9445602264933595545776) (lf 139104127639725) (lf 123156577386536))) (node (node (lf 112711552868493) (lf 11745468587) (lf 15101206673) (lf 8389615707)) (node (lf 47830433718291) (lf 12953460905) (lf 68725718491165) (lf 3211529)) (node (lf 6936696433977169445004) (lf 16980091037) (lf 61029942616103) (lf 3187075)) (node (lf 12013854883) (lf 179226167328839) (lf 17114718383) (lf 12214460470)))) (node (node (node (node (lf 1597587) (lf 16913031292) (lf 1597587) (lf 1597587)) (lf 92370051022980) (lf 1695949) (lf 1007715)) (node (lf 1695919) (lf 6936768500368374268044) (lf 52232641470535) (lf 141304224653501)) (node (lf 1253401) (lf 1499191) (lf 8265145767599913156766) (lf 3227943)) (node (lf 14966579351) (lf 106115691372719) (lf 7047274537) (lf 105563317338136))) (node (node (node (lf 13221666949) (lf 126458870415456) (lf 13221666949) (lf 13221666949)) (lf 100617059360931) (lf 7315628109) (lf 2056419)) (node (lf 7674638256168252833928) (lf 11745452199) (lf 1777753) (lf 140203773386943)) (node (lf 101715094462601) (lf 9076653869361651925158) (lf 123709622460577) (lf 3162443)) (node (lf 53330676293649) (lf 4362584096) (lf 9224444023324234498218) (lf 117658213859356))) (node (node (lf 10268778629) (lf 97318121824393) (lf 1958095) (lf 7986798679)) (node (lf 1946329093) (lf 106114751783085) (lf 6241869907) (lf 17248821441)) (node (lf 10671579283) (lf 16845725851) (lf 15772442787) (lf 3211615)) (node (lf 123705863905425) (lf 9445602263833815416992) (lf 139104127393965) (lf 100067101294636))) (node (node (lf 112711552966797) (lf 15772016811) (lf 1522266157846519826) (lf 16980599019)) (node (lf 47832446984211) (lf 1466419) (lf 53332690034775) (lf 3162383)) (node (lf 846764701413179532) (lf 139100905906333) (lf 61029808136231) (lf 11275395112)) (node (lf 1351717) (lf 14564253893) (lf 17248936173) (lf 126456051843126)))) (node (node (node (node (lf 1409359877) (lf 15033172047) (lf 1409359877) (lf 1409359877)) (lf 30239724216359) (lf 1794255) (lf 811059)) (node (lf 3288473609) (lf 8707709974640019669132) (lf 4353854988144777773126) (lf 1153060609606910140)) (node (lf 48930482233367) (lf 279253416822489110) (lf 1843297) (lf 3244337)) (node (lf 35736342749213) (lf 140200686117023) (lf 15638257833) (lf 117657945423896))) (node (node (node (lf 1237127) (lf 139653412798566) (lf 1237127) (lf 1237127)) (lf 8486285992611741450374) (lf 15906480325) (lf 1859763)) (node (lf 3422740499) (lf 16040452263) (lf 6510288921) (lf 9445881521099197104318)) (node (lf 7969822190145161576596) (lf 9076653868811560468630) (lf 1153045214564909216) (lf 3293515)) (node (lf 106113677910173) (lf 141300197744817) (lf 68726792478765) (lf 139648446742556))) (node (node (lf 11342585993) (lf 6789194545579406164104) (lf 15101206733) (lf 17114783959)) (node (lf 10537312403) (lf 12953460911) (lf 14698569883) (lf 3195139)) (node (lf 981871590655615122) (lf 1126004373065121946) (lf 7315431461) (lf 3195245)) (node (lf 8265006124671624773776) (lf 1859779) (lf 69826438291503) (lf 13892943916))) (node (node (lf 647185) (lf 26941055082509) (lf 14698602707) (lf 17114816731)) (node (lf 10256777044239291965458) (lf 3691405347) (lf 53332690001951) (lf 3293455)) (node (lf 6375612447) (lf 69823350956087) (lf 4353927054535982366758) (lf 1597575)) (node (lf 303139) (lf 15638143173) (lf 17248919785) (lf 12885549120))))) (node (node (node (node (node (lf 1106053) (lf 138551351017536) (lf 1106053) (lf 1106053)) (lf 335909) (lf 1044953874766020744) (lf 1153052362330144944)) (node (lf 1302673) (lf 130304007577771) (lf 134154915823812) (lf 68727732019293)) (node (lf 118208171548823) (lf 1466531) (lf 123710025195735) (lf 3211543)) (node (lf 10805829783) (lf 11732417495893667069982) (lf 8781695141208057757862) (lf 15436144742))) (node (node (node (lf 4630814725) (lf 16913129596) (lf 4630814725) (lf 4630814725)) (lf 10846928735012546469922) (lf 1053962173398220994) (lf 2007267)) (node (lf 9731940489) (lf 4228243499) (lf 122609976533143) (lf 69826438225983)) (node (lf 396334361072549896) (lf 105015777091735) (lf 436900847076180048) (lf 3277119)) (node (lf 35736342732825) (lf 17114325151) (lf 7449960547) (lf 92369446043676))) (node (node (lf 22541666230281) (lf 216195324652584968) (lf 663631) (lf 1040503)) (node (lf 7748434236364146507923) (lf 35737416622121) (lf 14564384921) (lf 141304359002305)) (node (lf 1270064574955216914) (lf 105565532897448) (lf 843875) (lf 3342673)) (node (lf 88521223381137) (lf 141300197695649) (lf 13429788191944845393964) (lf 11274936360))) (node (node (lf 95117487743109) (lf 8560118009301034107016) (lf 1843409) (lf 2056315)) (node (lf 702645114753925252) (lf 12953460909) (lf 68725987057741) (lf 3326211)) (node (lf 88521223397517) (lf 16980123837) (lf 59380607778852) (lf 3309935)) (node (lf 11208532131) (lf 1613957) (lf 16040943791) (lf 139649520484396)))) (node (node (node (node (lf 1204359) (lf 14362894422) (lf 1204359) (lf 1204359)) (lf 303109) (lf 876623) (lf 1153051262549885104)) (node (lf 1433735) (lf 130303739125901) (lf 134154513055892) (lf 68727664902236)) (node (lf 6715326495144419672198) (lf 409620) (lf 140202699612375) (lf 3277083)) (node (lf 12819095707) (lf 12953575599) (lf 1908841) (lf 92369177608216))) (node (node (node (lf 11074117765) (lf 126458199326806) (lf 11074117765) (lf 11074117765)) (lf 100617059377319) (lf 5436448781) (lf 2023651)) (node (lf 11879587985) (lf 11879702699) (lf 9076770979996205891734) (lf 572024230268092478)) (node (lf 119307280507029) (lf 105015642742935) (lf 123710025179297) (lf 3211591)) (node (lf 35736342700049) (lf 1581121) (lf 15906726059) (lf 13087506460))) (node (node (lf 92918464454789) (lf 468400752277356552) (lf 1712335) (lf 8523800679)) (node (lf 15944596496389) (lf 11215841098488869093392) (lf 15101272217) (lf 17249050849)) (node (lf 10537361555) (lf 12819194011) (lf 6913024035) (lf 3244381)) (node (lf 123705863938193) (lf 9445602264933595545760) (lf 16980484301) (lf 126455112319016))) (node (node (lf 95118293049477) (lf 11611234467) (lf 1728595) (lf 8523833451)) (node (lf 30238650343447) (lf 11879653521) (lf 12839366271999406604316) (lf 3227913)) (node (lf 846764701413228692) (lf 106115557073053) (lf 57731273252903) (lf 3219847)) (node (lf 15235080355) (lf 179227241070663) (lf 140203773485287) (lf 13893025846)))) (node (node (node (node (lf 1597603) (lf 17047249022) (lf 1597603) (lf 1597603)) (lf 94569074278532) (lf 1679555) (lf 1007699)) (node (lf 927837191354318982) (lf 8707709976289488486564) (lf 52232641470487) (lf 1153060609606975724)) (node (lf 18143619768341) (lf 34638307680295) (lf 9371954918371161129118) (lf 3326247)) (node (lf 14966841503) (lf 106115691372703) (lf 860201) (lf 13087473688))) (node (node (node (lf 13221798021) (lf 138553498501216) (lf 13221798021) (lf 13221798021)) (lf 127005875298467) (lf 7315496973) (lf 2056403)) (node (lf 1204243) (lf 12819226795) (lf 6510288983) (lf 9445881521099734106334)) (node (lf 119307280507017) (lf 9076653869361651925142) (lf 141302345441441) (lf 3195211)) (node (lf 87045020344130017658339344) (lf 35738289045536) (lf 1941613) (lf 123155772080156))) (node (node (lf 11342520453) (lf 101716168335497) (lf 1712209) (lf 7986798647)) (node (lf 10182728842672787832836) (lf 11879702701) (lf 14967070931) (lf 1157564759124213952)) (node (lf 120407194820755) (lf 855787295240175770) (lf 1053968771877191842) (lf 3277151)) (node (lf 123708011454617) (lf 1614019) (lf 1135037413930401964) (lf 105564659515436))) (node (node (lf 918820095555379332) (lf 15771984035) (lf 1761491) (lf 16980599003)) (node (lf 47832447049751) (lf 450611) (lf 69825498701915) (lf 3211535)) (node (lf 1302559) (lf 1564735) (lf 4353927054535982596166) (lf 11543830572)) (node (lf 2751766563) (lf 15637995717) (lf 17248936169) (lf 138550679928886)))) (node (node (node (node (lf 2483101701) (lf 15034081376) (lf 2483101701) (lf 2483101701)) (lf 56628003282983) (lf 1925327) (lf 679987)) (node (lf 5435957257) (lf 8707709976289488437388) (lf 4353854988144777773078) (lf 1139548161054703804)) (node (lf 48930482233365) (lf 531458844581576742) (lf 53332690051161) (lf 3309873)) (node (lf 53328528793629) (lf 12819292335) (lf 1908905) (lf 123155503644696))) (node (node (node (lf 1368199) (lf 139654889193596) (lf 1368199) (lf 1368199)) (lf 8486322021408760414342) (lf 13758931085) (lf 1728691)) (node (lf 3025491222364862709779) (lf 16040583343) (lf 15101272279) (lf 9445881518900173848766)) (node (lf 7969822186296669536392) (lf 106115288719529) (lf 1153045214564843680) (lf 3342667)) (node (lf 123705863954589) (lf 141300197744801) (lf 8389501005) (lf 94569274638376))) (node (node (lf 11342651529) (lf 8560118009301034123428) (lf 1712333) (lf 17114783927)) (node (lf 86321931657349) (lf 106114751766697) (lf 1126021967331868826) (lf 3227907)) (node (lf 1286173) (lf 1126003272882405530) (lf 59380608024644) (lf 3309933)) (node (lf 8265006124671624741008) (lf 1613893) (lf 13503516619794991923246) (lf 117659287601196))) (node (node (lf 647199) (lf 216197523944275980) (lf 14430134419) (lf 2089211)) (node (lf 87421443301523) (lf 3691405331) (lf 69825498701855) (lf 3326223)) (node (lf 4228112407) (lf 69823350956079) (lf 127008828350631) (lf 1105999)) (node (lf 3020234789) (lf 1044953874766020804) (lf 15906709713) (lf 13893107776))))))
set_option maxRecDepth 524288 in
private def p2292856 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x286e02f814294330c0450bc369142528561808a138d0209c41ac4a118bca1ae2507c2070f1d27c61b28a0913e1283631983589407280c1904a0b8b6e182a504c67f07260d9416e86cb126a052c1ab835b0c660c1c4e186b88e231c4404141b7810606dc388c6f50eda1c42503c5d90c0d28162f786b88963272441544ab895618c42584a0381d204f2500c043027527fe1c4895d92ba020a37dc7650df50d761a583ca86af0d7431c835693fb0b9c0e6887692fb191c4be49fb89f626da438c2f710e127e6325864d0fe121de235887693ef174c30549f586c60f424f9c36313e30e4c1e849ef8b3217a430649ed83360f424f5c34507a927a617b886a93cf07d44cc49e586ee0d624f1c1030959239619b8335020a23924f0c22f066925ce323897293bf0e5c1ca809693bb0d943d5468f8d1e0c324edc3930d79276631b86b693af07fc4cc48af85d622ba1d5c3a90756025a35fc05901691af635f862d0d79275622a844f0c19274e180836506b5274648f830c939f247c43c49cd93321fca4e5c613061d2726334868c938f247c18749c589e612b24e1c5b104f12706108826f052926fe13781f2937b188c31382310bd616124ddc2ef00ba099249ec6230c4e24f24dcc47109ea12724dbc6690d5926ce03489b2936b1894315891d124626ce0e381748db31db436c80048e5b1dac39649b180be0992377c76b0ddd26be32d85e90b0526b62e7869691670cfc45949ab895e12c423e8516935313ac346473f8e7e104a4d3c5ab0c19269610c833c934716dc34f49a185ee0c8a4cfc4770982122a45ac339066e0aec45a44918d02257a244c4890c5212424cec62d06691a3e30c868e9337017c202454f8a9a153c42c499985ee0c324cbc0ef01d61b824cac20710b5264e07986590641264617282d5012d1bde37b8082931f151c2bb498d85920ee24c5c20d1135262642b848e930f0344188498588b6020c3a0876d0de9260e1198334930306b41dc497f82160ce24bec64d0ff11ce639c841292f7069c1da4979821212ba4bbc219049125d61bb833492e7192441e497182120d0c19b496f86e6072434e844102e904c6098825c92db167c307496b84560cd239dc7510dcb104c372873a92d308642bd496780ea0a7a4b2c3e30982121a438c65710e1258e2b086150d1525862c982210491257e180838d06b50e2e041838b12bb1bec3b2872692b7062c4acc0af012d1c0600280d70db21db4380495788f2123a4aac3930d71254e283895188fa12a24a7c105012d25360cd83b492970bdc1904949842e09824a3c2f710e925161be86ac92870b6c04b49418cd21a2249fc0c910bd24f611985889277038c246493980aa0f9c20249378bd208cc2c248d98ce6236249ac2f105ba025a39ac46b012d1b6e36d8735082524ce08483f1095d24c62a38560925f1dbc36e492d8b3a0fca495c6690d1524a61f888d50c761622493c5a30b4e157a358c19109b6145a357c6b10c221aba492c6130c321ab2491c62b0c4a01a448e46a18bda0b6c306469d8d3a189435049218bb61aa248fc6190d19247648a80971237052c1d0835a922b09b448a4919829e225a48bc737082524561cf835890cf0e9443349138a16197435d4911813a0ee2487c26f06bd2436070890b8c86242623b848a920f072c09d490582a6109a481c6790cfe20fa480c30102960e8446748bd871e22f247fc4fb0d5923f60c288e386b60d7c0c488e291f70b4c04b48f986da1a6a47bc3a3066d23d6117839f066523ce070813a91e318ec24548ef88ba150a476c3730d35133e23384cf0a8523ae1cd839d012d079e13281e704cd23a61c6833691cf08ac19c48e5845e025a471c2b7012d2386324864b0f9e0fc43e548df887a1a5a46ec23304c5236e339869691b317a435c48d78cfe0d8246ac3f10cc212ba469c66911a3170434548cf866e2336316835a919708ac1818338919308ac12e48c78732197c35c48c580320f5c1ec840491871934460c2f7063d22fe14a8297088201da45ec391012d22ce11788b3072a22ee319833a917308ac1818332916f0acc45ac189012d22ce1ca833291630b641178264915f0b6404b48ad84ce09940f38216915711e424548a98c861a6a453c1d70275229632e84ac91470fc42c4470d8ede1c32450c2e305da1f5a44fc4cd01b604fa38cc76f0e31227623384069137151c2c885629133119c2a1489788f6031a44ac6c51005224e176860c912306440ae488f8106104c37b876f0e6d22361be83b2911711dc257488989f614a2443c4770951221606d847b0915220e041804b0dea1db4375488182960d6a43fc069053d1bfe39986e981061ba437f487d89d614a243dc1f5061921e60ff830c90ef01a405a4875841a0c32439c1eb048121c6110831e90df11dc259486d85de0164132486b840e0c32434c1b30769219e1d3809690cb06b41da48638a8e218610185608dc3001404186dd0ede1bda36fc0050dc21b7a42fc2f7061d2176074832090b70bdc1884859800a104c36f876b0e71215e064830e90ab11b4177860c8dcf001437486e690a7020c16786f50eda1c6a428c36b0d31213e1b4834f053521360e781bf012d212e2cd823304c9108e21180189093196407984b90941211e24f861f0641211627184f50a51210e25b84bd0f3921063f884b70fe5) (q (ReplayFast.packedGroup 6 0x168c495473b83ee1b7207ec0fd024d1c7e041871f05a113be39d84ee95d3111c2258526823304641254ac78a962b1a573c7db111d2b9632f86ba95030c7c540832095c706bc3714ae1850209fc21b806095bf0114104824e95bb01bc01c4adb83420ed256cc1a902452b5e03a844295ab209c00b800d002a1eba569c0d1061d2a1e33b86750f3600345434ad18b9e2a32567c4670a7d203640687d6959b06cc1dc4acb870a0e0c37b4a2f840e28ba564ca4f0e712b1e0fc8560958b068c561c17f02452b061038312934b0ddc4d24a878f3619d433b8a86957f092400f824c847f08fc16044f989f214a255ec6c70da620e244ac89510112aee36186cf10712ae61ed83dd0c812ade223844b0a552ad641486c70ff91d56367881c8a071d54281492f925e03f2559c17b02fa1ab2558c44d08961aa2557c7c9001a005c00a8758955b116c2954aab808604a2546c7ff15192a160068a84955307fc1894aa786fe0e043714aa58a8e164c2b04aa388b61b6c3a04aa181d2049254fc7ef002e003400a8772953b0aec11e4a9b8fe223fe32888fe95331b8c39883ee952f0dc42e8869c952b13dc27f888e9527011c0d88128952301141254a8f8fba173c545c00d15152a3600b8015001a1dba406c69b0cee1a742ea85cd0ffe2a3400b880c951b1a6c34e86750cee17540064a8b802a005c3a54a8985920eca543c017002a1e5a542c017002a1d92540c21d15012a0e27986ba9503086c4cb4a7f8cb617bc2c14a7d8b2e1f32089c18d018a044a53dc36900d20a5253cc6250c6e122a53bc81d0dc129d623686c90a85095e10c832301d204ec12b813c94e70da443f475b8cd226dc1da83b30d1a05f4269850301421ba43ad4a718e521b82478c62711e118be180826f042208ac0f9862f06720cd4082839f012e0164170825c94df036c08080ff027223d402c809685ab0e341b1834114da0f2c16a8991020a29aa536c2df068a0f2a535c30106660cdc316866306b209bc11e4a6984de289c00b4a6785ce1b541e84a138612284c00a4a65903e12f43cd4a5794ae207a531c62506b529863cb84bb0ed9297e3f984bd0f25297600c84bd0f2d296e421882d09761e7a26fc68309bd296641c84b71065295e25b881a91af0c041d188d694ab0c24183842094a7016c23580b494a3054c34189d2949f0be417d86de949b293414d843f091d293621e848e922f1a0c48b835a94970c041d18a498cfe0d62523c04f016928f61b182d505ca27ea466c633119928ee27b84fb0e7e1b9437c86e70a96188207fc30908f603fc0aa80c693f722f404b814b06ad27c6183835e925b18ac31f848e923b081c3d345878b0e18bc2c5491782b6108247ec377072627ec41548738c5618fc183881787ae123a40ac26d04de1d2404b4077806201da409c6df0b7e1ce2408c29b052a172c00b800d0429203e3ff8271001a1ffc1378271101b00543b7480b8d9627c23fdc36912391f1604688fc80331e1400c47af8f121f123cbc7710f2d1dce3bc87ae8edf1dec3b7476d8f061db23b5c7870ed51d963b987648ebb1e2c3ae47598eea1d623a5c7770e951fae33b8a3a8fb3114449644278f02109a394c77f0e510f6602083d88efb00fc43943f388a20fca3a4c7810e910fbe22483ee87db11241f644278efa109a00bc017084d00360068426802b00542134019902200623e2c81500311e5e3cb80188f5f1fac00c476f8ff600623b6c80f00311dae40980188ecb1ebc00c475d902e00623acc7c500311d2e3ec80188e93203400c472990160062210c42100310f661ec801887b70f6c00c4417882e00621ebc3d700310f761ee80188e431ca439047178e521c5a382c7290e09104e3ac841281071d6404140058eca001223ac76b08e91c563b587148e131dac38447038ed61c0a398c76b0e611cf63b789168dbb1dbc36e46fd8ede1d7237ac76d0de911d63a484748df31d2c23a44138e7a104a041c6fd01051bd637a80828dc71be404140058dc600124dac369136927c651e89f091cb0d0c472491d86022472504c2e714111cde226873692470da449148fd812623f2431c59310c524a63308928919f0c044674a3d85ce28f24e9c38d13a526ee2cf89ba947711e426f4939899a24e2498c591126124b61ec892c922b0c0448a48f5860223d2458c33f1161178622685e088b7111c22d45df889a177a281c44b0a0514162258504937b166c4de49c3874628ea4adc45312b5255e3218956822300f40884113807a044a087c03d021d21ce15a8872847b00fc11e423b807e08ea120c03f0481145e22985168aaf0f742ab451b88a6146a28ac4530a291466229851887e70f641f945f388aa17ca11fc03f047d0ae615c89c28d63114c358490586de1e043be838d142a2412522c5470af1290e308868c9483142c29e4a3f8cc20fc42c1499b87e2266a37dc6fb010524be002892f0e0d28f636589f29477197c33f86c094730bec17c82050dbd25764ae8386946f08c416046dd8dba001251ac92b0ff122de05788b682670cd4099833c946718d42c24a318c3a1582517c561145b18741884a2b88ce131429c42d785d20b5c04b4a2984de0d62513c68106b1289607f8481018d21de02d8876944713cc35647378826177c39b876f0ec12886332810d066d287e08484aa943b0c0401e803f0665) (ReplayFast.packedGroup 6 0x22d2499c4c712652e862e98ba090e70c2443949178d06245a5fac64317e930163658c049827197c6094b9b8cba2e6a4bcc66512f12c2e1838b0a90ff0dbc43f4a8f8ba22a3a3e2c0870f892e962658c089177199445d4abd8b322e9244acabd11292a5e3688a9694ff154453f4a8b8fba2a2a07fc0db01fd2fbe3408bee80ef10fc03b47d980821f621f9c04107e531161b4817502de01bc0a7875c986f20ac0068c36988707ac11e4b87808e01145c34c418c4215e42d485e0987f09b41ac4c3d84e20d7a61dc01d0e0130e607984b915b11cee187830d01aa1cea61bc82b002e00543ae4c098c62188c5894b3380ce00dc1448442922f056c18480130012109448b8c0906bd128659984a0986b19e434f4c33871a30c61808334985f19945fc46ff89f613dc37f4c2d984a2ca44ef4a2193be288404b4c2b860208bc1cf83349853121c245803501820f72613c3730d3930961e683cf05b22e7a611c553045a1612610c369029e05ca60fcbe916ed307627d88ff0c2e12720c9c33903260cd260dc6690d51306633f83a30d71305e1ea83cd07362e7a60ac03d007e0ce2609c22f07520cd2608c25f00560992606c21304cd25ae181896a97f303145fc418d86020e341b28337066a08bc1158c0d05be0bac04b89fb031a124413c4c0f8c9e0dfc2ee86aa981b0d945cf83ca98170fc42024c09856e09e2603c38d079930161cd8c038bda1ae2329c65315961bdc600c4ff0d592ffe22a84530d6d2ff602f826697f701741334bf9831a04421fcc58507f216325fbc0e1099a12225fac4bf09152fce09e802902812fc618183d8950b0024009821492ff19a44d448bb860a25fa3d9c7b315090cce45d8332928b191c4a24959830a25622c5c6610b3a0fc42c54bef8cf21a0c56a42bb856e0aec0f949d988a2114c22a865d13b212ca5f6c4c911312fae10382fb01960c425f4c66b0b721a2a5f3c5c1041a2d7a271c4e309ee14a237cc7390df219bc3104be58c6e123a19dc34505d60b644ef8097020a0cea5f1c101113d2f8608486650986222a5efc9c717bb07f410780cd10252f6e27580d1138d2de62728b7897b30c4c18680cd01aa186417c891f0dbe1a2c27284ed16b92f5e10685c1061a1864345494f8cc6253a46cc6731732196c46c893507361cd25a9c3df16a61222516c48709160f7c0648a2d0ac52f5636c872b07c1274627589d097a72ed42b048dd868623725e8c59f179f08641304bcd830614aa5e5c343020a05025e4c34310952f1e0a18187027d2f161a1823304ca050c09f818712852f0e151852d0a5202940c186e29783033436f4bbf8c861a5a5dec50b0cba12a25ddca4f17652ee615282a10af12ede361865b11b12ed630e886a975307f41078a4f17512ece066830e97630c345d7c61d0ac52eae1038baa975b07f436f4bab841a0b3a5d4c30f019a1b725d3c5cf0d3d2e7e0e68b9e974b178c2a88a3e9747178c2a8858497430b8c4b34b9f837a025a5cec4c1110d1cd64f78b990e6927ae0e489ea961b0fc45864b9b8a161b2435b4b83971e2e6c34686910cd617145c14b9b89c2139c5b84b998bd2196c35b81970d712e5e04f809b0a552e5617b8ad297270b8c3034b9183f62d825c6c37906f61ba437a871b171a1384273873f059e2e3e33585bd0d152e3637a871b0d1a1a44335866d111e17141674b8b85ee264a5c4c1b1024d087610e821b0dc1043e0ca810e968f2d1c1874b8785fa1bda126c24d024d2e161be86531181091617b824507652e0e5bc8b70970303842444113822605ba5bfc1c901c204f25bec63109192dee2708b798cda1a325bbc68d0d1610d45bac4e10e71091618f824506192dce1bb819b07952dc61d983b916460de45b7c1b5111d2db61668b6b836a0ee25b4c4fd09ea223a5b3c0d106252d96189830d16c7034c5274b618dee1b8c36e8a4f01960c3a5afca3106192d762dc873896b702c42004b59840e159a5abc1f506252d560fa8b5381920c4a5a8c37f0702223a5a7c3df091d28e61898a39061d2d36014803304c52d2e0d4887c969302e407c4b478192122a5a2c0250e012d0e27d84fd07152d061ef855e967f0c0c331823706792cf625784a9032a03040874b3b83fe093a59cc4ab095e26ac31f81971441018637a86f100c12cd63378b34966f11dc2434b358ce2223a599c61b0aed2cc6071848d005a04fa597c6710d5124ee1f3893a965b03cc25c89931657187c24f4aa5840e2a92594c1cd05d60f52593c63f09152c961b0835906ca0572591c37b164306941da4b1f88be110a58bc2b5162d2c76107831096372c643d78a29860e28a258cc309029e0d6a58ac65316292c5e0f5827892870bbc4a14b1585ee0df419048e9860223a237fc3ed0e621ce210fc5790aee087c37f83ec9627038424540cf808a033c0944b118c321aaa4a7c34113be0cd419b8239129d2c3e238847310b12c36332810911152c2e13b81f281e30c0c18283d681db03c407686e085fb0bf417f86dc961303cc19249f785d211944fb4b078a16221a582c4fb0a4d2c0e173836f07a12c0632884fb0d512bfe2e0886095fb042c23f88d48b4f169c3104afb80f205d257cc3770d7921fe172887e95ef01a40ba4af582f206042944af3854a1cda126c31b04992bc6163837f07652bbe2cc8aed8cc6154c11b858495d7))) (q (q (ReplayFast.packedGroup 6 0x276c34586670cd232344154c8f87321af24edc45513b6086422987ef19222302642c81b0cca221a4eac7c913aa276e324864d191d275610c83ad083a174462885b7190a111422984550d92207c345869117d2186433684e7061a0c3c39f81fd041e270c37387ef0d2b02e419143ad8f92107c20a83ad0bad1a4e1658b8c875b276c4ea8c950fba0a1c2db86c30d261a54415864704320eb4119820d19150eb641587ff012a024c3f783ad06fa0c7c17a8358992f0b2c4474c958d9620ac3688c7d104d323e41182330fdd27563ee844f08aa27543ff82ed0c1a166c64749d593b61f742db841f082a175c4ea882b17fe196c64749d5841a24c4411859b046627543f782c31119276e4ed87dc99270ddc2aa4c9192560ddc35e882a991f1d244114bff8ce61b0c5ff4c8d8cbe2ffa644c6a307590a1e20e841f050e17445478b170b6e276c3e48203191230746454c898f9216dc6444c8b9262208a644c58f176a21824edc749104621be2cd8c1c8e9316dc192c20d12610a0616481ff05010a1e1438547104e16dc222859112c6157c348868b17d2083c218866d0e721cb41f0428f88a611544ed428d88a611544e18c84850f209c143828988aa114c4e18c7d10550a1e3f78827104616dc20f84150bae09bc1448287051e0a3464487c90b361154227860d064a20ac3348c1d0432114420e841f08a6105434488c306fa1ffc36a881f09d61ecc3a4819b078e321c133879b14ca010c09380e901e6206c330886e8e9305c40ba814f01ca1d22192cc1d0432193422984550cfe196c3608377064a1a2a644c41f082a175c1378823104e16dc04a8243047630742fe892b105619fc32d8bfe990f107420f841503ae072440f84eb0f653216495882a984b0db46404b2986ca2ca445e8c24967f064c615809682672564158813294d30b5c2e9829a91f70b0c47d43258c320c7a18ec3250c260c724e0c663046e2cfc0968334921f03a44a542938022002c487836900ea0a4c53449bf845a26fa47dc37707650aee137801106d20aec1ab814b05ae0da4008800b121e0aec534807504de0d5c0a588110022270417088fa93e30a6c14a85b703ea158215dc29313e20aec1a88a7a93e30da4008800b121e09bc14988b713e1320e4cc87c0990319e44544c7f932a1fd253dc30704de0da41ac835f031e0a4c008800b121e0b5c4f8ca7b1021155633488fe85770da40b8429384de0044005890f06d20c1c03a8069002e22f4433855513e21a040c787fb075a0aec15f82930b6929ee13780110016243c1b483070422270453d8075002e15544f882bb031e025a63dc5d50b9a005a408c29b0ba6204254dca9b0fe531d61dc83b506260c341668aa718cf0354527490f86d2054c3418a55121d29261c98a4897cb0e3c1ab484f8cf21a6a0b4c7ef02d207343bc88bd109d28d631c8c04909f05a43f78779037a24d45cf884f0faa2f943bc87ef02d22e7c51a81bd126a213c1ab82730572073463387d5078e31d433c86830fee2a7c60b858f17cd31d63bc87ef11c62c6417a8773061e03240b980311259319633f8c04982f183421d8606946b28d40b48c17078e1a743fb81bd0ef21fbc5cf8935109e2f5c3ea4c1782d21de43f78b9f037a24d442787d517cb0f343688bd70fed28d60b481530ef21fbc5cf81bd126a213c3ea8a35153e173c21d87f717ca305c46987f897cb0f1c5f3858f0b2218342f587f4946b16dc3408a270b9218cc3fb8c051469213e136835702a6059c63a829a82d32f94173884f07961de463d807500de05a40b7887318c905a603780dd02d21dcc137835698f705d407080e501ba0d2c4e08772909f2f9417387790fde22f40348171109e054c63ac5d30b962a7a5f2cbe518f61fe25f2cbe518f205d4035816f18fe1fdc3688c6918e931fe46987d498cb054c54f868118c931f62db892a98f71de43f7880a97cb2f9463ccc730fa931de0a9817098e70324638c20d06252f96638817500e210fc0b787790fde22f40a5814f012e1dcc183827306b218945f24c7182ea01e4638816f18e631d60a98a9e98e71fbc3bc809702ea00c445e868104ea24b41ac4c71829605ba634c5c90d39305e3658c1718d206f449a4c6f80de0a7a636c6ad055a1aa2635c38f04ea0d62634c3d5079e0bc44754a118cf62842633c8bd04ea0d5a632cb1906b209dc3b949f18d0227c2631c26d05293186341815306b5289e2d78a2680cb0734032817493c711fc4f14aff8b262bfa62fc20718bb18641864c5b8b7e3166273869098af19a45f4892b0d1a16fc270888e96c70c4c1868b63183d315610281f70dbd1c461a0833683731c440dc49bf860e154c10889be98a70da41ad4c518ba6172c56a4c4f82a605ca626c2710b96178c2da44df82a6137a625c679177d31261a2805902712e260238b8894df003c5374c298c4e30a2317c0110c5d24ce3328932922f003c48b4bf588ee2fd2585c5551615311e01f80410b0d307622884550b0d28ee2258a3a97872adc5e14bc58b362f125b4c65118392d0e2258b42965b112c5b448478cb2211a584c65916592b1632c8b08952b12f45624a6f868629ba32ac44b1529128632a84a08dff112c37f4c298c7630a20c6c33f031930b619f8c2c91b31b0c46c4b1b86d22c6a317c3430c5d27ee1b289fa94d30c1c53448b5982a) (ReplayFast.packedGroup 6 0x3244e384eb03d303843d9409383f207b422784550c12181436886cf103e1ffc1618093159a1e6a049c455089e07b430286c310561b443ff86cf0c12093433c881f0586107404a808b083e10541dc819b035a1ecc1d9837706fa1fbc180835901260bcc13c8b17068607a402f8262812719e4180835916321e04049808b102a0a1406f8174849b207c3ff82c3083a107c20a836d13021eca0fcc24d104e07e40f686cf189507e6126882703f20dac12682d1104d0bf61be886485a319e40f6828f8c861a7a11dc0a5111d07e60fc824d104e08ec14787dc8093012437786e2851f207c2c7844508a611544a387ef041a0c3418986190c3a28c42b185c30b76270c012882b149e1ce427b86ad154e0a261658b6a849b09345eb87dc849b07e4222828f0936147414482d105fa20ac3f7892b086a09341e0820f0626035425843c1883a107c2278453082a2de43d983c1099214ea1e0c19b03961e6c1e080d30252007c189424d8b4a0c4c103824c8b4b0b44415892b086a19a428e858f0b4a1354300830b0ab21882300c30d0c3a0be417d86d90e560f842b145a5886a11142d2830d149e2d722d2c435088a16e427780cd03fa2162258c5b909dd126e0fc828f03da1e04222841d0126022c20f8415103e138427384eb0f66126c30c86670cd6276c186830f0e721fbc0fa802306d21c0c5b882c3052e0a7c0378815016e2c6406b837710d1126e126881f088a16644118c1f040e0c34189889b063b0094527428f9486163c18e881f08a611544e386910d1a272448f86670cda19ac4ed882b061a1fbc591849b06ee0de4360865b0cba208c40d8a57051e0884126449b80461114460894b03c602e4409431d85a212c217ec44505a220ac334837d111a1ab4355892b13920ed42d182a5086a134c55980a1111d0a2632382890d9220aa168c1ed089e114c22a86c90c1623ec35e428f888a1a3448f86150c2e0c8c2bd8c4109361da4294828d836a1ba2143c221063907e60fc824d8b3e1f22100c21318dd07e63ff81ed089e115414387ef03f2207c36a860b05ce275c3ee41f9850e1fbc3ff81ed089e11540fc88270da2182c300828c83f3147414387ef0c9a1ffc2c7828f105619a43a189770f36299417e80f3050e1fbc32688c112ee1e6c14387ef0b1e1ffc326828f105619a428e8a6505fa03bc222838303f2092c12480470dea166438d882305a2170449841f98b1e1ffc147882b0cd20bf418c838301d603bc222820103f206c4023824d014a14b427084e703ee315400288590df2169449541f9888a07e44cb4201888a008c55f820115261c7a17ec44506460c745c48383070a194c5c382fd0496008c0924977850e1fbc4bb881b0c9a114422982f7064603a426184aa92ef1ffc147882b0cd2163c32682f70646166441185470c4223f624c857a8e870a1c3f78601844223f2146c2e70fba0b0c2c781ff04910a1e3ff858f062a0a343cd83c1050e207c4bb881b0c96275441584fb0c021b4441389db0aaa306c63689d9019613ec2c7874300f6011c0d883870a561c940528c55049d1d0e27d844513ca068c294852b09c2139c22d85990e86208c2ed873c93cb11144ae49d9888a2a4c54a895c8d3307fc43780d3062518063cd81ed089e115430582c305ce18043ee804503fe21bc1248827043219e41b3838d0602257c34c8bf90c460cf24eac45308aa1b2c64749778cca11442298b9c90df11144e78879171e13842738ac88c030b0c1738b3b0fb90f062288453096a12ec6424287889e07b422a86d50c160a1c413844f08a60f0434e42878daa0b9c3ee828711a620aa1e0c3c10a7d0a362278453051a1b540eb853e851b163c146886f104e18044bb881a90df113c0f684550c160b9c3ee82c3068207fc12482190cf20d9c61986230d311806143882b103e0d0420e841f082a15544e48377190e13ac4ea83ce851b0a3440f8341083a107c20a86010d961b44415882712ee206c43789c909d627561b287b290df19a447f837710de321c1e549778682199408488e890df13ec47f8b730a510a362288453096a21ba144c45108a6115432286470c921934325882b10461fbc40d86bd191a276431a832f0b1908ee322864717fe20aa0f6c1ed051216dc20e841f04760a3454748fd8b32208a146c5990406322a11dc5b7051207b4413858f04750a1e2298455191d08ee103896283db0a2414385b708a211542cb828d12ee1b2c36a86d11056207c4138aa51046081c0f686630b0615142b041ed983a191c1218451083a025404984550476004c0f781ed0b0618b43308b2511fa206a4bbc5b7089e115430682c305ce1f741018c8b0fba080c2cb8976851b0a2412185b708a2107404a89d50ba231444f2882b154a208c4d78c1d0aa60a3411d49e5883a0a244ea85d118fa31424eac7ff0b2e16dc3ee8203059224c4411897792ee3072437ca1f14ad0eb6103824a85130eb420e85d118a21f2414385b713aa21bc41182890fde27942c88547088a107420f841512621a2c0fe820f0cda19ac42f855f0d220da421887b317821ce24f2c7c905121fbc43788230b2219242a385b7088a24c434586670cda19ac2af869108621ce401383df03fa217c36f80c90172252c49689e4851f1b2c14749db88a6115433489c3105527561d6841d0ba231443e485b713aa)) (q (ReplayFast.packedGroup 6 0x23aa016c8a308da184c0a4802d0c9219343fa8399067e23b459c86cb05da0f341b784a491db192430986730c8623b20c6c33f031a00fc61948ed91da2522308c6490c9620ba016ca090292228c23681150c8a00b42cd85e9181500b623686130c8a08cc1cc833f06660cd401e810d115e0c3c18680c903ea0974496802d01e10ea631e82330b1230444634149914611b432286490c9619340a488051002290c3f4414987521a143248611106a2ce43258649105e11dc410864d0fea11b432284c11426272c06480d301960522308c3a90c9a18445ff87f30fda29ea605c47709820fc451f8b3d11e12ffe451846d14121914521c2330b1711dc260860115fa0fc42ce858b142612a42c48a7f0a1e1acc31e855315720f940064a09914611b432289f90466272c2cd85e90192161c2c286270c761cd624583f5091d0ea6326864b0c92228c23686450752201440087e9100e08cc339859b0bd22e8c6238aed0e690ea632488a30c260ea441d86430d86236c2e884a492932b4c3dc44a590ea1f8a1d4c8a30c9a0ea43f98a430fed0ea623688a3075211dc2cd85e9188e19141198aed174616142c386270c6a1cd441b81b3139603241da848b06ee129436047358d86282435b82ef0a1e18343038c17015a174400689488753166c2f48c470c9627e441886730d862edc5cc83a9116a1cd25f8c6c30d352f162c4855318512f061d1830106792e7e1ef89568293130423b81b3048618443228acd076a1a2c3468c1f17d20ddc15184350b82138436f873f091612240f087210c560f9c1eb82cf0216031c04c833d02922e0e117809696ff05bc0b981870152077a55fc36d06b5228e323883916fe2afa222c44511452dfe32388290c2229ee3098a7a92cb11dc4b24abf8c8e20fc33c86470c8a25cc3258833157e25f25b9c9d50679231e1828bf088db191c4ef87d308da19343e086490f9e19fc4634b6b8ce60f16363864307892d760068015002e1db259fc015001a005c00c4b3b923a0c3259cc83b106a2f6c3dc4b2988b6149a58bc42715f7005400b83d6918f1b2c2f488c695a3005400b8ac9801a1daa476c6c711d92afe3218477088a13043208afd060628c601a875c94430f9c1eb446d9462288432589df0f96142c32687c10c921f3c3228477097e284c36485e90d7a0eac236853891ef0c0447b49a3973618944d14a958182039a549c5e90b321812518c6110c2628c44ef87c70fa21f3453dc30f01a6032c5b18bad183d29be074812694d30f9c2444a3d8cfe28f2532c0e5091d295e2e48ad0948706cc4ea8bb6947b0c043204a318c8a277c3e187cd0c96238425e81b30f9611dc26084af01d2048c064890a9443191c50fc9df0fa5284e01e8041095d28261d586bb0d72144c4fdc5ed012d27962d5842693bf184c43549db82fe049a4ecc0c90d3127561bb83b4939f0a8c5b049b584320ddc19949ab8bd21612489c3771225268e3098b4693230f5c243497788f22aba4b8c20d040e1efa087c10f0951022e0458b2892b3022c59f4133811604ca4a7c08b14d122be04588ae9287022c63d48118116204249ec08b14f50aee04582ba8527022c14949358116256219dc08b06750636045818c9247022c51048eb811630b239ac08b0e6923960458b3891c7022c5e248d981162e7a45ec08b11b122de045894e916b022c4a1400d8116003200ac08b002921be0458a1290cf022c537484d81162642317c08b0c5d20ae0458a3c904f022c4fd40178116005a16ac08b05a9208e04589de903f022c45b43ab81160eaa40dc08b10cd205604588ea9017022c50447ff8116202a3fdc08b11c90b5e04582d68fdf022c45a47dd811626aa3e4c08b13691e6e04589348f03022c49147438116238a395c08b0ff51c7e04588bc812f022c04b4703811621321f2c05707ca302a37cc075052a00cc0ba46ef81ca0fa424446e18aca1a661ef84888ca7084c130802d00521222300c59d07e224f201ac487006a122a2d2c9a30abd152e2a88681189912c607488e88937073c0ba44558b32119c1ff442b8a5210ac29544538ba21a7a228c0e9089f0c0419c44458aa618ec26088d5083f00f4614441d86d61a7a20ac665060225c21e4c73107d90f161b3869a8787032c06986e687830bdc168c477168d09360f186e083f303740b741ed86ee28a20f4c335185e0cca0f2cc670625044e2a581e4812703a4251408b81161e6c049882708aa113c0f681f90c12044c40f824d0fba07a43ff82ed0d321f22126c81f0f360b0c1738acd0ffd07a61618acc822707b4227845503f2182430286d50ffe0b0c26481128117115422781ed03f21814304808b0daa132c3ff82c30227113c22983b9033614ea045c093104e115422781ed03f21814304881f01161fbc12682d10ffe0bb41e183c9078a1f2408986230c621f7420e841f082a13344e784eb03d2122a089c7dd103e133420e841f082a0f044e784eb0f6603840898b7e87831144229888685a31f7440f82c3088a2e0a126c1f903da113c22a86090c0a024c04587ef05c627a43e4408b88a6115404583c305a102560808338811709341e0882713b6207c20e841f08a6105422a868d09d61ecc04582e705a1022e3e48095011610543ee82f310de0f2400d8afa8783114c22a82ed05a3270c36b424d903e209c20e841f082a) (ReplayFast.packedGroup 6 0x18c4245497d86d22822048c36905760c0433287dd067a02440f547dd8cca0e844be80410fb909de2ca829304ee2712149c2c903fe2634149824e938b03e457885950fca1f6c3ef866913921a2c27d843509c2323a13bc66504ee091e16481ff131a091c149c19b140109de07c8af10b2a1f943ed866913921a2c23b843509c22714647405b899a0db466184b704ee302c4708b8102760f9c1f1817500b61db4149807884ef0db41808679123619943ee8277008225f2661c4cd060224340384cc1859a1b8a65fc67906d607ae18081ea997b06b44ea4091847a18dc34180910a2e12b213bc36d04ed148e3568523076925f61d0839f012e268c4be4c0b8336071c4c687df0cf20aec60549798c7e231c4bc4cbb8a8e16442bd4cb997de1d0a65bc19b13a932d63b085e08b17084412e82d305c2025a196c10500be0d0c45a826504ce0cbc196858b08d61fea659c22f04b926d606f89b499630d0c47a8785045622e41d089bb012d32be0f18a76995b0e8445c4cab8dba1c4c11349b581b20062480c49d0c2e186c35689b50af521de02f877b068626dc40388f506da167c6548901116a025c43b88ac9953014c06f8ca1027206ec04b49df8cd2272460d89df125524861bf80a5166a24844474ca7924a0c3a07fc00f10ce03fc0cd8097156e0264295842b076a0e041bf8984994b10ac55b87b5166a1ba427186a90bb61cfa651c0bd093d205e1ed8816994301640e3813895e706ec5794c9f9856025a5c1ca1d17060cca64ec52107692a76180844f153a0cda428c67910a1310e1808359066a0ad615a8c4284ef19e41808276993731b429485271566028c0db4c9987660ed416681b8992b1ac40b74c9392fe1f42648cb770e1202f2647cc1b0bb6223c10382cd172e093a5b7cb8f16de26320b6c1bb02d932363f38c4585763112620cb2117662bc46204c7b85922a240ff898d15e20e04127809b037109de13b8c7a83d707ac63d4c85903230ee3da81ad164226041da8c2f976630ba547c313049e0be417d8c3a85031ed454787de80e3190c070867906da238434f85b70ba22e9c2e4807106ee2afc1ac815304d20a04545407186da321427d88ff16d219bc33883b7033605bc0388153002d0ede22483b680e30db40b78153151201c2645c6230c5a114a13bc36d0cf22afc0f5835902a6188c13b8ba7002d321e16583b8876f0edc215852b059a2a8a4d1c03b1345321654487de80e31d2c0388a8a83d70cf40f5835898f70cf41ac82b5047931be1d983b5059206b43d44975900213ec119866308a325d430b8451093d30c60d683b506ee30c2633c0b90e0125d627d82330cc623fc35483770bb20cd431e87d891bb0d0c119866300be167446e826503ea0b0c18683b305ea25d239dcb2117661c1c63686e28e0f2c8430c8617061e1cec24f87071691313630f8473061e0c3410281f70e011d4e3a9876909e210442ef41458c8619e40b7869f02a6295a05fc145017d310661683b9076a30be1668aa6985b06740d586e2976731540f24b2185f62eca07cc381164102f65a480f9017a0c3a54cc4491531302e395800f000e1db20f2c1e506192a3e1648980941303844708301057626cc50487c90e5618dc3408683091e0f5c1f4800c941300f4003803f0f121db4649833c93bf138427384378b4624a2030c67902be2bc416481ff10f20ee41d983130c3206940da837715620d64134828104fe10dc010806092a31724547407180e205d2494cc6d0e6e1aa248cc47909bd23861808101123118462a98a088b1700ac01b8402805b162c30886490c9a1fd401687a1021225cc32288e1068623da473c3430212130c5f0805f113e04fc07188c711ce1daa470c58b0c92277c3e745f1829e031a2c5c64d0b16191449489f9005a1e4c4ef89510f81162e47082330be224a4322858a91c317c449483a313be00b4470878e8be324a41d1802d0c961e744ef87cb068624a43228c1d143a04142f88a7f80b229ea4cdcc0b0d75254626383f100be16744cd8a7f080e10e454f850f12a130a608484c317c22cc41ec48e1821230744ef88e117c12ce63f2836f0f75287e0068017167125f60e3813a9253191c3258833005a1e944be8645143e04243c583430466166c49488bb06720c0c3ae4c1d868608cc1994c1188d627ba236c67d08d9281633d8a049817144c04b4bff8cfa143c3604bc58cfe2c625cdc1d30382025a5c9c05b02852d362cd8b92967300543cb4af3838e025a53dc8b5109517c611983431396025c31e85f10fb1290e1748877838e21da059c6050166181a519c67f06d2184a504c2370b11272e60a83ab0ff501360268142934b016c4a449a380b6025a4a4c1c7028524a6029834304660ccc19c83a9169a207c09c48ed80a62fcc09f881f00660972451c2c30c11091e1d989a5048d221e2d18af290ab03643b7461393661caa236c50f0d7500b6236802d12e618442c0c50b097e1b24233853888db184c4be802d08da19144fc85810bd221522c0c9f90a16191425f888708ee16044d148558b36228a3ecc58d0fb21612309c61308da08cc42a802c91d7166c2f4858690ab17a42ce8645188e161431a86c910a9228e5198b9a90ab119c5cc88550d42025a309c6470c9620cc2368233005a191425f878b0b3a0fc45e28928894b21ec12e414986e6)))) (q (q (ReplayFast.packedGroup 6 0x24425b8235956e3102048c1ad076a0ddc04881ed103231020f6c6630602042419e888b08ee15fc5b9409190423102038c30100b6133418a8115012213ec25b80710f721ec43318235048e07b43dd42478f5207be321813586d619e422940718122016c2668071022a0c540f78663060204d41b486630926282209ac4b709f60c5408a80f9026a08d6123887901d22caa09ac4b709f61f943ed8669125604d460d41ef896e13ec410883b03db19a44958c1b01f204d662685a31922127a038c4b70602124c038409180b6133404887b9161a1ed2048c05b099a04d4048882f103220c4331892b139203e457884e1086a2dbc5034091899a1994084809107e2222a0cfcbb50ac505b60a5816c81230424410883b012224ac4e480f915e21f8c270843516dd04d62cb88c680b7016c40181350f9a165440e811518821edc63d89b505761f8209ac7cd0b2a207408a8c410f6e31ec3f08133026a20da099c36906021e1449585b713661cac31686810d062cfc03a817302ea0d541a88133053504d61b487850cf2184a03dcb211765016e09a87c300f6016c40087fd062a0454070819e80b701ec09a805b099a0424332877b0ad20c042278a9d066e004c00582350742025c4d18141038e1eb406481ef1776201a02ac665021223944848055027d01ee09a807b0afa04d613b80e100b6133409a81ed0a9e148c54741ed81c20c04332810908ee0cdc256837709e61f7209ac27701b6038c07080c900b607bc0f681350f8e29aa09ac2770192038407180db00b607bc0f68135096e13ec08a89c5050107b633c87cb0f6a1db40d68aa90fbe0dac0f683b483df19e432183010cca042423b844f182a2ae40f78b72876f151c57f4277899a016c1808909076e09dc3e58a8f8fa21f1c4bb454f906225fc3da4277899a0c0448482770a47321428f87bb0f6225da13bc595099a0c04484811502be09dc25b8831134a19a4291854f06ee1f7c50e8a790e5509de2668301121209da4e2c0e9151d09de470815f0b2a133408a82770a9e00f44e28489057628821dbc4cd00b60c0448483b70f8e0c9c3e58a6b908a1e9a1dbc05b060213344848595076e12dc40c8c3b118f19e4321836d17021a7c1ef873b8b6e2d621dbc05b0602133448480710602242464283b7035a2adc42243b78b2a0c044848c8509f619e418a81150a9e313439d849f06d6245407483b714d5015602a88c692131994084813f027a02ac3f7405b80b61f0c48480c915812486321837514f21a7a484c05b121201ee403897f100e19a43fe8569099a0c5408a87ad1242200427d84b70aaa2c046368c9b0bb6139c27086db0dca1d04393838700f62acc5564921900e042404888d30fad242602d857d8f861ff42668315022a190c48488011242067e3d684b709f62c845d987250e0e31b447f8b01070e176c0cf84e30af91c1e25b84fb0c2e19bc3388707093e1ce42748af49243190c33c836d0d3e16dc552432b88662f52096c37508a5016e180805b0f8e0cac064812d01c2038c06d87a70eb206b442287cb0cca11dc4908b730fa22eee27589c696e719e43218640924307bc5b9432b80b61f1c266832b0f4e21143e581091926190c5dd4845835a13ec25b83b901f20ed4295842b108a24825ddc665111611dc39a432b80b61f1c26683270fa225dc3e58109065525de33484fb096e272427384e1181e306c07c85db111e06d41dc83f7814a14aa195c5690122234c3df43278cf20db43218b810d3e122c2e4843d12ed016e02d80c9025a03841408af101f2147c18783130f620be417d82050dba2db437b42818ad203840648315022a19e4140830f062618640ff873b06d604d43da80e301b623fc0f6876485030324332831303fe24740d683b506ee32fc18787db07720bec6174135835a0ed4189830f0c320bec5588981059a3154553405b822a016c07481090202041409a832706560fdc140851f0f6a13ec25b8a8f989a127a140c03d060219e454784b705021ed440c864306d628a448a81ad18ea2ae404b81f500ce2d761f38038951f03a464284fb0946127c224861708e211cc58085db189a2ecc0d6857d88561ce21fbc595022a057c1fb857d096e153c503c97d0fbd15f60af8595022a153c4be89c48a9f0b240ff8a8f10f10fde18084cd0cf20db455f835902a6330c25b8b810c860f8c34f82938b5e2d7202dc5950602133402d82930dae2bc407c851f0f621eec334868b139210d427083f70f6a13ec25b8c8e87ef147c1fb854e8a3f06b41da83b9059a25fc4128c75154e08145dd8bb287ef19943dd888b0cd21a2c4e485b70a4a147c24483b918360fdc1618a068a9f19942ca888b08ee0fac25684f30fba0ddc19e82190afa15ec226861d061a081459d81ad1642138c215854e8fbb26dc1da81ad0f750a4e02d84cd0b2a0a4c18a81150fba1cec64584b71909322e1b58679122a15a42668c85076e322c65f43b789f60ddc1d088ff16d2268c3378671076e066c09d473b85021ea463787db09f612dc0d683810e760b341dc47dd8cf215a433287dd06d6245465f83770742268c4a6813a8fbb1ea43ed81ad12e231d202dc4cd0b2a0a4c2b4805b04ee12dc3ee87df11c20aec3b683e717ed1f7618086650fba0cf4445821907d6151c2bd4277860215a42668277012225f4605c6231403) (q (ReplayFast.packedGroup 6 0x15f40f688650f4d0186266806105ee0df412388651675091e26682fd00c20df45448b8103da0f7c3ef89710b2e13ec12340618c8601543f68c410f560db458981ed0c7e01843ea42fd80aa0bf412287c10fa219a41be89c9193a2512122c2450fda1fdc3348597040e2ed434585b916ee0c34189831d0ac50bf602a84cd121a1a943e082fd0f4d1a9602a84cd121a09143f68c410f55063e0c7815c8c270c240a78c3d002917f61108a448be30a841528b11063d036606c805a851b069414645238f821f2c3e884fb0a4515fe40180550fe61f34122c37d048915f64b889988a9f037c42a405b8612040c02d45238cd22512252c4350acd11460a9816e87ef02841fb42478ac618544a241338c421a942bc405b88fe17c202ac05b08a20d0c404883902661ef40d680550cc608cc1dc82c3076a0ddc60e896b066a04043ae82f500a6129202ac05b1012133422881330f7a20e40d6834300be01541f983b90586091c06480db01c60c4c3ae81f51191091e02f834302862f1c0ee80b10b3e101a02ac05f068619940848be100aa232c0c9413380b62024266845111ba03841a1878b048e04ca28fc02303c61c02228c05b07931f4c1a8c5970473081c5da830d0626158c2b082f905f600941954071861a0c4c17c82fb1689016e02d807104722374401423980e208e211ac0db01c60062099c3f300be08d45e3813284731e1402d8343099a08e408483f306a10e1e33c832786d61a6a11cc05f068604fc44f80e31962006207fc94d028101c602d8343099a03fc038877b064e201c11c833192fe1eb211cc77b00b60d0c266824707e620041a88238848f199412342818bb21f62038c0ff00b613340388281066212dc2a7433180be153c27d87dd06fe0e041a1833101d2041424f84a30c3e112418780c90286066c0ee852b085602644c24331868604fc06480e301b60c3c3ee82f506ee287419b88b90c4618c44c84281899a3024140407180b60d0c26686650212015403888cb00be064e44f80e307b103fe02d8343099a03fc3bd8193064f0c9c40084b712e9064e3bd805b068613340c983f30662188c318893b06a2017c3bd83430282227c3b788b9031204ca198c3430ef60cc41a8c101020a04ca198c05f0686232c09f889f057f038c3b74239868613ec02f8141038e06ec5c1837710ed064e40283430cca0424266844f043201c41f58cba81ff064c07f84cd00b60d0c3318239064e0cc425b82be866308cc331834318621ed215fc4fb099a016c1a1866304720c9c11984508327133402d80ff0686198c11c832706620d0c3318239064e08cc313862b0fb2064c19a82bf14fe025a198c2330cc60d0c0708b1311e218fc3ec8193066a0afc04b805912910c9e11986630686042403888bb183a232c47683d881ff190c07f42478686015406c82468267017c1c340ff864e03fc332863100b6133419884b709f60fcc09988210f7206b429580f907720ed4052837f154e1bd40f2871b175504ce27d84b7068616440998449108a017c1a8803d020204141c3c59f116a24e41c3435180be0d0c44f8b31027e1d9406488b906ee329a198c32701fe1994318805b068613343da81ad076a0ee41bb82c300be0d44198859f04c90d461a18b31068604fc45c832d81b61db2193c0ff0c6213345894277807604fa07fc4cd00b60d0c140827704720fcc02f834301fe20bc3dc84fb096e06b418083b50a560ddc22b896b066e10040808a2081ff0d0c2a3859101fe12dc40c87b5035a0ed41808377066a1fec10c80990af60f2455340ff8b22151c02f834306a213ec1808c2b064e03fc082859f116a0cb41c3c1e711890d461a187b501f206b44c083b517720c041bb83350ff6086404c85790d4e3292193c141196e0cda13bc27700b50a0602d805f068608e426680e1134a2f1c64f427780be0d0c08488cb021211dc44f8c28848f0d0c084805500e2232c06f83d8847300f401f844e846b040406c813e8267024c480409188de1272038c10911c9016e02d8803012220dc3e6881d022a31043db80e1026601c2048c05b099a200c3e6881d022a31043db81ed00e31f8453e8c7a80b701c402d80910f8507b607085d11241024640280910f5a1ff42668315022a2c3440084fb096e081c03d830d0e0e1c9430f892518da0e1c0a2c17f093d024640286630ffa133408a815f0122201c3348b0d100213ec25b8c9b09c2139c4be88070cd21f5c5c789288123038418086630ef6190c33c836d1702051434f891b0d36122c0e3843d012e11e454682390bfa2e8a038c09100b61f3c03880e101c6036c3d38759035a0c0c4ea89c0812301c402d80910602147c07080e301b61eec1238765139227041bb8c9d0fb902460f6807100b613340708247012212dc13b81ad046909de06d80e301c20c043b289c106ee07bc637409181221ed2123c82118821ee20f6c07100b6133424986650212038407180db111611dc4bc83d916e6154c04887b880e301c402d81ed0f9613ec12389df0fa1091e03881ed0f9612dc27d87c7099a0c5408a8643064e1e9c0d6852b01f20ed41dc80a506fe1bec245870b08de328a0f6c10900e2016c3e78663099a07b43e8897f0f4e222c23b804109161f245eb87be83db133448687a7035a0ed41bb81ec817b1c2c05e407180b601c40d684cd0a3e) (ReplayFast.packedGroup 6 0x2692504c24516e60c241ec48879256272421a84d3110d281e27085bc940b24ac4e48b8f13c710d427745bd8b8a16f439f49df96ca31540658a38939703940ba49c58ba6183a4e0c0dd01ca00624dac215006e29924d9c48b090e00d406e83d688c7118c4d2c5d315ad107633c841c83570b340d54991806e0f5a4c7c1fb10b1261606480bc809b038c0264983861a0f7c5d7497d86020da450c8c61143d25e606e80e50f2d250e4a1869e92ef198c119833c8b67053c3b541f18b6607c42ab4975801a005c55c495986da0dac3d441b9876a0ecc05081b8849b082c12644a5858a12924a6c3011299164e32b85929297197c4a540638546018a2eacae90ba907b622681ec8e0f0d0c383494d982a25622fec0071951164e2c985fc8b1700442c5494b8686272a1d4c6330751239e33288e687cb16741f24949805a26821bac375066124f61b68c7691c30374470493b899a24ea309c3690c2524863398bf0923719e455f490f8cbe28f2486c1d318912406016894a91ef19745ff48ed8cbe2f02472c65f11ed237632d8a048c23198c30848c98ba23142463c05904b9230617d830e821b00f40868096835706ac1dc4855962a0ed442f885513311d6e152875a8e0715fc38148bb8cc60cd2422c8450d591bb60d086ec913f19d433b87b2837305f40dc489d83422b8a43bc14f02dd184e3098681002921560bc8162908b2bc41da817d193121062cf88b50fd608bc12f47eb8b3e22d45fd80968fbb0fcc38747d980b2050a3a3c5b712611c3e2cf889c8e0f28743fd805903aa050a378c66313051bb60d786f68903053c5bf8c21018e01d431b84810c251a962e7869c8cab1a0c0a98a5506b5175637486550e8e2ca22b9c2a90af1147e33c88f8894b2e3c64b4497972e049a23aca4f08ea18821e0c72b05d229ca198c5d50d3d0a2636e86ed00950a0604e801f16c1051e33884f70d59015621884a4806300c440480550ff220e40a3883f05020a2427584e709c21ef417b8829061e2c8c4cc816306f20bf41b487e685130a0417b882910ea1f9c1b487bd138e26643488be916f22f72140c83913d2125c41c83c113d21f4c31486250c4618ac17b8829051221d425a8a590fce017c140805f0f160ddc1ad835914521ac413689e3095a1d7408380e304260f9c04b806700710a061408330878320e44f483c1092f13ac27384e10f7a1f4c17b8829022a0c3c4cc887517d207d410781fd0fce2dc438082c3016e02e419182bb04321d7402984538b3e09821e0c83910520a2425a83c114b110de05b875c86630ed43de819b01c2243c09d428985ee0c3c59189990d1a1a445f481630cda16fc14442fd96462e3c64b8b7082c7008c4a580b902c50a2639e8b7106f20ec438386f683770bdc5a341478062202402a87f903761ef4140867906f20dec41c864305ee20a41878b2101aa266412681470fcd0a064328838837700c432180e10cf20db434f85cf0b9230dc05e845102a61fac26181bb0a3109360fd828882c70ecc1da88c101420a8412640f5877201ec66040618e5e0fba018c03102c620dc40180550fe6018407a82fd106a0bdc334837d129626dc0748331105a125c31085450502188c3188b46866311dc46a42fd903a19a41be82fd129626dc60784970eb50a061be8b850d56086414042fd85ee0df43108b850ae61aaa13ec211045a09820b1c031100601543f980f502c61edc17b837d1332252c5c283b3076a0c3c05c81e30542067405080d514ed058e33c864301c20db405e869f0b9e148a07ac2f706fa130c416894b170a03d407b830f07660ed44cc802305420284657403180aa00c43f4806102c6201c17b877b127e133413e897f0f5a15541bb8a7909120f9c02d82bb06d22c641eb427d927e201c17b880100b60cc402f82fd04260f9c56e4163806201543f482f70cf20c34321820d0fae051e1b58452817b190c455405b90ea1f5a018c0bd00aa051c02a80bd04fa01840b187f712fe1eac0708a79091224ac02d85b717ae1f5449e82e30d4a0da43b98031053d09f62618147822a051c3f687f70fe219a44e484fb12ee139c2708b01086e24aa05ec0bd02c704540a3c37d05ee0c3c5c28b1510ca266405c851e817b015408a84cd028e09f442080bd07020dfc1b6836b0f561f540d68162885f038c53441638fda058c1dc427d921a1eac0d687ed076a0ee41c0837f06d61f540b1c2cb02c1051e02a84cd0fda04540b187f1108202f427d837707020dfc13e81ad108a051c1dc846f07ee2a6424e427d8cf2190c3d58b130d3e18fc23c85cf144e2a7a0b1c055099a11dc0a341618dee1b8c5d481e4828f190c33c848b08a631e2031c52d178602940f286fb0dea1c3c378814702c2058c06a842f04fa018a05ec0f90fe213ec3f68a9b0d5e0ecc30b82a507ee127c37d80bc8f93014c09f478586da1eb238dc591131d1c1e052852c8d4f113422586ae88a30db422846a5842608443b9457f85a6318a144c6dd05121bda2beca4f03f60c32291c5c9167d0186030857e88b3036c15f431d86121dba030c05500c21f0c4f487e885fb036415d876e848f0aec1b4863f0c6e11e423d83db06b21bbc138800c831f0d640c7835e8043008438042458aa60c1c5b941ed8bbe1cdc3b484590dd1018602a82fd00c20914291406180aa133403087c106fa))) (q (q (ReplayFast.packedGroup 6 0x2efc2e884670a72142463987e68f0b0c4c0688784970f17a460c435586d201d40b983550296253a5a4c0d118712d1e0fa820d1142099a2b1c32b0ac52c4e40d8b450d7606441ad4adb8fae228456d428784420a1c2c98323055a2e1a56dc2bb06d2120456d8bbb0edd0ba63bd8a8d101e1a042e5829b05d21caa578c66b0b721a2251cc46b0c1928b615d87908dc30c4c18680c90c3a1b82443c6690c8e26dc35588870765283e23386cf17da135e29c818b09ad1116222879310ab0df4323879910a911165a3879f0c8e198c507859d046611142c485870f3a296c31e85d909f62c04357861706ee2c4c24f4a0f8c8e1e3c51c84b514b611dc5078597145a190c5d44a39862a1e7c2b486470f3203e45b68af10dc62a643848a3901922d245b4879d0982242c5d4c0390f452da627d84a2968f1e7c32383af07d60fc43ce8a5b09f6128c5b480e906ee0df43c9866306022d1a222c66308892e461be885491770c0445d4b178cbe2c5a1c7c6250c560e3c61f4b85971e1a44525c4e70e7126ee38f8a26922709c4415829a91af0da446c826d17c90a760c2817480731e7c1d7879917ae1e4401c8619123e307c2758a4f0f1a006c15d84810f2d00e65eb879117d21e64186830f03ea083c50781fd11ae199c33686690f4a00e442c881318b100e60648799016e03343c6836905761e5c01c806f189e00341388a4b053a0a543c985b7058631645b848d7983e1a2c36f855912250eae32f833513760eaa15ac8d7056a23b256dc2bb090203943b74a838b3626ae32d89aa9427106421285d693f31aa435782a31669276e07280dd0edd25165c78b7689030374240428b86c20a2c1ad49378cbe166c49b4751836612f42948183156e14b4348868d085a19ac447423b836612f42758acd05462de4348868d169614b455b842d0cd6060c11d46e582be06cc25e86430d0a191c3ed867906da1a7c4a884d108f2054c26f84f30a5210ac27887510dca19bc4a286ad0faa0ddc180835a84ef00f413b45338d8214cc35c482d8b221daa3adc4bd0f41155e0c3811089b3145426c84250aad1d5e334802d0d560ecc434875a83030604480458183aa2e6c018417b82f6276a282c5810a0a1f543f686a307161b243f945058b021d5c35186c90a091d5e23b8581128e1f6c36487e1036612f41dc88690b7a2e3407483f709e6130445245818b021d5c3f287f7106e06cc41282f707720c3c16280cb142609344cc47578b021a8c3ab87ed0faa0e2c3f947578b021a8c3ab8505822a296c28287db0fbe1f8407981b30b791416326811514b6284c4c789f9105a1412509c37b15b520b60d98ab71781141641680f30a0927e60d78c868eaf160432e8757096a12f44fc811d876a047448049f98b3e11dc32e8a1306ee19fc35c86bb0bca17b42878513012e2cfc02e846507c610223abc75713f21f823abc757131e21a41da881d148222723abc98f06f61d5c0d781b3103a07ea3abc3b905961d5c55b8b8c8eaf20743ab49f98fb621a45668377171a0fdc33f8a82922702ec3104581922620943f287f705ee160441889f9034206bc18780d3171626641bc8b9096232dbc3a149f9906212ec07988250772049c09183b5058a00741bd8b109227244c4fc8bd70fb61f543ef82f701e612ec18780d317160c8c4cc837906f6078c5b081af0b7929065c2820b16c9141628284490896128a3abc3b905960b141da837b03f516f609383b9076a02741bc837b10a5141637d86e90eae1414346868b0b7a11c4269849e8a0b185c3368505093d263e1bc82c50765244e489819b1481244e48983b4871712f40d983b905960b144348b8f071606cc0c18ac3085614a45d480d3019613844c749138cfe244a5e0c1b307720b2c5c6886880730da4109806f0afe001c1f48039125a05d43e280969777084c03782011742313c2e5800c89030da41848480976b13cc1fb4b5d842601bc5ae4a41897e29025aec05716b92d3e0648b4e91d708cc4754bb381d224025d7c631091d2eb639c866d16ed2e165278b8497530c345b286190e7213843464b85861e032c52c4b838cda139c42c41fb933207ec5c14b07897e2c1a5c1c99904162d825c0c20f17592dfe15088c296df05cc054816e9103220404b404f96660f0201cc04f042600e226bc4d70a3529d653a89fa96b30a841d94b47866e25dc1a64b45812e206c601496d88d625b24fdc65f075627ea59dc85f0fe52cc602e840296570ff43074b298f0e1cac3f14b198dc6277c4294b1787460cd2589c0e912ed2c4604e82c911052c362e787b292cf0d6c0a5835904da025c63088c905ae1194599896696130d3419b45578aae190257fc1b3156d2bd60c884db0a29271623282e913892b8e2f486c0958705ec5614add98c2003256bc819111d27ee36486bb0d7214344fd489189b6224255fc5c50d2109ae2df8690822709ac0894ab9956219a44124aad954e22746434a9d8d9e213a54dc05d016905660ac87b2951f1a0461e4a7f80de0a7253bc17302de01d40348cb894e7308403a861294d716dc2cb8a2e94d30aec3ea4a6585761daa52cc57d0dbd29162ad892a932f003c00387968a072ac439e85031251067e103819e91130c7c19082250446265a25cc4b9111128f627d8b08944300d424383e3162d26963f182bb0c261daa22fc3e308be) (ReplayFast.packedGroup 6 0xbdc027880510ea1f8c03d83630f722014176878701160a6446b85d30b96054c568408b8576272c3b5814f03f100be0278805104200bc3d0808b0da21b2c41d883d08eb19a423189b48117013c402808b0f7200bc3d0804f100a0cfc1768bdb056a20ea045c33f011500be0278805071a1e1c0278805067e0bb402f859f04ce079c4588b9b079600bc5298097052313345e5402f852200bc10b42b586ce301a14cc8d911ae09b40b3829a850311dc261848a849b19a447f8b0113920ab427384e115d61cda045c787011505ae0168474828b29044a240f5809e20143c389c90d1a1a4441e8b330b6e1b2c1b2880b0c0501ee02788050da21b2c41d897f1079013e1d7851d005a013c35180310eb61e843a98868809f0934410883d053201ec3d0852501a21ee43d0883d0fea0ebc28e88210cfe013c1c5816a809f19fc3c387e3165219542408ac705760da4043894f0ba61194027876a80f703d412687f500f619fc0a2816b9076190c36188f8828b1e1c5198bd70fc501ee3dc898110ca0a8c0d68299049a05143e7807b05922f0c3f184eb1076190c1b58920828b19fc3fa830106ee197c28e802d1296239c1a18099010e20bc472896b168603a443e849f107611bc32186c309b21aea07ac299049a1fd4016882101920c3c189861f03ea14943d0816b105e03843dc8981035a219416182a301c6036c3b588c70f9e2db407a8b43028905ae41080c90a4a1e841d1867f0cbe0a040848415056a05ac0f54525861e0be418981b3024604a41da83b902fe027400f89ce8503032418782f9062620843dc8981035a219415185250f4204a456182808a4b11dc08488e70986036c452889105690a6625b882f049a1fd425e87a111ce1f3c14c87e30212197c29287b910ca0ddc65f8a7f1075149625b882f049a1fd425e87a111ce1f3c14c87e30e76290c5888b28853312dc41784b503fe263443c83130a4a247c064890b10750936126802d10422e42126c83d05321b0c1268c250f71093614c86c30ce6190c59182f7104221941bc83270fc62c84126830c85332c8c410883b134a1ee44c081ad10ca0a644c686928533208441d87b9035a2d8c25b882f06f20ddc33f82f7062a1f8c2fa885710f61f8c25a883b0f7208ec3d082c3104229fc3e788530b3e017c04c82610efa0a6403b848896c713ac5908b7900c5269659182f7104226943d08869159a0c341878379058607d406480cb049a1f8c32a8369189e2d8a4d2c2f7128e1f8c32a887b16c919563f183690f0e01bc0348075134a206c32a4b6586d203843c38c4f02da0b5c5b1c29f0ba6172c5684b4f8d86236a4f6c66d09c21a22301c3d111b217b4303860b0d7a13cc22b860313da14aa0bec183093d03be0778123158605f44234b338cd20e4c41e4a8f8cba1ae2515c3d5079e0e5c457423b8476219247bc597151d231e1a183030456231c4a540d981b229922fac65d0b96174c568850f11ee17d435d49cb80de272a4b9c6cf1456141c46f86750b922efa3adc973106a00c43ad4b2b86d2235c0b84b118cfa19ec5684af78d061a045684ac98b2e081c31b8625033e2d3c1894ac785760da41d1830114322f146308ac8940f1a34503868a951f1704101896294ff2de45f4882113f220d427586910b7e01ec39c49f98b2e20843c382071332258c3fa85c10fc62f64189819f0f7203241ef836909362bdc24786371651246e36785d1189524460d380d112f60c3c1dc838106fe0be4189828102511d4e1bf838108c600b441089110f721d4c41a880f107619a449589c917d216fc27784d30d52177c12787628ea720841c0837f12221ee40168b910fea0c041bb84630f0e1d4c417866513b620ec33c864312360db40a781530d3e2e9c2e4897493b719a44dacc1f17022d8a488c0d1034e0584408c9110251203e3678c248ea700b427d80f9036621a41dc842b09720dfc1fb89f918ae1ba40b08752849f2e045b240478362011c29680a5049d0fee245848f07f62caa39dc3e317ed153e184814f1621118e06588c085d3081c2cb880717ae1f5c5ee82bb0a9e1e544ed8bdf17ae1f5c15d89db0b2e081c5eb87d705762f743bd82e910e61dbc0a78c21151e2dbc3a180750d062a32174c597040e2f745eb87d7048601bc0b9818508c6158430a82e90d11118e0a9806f0ef616dc16b8811053e09b4407809708ca2cca174c2070b2e2f745eb87d700de05cc0a9801b17d601541748ac717aa159a174c2070b2e2f745eb87d70ffa1a1c186819f13d2293c1ef87e9183e0ba423188028a9f081c403802d0b2e2f5c3eb82bb17ba1dec2a78be503962bcc01883a504da19fc5e2835706b21dbc0a9863f0c560aec121892d136a0f7c1f4873b14fd2f9615d854f17bf0aec0ba816f00de053c3b74bdd92c617041b487d695ef073c57b449b86d218943c0849b0e552f0626a862094ff0aec309880f14fe1dba2cdc6910d1a19ac5bc8bde8327017c26183430cca04245f088cb032604fa23ec02d08fa12a44a9850f006111fe2cd83a90de1040e23f8103095d2bee1ea83cd03a61c7a477c15302e629dc0378a5481f70c8c18f817f01f5237e1f383e315f5135e32184c911be23bc22e8487166e135a5d4c4c90cf2190c3678bbf135a17245dd8ba901792eee2138017001a00541eb83db090d2ea626486790d9e)) (q (ReplayFast.packedGroup 6 0xe343b7864706ee113c3bf8669017e045401883430a3a1dd46208844817f00f401f88ed0f160044007800706020cf41c6876f0f060ddc0758765110e00f401f88ed0f160c0419e83770cd2191c35585db0d5a140447f877f02be27244f1892a809f1de401e803f11da1e2c0088007001e198c3328783009e0ddc1c683290ede03fc3c480bf0aaa006205fc78900560044003800f08be02fc3b240eb802203aa22fc15f0a3a19a43c186450efe272435686ab125614042ed89e281ff004400780070c8a188c07f876506da2a74008800f000e1dbc00c803110d2265a07fc011001e001c3b780bf006203aa05fc011017e03ae4bd8996817f00ec01e84cb01fd013e3bc86310c46001c007804f017e045407580e708a3132424540eb811a013c3bc80eb0cca00f401f88ed14a2146c0e886d5159d03ae05f8a1d022a0d34020803b09921c3a05fca1d007a00fc476878b0efe0044003800f0ee20d041a1876f0eea31045d28764809f1de450e8645007a00fc476804f0ee20d04018404f8ef219943c18011000e003c00c84b7007a00fc476878b0cc600ac322862d0c460c043bf804f0ede02fc488876506da0a3c5d38c61144e109a05fc011001e001c3b781b309f612dc3bf8789183612e4295842b0bb6138455183f71599013e3bc86650f0600f401f88ed0f1613ec25b862d0efe0044003800f009e1e243348b4b0eca274c0a2874b08be2412027c62d0c460d9c368869a805f00f401f8011000e003c3ae88ed0ef20e2439287230dbe1c3406580eb017d00ae0158835009e00bc40281d70daa133a175c34506ce2bec1e782eb0e3d00be228883b009e00ac41a84d90396147c41e80e1005e234c3f1451f805620d4364804f09b2072c26744d988a220ec28f83770b621fd41d184d88b6316c43dc451f8f72147c3fa85b188a220ec410859b97d22de442f899901aa03342cd81fd09da216228fc4510f7220ec027802b106a208418085b10f9e2c84265851f16f213b45ec8be9047d16c6228883b14fe1ee228fc4511076013c0158835138e2724064883d0cbe1c1a26cc8871079114601588350d9e114441e8c250f7200ac41a8679177e190c02784cb10421e1c4d685c915a2310423c87cf090e017c4b987dc88a300ac41a86a317510a7614e8172809f00ac41a804f08a220ec4fc87ce88a311443e7449183fe2d9a228c643005620d4367845112361f8a228c7a103fe0c4c0688450809f124441d802b106a1e843c3804f0c3219a441e830f019203443dc8875061a19543f181f506d21c0c017404f892220ec3d0882109b216dc2e087e305c6013c3dc84e581a216e42df8463061e0c4c17c820f10b213944e3404f8f0e013c15d8369005e08043b58c210a9e01d457b44d989221a2c41d4491892200ac36788348923190c3d0851f109e1ee41b580d118e21f8a228c51f0f7110761b3884e872327ec0e78a7485cb197c33983990d8e1aea14cc2130afd09d62758690805f0da4017424d80be0d14133418d8cca063211fcb810e7108560b288d681eb0f541e782e50e3d0366321841c809f039406e8a64805f0aec0b789cb0b6500ae01787cf040e013c40280f50da220ec2cb882117b21ee45eb87e306de2b243c382150622032401585cb0ba62b440a988d702dd00ae01787cf009e201407a820710421b4441d8bd90f722f5c3f182bb06de0b9c5648787053200ac594871f03f20f2c06c834a805700ac43f421585761f3c10387870c3a0bdc2b087f50b6e0f04395802b842a00ac4fe41f98c560dbc38f838f11010366027880501ea1b4441d802f0f9e081c365883d01b2093441740d990422f643dc8bd70fc611dc49d80d881eb013c40280f506ca00bc3c381f907221c7c22882dd09221a0463585e704ea0c04183823e8923013c4028787005e03d40fc83910e3e0d9422882dd079a03d4017804f100a0d2c5288ad10922173c6134491805e1f3c2cb883b15922f9c5944451809e20143c3802f01ea07e41c8871f06ca1f3c46c8097104e2c0c0a5845104f20c1c564835a88a3013c40280f506ca1e1c01781f907221c7c04b814b11b20f3c248834a87230d9417881cd07aa0f441c6834a83f3013c40280f506ca00bc3e78787039207e43f18391107613641a087f5132a03244b7845118d22b4226ccafb079e0bc438f4391805e23dc3e741f98392290c38f8b0281eb013c40287b901ea0d9c1b1883b0fc61704275802f0f9e081c34740f58f72013c402878709b20bc41c885b1107a03d40fc4391809e20143c3879b07220b7401787cf079e24d45cd81870f42233c0688c7e89b31ee426c85b1107917d617b89868b6325fc2d88643107516c64bf884f10751366017804f100a14741c983cd03f20e4c1e8867f0f0e18ac31180f514920d6c3e28c050d721aec05485b109b6224428a8013150a09e42fa829e83f319fc3dc81f90d3620ea0fcc02f0f9e013c4028bdb0f420d044f487f481eb19fc31586231625022e1a28afa80f7197440a899a805f01ec41d802f0fea0bdc027880510ea2a5c3f1407b805e1fd417b882101161ee403d87a1097a0c34187820f03fa032c36f8c1f17d22e0c07a407b81161ee403d804f100a0bb41a281c913d60f4c1b78b3311a21f8a045c02f0fea01ec17b804f100a0bb43c38bdb0f4221d41a287e306c62bea03dc02f0fea) (ReplayFast.packedGroup 6 0x1dfc07f828707f226843ba854706ee013c3bf82a9062e220c31081b1013e14b42cf821d07be120c2af85b70d0e2d3c3c4421d808200ec201821d0c462eba10ec6bb0bf21b0207fc04f0c9a15bc4d0403f809e193405f8011000e003c00c802f011e03ac3ae80f308de187c239899306460ddc07f84f309fa125410e81b10246049c00e809f0a5a00fc0158223105a186c237877f094217643608623091e0f7c493855f086a2c3a01fc03f005d0876154804f017e1dfc37a86eb024a048c093801d043a012a092c77f05521bec39381b3071103fe027864d017e187c4c980f306460aa4239846f0022001c007801901d61d7407f822104460f1c1448a7107f2034c09243f9809e007400f885a85132b0c0bd801d05110f1e0d8849684f324c4013855e81ff00bc3c3803f8bd2196c01f8c4707f20ff4313848e81d7013c07984fb147a2da424f8383070a187c30b8323160215d42ec87871532311c5c4859d0ee9023e02780f3007e18d431686670cfe1e2c58084fb16d2176424f83f90c3e00ac2ba8322805f03fc04780bf002203ac4cb8007001e0064020803d005e1e0c25584f30a52066c0d981a90ef61d9413c865d06ca325213cc041007a222a017c08f009e02fc00880eb132e001c007801901e600bc0d984b9024e14a429684f5013e013c0088007001e1d745c58b4906f21d943a8878904ef190c1b68920805f00440758997009e03cc047864d017e001c007801905ee2e2c19182a904ee09e40158223169200bc23983c70306068c29443c78efe27fc1c481b10e4a048c093801d0dbd00be02780f305ee0c8c1118b8b0552127c27e84f5005e0ca60698b1c84f30044003800f003203ac4cb808f04ee1d742f4865b008200fc478858c84ef013c32680bf171603cc17b8323055213ec5b483850972127c0d88617160215d454c409b91560572047c04f0c9a02fc00880eb132e001c0078019011e1e0c04d80c904ee29e41948a0104f10ca63c182819716013a13cc011000e003c00c80eb132e013c32680bf011e1e0c13b809b019222ac0088007001e00640758997009e193405f808f0f0609dc04d80c9010a0a0413c832906da05d434f8441084e173403c43298022001c00780d10ec909e60088007001e006402780eb132e193405f808f0f0603cc04d80c9011a1454140837704ee1dfc3c484eb09ce138413c87650ede12241be83790eba0bf4360874b06d217940ba843f084d0a06027864d002203ac4cb80bf011e0234003800f00321e0c13b809b019203cc04281df011a14541bb87830022001c007801904f30044003800f091611bc24f84fb01de1d7213bc0bf009e026c0648011000e003c315862509120bdc5c580d110ea0ddc3b2874b06d231841ac827107c6109a077c6cb0d75023e020803d011e188c31484ae811f010401e84ab09e6013c046888b166e198432e83df00561e2c28b86b1084a023c4db89250d5a1abc3c4831f0c2a0ca42b685b70abd023e3168633009e023c008837706fa1dec466836106c609e204dc04f0c9a0044003800f01e603bc09281230136148424f88470c3e11cc19182a910b6007c0f18a708377010401e84771116046e311848a81ff24fc02740eb8022001c0078019009e193401d803d01d61e2c01880ff0eca03840e4813a81ff00ec01e897f0f12190c1b380ff019209dc09d83c7109d03fe42f804e81d7013c17b830f007600f4064813b04ee013c046808501d607741a289e90ee903ae02782f7061a07d401d803d019204ec0cd827701d60044003800f062a00fc0e4876f068e0ee41da82c306ee098433f811b0cfe18c407f411b8916188c07fc6bb0bee1b02075c04f0c9a02fc17b80eb0f0604540088007001e0064046803b0efe00f42798515061e0c340648023027602f40cd8789085621f40fe8be90e022c3c05cc0b9093d03ae0278041007a03aa05fc04f00820044003803d001e12d405f801914ba12dc3c180eb9116188c49f8280817f12d4027864d008200ec0088007007a003c05f899714c211dc46a802b0e1e1dd417b8221132a046c19140bf817e1e2425a804f00761dfc0088007007a003c17b830f019204ec0e5859b0ec902fe07584b501fe02fc2cb877481ff03ac5d48643096a013c32680ff0f0e0ca4321804f0b6e10641ef83e30abe15140dd8041007e18c423c89e50b191066020845481ff12d407f8ba90d46190c2a383290b6e157c1ef8a0f090d0ca633c869f009e1dfc0088007001e0d9c5c8876e81ff013c49f8bf481d7190c25a804f0c9a01040088007007a003c00c8a5d096e1e0c23b888b11aa18b432e802b00622cdc1ef882d06ce151c2d240bf808200ec387404f8ef200fc01e830111da1e2c027833d06ee0e3405f80eb0f12004400780070ede124c020877f00222f843ab899681d702fc01e803f11da0044007800706020cf41c6876f06ee0234042804101d6265c445864308ee12fc25981df0a2e106409a8079127a03fa05fc03d007e0044007800706020cf41c6876f06ee03ac4cb80bf01ff25ec3b240bf8022003c0038301007a00fc19e838d0ede03ac4cb8377017e21a400c40bf817e203c3c440eb807a00fc476878b0022003c0038301067a0e343b78647089e00ec3bf803106861dd42658c410eca072c47940bf807a00fc476878b0022003c0038301067a))))) (q (q (q (ReplayFast.packedGroup 6 0xdb433c828f0c8611cc1ba85cd13821c3459f47438f6e1cee1b6828e8e6f190c193443f888210fc2d985f9099d0ce6020813b06710ea62db8b5e86731ae405985b28023087407f83a900220ce40218aa08e5716141ad47278bc60f4a1dec345077a1844387c105066513f607f8c32875b0d0c27e4163820a025a04fc09f02c5012611082f7005a0c8c438817f12c20eb4151809d00911b1e07a86c7038217ca0c7c01304de0aec0c74065925a01943874007800e28aa0a4c00702910bae00382ea842b001c10a40f5800e03d20fcc00703f1022e003808a80f7001c03d4723800e2caa2c0c0070b010d5600383548e3f001c489454f800e153a387c00713751c3600388ee8e0f001c46b4703800e237a37dc00715e50eae00383aa8de3001c4c846c7800e2bea358c00712cd1a4e0038b448d1f001c53b4663800e25d2330c0071365196e00387ea8cab001c4204247800e091a322c007173512ce00384b28c53001c4a74611800e22ba19dc0070675180e003892288ab001c22a4601800e2362213c007084d03c600380f08833001c20c45f9800e22d22fbc00714a917ce003884c8bdf001c43943d7800e0f5a210c007084117ae00388c487b7001c1ed45e9800e20aa20bc007082d0b5600382d48bc7001c41145bd800e207a2d9c007103516c600388148b4b001c3ff459d800e1fea16bc00705ad1666003879a8b1b001c4ad4589800e1d0a2c3c0070e551616003871e812f001c04b458387d2110a2b7ca690f5512a63f4816982d21eaa24dc4ff156614a2242c4c10951108e0688ad887bb001c0878797075e105c21084230d46191c01883918c8615ba087c10f09361eba087c10f0e52160a087c007022a105c1eb842108460e4425a8a5d14c20f745dd8489021e1d7406480e711a61d2c003862515821d643958781039e0b842348a9a8723001c1eb83c1072212242c284e109091616231824f17d21ca4525800707820e441eb848509110e4608a8729019214941c880188b072fa4231891f0d1a1a4418683290cda07f440943dd800e0f6c1ec84b507ba297225fc007102d126e1d7849a87830ebc1e0849b8c8612fa1e0c0070c8e1ca43d785830c4a24ac46984e50b6e2e44231874b0eca1dcc4ed801907822d5424d4583800e105c394842108462eec40b80c90a4a1216264801887231d741c880e687bb2ef45304391800e19fc06483db07ba0c3c17b8773121e12141c8456f89962eea25fc0070ede12fc2b783db07ba1ca42c189110eba243c42f87728b071d9461285830d9e00622c1c56f0ede12fc3948524897f001c064881688d7167c2358b30895f04ec07f821d00f1043e00383d707b60f6425f810f0c4626cc073848c821f043c257456f800e0f5c1ed84b50c86121a2b4c5ed07361af20f8c56903e100ae45d802a8adb2e1c0154445888a00aa23fc47f0055155649b802a8aa72a0c0154551935600aa2a5c8eb00551516504802a8a672f24015451f92ee00aa28dcc23005513f6378802a84fb09f40154245848a00aa27ac569197d13662b48c4283d715a40f543a9875200aa267cc11005512e65a6802a896729ec01544ab91ba00aa250ca930055125e308802a87cb0f9401544958c0200aa241c54b005511ce4df802a88df24cc015445f947e00aa22ac8e30055114655e802a889f2e8c0154441976e00aa21fcb990055109e45e802a883322dc015440395fa00aa1fecaef00550fe6576802a87e726f401543f1946e00aa1b0c9ef00550c5e4d7802a851323540154231846200aa116c22d005508de11b802a850f0fc401542818bd600aa120c5ef005508f62f1802a8467154c015421d846600aa0ddc65b005505e6330802a8277167401540ff8cc600aa075c599005502fe2b4823c813715a4120408f8b0e00aa042c585005501e62c4802a809f160c01540418bd200aa01ec551005500ee2b483f2805f15a42f94011909600aa007c3930cfe2a3a003c079009e19343bf800717221e2a003c02f0082003c0038b070f05001e02780bf05ee0c340038079005e1dfc0088085132e2e2c079846313d208345c08379113a16f2007c6230c62013c17b830f019211440174007805e013c17b8079000e003c0088765061e0324326877f17221d740688771099600ec01e813b03360ed41bb809b011e03ac33f848b0c7e18c41b085330b360ae41b5878881d719fc593835a8137013c3bf86430b361e22046c3d1079e0b7c1a540858996038404d4079809e0bdc03c88750eed01e60278011005e0bdc18780c9000e003c3bd80eb0eca03fc4cb8079097e1e0c5c5837706ca0744533407980220324003800f01d61d9407f899706ca07440b7815302ea013c0468085091229e40dd843f0f06109c03c8b8b04e20ddc59281258c562c9a07fc4cb013503ae064803b007a03443b884cb114d027e0bc83b4813700ec01e8906811f0234007809a807f092404e824a805f00bc266803f0f061304017403f809e24fc0088007001e013c32680bf0032265c07580f3007e127c0478127036213f402780f30c9a0a0404f81250645027e17b804e811f0044027899717160044003800f0032013c32680bf132e03cc017803f093e13cc04780eb0eba0ddc04f87870cb62b8a04fc011000e003c00c804f0c9a02fc4cb80f3005e00fc24f84fd09e6212404780eb0eba) (q (ReplayFast.packedGroup 6 0xe40f28019005a00c403184bd107e1f9415d836909020f0403780e5189e02bc315862503be2b540fd89ca83bf00e40f28063005a00c441f80af0c561f9400c81b313aa285a057c019097a1f941b4848105760f04072806f189e0a74006827101ca01bc1b489cb02e6052c0ef80af0b960a6a14ec1f101ca01bc1b483e9139624b40fdc7c503be118423a41f181ca18dc5f783e9091d07960f2864303e204d43f341f180c60794321801903660ed41bb867906da1a7c5d385c9186e21d417a8c6083cb190c00c8063028a04d400c86e500c5051625e81b3156e04b607c886907720a8c55681b3097a0ee41658ab70a4a034c2be8b6080c700e401680310f461e9422286430cf2018c3c6836d026a1a7c3a4879080c700b401880190f321e9409680390f46190c22281ad09c62c84432898101f2018c15184e9026a1e44165888f0dc62cd42ed854d03ca2c04105816a825b00b401880390f461e94096878d0032210c23b84450f32215452f80f910ca260418086650cf20ddc1518b7302c207c4165835906d61e42096c02d0062006442184b500721e8c321890b12ca03245438c71025a1e4201cc02d006205140fd802d007109de4e484e109ce03e425241fb803212f40a281b3156e118c4ed8019097a05140d98ab7077221a415184dd04ee0e2c16581fa84ef137400c8145036600b401884bd156e149406483b910d20a8c13b87e7163202641b482bb0902311408781df00de0a7226ec019097a05140d9802d00622adc434837704ee2c8c0c187f9071614ac18087e706d20aec2408a1908ae31840878c3700de11d62e98582828b00b4018827710121ff400c87950cd2051434282e915b61f0a13bc02d0062006413b87bd00321e343d8847484ef2f6c4bf87a4803300643e6820714fa09dc4b185bf17620c34189802505f20bec5ea44cf86c61b1a19cc20716cd0b861038bd8846b188c5be41c186c617a414a416d85c20b4c04b41318c8a08bc09888b280f725b43a384ce80ef301403d40198ee205b440182df06c60064108826f060e292414b883918fa09da00cc16d10061dc41b18019046a01dc1c68301067e07040e981db012e1674316891483a7061c0c288ce838305b4401877106c60cfc16f838d079a00643db81d301521e7c06881c10d9620e20e0c2770ee205b440182df125616dc5ab829e80ef1fcc11a816d10061dc41b182df0672022c0e0864503a60efc13683570ee209b40b6880306c60e3c17b801905be217c18680c903ea15fc45f80770012057426e848e86731fcc00c83390f6d08d600c87b702da200c3b8836305be08d453683cb0f3e0cfc291429982f20a1c59e423580321edc0b6880306ee0e342c287f30b3608d414c459b86721fca14cc2f7005a05b4401885d121900660b688030b361dc415d836f0c021c1c0a78167053200622cdc7710576200c1b789c110ee272c00c458996de16240b7416d8b5e1e7c3bf83430fe6279c2d7879f0efe0d0c3f9881d02da0ddc04fc2f7005a2664187809f064105b62d7879f0efe0d0c3f982f704ee00b41d780310ee20b8c40e8781061e03242cd87b705760da45e2801900a601bc100826102da15fc2ff80970df6291a3c0c5af0f3e1dfc1a187f304321e023c1c99903fa008c2cd87008f030bdc13b802d103a2664187802303fa0c8c2cd8c668eff16bc3cf877105c61dec01683af0b5e1e7c018877103ea08441098019139a1df608088e48ef7167c5fe4095860a02522d7c3af0ee204543bd85af04261df22d7c77b0ee20da41d781150ef61dc41718ba10b5e1df63b882bb090200622d7c77100de039410082950b5e313c59f477b84ee1edc40e84e581a20c3c30c84e50d15154e119822d0aa51de60e987d88833074c20c47778b8208342c889628eeb0c0458b477184ee2f5c3f0476b855a17823adc34513611d5e0dd80410d711d4e2f485f3050a052c3914103850e040a3a1c0410d6d1afe09d808e875313041444277906e09dc1d4452381a22cea15ac33f0569107619f86d1056b0bb415a43a98676200a1cac64314410cee3688643083902b633a803d047a16d2053c345045625ac19d83950bc6079c32280a7015a1afa19cc2f715a61e7a13bc83704ee0ce42db85d114fa25c45af43398f9a036432187e106722d3c41c43758cbe306219cc1ff075e00b435180310f3e2d9c33c874284ef0ebc0168837067207bc3f083750f6e09dc41c80310f3e1d24321820d18e2226c06483df0912123c25a86370ea60a3a1bac1ef0fc20ebc321802d06ea00c4106859107522d3a28cc0d118e10dd63cf80d103de31c43f04339906e0ebc28c85d1067220e4291802d0062111440e891106ea1eda291c02d067200c409d85230eb50ce636186730671146609d83af0a321d5c3ad8519075e190c0168b4f107200c4222875318690ce60dd83388eb712d4321802d169e00c452d8b3708a21c0a3abc3af0c8600b433b869f0d2e2d3c55d8031088a148c3a9c81d12220db43db452388f2190c25a8a5b006a02f41448179050e030459e8497003114661d78643005a20742e7852308f214643db8753107200c42228911096a296c01a80bd152a0a223a9c6770d8610fa2e6c4cf0b6514662e7852308f230941b68153122e24643618abb0b9a09140bc88cd032e14622e6c3dd13820f9c4ab4375906e) (ReplayFast.packedGroup 6 0xc42d28c250f79169606880310c862aa453588510fcd166e0dd8742872b05e423b83948b1b139c1f0c3e10e5a091a2c0c40305860b5c1d9845d15f101f603e8bac803f01f400f427780fa09da11fc07d047d0b8603e82e0813f01f404f457d80fa1e0a272c07d09c9012603e80488ad301f4503455180fa276a292c07d0a49153603e8b848a8701f4551454180fa216229fc07d1409143603e850c8a7b01f45a8453b80fa1bb229cc07d113906e603e81b882c301f40b0453580fa214a17ec07d05f914c603e8c40851b01f4146452f80fa25720dbc07d036d145e03e8c2c89df01f462b448d80fa307a22fc07d17b1113603e8b76889701f45b8444980fa2e32223c07d13fd03b603e80ec843f01f410f441f80fa2a02209c07d154d103e03e8aca881b01f4447440b80fa13ba1fac07d08250f7603e86da871701f439e431780fa1cfa147c07d0dd10a2603e86f6810701f4041425780fa1bd2123c07d0e71077e03e86e282a301f44094107884e1312049ca8d002a005c00683dc81170f3c1ea83970be502060e280968033119c0ec801880ff1634264407d805a02041f3838b00fe206425b807d0c7a189c0458825089611240ef8233007a1ca438181070f322f6c3d880dd02a2024c44b4107899a2212040c07d0c76189c0ef8233048e1e64266893b091a036c394407f898201f431d81df0466107c144407d881e01f4040807f081610341c58107096e2b5c0ef80eb08be14d40208828820f041c1ef82570f8e067e2cb819e84af077c07583e70716022c412844b089a111c60d8ab70a4e20a40cd84eb00820c5c2a885530aaa0a3c3d8845f07ea086439487ed0646206406e80f304ae1e62250c3e70c6211ec23c83db0e0608f428d4107848e1e64266838b081e1034205808100fe01f425084b715ae11dc0ef81068943091c3cc85170941091e29a88290716091c3fe808b104a112c25e8b4b001e1ec2083c0eb00f2117c1438289057a101408389a28a2f0e2c045882509d62fdc3d844a195d20e2e250838b080620a21c5c08b0715128604585310a2e077c23084a10f8e14e41b0852e8a730b8c29c87da894311840ef8517011620942cb82070a6a20a425085b712c514e604588250bf2117446988288a6f11840f284a7050e114438183fe8a6b022c55c4517881e1034205808100fe01f4323864b0a2e20a2298c1e50a4514be55c8828872b0a1c2424391872a0e442e486968a471184264451d88c2183a28bc42f15ad10e620384050872003228ac3910d35144e1e081d70989004609d80108a1b195c444450584861412098c34502610e560f2839483f719445b441d38b3e07ea0c4c18903a5142e1a287788207131c0814007867e001a1c8c1e507211426044858080631b4401845078a3a1b5a0edc51d03b5077628e81dc89d3147428b44e38a3a145200cc5410031137629d801889af14fc00c44cb8a7a0062264c539003113162a1801883ab075400c41d983b200620dfc1bf0031070e0e18018838b071400c44a78a0e00620ebc1d7003112962978018892f14dc00c4481898a006223ac535003111a6298801888cf11a400c446188ce006222ec50d003111162848018885f142c00c442788ba0062201c6c90031072e0e58018839f073c00c43e58daa00621e0c4cb00310bae3678018856b1b1400c429d8d9a00620e8c1d100310a66369801883cb132400c400f8b4a074436586010ad219fc602863306ca073439585ed001e2bd2045c08b0f8e190c016829903ca00c4122c597040e0912018c6c30d9e00c20f2c643005a079414cc44b089a199c33986a91051079604587c70b2e081c0f282458d2e16dc5e941e5805a022c3e38207075e2ad462e8ab08117079404581df0062091422086c30b99091622083a70bf1022e045879905da079400c84bd03be00b4122408b86ce1b44176808a848b109c14e882883cb077c09d844b089200b45d4824505321ff40f28ab10fda199c30b80ff043a127440c8301050e131403c84950806254c24b803d0e520f9433142998da60ad426482eb0f321fb414c81d1172a1ec214cc6d3113109160ef813b096a0a6412282eb8da6075c1754299896a1e6425d88190c8605e4143847717ea222c01a82990182125c39442458ffa2ea40ef824501fe07943f642458a3a0e442178643110a1ca435181df0eaa09121c8c6370cea19dc1ca42458276146c26b8bbf0b560e4423c824480f305e41438078871700b455c429d95721a9c55b86d106ee066c1b383d0851f077c020844b089200b430f82f7093a1fb440c821d0a96270c25388ec83bf151c016859103bd091e25e8afe8333052c2898107033107ee176875a83cb0df435341df889211342bb4145956e2f0c2738b74825b14b429480a5165902be0a98c5280c70aec123866080730c1c3b7403180c600c41868039100e190c0574031825a032401c8063100e00b401887950c3a0c2c3c28679051e16dc52b8b9f0ac904b601c8063100e190c18980af826a08343eb401f88c612f4016842301a206a418781290626217c30c82f9003e02bc49784fb11fe2e5c636895c815f2b0c60040638032018c0d984bd156e02bc09687bd01a21492096c01900c612f401c81b3156e02bc09686431222051409a87a8825b24443dd40af8032018c25e81b3156e00e40f2883f025a))) (q (q (ReplayFast.packedGroup 6 0x384097812b04561ed458b84b3000e040440040c78686239447a88330c8e031c07188b90742025c02c850904a9031e1a188f5018e0f0409f813d00b2070a063c141000e0d0c266813f027a016406381dd195a09420a0c34311ea23840708ca10bfa025c656876c82030d0c0a0810101b6219c09f80ab018d0506419802d0686050408281930eda038c0298143033614241dc8097058608bc615825d0de208d20c9c62f0fbe064c1dc83b505960b141c08160832707840cd819301920c3c189861905f6082c60781fa83270d0c0a1819300b2025a0c9c343181630aa0a0c34304a222e41bb83b50336050402c819284a31db407187c8832723d41d08096818f0c1447a8193012e031c1d08631066d064e0aa88f5012d04de181822b162d04c61698cb28237226c1e08698814f014c6064007832604c4095800704a2096c0538631026e046a128c00703260d0c098812b026e040412886f1046a30ca0c9c59f03250a3e1cb870e832707040c9803b051e22c43228343099a24e45e585eb0c22079a147c10101b60d0c4598645027104c6003834304a201642f1833281c7036c21540078262038c1a18007070a0f4c2f1832f00b209562668140800f038c0988007068618441dd8105066609541484131851e04c2071c3bd045e12740828097099a0f6c080832d04560704071849300760f5c235449d899a0ef4117864508a70d0c02f8140865b13341de822f07b6191411583010686114c0a08bf300b2180c1964453899a0ef411783db04560404084842b81c61db21edc6450686142c0b1813c877b0c041a183bd04ba01642f1859d066604ac2668c0a878f038c3d743858686097409880590e4d0d7610686e083ab07540e1c1c3012d095e22f820f03fa095a18dc47b07b50b76233809685630b2c16281de84af1b342be422d88f60f9c1ed4079846608b403c41fb8dbe145a0fcc4670b0906de0f28461098902e617b830d13d202e43c680f3129212ec58a81f504321eb417b87a7036e049c02188750f520b7c22941b780b602e43c680f312022c541bb87ad05ee0c540cd88750f520d8c1f2808c82670f0444240bb8782286a05cc05b13d21e9c05c82150f5902e61a281d705ee0c3c06489470f520b7c1b183cb0782142c2c2409186fa221a047c4610c09016e32684b709f613f41be838507060bdc047811500b6306c4bf813309ce1384186830f1256008c2d183170e0a035c05d80b880b70bdc02d84fd06fa201c0db809106c621d43f241b780b613f41be8807011e0bdc322830d03ea0b740db85710fa207b61a2877a836f07d40db82dd068a04ec118825e8123016c27e837d100e023c17b8377061a02440dbc2070fa104ce05181b70a5102461a282d8811f0f1c32684fb1836095c32684b709f624fc18d84fd05ee0c541e38c1b12fe04cc051837d0f2a1e3404c81ed012213841bb866907060e14075808e81230fac048873483db18940fc88750f21023e1b285d9011e07b4295819b02de052c04b82b104620d720f6c1ed0b461a2a099c383070a0df427d8133036e26e421581fa8637193425b84fb078e306c18d84fc87df1e345168978878f193425b805b09fa13ec3d180f3093e185c18d8b0085d30ba43d6431b89f603cc1e384a3026713ec18c8383070a2a6424e856b0aea04ca16cc2ed07950a3e16c864484af193425b84fb09fa0c6424e859102660c6c2ba84a283f713ec12b828f081a1d0439985db08b60fbc29581fb01e606da2b8c4fd09f612dc32685708147028c29445958b46177a2b8c2210b2a127409983198c3e0c6424f413382660c8a24ec4fb0c3615c424e413391fa04ca2b8c6150ae22c0202dc4fd06fa0bdc321805b06ce1b44427405b8cf200c4193805a8bef017c266814289fb13ec32684b711fe1abc492831f0556185c24e857509f9028e051852689fb13ec25b88ff0d5e185c337849d07de1cc43b185de88770d8c4eb87a888370f940eb83d287ef13ec1fb421586fa027a102c33f05da08141f283cc840b0f9431e41c1867e087427e4185840a034c42d40658576061420d84250c261d74138806f03820d8c38f86f1006601920c2c3630ea6061410a843b186e1a0c0a9872300d201bc2fb872a88770aec03a8171029e052c3ae80330df200a414f826d087602d404b418586c6311438381850c02059c0a9826d0c5230da104c20915211b5623081cb07821312369c0311849099e34282668afb1a2c30c8615061e157c34880cd08622f52133c83f0afa1f9c13386cf88be1b362df85b916f22c8411f4267907e1b3410387d3107e09ec133457d841a1704366426784ce13943d242678fce0b8c2cf811500be15f43fc834304ce07d422f457d90be03342be46cd92c624c42cb87d3061a0c4c17b80c901a21fe43d284cd0d93017c22a412d8d1a19ac09646038cca178c4f086028d8f167c23084088d8b04ec10e844e8d4f0e2c65a4027804e00941894663839e025a32bc58506b119462cf86a08a1b0264286463d8bc60764003462d808212e2307c647136d0b5e16b860a8bff07140ec80968bd3129c26445cd86fa04721eec4f107ba1d3215ac2b50d3516be23084068a3b167c28e45ab80ba098207ac36301ea0f340ec85848b1300b45c0855905f6188405d830e8a6f1a0c0a98588890b11dc0bc8287090a03ac29b45a5907e) (ReplayFast.packedGroup 6 0x112a125c0350faa04bc1dc819b04020df43f38403036d067601a87d503561f9409783b917d208041be87e706f204b434686910cda16fc1c5844b0a76051620186d50f2104be0d587e5006a1f54100837d0fce04bc16687bf0a0a1e441d882c30c9a2fa42cf832700be051442f89991702092c5e7818c825f00d43ea820106f20dec4f48534825b06ac3f280350faa1ea45bc8be9025a1f9c1be8669111a272444383b5181e13b4050819d081904b60d587e50f5204bc5f48b79025a095c27581ad0a5a1a441dc842d014a150a12bc4c104771184195412f825a06ac3f287a9025e08ec3c8897f0fce095c32e858f0b22165c143810300821efc49c851b0e9504be25a812d006a1f540d587e50f52118419587e706fa04bc4e4432b880610bc264412d8fbe00d43ea812d0c4a18dc340867f0d061f9c02d870303ca121a193c46108061a84190c1d5036d04b63d480350faa06ac3f2812d09d604bc1bb837d0fce100c3ab859104ad04be01a87d503561f94275846103ca19341da819b036e137420184f3136e1f9a096c7df03561f9401a87d5025a0c841d983b5014206745bf812f0a690c8601a87d503561f941bb837d06f60de43f3812f08061efc3ab85050076031c3c8412d835a12dc13a8865077216fc1bc812c85ff16a42d3417f86f60c82089c2f71292230c0bf828903be1c6436e8b81022506ae0188c250f5200d43ea81ab0fce0df4625895112f61e4442f84cd130906ae3218b4f006a1f5432182f70cf216dc4a8824508f21efc21f85910a8e2d044c4412f83561a445f48b79025d04e65d981388347068c27c42bf95e21a242df831684b7188426a868c849700d44f387d4840300d404f87d483f719ac3368246803b0074011824a831b0bfc34a418781e625220a4c40f083d02061f283cf079a07142cc4035806a0e34100403583f61f9c10083af031a1f94018864304b6001c450833f02921e441e987a9030e007c0f28081006a22ca149c597004d06360fd87e70526096c10083af11420cfc23f80070f2216dc016859f05a62f6c3d482bf031a1f7a169c3e50a390afe25d85b70cd22c0427d85d90b46177430484570a4e14ac21a84e103622acc573425b8f7e165c12d42b587ca07440db429383f624ac3f341fb8cfe08040fd87e50cbe301400787a905262f6c3c882e1000e1efa149c6cb0bfe06da12dc971004d07ee10086cb073219cc17284410b22096c62585110b6e2a943df8b5f067e07ea11ac4e708b62f32116c643169d08061a882350fca080418a87d70f2208b414986d30f5203440d38b2112f60c3c189812302522b0c1dc82f9041e24bc04e80ec85270a4c151897b006230943d442938c8619e41d983b906fe069c0d987e712b20ad211ac2010f221efc3eb83150b3e118c127823501fe087414982bf07662b341bb837f0fce0b3e33f81c2857f0b0c1518869110e11843f382a588060d82149c71d045a08043c883010fae14e41dc83b5059e0ddc04e8a6f067908d60168463049e1d8c5f485910a8e009c10781fd0dba1c4c11a85790bb20a4429c85e1077224ac2a882c30b6e11843044291855a0a941d94235844e0aa45ac422d84021e4425a84bd09761f7c23b8665045a129c26f84ad0f5200d432184e50fc908b611682010f220c5425d87df097a1efc242823507be095212dc951177d09562a38591097600b444d820f03fa118c36e872f0e2609461f682178aee085c2bd423589761f7c25e84850a8e1644230859f08ee12d43eb802d0912121c36383ff0c86015c1f587e509ca1ea406e857b004e043c10c81f5161508b6100879109761f7c23b84bd096a1efc016831515161c0c2138489090e032424a85910a8e167c18783ff08c6009c17c83eb041e1b742bb857b0e26085e155822684031efc1a183010fae017c100821d02760eb447d826484031efc02f805309260d0c2c8803b099a08042cf8216804f0c345d88b5f05f20bec013832a842f098c20281f51305080602f834317c6014c249803b04561d2c2cf893883f707d432a41eb8a02102a0f4c22d091107761d181ea83b313cc27d81e505d6148a03cc13b00f1070e201875683270f942ff83d2830f18fc318847b08ee155c19b40818532061c04083d2830f076414c83d2806b00d454a848a82830c041b18c33002707a44664009867e0ccc1e98557030e002400982170ca904fe01e85b4826f255c50940c78b3e031a026c4cd07ce2d6c026412f8b7e1032071c717062d031e02f83c10b5d014e06384c3025e038c0cd8377076a014a097c0c70212114a071c415018d014e06383430cca0424465800700a60afc06380db00a70d0c33281091196001c029876f060a131c4844053860204241a18053027200b433287ef11ca1422063c0c7068604dc06383430eea038c10e812f07be262a097c0c706861df407186f10fbe0d0c095c2e30ef5038e063834301c6252c1d5846b020300ec10e40e38c5618fc182830312761db2063c0e30f6a038426680c70b221b22063c4cd01c61ed407080c70fbe08345f38b5f106229e42db873a818f038406388e106d20aec082876d02da01bc377821304020a54627829281c7001c400883301c60f044bf81ad10620ee432186790062219407c837f02c20b2c19387de81c7038c003880100be040422a40e3818e0414180834301c6)) (q (ReplayFast.packedGroup 6 0x14dc404402983ca118401483e70e0600f43fc89e910be1f4c06484a1091500f611e803d01fe03c41fe86c5089e0c6c3e982190c82165c10382490b5a228a014c1e50052039c189820d08b611ac61b40e781921222014c1e508c21024014823d0c0a18241f282c307722022014c115186e121c244844308f6032401480e70626083403a437b896a12f425d88330a9e0dec41f8417097a12ec419848504ce217c18787bd056a20241898be90ad5105e25e84bb106612142a385910a9e118425a80c901a21ef415a8809036e132424483b9049a129c16184168a9f12ec41984bd090a12d4018883f0aea032406887bd0eee122453c83e7191a0da415d854f07ad15d656084bd006220fc25d8833090a10fc42f830f04aa18642ae868a8ae7118c127817e891b0ebc17b89dd095105fe2468c5b03f502be1bb80ae81ef03dc0bf426588b62aba0eec30106b62fe40ee409b813609922b8c7e9065e12a22b6c5910a8e157c348868b086207ea29bc02d0b22151c29b456b840e07f410785470b2200b417d8a4f0dba1c743b18713002e14de1d983b5177202845d540178ed6089c2bc400d802e003215bc5e50aa211ac30584670cf616cc35c400d802a0034087c10f0f2d07a60f4848a85670adc159829485cf14dc2ab427b887a121a007c2e7001d029e053800e826f09ec09b41418282003a098c131001d04ae095800e801309ec004406580ca003a16bc2d7001d0cc6198800e81eb03d4007456996ba003a2abca73001d0e1e1c3800e8aa31604007454d8c5a003a2a1c737001d133e267800e831f063c00740af815e003a0b6c16d001d022e045800e8a77285c007427d84fa003a239c473001d120e241800e897312e4007408d811a003a295c9cb001d036606c800e864f0c9c00745298e1a003a145c28b001d148e4a1800e8a371ac400745178afe003a28ac68f001d13d627a800e8a27162c00742bb8576003a288c653001d142e464800e8a1327c400745059452003a27ecb1b001d13e6437800e89cb29b400744e38be6003a26fc62f001d1366526800e85ab0b5400744c593e6003a15cc27b057112ce50a800e895b2454007449d84f622b2034c069001d019e033800e850b0a1400742838506003a138c271001d11d613d85d680df01bc007426f84de003a16fc2df001d0bce13d82f285370a6c007407580ea003a039c073001d01b6036800e852f0a5c007429f853e003a235c5cb001d116e2e9800e88af174400742138426003a108c211001d0b8e171800e86df0dbc007436986d2003a229c38d09b111062e28a5903f50aae1c983cc84db09b4007418385560ab446141818306060203ec43f041e16442a38be900fa1a442af89ed0b1901f601684bd087e2fa410781fd05ee12dc2df8701025a01f40c687310b1208941f6866d0d4e0e4221fc591004d035e38280d6803b088400e8994852b0a54007442b82f2040c143805f027601e449c85ea80c7018c00740498f1a03cc3da401d840e007402441ef83de003a20fc34b07a5105e1ef87030abe179c505437b8c8611dc1bd441583721e52207c40f06761e52207c1b90f4a19cc36181b90f4a0e8c35c85d90d7615b418083af005a16442a38579043223b458b8195069a17e4349807b8b3e01ec0fa85aa880b178c1e643bd888a0b921ddc59104010dae4fb800e86ab100c217859a83730d543d1864303721a8c0188c250f1a0dac42740938b92173c04943558cd206e44d48b7b0d1a24ac3c685b704ee003c1dd83bd076a0ddc1be879307de0da415d830118c225f45398075082e0d540ba85830162161a1dec6470762148435643bb89ce191c1d983b9036a148429e85a3183509de1ed866904ee15a414683b883730bac3d183bb001e19a449585b707b60ef43c681b906ee0df43c983ef06d225f418082bb0a6e29cc03a879702ea1bbc23a85828373191c0dc86ac87b719a4607837f110d0ef617587a30d9e24aa1ddc2eb11a61e8a175c67905d62efc2db85d1001e08340f286e0826b04d4007436b8f4a06b41dc80f9076a0dfc1b5800f059605821d5c36b001d0e46324871a85cf0b9c4fa438f88c2144a1c2c017001a00541ec409b83ce026a17ecb7b131e0bf42738abe86f711842f48390851331b4051828886e319fc4aa436385ce003a1b0c3d1065f0d8c007432d874a0d62195c9c5001d0c9e1b1838e8647028c63685d486330dc400742dd81ba1d72154c5bb0b860e2a14cc4f7165d06960d281b50511095e1568572844f0aa4113420b8a9a1a2c52c861904160c32126c1bf0cc5092e32186370cea19dc381848e8403083401341ab80622efa0cec2310eb5064656283190645051626d819109c500d62ff84cb098a117416e40239142167c303400f806a1f5417b830d03ea0c3c0a287e700461f5c4b888a10b3e09343c880d1001e1ea20a2c1450fca190c01a87d500461f5c42f80c9133e1f7c02d829906ce14520ccc42512a1052636e8148828b00d43ea812f85ee1934096c669125616e42df830d139216242ac8bc1048d008e01a87d5004608543f34023825a04bc0a284bd0f2212dc3ef819d02be00d43ea864d10be266401181f512e207f42cf805f0e02063410c826105b617e437d8198828b04bc09682570fbe12ec0a2419d86ee0802097c0350faa06ac3f28be9025e067412584e709c2) (ReplayFast.packedGroup 6 0xf43da864b0a8e15e410c85ed005612dc00586cb0d460ebc17b8593044a088c3d382ed03a61e340248993065201ec04b8177088e0e240d887250246032c36f406d805600f400586cb0cfe0e4c1ba83710d7a1eac319814506b6251c197403d80160e4c33f800b0d961d5c32e86b90bb20e441f58a1101021ecc03b8465007a1e9c48e8aa5113616dc1ef822d0f760edc26084010156003a01ec03d00d9020632e846c80db002c17686cb008204ec60b8081053100f600582ed0cba1b2c0408a11020603bc359850f00ee1ecc1e287bb0eee0cbc01e845b065601b412c829e81df03bc00541038cba0dc400540818726002a01ac59f147100ae005802b0f4e1b2c0f284610ca200d2015c00b0d96040c3dd802b06c60bc42cc83b70b62117402086bc8057090c01587ab00161b2c1c9843b01020f440eb834a82072dac005402b801604dc0aa87a702061eec1de802a82ab197c1cc833f032628d460941038016197c1cc82cf18ca0edc08140ef8cfe03ba09bc00b07321b2c1b182ed0b321e9c22e82e50d7a1eec1db8040802f002c1bb8393136e1ef2005c1370f7a005c46987bb001619e419285b7035504de09b8017064a002a015c6c3005504de00b85b70b8208b43dd402b8c86236c2e48b0c802f002c2a385910c921eb4015813717d205540bf8b7b18b61c5418b838b0e421d840ec89c9123e0c3410381fd0a6e095c00b828d089601f429680a50891076662d8b7b02fe002c2c881d90d0e07862c4802683b32fa400585470b2209e40adc3e10abd05560158be90016151c2c8815502b6157c34884310815056e015815517d216dc2df840b139202bc3de87a70806082a0aac1370016151c2c886490cda1a3426a86210616009a09bc00b0a8e1644324885f061e0c4c5f4861905f20bec48e8207041e2e0436e844d0e26085c1f58137018e1e3209bc00b0f5a217c189830f17d218642b582fb17021c7429b841307b61a2c2ae820704aa024629c881080430c241ac835b04da056c0aa809709f205b4036829e8017002c00dc20d00360c34189861d01922f5c3dd867900621a5c2db85cf0b9215943d983df026d006e3218bd70f75002e0ec802d0042002c31386430f762fa418689990c32247c3d5868b086a009c2c785970f4e155410e84950f7a02143da85d90d522c040f5400b805600840058685061a266418986190f56032434584830b6e006c245848f07be2ec42cb87a705c61cd41fd81e50a96141a00dc6190d1616dc23c831b0f66006c1f48073149e110c0bf8426805707bc3dd40218f5a008404886430f7600ac0f087aa812307fc3d5802b026a1eea015c7ad10be00840168091013e1ef41bb837903fa0924015817e83ff00843d681e18f4e08740fa813b05c6097c1a1878d08c62e043b1820f03fa07bc3dd8be90ae607843de83a3059d0786016866907b624ac4e485df058e05420ecc0ff046900ae38a8b8104520632010c2431239002e00587a7004207d414940218f5a002c3d38307046607840ec81ff155221e41648a8913ae0bec1bb87ab046e07cc0158269069a09fc08a802083b3002c183823304de07cc11b87ab123a2662005c7ad0276154c3de82b50f560fe42ec800b08e600b40ec861910e9076658086a903b2140429f87ba801704ec3d682b50f560fe42ec8233095e03fc2a987bd001600b43da847708e615143dd82770a7e272433482c789a61aa215ac553042a1ef2041c6690c8e0f6c4e483810a7a020c26987670bbe1aa211ac2350f550ab623b83a882070e4c33f829d0bfe1aec15684c480f304ec02f8079020617aa156c45d09c50aae140826d07e10a663ab84ab0cfa1eca124c40300821d5c25586bd0cfa1ecc22e845b084e0b5a11ac1bb02f21ef405c87b484170b8c28e41df87ca0e3a0c3c5c707ea1d7a093c33f066d044e01684bd0936049c0a384f705320ab414480a301061b7429787670226088c2ef4127848e293c01684bd09360e2c51d8288820318ac53140f185aa0c0420c40e7828e13dc636852e815f247c43540658c860e1a01ec32f055500a601480af03521ef40d98809007a20fc5eb8064815f00f441f8029033602bc40481a70f7a2f5c64682bb06d214ac16e40af8052066c021c3e5036d0046176833f002100f601486d30f7a06a40d38895033606da014c029007a15cc41f403d80520dec36987bd01a200f42928808807b1b4c3de803d0fa6034442f841d0ff100f6014837b0b4a2dec01e8809077221a416382cd13be1d440ef8745046900f62318bdb0f7a00f4069806504162e3c52c8441089900f618981ff00c900a6016811508c200f40148493090a16442a38463004e07d410381fd041e08343e986dd05c61cbc38983ed0aee15ec10b85d904320c54306825f07ca0d2201ec58f0b3e08e43e9402983ca00a441f80311896115c2db835c805300a40f28461007a03240688a79024a1ef415a8809076a2f5c057403d86f6217c3fc8313025207d4103820d00861f4c171840702020982014c83303ca11841bd803d0052188c07887030812039c55540f188c208f42278219030e1fe410e87d30b2e081c5af82490b6e228a01ec83303ca11841bd802d007616442a3840707fe010c1ef87031136168410381fd041e08342318129024e1f4c1e186df0dba11ac17180f30ed21c7438982d3002e)))) (q (q (ReplayFast.packedGroup 6 0x6a006c037001a083402582eb010e12d425d8831090a31c44ec889a810f00dc63880c900960bac106800d010e20c4240848907be226c2424087806e31c40698875149e021c1d983b503420ac2043c03718e2034c006804b05d621d452782f90c3e251c3fb802d06ee021c1dc81af022e104c24f801b120613cc2018ae4810f0b2c16282b101da05f2025c037097a21d417c8c7101a606cc23183b507720b24165820d013a021c36c817b0dd6012a01bc123013a002c0068037097a149406480a706d214a2053c1b307720ed41bb82c303de0034005867f024213f41b4899900de07d4285829e806f003409181ef013a002c08a867f06d20aec09f81330aae1ebc295824d074a029c315803682470274005800d024e07bc1b482bb026604dc3d7806f0a5604e412684ad0102048a093c01b03660ed41bb837d03de048625e800b0fee14941b482bb0602032428a81370f5e04e40938358813b069c1dc80d118e204a425d84bd034e03441758153003614c42e6830f076a0be417d82a3070214d404e83130242083c4974129834e03444bd82a302522b0c04e816082a712d425d800d047620c20a8c643066104fe15d852901ba0394210413d80160fbc2944127857604cc09b87af02720d4c1a78126827318940f8413786120b9a099c0e501ba1eba093c51b0a762b7206ac0d5019a1502043c30d05f2293c36e86f305620ee41d981b5034a0a9c5704067810e05b40338213053d047e18f82a1034904761b4800a821f19fc00d40a784da0cb2048c2e30276029a03bc271027d00f6214842d0acd0066201801a801b00b42b9800d007a00642dc85bf08c6093c189830d004e247c3b181fb048e047c2c8809109a60ee435482c300ee006a01ec573007a003425d868b0cce19a400d835503860ddc1d1811d0fe1024614885de807b1a2c30c830f0196093c2b64019840e003425d802d0b7e16e42ac855d08c600643e58485049e08fc12a81fb05ee096a00cc02d0ab6118c2ac85b90b7e16dc006846103fa083c103820d09760b8c2cf820b0c12100c2ec801b0cd20f6c2e686ab13921aa41c08cab09a615e4281400d801a0c3c00c803c801b2fa45eb81150c32247c34585b70b7e024418980d108161344269810f003610fc20180410aa2182c21384830019043e016868b0d520f6c231824f0ec610fc2ca40918c321a2c48f82f917d2118c107830b049e054426884d3021e006c1ed860f0122104a087c6190d16081c2db82f717d22f5c35184030ad606ec020854d056e15443058427155d00660168be917ae118c0af830d0652043c30a86690cda006c0938691081610c42af85910032154403b412783fa0542087cbe90d1a1a2c2df85591782102a01bc2bb06d200dc33f8bc5021e14ac1268497094a09b450686ba82471f444f487f6823710bc00d411986ca002a083c4cd0855040e31c899c8203034401540ef82ea002a070c669160103660a9800a818b0cfc30140bb84da17fc04640b981fe147c58440b188c2183203fc42700fe041a055c2e90f850206109851680f7251c3e040798b32106a03bc461054901b6263805f0b3e11440bc828700da11f421c40738396002a038c48900c70384005403785760da4031866106360394037852b0912093401b82b2805f0dbc005401b803600ba014c1f70436216c08c894880370f24038883f0052099c00581cb0036217c0648267128e3234005407180522aec33c801b128e150a036c17900f101661b6800a8093016409c4029805220fc321801b05ee21d409a402984ce002c070802910120d140e485f6805300a4133800b022a03842b4801b04ce002c17b8999061e083c0fe8701057610da014c2fd0037006c3e987f900521e941a18049107e017c5f1826700162f5c070856909be1d72024c02f0c86006c3e987f9000e202402480310da6002c432837706020eb41dd8386809300a43d2804900da19e432183ab066203640cc8c3708f2006c3e987f909be0f040998a30809300a43d28c710192083400d87d30ff20d0c1e0811b009203fc615406d805e20fc00d87d30ff20d0c133800b0396038405d404983aa050c09e805902c500f6068800a8037006c017c0290f49006e00d8115040e165c0388bb080571b4c005401b84ce20fc0188c8104ce20fc00d83aa80430744005401b80362f5c41f401b8c8600c433c824480331644020400b80161e9c48e8292802f0f942ff800e801700ac3de8049007a19a434585b700360064312862b002e0d6413885050202002c1938363005e0a7c010876500ce01cc0ac8096805f0064312801b0092005c28281010c4618ac00581f504260c343b2848d018a049a00cc00b00360d8c01587bd009200f41a887a7002e00643d5820503820cfc00384b305b205040c4822f03b600bc05480b118fa0a7c1298608803300ac3de80b90f6a130401587bd05ee02e416887b4802f00ac3de8049007a191c005838d0b0a005c3d584f301721ed403683e509020062036c00b0b0a02641c687ab00561ef4024803d0c8e005c0c0866906ee1aac0c184ee809300ac3de800b06ce0cbc46987ba807b002c3dd86d10c861a6c00587bb0da21a9444f402b80da01042c885d9007a1ed432585470af2086400583930cfe00ac3d5865f18660f141a0833f0f7607743bb832e805701b402085910bb2) (q (ReplayFast.packedGroup 6 0x163c2c880410161077610281dd042e035612c845f03fa083c5bc8be90a820354460421b90be09644cc80cd17022de45f48246840b085c10d825705c2081212bc25705d627a412dc7f704b600640bb832084b700640c9425989da09aa12bc2e1042d095628580370991085e0e783510f8600343c74205801a06fe17587a2836f00640db846103ca06fc0e584c9012e00dc0bb81d105ae116c54641dd85d61f420e7c073036700640db4193821e0772062c10f0365029e0598123014e03ba044c10f031e073a004c007067e0c041c6813105da0f9410b8193057a0224062800882630cfc003838d065e08f400985fe82070cfc0d08103026218440d28111821e0812081c17903420cfc0038137038a17fc11788b3066a040c182820502360442129c2df01e9093e1a08079020a23a2126c0630bed010e010804283b30c040ec424985da04ec027c1a1009d01261bb8049030109060b184b282cb07240de8097021e1414136812306ae0c240b38165125a1bc414a4183879e060c271423d85be0cfc1e5400b8296002a11dc1331576150a0d9c307036508e60ac81a7034a01e211bc5d90b2601020a2c10f034e06ac09c8144846b01d407741eb8e56052c04b404f8082183460b8467009d022e04581bd0392138c20241898392025a059c10f031202ca091c10f031e048a075c11d07420e7c0f58096816704740a5835a814f01a404b4077814e01dc02640a7847a114411a880101d6201c17580a70b9200c402d87e9015a02cc34e4077925616dc11e88d300ed08d65eb84828467126c1914231896e2c12116c179026e06aa027c15300820604027819c80a7192c32680530fed08ae00687a281d303cc0748221055a20c20f9c06f01ca084c171829506a605ca0f6c041035506e6178815907a506760208159035504c60bc81a107a5037e03780df01dd048e13683588243001c19f87a30962108a07bc00d100d02760ce864480270c0411780131855024e0268027100e083410781fd05be024c17b82fb065e1fdc3738007067e048c1c6822f0e661e8c1e585ff003e03da049c807041a0b7c0fe81f5061e032404987a301a20f0c04e873302420cfc3fb813100b620c42608a7903360a54138817309120364381419b813a01a403785850a0a1ebc184814f0e5504c604e81e5004229e4077816f024a06cc037814f0f5d0486106809d061e032416f80f70042042607783cb00d2161207bc20d013a0b7c0fa802d0b3e097c10c80f7037a0f2c1bb839711861fda07bc2190cb6195411887f70a8e15ec02d83ec81430f541e681c90b09024e0f68806809b024c00687a3014208543fb82390fa2014c249810901ee00ec1a18027099a017c0fa820d17c604c426f83c70f5e2f1c0268096821300343d180a1042a1fdc11c87d106860ed40cd8867004e17dc0fa820d03e60f1a050c00d0f46165c2c887d1014203de1bb837d0fee0c041d640a18b2e1f442c883af001a1e8c036883100be191c1da83b30586028429987f705ee014407b89470a6903e632180590d35024e04982ea817b190c0318959017a148a049c093001a06e2049c3af099a024c0d680f9024208ac23b805308de199408483bb076a0ddc27a422b875e13340498121042a190c29887c1020e0eec09a4121875e133404980f9024208543f8412181f2014c29887ca81f306b41dc80f910ca04841bf8160812719e4321806311560164049869e844b21941754223840610fa10dc3510f85077609b81dc8303060c0c08096842f167c23083e51125081609b8179035d013e0a98635028204fc1c2804e82af05ec0d54015802a055c5124195855a06541ca41ff867e0bb423f41d384de074c0d941fb85d6201a0fbc45904560d0c5aa805f0b3e098a0f9c22b099a017c289825d020a2f2c2de83328187010435f40398bde030c01c41f180d203ba047c0eb011d002e005828506ad02ce059860705060abc17941eb80d2018c07741dd82c606aa0d9c11d04de03b406c835e832b06540d941db81b205ba0ecc1630759074e31a81f283a311ac16b41cf82ee06aa0e6c461036e167c264818b006e17e44d3870282e30064020860482bf057c0ed415d82be0572005c171001505ce0b9800a82df05bc00541bf837e002a0e5c1cf001506f60de800a80d301a4005406f80de002a06fc0df00150396072800a82cb059400541c9839a002a0e3c1c70015070e0e4800a83770dcc00540dd81ba002a035c06b001501d603a800a829b0534005414b8296002a0b3c1670015053e0a7800a836b1a8c28341b38d4613a200dc6c1003506c635b801a835f1aec00d41ab8d72006a0d3c6bd0035069622e801a83430a7400d41918482006a0c7c3a5003506261d3801a83070e7400d41818736006a0bec50f003505ee1c9801a82f30e6400d41778bda006a0bac5e500350106020801a82db1ad400d41638746006a0acc6cb00350556361801a82a706ec00d41418cfa006a09fc67b003504e632e801a826f197c00d41338ce6006a096c49b051104a6323812c810f196404341278c8e1aa207bc3830be1007e006801e80a3196407b404d80a20132091c38d0281048625b83f6822f19a435540778d0201da01ac2ef006903b6183818e81a70d0414740ad81fe1b12053c5c90159027618c8b38810f12ec0798190809709340054037888a) (ReplayFast.packedGroup 6 0x1234186405186760012027cbc70c22027201ac3cd07aa07240c0401b80360014007804f0eee1e8c0878519023201442cc80350296257a028c15902f6043c08c803907a218cc46681c906b205140f582730571013e002801b009e146405389470f25013e106804f02020c4a027c1bb075e029c027403982b2043c0bd811901120f440d7818b0311006e11180050036056403d813701120d040bc81370c8a06e405f8096806b123443a401b800a017c1a2800705da05642cf877b013607d40bb87470c0d001601c801b000a00d428c8794806b018402f8039000a083401a88070b82251c3f481f7099a24c422a403580c204cc0aa805102a6010405a80350362065c0c7809680a3164410080048073001403080510072014a028c01b000a0554099822506ee0eec05a401b803604cc0aa80f88037001400d805100a72f5c115405180c2001401ccbd70776251c0ec87f6803700145eb8806800b01940024019829a05ba002c039001a00e4030800f00321e8c00287f70686006c2c8802703ea04aa00dc343026e01041fe821d012202543d7400585c61e8c02b801b0b22151c3d1805305ee266442f809f03ea083c0fe80cd06f21b7c00287630e16017c2cf82610432252407d857b0af2126417f85e0803701040a981ad05ee041c41884b707720144432837706f2043c0b08bb50035015e17187a300a6266442f81f5041e07f4380818d00be2f4200cc03900c2003c02b806b0032164402081530b1e01743c9821d01860214313863b07de1cd202ec2e3062a0d240bf802d10be26640fa8b81042e097a00cc06b00c6047402e801880af035405d805700f31a1c0f0817e80af02ec2db82e3123e0c340fa8057023a01e414f83090159015e05d85bf0b72090c016891f061a07f410789c716f605fc1c58701013e112c38a818d06f2112402b8229014a01f429640bb92c61a44345820f09ce138430a866b02b502b603480b080f3031408e829f00d201bc05883010ee501760f985ee80af0ec408f403980c2003c01c880717b604542cf805700ba1fa41a482f7168e0c3202ec11d021e0904180807901622a34381806908b62c7a02bc0c500ba015c18e80b08073201c06a80390f29023e0f386f080730474031801903e600e2030c0ad0f860184099800f011e055407c83bb197a02d2032c15500c902d60a981ec815b0184099864302aa0912053c137081d023e0f7806080f3058c03c40198032029a043c00d0f85018604380f700c1021e030800d00c2003c5ed80aa80c30d443e8878f01aa0182035c2750ab6117a030c06b00c208342e084cd0dc10186087816306020474030807981b20d6a035c7c1068e251c0628063099a01ac315863f061224ec3ac406b80322e4c0584061823a018c0b183010966006411a8aae804b165c10389630b7216fc435831317622dec17d891f004a0c5c27580d68033071c0584017812e268c05a400f801e00641b3800f0032068409988a8801f00640078103002e1fdc4a380610032003c0d0825280c3005c3fb8019001e0d143d1808f172a06844a3803785be05c200bc00f0032040c047800f003209240d080170eee094a00bc1a105da00dc1a280170b82018200bc10f03420cbc05d808d06b207143198205002d01861928248809f251c2544037804204641e840178342043c19780bb06b20d5c184815c801f00640d08017001e04443e881a10fee05ec11b81a6801f005c00c800f00f21f44279811b1062013c3fb8179026e00dc0d282030342043c0c98089033a05d404b886311362b54248806b0b6e0f7c58f404f8b2e192c25d80f3010e128c24f82210c3611c443082a900c1005e00c81a1001e170400b89470f8205e4106804f034e24c4020404f834a16645af858f0b22013a00bc8f7001f00640d080ad001e023c0d38177002d003e00c81a101a6003c01b81a5034217fc234817705ae074413240d3806e06940d0818102da119c1b581d1155d02b603c8019034202b4088801900f202b40d08179034a138c19c8170815b045400c81a1011e02b40d381770bfe0d8c20f40ad822a06840d2803709c6107c2ff8469015a05dc16b81d108b62a7a056c1a1034a138c0b882070be9023e0bd801880f300640d080ad011e06fc3fb81d702f20d0403c83d2811f048c04788f70f1d023e056801901a6023c3e0407980f208e40d285fb09ad034e47b8122817f041406980bf06061c42091c0ad00320684091879302f206440e285ff02ee08b40d386250c6e050409f84a508d2121c50f843d05ad064600c81a102f2003a0b8c021005e0f42091c01902f6075c0d083c10996075c0d081a509c60d82059c153027e06440d540ad803227a43c781d70365023e0bc8137049d01fe1a0808a80330bac03f800d03ba02cc3d181710f26048c09b8be70eee163c020821d015a006404281e5011e189c31d827b08e9048e06a83ef060204740588069024505c64a380b30f4603540ee80b300320fbc0f2820b039a1222059c0b304b603540e740b3928e07740b88019016505c610d81ce8247072c07740b385c60f0423082550a3902c608e80b30246025a03fc01905d606dc40385c10476077410681e516be24c42c780b1015a11840b882db00fe11d211dc7e9128e06da10bc219031906de0db823b100d081601b81ae836f03540db40b18032))) (q (q (ReplayFast.packedGroup 6 0x6e007802f075e006c2544033800a0024334800f12822bc42df8112803b11cc04084be803300bc0de81c909c6161404b826d00720a6a003c0070096001c007803a800f003c01780070d0a006433c8643008100660198007800e151c007802f0086164400e878f05be0fbc01a8019037a072404b858504da0d5c0b38508806b0b7c017842508d61a041388035052e0a6c10980690f2e0c2432b4043800e0014327800f005e00240e18063003a010c02d801b05ee1f44418834509ca130c1bb8a028087003c0178168803b001c007802f075e00742544007800e010c025c00f07de003c017838d096600640de81c909c6025c01b84ad04da18dc34184d9143d010e00780f08083054434f8199027a287a019c00f00c6190c266824b017a07a2003c00f0066001c3c783ef001e0b7c0178483003206f40e480970b0a0aaa00cc235009605ba003c00f006600bc1d784a9000a002402d800700321f2a003c00f038600bc0318009000e0012019c03300821e7423b8243001e00bc1f7834b06c6120c0508043037a07241df8097006e09b41ab84d90097036450f4043805e0422020c1c30066003c0178009000a27a43f88063000d00ce0048005001e00bc02d879300c6070c0b780df029e00ca01dc1c305a900de017862b0c4a0c9c0f5400b805e002c271401780ea005a015c681005500260f28009040e2d4c0cf40358d0203b2019c56f0ee500ae31286370d062882013c92b000900860778235002f2fbc0cd401581ba03943d74009804200141d780150b2201dc00b81e50012003c013806300e201cc08e81db0e05009e01b8004802b008400a801703ca0024002800f01aa24ac0948215004e01c403985b90b7e0bec3e0823f07c6047407584d109662aba010c0150f86002406a8042802f00543c78087002a003c1b183e5002e003c1a580f4802f0f940078363001203541c68170802b003c00282e30042191c01583c1006611842cf805f018e1b1c1f583df07c60f9c01a827d07ae036c03b83851156049453c83f3002a075464484dd002e136c14540358a8e164444d81f512d20982019c02b0782003c17183430b3e017c0958be3011e1b1a015c009000a0084015802d001a1052015c005004210540068009004200cc18a859f03ca118400782e3100200d410e830108e6035408e802b0a220ddc3b780b90182053c53c835a806f291422f4035800a191c33485470b2200ec1ff83df1136157c2db85b90b7e18242ec81170af21aa40f1850101c6089a019c4850b22151c332859f03ca11840028647001e0b8c06a8301023a00ac1bb84b300660fac2bd8219067a144408583d90422074a015c0050c8e19a400781170d5a176427984dd009608bc015403383ca2e741ff84a70e0500b6002812f0fd100ae1cf826d05810086004802107ca0d14007800505c6075c1e98377005a0f043348a230995008600483e50056003c06a8037005e00841f781f10b0900ae1d7800f005604c400780d50ae100ae002864707ca003c5ca803700420ddc4db84f303f2135a004c2eb000a01340fd87d103be0bac3d182eb00121fdc5ca8042803704bc0024019868a070c126400f800a234c00c800f003614640df4019800a234c00c401b801e006c4bf800480370014007801900360cec00fc01f0f45006e00f84148033006410680270b1e16442cb833b0fa2017c26682ed068a013c24e80330ef5006610680270b22165c00c401380260102007c00511a6006c00740298c8e0bdc01481850291001e0ca80070729006e2cb8200801f006c002804d128e00ac19d800f03821f42015c005009a00ac403401b8b220014106801b126216dc01a804981261f4201ac1bb0da21a7200dc005009a201c49880310b6e016434e4019800a01343e1813b128e1fa410e80ff068621b44a6400f8fee06ec254400789b605ba002c035000a001c5ed800e800b00d400d8019000900e60b383568033056402481bd0392025c0bb819306c6045400c4035800e006c002800f0072014410389d1005e05641b1803480a300e4003824300360014028834b01aa00bc18080b100d207241f780ee80a300e4007800700a213ac0574051807200141a0820700a500762cb801c8073001c06a801b000a01440ac803880a3001400d80510f1e0b7c19f801982f600bc0ac801880a3006c00281c3009300bc0ac836302f60f4201cc02f007200d416f878e807300d40e18182800f006c002800f00a2001c01c8597040e012425e81a901a20192024c2430f46043c19789e90fee04dc1a0845301e100e602887d1000e006c002800f007212f4068804903ea043c0bd832f02b2034408a87d105be0f341e8833f0fee30e44188139035e062c0be815f0a1602a414f404990b601aa01cc005003601440ac87d10f460d14267400786a2001c0ac8004800f001400d80510fa2001c02481530fa20b7c01c404985be00bc01a833f0fee0bdc3d1832900c200660b2808c800f00140ac8051000a006c03180070fa2012402b8063005e070c11a80b307a22b5400c84e2809301743fb8597022a0072003c1c3005e001c1a284e500921fda035c7f7026e0482032cbeb145e0c44067861d05f2158a030c3770a1a060202ec02f00fd015e0bd8004809f017c09d804f028501060de81888037006c0a9800502b20104087815680a7) (ReplayFast.packedGroup 5 0x2c00080070006001400a800d082a00442c8855b01fe002400680250b7e16e4002888706ee020c18689c901320bd42ce8020802b000c2db8001000e005c00480ab000a06d400a4017801e000400480ab000a06d425c85d90502000400480ab000e0014323800f01c2200408e830108e6045c1bb851f021a042c033876e8007000400780050006004e34289590c860134018880c8007004c000800700061644008c011000900562df85b90b6e00143238009001e008c2ec83910dfe306a001c0090002000c00380250002000c00682e88007000c009c0010017009c00340038002001c0028003082a002c008c01d1391002e2db855b1906001c0028009036a003c25c85d901c2266403687f0800f0014026880680070004006802c80030cec0038009001e001432384bd000600442cb82070002011c0058aa5113610cc00984110ce213dc2e386fd0259004e55285470012003c0028c5f0936061c2ed8b01043d002e00480110b2e001c001801b097a00141038001008e191c18a83af0026002c33881a301cd004e2cb8009097a001401e8527046213cc009400b8022165c0038003001e001410380010c8e317c00a85490ac216dc2d186ab06ee002a00ac38b001212f40028647025a13cc27d8013872a20c2000c0030036004400383150026001400482070b2e01545f584bd09e20f743a785490cde1c242b085a3024e2c0427f8521000205aa009c0050012000c007864709a2051c1bb850b001700bc00b801901de002c00a826f053500460038003001e006c08a80130fa1000e0028669000e002425e864700360c541d780030b2e081c5f580110d122bc424d8047006616fc073840d15be0a8410440118b2e081c00e8b5e8003000402280fc800700143348007001212f4323801b062a0ebc0088037093600a400184f70146039a001c0050012001c32385910cd20ebc01b86890b7e16dc578800f06c612f401782bf048e0e2c38b8731025a13ec0018033149e02dc065831103ea00d2014c029000d000e2a3800304a100de00285910cd21a2c00ec079001100460028009000e19a425e8647003600443448af10b7e00a400e4035853e0a5c037826f0eb100760048005003a08ca014c115001e004a008c005000e006c008892b0043002427384e1000a19a432385b912520076004800509e613ec1ca87ca8023002425e800f005e0cfc04581ff0022178c1df80c903e1004e19f802f071a004c11e401b800e002400284bd00361fdc00e8597040e2fac0148b8901d200fa00ec01b000a1f4400e85910125007600d87d1001e00bc00b8473002a00840b981bd0392053c04b80370039)) (q (ReplayFast.packedGroup 2 0x190c005401181aa0002006c001001e0034103845f002207bc3fb401193d20036001833b00020024002800d12fe1fda006c009000a0004006859112fe0122006c0050012000464980050012016c000810712fe20c2001c0030c86000c005c00f0269000e0008005001225fc00f40018002003c00280130002) (ReplayFast.packedGroup 1 0x60024002800112fe0132001c00300160014000800912fe001a001c00d0006003c266832f05aa191401584ac801b003400888070017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292856 : (runProg 6 (evenMask 217) (s2292856,get4 s2292856 0) p2292856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h3 h26 h28 h30 h33 h50 h58 h60 h64 h90 h93 h100 h106 h110 h120 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u114 := (R u50 Z2541 50)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2292856 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4071,(R u1 Z5 1),(R u1 Z5 1)⟩,Z876,(R u100 Z1866 100),(R u120 Z2903 120)⟩,⟨(R u7 Z316 7),(R (R Z1098 u30 30) u150 150),(R u121 Z2109 121),(R u121 (R u93 Z3149 93) 121)⟩,⟨Z522,(R u121 (R u93 Z1274 93) 121),Z2394,Z3412⟩,⟨(R u7 Z723 7),Z1563,Z2639,Z3920⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4122,(R u1 Z40 1),(R u1 Z40 1)⟩,Z926,(R u101 Z1898 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u7 Z342 7),(R u7 Z1135 7),(R Z2194 u171 171),(R Z3210 u110 110)⟩,⟨(R (R Z567 u28 28) u140 140),(R (R Z1364 u28 28) u155 155),Z2439,Z3551⟩,⟨Z764,(R u93 Z1591 93),Z2700,Z3955⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z969,(R u101 Z1941 101),(R u121 Z2945 121)⟩,⟨(R u65 Z415 65),Z1177,(R u106 (R u100 Z2251 100) 106),Z3263⟩,⟨Z597,Z1426,Z2486,Z3689⟩,⟨Z790,Z1646,(R u50 Z2771 50),Z3982⟩⟩,⟨⟨(R Z269 u5 5),Z1019,(R u100 Z2050 100),(R u121 Z3039 121)⟩,⟨(R u106 Z479 106),Z1220,Z2332,Z3322⟩,⟨(R (R Z675 u30 30) u142 142),(R u93 Z1499 93),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3820⟩,⟨Z811,(R (R (R Z1734 u33 33) u36 36) u42 42),(R Z2830 u56 56),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4078,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u50 Z880 50),(R u100 Z1870 100),(R u120 Z2908 120)⟩,⟨(R u71 Z321 71),Z1109,(R (R u106 Z2165 106) u110 110),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z529,(R u121 (R u93 Z1280 93) 121),Z2411,Z3425⟩,⟨(R u71 Z739 71),(R Z1577 u29 29),Z2644,Z3936⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4130,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z940 u3 3),(R u37 Z1906 37),(R u121 Z2933 121)⟩,⟨(R u71 Z362 71),(R u7 Z1146 7),Z2217,(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R Z572 u28 28) u140 140),Z1374,(R (R Z2458 u64 64) u176 176),Z3613⟩,⟨Z771,Z1597,(R u37 Z2714 37),Z3961⟩⟩,⟨⟨(R (R Z163 u3 3) u36 36),(R (R Z992 u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z440,Z1193,(R u106 (R u100 Z2260 100) 106),(R u120 Z3298 120)⟩,⟨Z626,(R (R Z1443 u90 90) u124 124),(R u57 (R u50 Z2493 50) 57),Z3701⟩,⟨Z796,Z1652,(R u120 Z2781 120),Z3989⟩⟩,⟨⟨Z287,Z1023,(R u100 Z2055 100),(R u57 Z3106 57)⟩,⟨Z493,(R u120 Z1224 120),Z2344,Z3328⟩,⟨Z683,(R u93 Z1534 93),Z2594,Z3825⟩,⟨(R u65 Z843 65),(R u106 Z1756 106),(R u120 Z2837 120),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4090,(R u65 Z26 65),(R u65 Z26 65)⟩,Z891,(R u37 Z1885 37),(R u57 Z2919 57)⟩,⟨(R u71 Z330 71),Z1119,(R (R u106 Z2169 106) u110 110),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z541,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2424,Z3469⟩,⟨(R u71 Z746 71),(R u93 Z1582 93),(R u60 (R u50 Z2649 50) 60),Z3941⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4145,(R u65 Z68 65),(R u65 Z68 65)⟩,Z950,(R u37 Z1910 37),(R u121 Z2937 121)⟩,⟨(R u71 Z369 71),(R u71 Z1161 71),Z2221,(R (R Z3236 u64 64) u191 191)⟩,⟨Z577,Z1387,Z2470,Z3645⟩,⟨Z776,Z1614,(R u101 Z2742 101),Z3969⟩⟩,⟨⟨(R u100 Z180 100),Z999,(R u101 (R u71 Z1997 71) 101),(R u57 Z3011 57)⟩,⟨(R u26 Z452 26),(R Z1206 u56 56),Z2276,(R u120 Z3305 120)⟩,⟨Z632,(R u93 Z1489 93),(R u121 Z2525 121),Z3746⟩,⟨Z800,Z1656,(R u120 Z2794 120),Z3997⟩⟩,⟨⟨Z291,(R u93 Z1058 93),(R u57 Z2076 57),(R u57 Z3117 57)⟩,⟨Z500,(R u120 Z1228 120),(R Z2354 u42 42),Z3372⟩,⟨(R Z702 u110 110),Z1541,Z2606,Z3896⟩,⟨(R u65 Z856 65),(R u100 Z1799 100),Z2850,Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4116,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z917,(R u101 Z1891 101),(R u57 Z2925 57)⟩,⟨Z334,Z1125,Z2185,Z3206⟩,⟨Z548,Z1353,Z2433,Z3519⟩,⟨Z754,Z1586,(R u120 (R u100 Z2679 100) 120),Z3949⟩⟩,⟨⟨⟨Z87,Z4152,Z87,Z87⟩,Z961,(R u101 Z1932 101),(R u121 Z2941 121)⟩,⟨(R u1 Z389 1),(R u71 Z1171 71),Z2230,Z3259⟩,⟨Z593,Z1391,(R Z2482 u110 110),Z3665⟩,⟨Z780,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u50 Z2758 50),Z3975⟩⟩,⟨⟨Z184,Z1011,Z2026,(R u57 Z3015 57)⟩,⟨Z467,Z1213,(R u101 Z2316 101),Z3317⟩,⟨(R u93 Z641 93),(R u93 Z1495 93),(R u50 Z2548 50),Z3756⟩,⟨Z804,(R u101 (R u65 Z1698 65) 101),Z2806,Z4004⟩⟩,⟨⟨(R Z296 u69 69),(R Z1072 u69 69),(R u121 (R u106 Z2096 106) 121),(R u121 (R u93 Z3138 93) 121)⟩,⟨(R Z514 u3 3),(R u57 (R u26 Z1244 26) 57),Z2386,Z3385⟩,⟨(R u7 Z710 7),Z1558,(R Z2616 u179 179),Z3906⟩,⟨(R u50 Z868 50),(R u100 Z1852 100),(R u120 Z2893 120),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4072,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u50 Z877 50),(R u100 Z1867 100),(R u120 Z2904 120)⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1104,(R u106 Z2157 106),(R u121 (R u93 Z3150 93) 121)⟩,⟨Z523,(R u121 Z1276 121),Z2404,Z3415⟩,⟨(R u7 Z725 7),Z1571,Z2641,Z3924⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4123,(R u1 Z43 1),(R u1 Z43 1)⟩,Z932,(R u101 Z1899 101),(R u121 Z2930 121)⟩,⟨(R u7 Z343 7),(R u7 Z1137 7),(R Z2195 u171 171),Z3211⟩,⟨(R (R Z569 u28 28) u140 140),(R (R Z1365 u28 28) u155 155),Z2442,Z3608⟩,⟨Z765,(R u93 Z1592 93),(R u37 Z2703 37),Z3958⟩⟩,⟨⟨Z141,Z970,(R Z1957 u110 110),(R u121 (R u106 Z2978 106) 121)⟩,⟨(R u65 Z421 65),Z1182,(R u106 Z2253 106),(R u120 Z3292 120)⟩,⟨Z598,Z1428,(R Z2487 u110 110),Z3690⟩,⟨Z791,Z1647,(R u50 Z2772 50),Z3984⟩⟩,⟨⟨(R Z270 u5 5),Z1020,(R u120 Z2051 120),(R u121 Z3040 121)⟩,⟨(R u106 Z481 106),(R u120 Z1221 120),Z2333,Z3323⟩,⟨(R (R Z676 u30 30) u142 142),(R u93 Z1528 93),(R (R (R u50 Z2565 50) u58 58) u178 178),Z3821⟩,⟨(R u1 Z814 1),(R u106 (R u100 Z1749 100) 106),(R u120 Z2833 120),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4083,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u26 Z881 26),(R u37 Z1873 37),(R u120 Z2909 120)⟩,⟨(R u71 Z322 71),Z1110,(R (R u106 Z2166 106) u110 110),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z535,(R u26 Z1296 26),Z2414,Z3427⟩,⟨(R u71 Z740 71),(R Z1579 u29 29),Z2645,Z3938⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4131,(R u65 Z64 65),(R u65 Z64 65)⟩,Z945,(R u37 Z1907 37),(R u121 Z2934 121)⟩,⟨(R u71 Z365 71),(R u7 Z1148 7),Z2218,(R (R Z3233 u64 64) u191 191)⟩,⟨Z574,Z1377,(R (R Z2460 u64 64) u176 176),Z3632⟩,⟨Z772,Z1598,(R u101 Z2729 101),Z3963⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),(R (R Z994 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u26 Z443 26),Z1196,(R u106 Z2262 106),(R u120 Z3299 120)⟩,⟨(R u93 Z628 93),(R (R Z1444 u90 90) u124 124),(R u57 (R u50 Z2497 50) 57),Z3703⟩,⟨Z797,Z1653,(R u120 Z2783 120),Z3991⟩⟩,⟨⟨Z288,(R (R Z1047 u5 5) u29 29),(R u120 (R u100 Z2056 100) 120),(R u57 Z3110 57)⟩,⟨Z496,Z1225,Z2345,Z3351⟩,⟨Z684,(R u93 Z1535 93),Z2600,Z3854⟩,⟨(R u65 Z849 65),Z1765,(R u120 Z2839 120),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4094,(R u65 Z31 65),(R u65 Z31 65)⟩,Z902,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z2922 57)⟩,⟨(R u71 Z331 71),Z1121,Z2170,Z3186⟩,⟨Z545,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2427,Z3500⟩,⟨(R u71 Z748 71),(R u93 Z1583 93),(R u50 Z2651 50),Z3943⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4146,(R u65 Z69 65),(R u65 Z69 65)⟩,Z952,(R u37 Z1911 37),(R u121 Z2938 121)⟩,⟨(R u71 Z370 71),(R u71 Z1163 71),Z2222,Z3251⟩,⟨Z578,Z1388,Z2471,Z3651⟩,⟨Z777,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u101 Z2745 101),Z3970⟩⟩,⟨⟨Z181,Z1000,(R u101 (R u71 Z1999 71) 101),(R u57 Z3012 57)⟩,⟨(R u26 Z454 26),Z1209,(R u37 Z2278 37),Z3306⟩,⟨(R u93 Z635 93),(R u93 Z1490 93),(R u121 Z2529 121),Z3749⟩,⟨Z801,Z1657,(R u120 Z2795 120),Z3998⟩⟩,⟨⟨Z292,(R u93 Z1060 93),(R u57 Z2080 57),(R u121 Z3132 121)⟩,⟨Z503,Z1229,Z2382,Z3375⟩,⟨(R Z703 u110 110),Z1542,Z2607,Z3898⟩,⟨Z859,Z1817,Z2858,Z4043⟩⟩⟩,⟨⟨⟨⟨Z35,Z4117,Z35,Z35⟩,Z919,(R u101 Z1892 101),(R u57 Z2926 57)⟩,⟨(R u7 Z339 7),Z1126,Z2188,(R Z3207 u110 110)⟩,⟨Z550,Z1358,Z2434,Z3545⟩,⟨Z758,Z1588,(R u120 Z2680 120),Z3950⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4160,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z964,(R u101 Z1934 101),(R u121 Z2942 121)⟩,⟨(R u1 Z396 1),(R u71 Z1172 71),(R u60 Z2233 60),Z3260⟩,⟨Z594,Z1392,(R Z2483 u110 110),Z3666⟩,⟨Z785,Z1634,(R u50 Z2760 50),Z3978⟩⟩,⟨⟨(R u100 Z185 100),Z1012,(R (R Z2034 u36 36) u56 56),(R u121 Z3036 121)⟩,⟨(R u106 Z470 106),(R u120 Z1215 120),(R u101 Z2317 101),Z3318⟩,⟨(R u93 Z644 93),(R u93 Z1496 93),(R u50 Z2554 50),Z3757⟩,⟨Z806,(R u101 (R u65 Z1703 65) 101),Z2817,Z4006⟩⟩,⟨⟨(R u7 Z304 7),Z1076,(R u121 (R u106 Z2100 106) 121),(R u121 Z3142 121)⟩,⟨(R Z515 u3 3),(R u57 (R u26 Z1245 26) 57),Z2388,Z3386⟩,⟨(R u7 Z713 7),Z1559,(R Z2618 u179 179),Z3910⟩,⟨(R u26 Z869 26),(R u100 Z1855 100),(R u120 Z2895 120),Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4074,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u26 Z878 26),(R u100 Z1868 100),(R u120 Z2906 120)⟩,⟨(R u71 Z319 71),Z1105,(R u106 Z2159 106),Z3158⟩,⟨Z525,(R u121 Z1277 121),Z2406,Z3420⟩,⟨(R u71 Z733 71),Z1572,Z2642,Z3926⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4128,(R u1 Z44 1),(R u1 Z44 1)⟩,Z935,(R u101 Z1901 101),(R u121 Z2931 121)⟩,⟨(R u7 Z344 7),(R u7 Z1139 7),Z2201,Z3226⟩,⟨(R (R Z570 u28 28) u140 140),(R (R Z1366 u28 28) u155 155),Z2448,Z3609⟩,⟨Z768,(R u93 Z1594 93),(R u37 Z2706 37),Z3959⟩⟩,⟨⟨Z155,Z971,Z1958,Z2999⟩,⟨(R u65 Z424 65),Z1184,(R u100 Z2254 100),Z3293⟩,⟨(R (R Z623 u5 5) u29 29),Z1437,Z2488,Z3691⟩,⟨Z794,Z1650,Z2773,Z3986⟩⟩,⟨⟨Z284,Z1021,(R u120 Z2053 120),(R u121 Z3041 121)⟩,⟨(R u106 Z484 106),Z1222,Z2339,Z3324⟩,⟨Z679,(R u93 Z1529 93),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3823⟩,⟨(R Z833 u145 145),(R u100 Z1751 100),(R u120 Z2834 120),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4084,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u50 (R u26 Z882 26) 50),(R u37 Z1879 37),(R u120 Z2910 120)⟩,⟨(R u71 Z327 71),Z1111,(R u106 Z2167 106),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z538,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2418,Z3443⟩,⟨(R u71 Z742 71),(R u93 Z1580 93),Z2646,Z3939⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4140,(R u65 Z65 65),(R u65 Z65 65)⟩,Z947,(R u37 Z1908 37),(R u121 Z2935 121)⟩,⟨(R u71 Z367 71),(R u7 Z1149 7),Z2219,(R (R Z3234 u64 64) u191 191)⟩,⟨Z575,Z1381,(R (R Z2461 u64 64) u176 176),Z3635⟩,⟨Z774,Z1604,(R u101 Z2734 101),Z3965⟩⟩,⟨⟨Z178,(R (R Z995 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u26 Z446 26),Z1199,(R u106 (R u100 Z2264 100) 106),Z3300⟩,⟨Z629,(R (R Z1446 u90 90) u124 124),(R u57 Z2499 57),Z3742⟩,⟨Z798,Z1654,Z2788,Z3992⟩⟩,⟨⟨Z289,(R u93 Z1051 93),(R u120 Z2057 120),(R u57 Z3111 57)⟩,⟨Z497,(R u120 Z1226 120),Z2349,Z3352⟩,⟨Z699,(R u93 Z1536 93),Z2601,Z3866⟩,⟨(R u65 Z851 65),(R (R (R Z1787 u3 3) u33 33) u36 36),(R u120 Z2841 120),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4100,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z914 u90 90) u114 114),(R u101 Z1889 101),(R u57 Z2923 57)⟩,⟨(R u71 Z332 71),Z1123,Z2181,Z3199⟩,⟨Z546,Z1341,Z2430,Z3501⟩,⟨(R u71 Z749 71),Z1584,(R u60 Z2656 60),Z3945⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4148,(R u65 Z70 65),(R u65 Z70 65)⟩,Z954,(R u37 Z1913 37),(R u121 Z2939 121)⟩,⟨Z386,(R u71 Z1167 71),Z2223,Z3257⟩,⟨Z580,Z1389,Z2479,Z3661⟩,⟨Z778,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2748,Z3972⟩⟩,⟨⟨(R u100 Z182 100),Z1002,(R u101 (R u71 Z2000 71) 101),(R u57 Z3013 57)⟩,⟨(R u26 Z457 26),Z1210,(R u37 Z2281 37),(R u120 Z3310 120)⟩,⟨(R u93 Z637 93),(R u93 Z1493 93),(R u121 Z2532 121),Z3752⟩,⟨Z802,Z1658,Z2799,Z4000⟩⟩,⟨⟨Z293,(R u93 Z1064 93),(R (R Z2086 u33 33) u42 42),(R u121 Z3136 121)⟩,⟨Z509,Z1235,Z2383,Z3382⟩,⟨(R Z704 u110 110),Z1546,Z2613,Z3900⟩,⟨Z864,(R u100 Z1846 100),(R u120 Z2887 120),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4118,(R u1 Z37 1),(R u1 Z37 1)⟩,Z922,(R u101 Z1895 101),(R u57 Z2927 57)⟩,⟨(R u7 Z340 7),Z1127,(R Z2191 u171 171),(R Z3208 u110 110)⟩,⟨Z553,(R (R Z1362 u28 28) u155 155),Z2435,Z3547⟩,⟨Z761,Z1589,(R u100 Z2683 100),Z3952⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4161,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z966,(R u101 Z1937 101),(R u121 Z2943 121)⟩,⟨(R u1 Z401 1),(R u71 Z1174 71),(R u60 Z2242 60),Z3261⟩,⟨Z595,Z1393,(R Z2484 u110 110),Z3668⟩,⟨Z787,Z1641,Z2762,Z3979⟩⟩,⟨⟨(R u100 Z186 100),Z1017,(R u100 Z2048 100),(R u121 Z3037 121)⟩,⟨(R u106 Z473 106),(R u120 Z1217 120),(R u101 Z2320 101),Z3319⟩,⟨(R Z647 u69 69),(R u93 Z1497 93),(R u50 Z2560 50),Z3811⟩,⟨Z808,(R u101 (R u65 Z1704 65) 101),Z2824,Z4007⟩⟩,⟨⟨(R u7 Z306 7),Z1088,(R u121 Z2102 121),(R u121 Z3143 121)⟩,⟨(R Z519 u3 3),(R u57 Z1250 57),Z2389,Z3388⟩,⟨(R u7 Z714 7),Z1560,(R Z2619 u179 179),Z3914⟩,⟨(R u50 (R u26 Z873 26) 50),(R u100 Z1858 100),(R u120 Z2896 120),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4077,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u50 (R u26 Z879 26) 50),(R u100 Z1869 100),(R u120 Z2907 120)⟩,⟨(R u71 Z320 71),Z1106,(R (R u106 Z2164 106) u110 110),Z3166⟩,⟨Z526,(R u121 (R u93 Z1279 93) 121),Z2409,Z3424⟩,⟨(R u71 Z736 71),(R Z1574 u29 29),Z2643,Z3930⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4129,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z938 u3 3),(R u101 (R Z1904 u69 69) 101),(R u121 Z2932 121)⟩,⟨(R u71 Z361 71),(R u7 Z1143 7),Z2214,Z3231⟩,⟨(R (R Z571 u28 28) u140 140),Z1373,(R (R Z2456 u64 64) u176 176),Z3610⟩,⟨Z770,(R u93 Z1595 93),(R u37 Z2712 37),Z3960⟩⟩,⟨⟨Z158,(R (R Z991 u28 28) u148 148),(R u37 (R u7 Z1962 7) 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z436,Z1187,(R u100 Z2258 100),Z3294⟩,⟨(R (R Z625 u5 5) u29 29),(R (R Z1442 u90 90) u124 124),(R u57 (R u50 Z2490 50) 57),Z3696⟩,⟨Z795,Z1651,(R Z2777 u56 56),Z3988⟩⟩,⟨⟨Z285,Z1022,(R u120 (R u100 Z2054 100) 120),Z3105⟩,⟨(R Z487 u90 90),(R u120 Z1223 120),Z2343,Z3327⟩,⟨Z680,(R u93 Z1530 93),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3824⟩,⟨(R u65 Z840 65),(R u106 (R u100 Z1753 100) 106),(R u120 Z2836 120),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4088,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u50 (R u26 Z884 26) 50),(R u37 Z1880 37),(R u120 Z2911 120)⟩,⟨(R u71 Z328 71),Z1112,(R (R u106 Z2168 106) u110 110),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z540,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2420,Z3446⟩,⟨(R u71 Z745 71),(R u93 Z1581 93),Z2647,Z3940⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4142,(R u65 Z67 65),(R u65 Z67 65)⟩,Z948,(R u37 Z1909 37),(R u121 Z2936 121)⟩,⟨(R u71 Z368 71),(R u71 Z1158 71),Z2220,(R (R Z3235 u64 64) u191 191)⟩,⟨Z576,Z1384,Z2468,Z3644⟩,⟨Z775,Z1606,(R u101 Z2736 101),Z3967⟩⟩,⟨⟨Z179,(R (R Z996 u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),(R u57 Z3010 57)⟩,⟨Z451,(R Z1205 u56 56),(R u100 Z2267 100),(R u120 Z3304 120)⟩,⟨(R u93 Z631 93),(R u93 Z1487 93),(R u57 Z2503 57),Z3745⟩,⟨Z799,Z1655,(R u120 Z2793 120),Z3994⟩⟩,⟨⟨Z290,(R u93 Z1054 93),Z2064,(R u57 Z3116 57)⟩,⟨Z499,(R u120 Z1227 120),(R Z2351 u42 42),Z3353⟩,⟨(R Z701 u110 110),Z1540,Z2604,Z3868⟩,⟨(R u65 Z853 65),(R (R (R Z1788 u3 3) u33 33) u36 36),Z2843,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4102,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z915 u90 90) u114 114),(R u101 Z1890 101),(R u57 Z2924 57)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1124,Z2183,(R Z3205 u110 110)⟩,⟨Z547,Z1352,Z2432,Z3506⟩,⟨(R u71 Z751 71),Z1585,(R u60 (R u50 Z2662 50) 60),Z3947⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4151,(R u65 Z71 65),(R u65 Z71 65)⟩,Z958,(R u37 Z1915 37),(R u121 Z2940 121)⟩,⟨Z387,(R u71 Z1169 71),(R u60 Z2229 60),Z3258⟩,⟨Z581,Z1390,Z2480,Z3663⟩,⟨Z779,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2753,Z3973⟩⟩,⟨⟨(R u100 Z183 100),Z1004,Z2011,(R u57 Z3014 57)⟩,⟨(R Z462 u42 42),(R u120 Z1212 120),(R u101 Z2313 101),(R Z3313 u124 124)⟩,⟨Z638,(R u93 Z1494 93),(R Z2537 u114 114),Z3754⟩,⟨Z803,(R u101 (R u65 Z1692 65) 101),(R Z2804 u114 114),Z4002⟩⟩,⟨⟨(R Z295 u69 69),(R u93 Z1067 93),(R u121 (R u106 Z2093 106) 121),(R u121 Z3137 121)⟩,⟨Z512,(R u57 (R u26 Z1239 26) 57),Z2385,Z3384⟩,⟨Z705,Z1553,(R Z2615 u179 179),Z3902⟩,⟨(R u26 Z866 26),(R u100 Z1847 100),(R u120 Z2890 120),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4119,(R u1 Z38 1),(R u1 Z38 1)⟩,Z924,(R u101 Z1896 101),(R u57 Z2928 57)⟩,⟨(R u7 Z341 7),Z1128,(R Z2193 u171 171),(R Z3209 u110 110)⟩,⟨Z559,(R (R Z1363 u28 28) u155 155),Z2436,Z3550⟩,⟨Z762,(R u93 Z1590 93),(R u120 (R u100 Z2692 100) 120),Z3953⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4167,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z967,(R u101 Z1938 101),(R u121 Z2944 121)⟩,⟨(R Z410 u137 137),(R u71 Z1175 71),(R u106 Z2250 106),Z3262⟩,⟨Z596,Z1425,(R Z2485 u110 110),Z3670⟩,⟨Z788,Z1642,(R u50 Z2770 50),Z3980⟩⟩,⟨⟨(R u100 Z187 100),Z1018,(R u120 (R u100 Z2049 100) 120),(R u121 Z3038 121)⟩,⟨Z477,Z1219,(R Z2325 u110 110),Z3321⟩,⟨Z652,(R u93 Z1498 93),(R (R (R u50 Z2562 50) u58 58) u178 178),Z3816⟩,⟨Z809,Z1712,(R Z2829 u56 56),Z4009⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1097 u30 30) u150 150),(R u121 Z2106 121),(R u121 (R u93 Z3144 93) 121)⟩,⟨Z520,(R u57 Z1251 57),Z2392,Z3390⟩,⟨(R u7 Z722 7),Z1562,Z2636,Z3919⟩,⟨(R u26 Z875 26),(R u100 Z1865 100),(R u120 Z2897 120),Z4069⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292856 ok2292856)
