import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2448026 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123156845821996) (lf 155653) (lf 155653)) (lf 8486285992611741450374) (lf 1794243) (lf 1153052362330144944)) (node (node (lf 1695919) (lf 15301640271) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 4353827965996922093590) (lf 572024230805094494)) (node (lf 1253401) (lf 106115288703129) (lf 69825364451415) (lf 3195205)) (node (lf 2885984291) (lf 565315) (lf 9076870067985174806694) (lf 15033171975))) (node (node (node (lf 4630814725) (lf 105565330604086) (lf 4630814725) (lf 4630814725)) (lf 128105521160359) (lf 1062963875027648652) (lf 2056439)) (node (node (lf 1204243) (lf 126458870415456) (lf 1204243) (lf 1204243)) (lf 106114751733905) (lf 53332287348761) (lf 2105569)) (node (lf 87971467575436) (lf 1564735) (lf 53332689952801) (lf 3342675)) (node (lf 29140078370853) (lf 97926090784102505085681668) (lf 15638257833) (lf 10201194520))) (node (node (node (lf 1122313) (lf 117660629778496) (lf 1122313) (lf 1122313)) (lf 128654538793122) (lf 123709085556937) (lf 8523800679)) (node (lf 14295474329) (lf 12148170899) (lf 123709622509721) (lf 3178765)) (node (lf 14966579351) (lf 69823216672799) (lf 106993846205060452603936802) (lf 3244399)) (node (lf 99517413531813) (lf 98531217821735768159698950) (lf 1941739) (lf 1278031))) (node (node (node (lf 1207006482650996740) (lf 15302418532) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 3288719399) (lf 14698586323) (lf 1007723)) (node (lf 47832447000599) (lf 531458844581576726) (lf 8255168603) (lf 3277083)) (node (lf 106113677910169) (lf 292768064666468384) (lf 1044961022799544484) (lf 12080701492)) (node (lf 30239724216359) (lf 128107668906183) (lf 13503516619794991923246) (lf 13892911144)))) (node (node (node (node (lf 1204357) (lf 105565196386356) (lf 1204357) (lf 1204357)) (lf 22542605918217) (lf 5436448837) (lf 1153051262549885104)) (node (node (lf 5435957261) (lf 17046683727) (lf 5435957261) (lf 5435957261)) (lf 35737416605737) (lf 8191327264458147414166) (lf 572022031244836926)) (node (lf 48380659310600) (lf 864792845361676440) (lf 105785658223678075989245982) (lf 3293511)) (node (lf 11208532131) (lf 1614019) (lf 57731273498665) (lf 15436144742))) (node (node (node (lf 1351813) (lf 116560447045686) (lf 1351813) (lf 1351813)) (lf 8560118005452542083208) (lf 778319) (lf 2056419)) (node (node (lf 369322658980085779) (lf 139653412798566) (lf 369322658980085779) (lf 369322658980085779)) (lf 1466419) (lf 53332287332377) (lf 3162371)) (node (lf 6375612447) (lf 8523358271) (lf 436900846807679008) (lf 3277149)) (node (lf 55528894308389) (lf 112713432342661) (lf 128108474212521) (lf 123155503644696))) (node (node (node (lf 40134926016521) (lf 139650862661696) (lf 40134926016521) (lf 40134926016521)) (lf 33538393350181) (lf 123709085524113) (lf 7986798647)) (node (lf 14295474309) (lf 33538661834789) (lf 119311307448473) (lf 3211535)) (node (lf 35736342749209) (lf 140200686117039) (lf 15772475619) (lf 3252619)) (node (lf 125906229469349) (lf 8486466157489704943750) (lf 15906676941) (lf 15033663584))) (node (node (node (lf 253969) (lf 13893173320) (lf 253969) (lf 253969)) (lf 4228243495) (lf 1744981) (lf 17114816747)) (node (lf 84022336846697872777953286) (lf 9076653869361651925158) (lf 53332555817045) (lf 3326245)) (node (lf 106113677893785) (lf 35738289045536) (lf 61029808365607) (lf 12886007872)) (node (lf 56628540203047) (lf 8560262138234951729288) (lf 17114718439) (lf 125355600674856)))) (node (node (node (node (lf 1335431) (lf 12080242740) (lf 1335431) (lf 1335431)) (lf 57727649128457) (lf 7315497029) (lf 974899)) (node (node (lf 3288604689) (lf 125358553464916) (lf 3288604689) (lf 3288604689)) (lf 11215841098488869093392) (lf 9076798001593970114710) (lf 9445881521099733975230)) (node (lf 119307280507017) (lf 549473243426537498) (lf 123710025162911) (lf 3244363)) (node (lf 15235080355) (lf 1613893) (lf 7047258185) (lf 92369177608216))) (node (node (node (lf 73735) (lf 126456051843126) (lf 73735) (lf 73735)) (lf 3154485291) (lf 1827023) (lf 1859763)) (node (lf 10537345171) (lf 3557187603) (lf 6510288969) (lf 3227907)) (node (lf 6375596055) (lf 69823350956079) (lf 1153045214564843680) (lf 3318163)) (node (lf 55528357404677) (lf 125908377247941) (lf 8255299691) (lf 11275567144))) (node (node (node (lf 92919001325701) (lf 1695939) (lf 92919001325701) (lf 92919001325701)) (lf 59927477723173) (lf 5839167571) (lf 17114783927)) (node (lf 954862087250788484) (lf 4026966052) (lf 977398781112287384) (lf 3326223)) (node (lf 53328528744465) (lf 1144019871287656622) (lf 486445941139456068) (lf 10201653272)) (node (lf 125905692565637) (lf 44535120453641) (lf 15906480301) (lf 94569274638376))) (node (node (node (lf 9961593105864873607174) (lf 125357748158536) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702695) (lf 48384216547396) (lf 17181917420)) (node (lf 118207768879251) (lf 9076653868811560468630) (lf 1567303803656110156) (lf 3326247)) (node (lf 106113677861009) (lf 141300197695649) (lf 4353927054535982596134) (lf 13422878792)) (node (lf 100616656707747) (lf 876635) (lf 17248936173) (lf 100067101294636)))) (node (node (node (node (lf 873787397950718084) (lf 123157382692916) (lf 873787397950718084) (lf 873787397950718084)) (lf 468400752277356552) (lf 15906513101) (lf 811091)) (node (node (lf 10805715081) (lf 125358687682646) (lf 10805715081) (lf 10805715081)) (lf 11879702697) (lf 5973401685) (lf 17249067233)) (node (lf 1269787) (lf 4362575917) (lf 9371954918371161129118) (lf 3178833)) (node (lf 29139809902627) (lf 55530236715013) (lf 15638257893) (lf 105563317338136))) (node (node (node (lf 1122439) (lf 109964048269376) (lf 1122439) (lf 1122439)) (lf 10994736874783114616866) (lf 53331750395921) (lf 1040503)) (node (lf 14295474323) (lf 417827) (lf 123709622509781) (lf 3326211)) (node (lf 12819112095) (lf 8523341879) (lf 7181475939) (lf 3260771)) (node (lf 125905424130211) (lf 1630279) (lf 59930565189677) (lf 12886179904))) (node (node (node (lf 110512261177481) (lf 14362894422) (lf 110512261177481) (lf 110512261177481)) (lf 1062946280693907620) (lf 5839151123) (lf 2056315)) (node (lf 30238247673875) (lf 34638307680295) (lf 6376104027) (lf 3326231)) (node (lf 10625756950164884619280) (lf 1581121) (lf 486445941139210276) (lf 11275395112)) (node (lf 8412526040113556504708) (lf 3837319128084159971336) (lf 1957999) (lf 11274838056))) (node (node (node (lf 1302663) (lf 14228774996) (lf 1302663) (lf 1302663)) (lf 16040452267) (lf 52232775720983) (lf 2089087)) (node (lf 118209782145171) (lf 106115288719529) (lf 53332690034719) (lf 3326257)) (node (lf 8264866511433774596240) (lf 1153027620231053472) (lf 9076870068535266394278) (lf 14227767303)) (node (lf 127005875314855) (lf 1794253) (lf 15906709681) (lf 109962706092076))))) (node (node (node (node (node (lf 286739) (lf 125355869110316) (lf 286739) (lf 286739)) (lf 8486322024707295297670) (lf 1925315) (lf 1071986469257216176)) (node (node (lf 927837191354318982) (lf 15302516836) (lf 927837191354318982) (lf 927837191354318982)) (lf 26941189365801) (lf 4353854988144777674774) (lf 572024230805094462)) (node (lf 48380659310614) (lf 101716973658265) (lf 69825364418591) (lf 3227973)) (node (lf 2886000675) (lf 581699) (lf 1908841) (lf 15033491552))) (node (node (node (lf 1122437) (lf 13087719478) (lf 1122437) (lf 1122437)) (lf 6789194545579406164104) (lf 1695823) (lf 2023651)) (node (node (lf 1812127763) (lf 139653010145376) (lf 1812127763) (lf 1812127763)) (lf 12953460905) (lf 5973401673) (lf 2105537)) (node (lf 2214846491) (lf 4362592311) (lf 53332555735073) (lf 3178845)) (node (lf 24741763391493) (lf 97926681079912863791333380) (lf 128108608430249) (lf 13892780056))) (node (node (node (lf 22541666164741) (lf 123158187999296) (lf 22541666164741) (lf 22541666164741)) (lf 1417261) (lf 14027432137) (lf 8523800663)) (node (lf 12147957893) (lf 12282388643) (lf 119311441666201) (lf 3195149)) (node (lf 14966841503) (lf 106115691372719) (lf 15504023779) (lf 3285391)) (node (lf 95119098552453) (lf 127008023060679) (lf 15906726117) (lf 1695900))) (node (node (node (lf 95118293082253) (lf 15436636262) (lf 95118293082253) (lf 95118293082253)) (lf 4228259887) (lf 14698602707) (lf 2089211)) (node (lf 30238650327059) (lf 531454995955236886) (lf 6376087579) (lf 3178785)) (node (lf 123705863954585) (lf 35738289143856) (lf 1062975421309026468) (lf 12214255623)) (node (lf 56628003282983) (lf 8560262142083443769540) (lf 13503584176538449985582) (lf 116559507521576)))) (node (node (node (node (lf 1335429) (lf 12080144436) (lf 1335429) (lf 1335429)) (lf 26940786663433) (lf 6241787981) (lf 1007735)) (node (node (lf 2214731785) (lf 17047347326) (lf 2214731785) (lf 2214731785)) (lf 26941055115281) (lf 9076798002144061571222) (lf 4686022498755334094910)) (node (lf 10268893321) (lf 4228358171) (lf 123710025195735) (lf 3342663)) (node (lf 11476967587) (lf 1630403) (lf 7047274569) (lf 17046683655))) (node (node (node (lf 1613957) (lf 117659958689846) (lf 1613957) (lf 1613957)) (lf 8560118009301034123400) (lf 909391) (lf 2056403)) (node (lf 1237139) (lf 3691421747) (lf 5973385289) (lf 3187075)) (node (lf 2080595991) (lf 35738356211759) (lf 436899747296051232) (lf 3342685)) (node (lf 55528088969221) (lf 125908377215173) (lf 15638012073) (lf 125354526933016))) (node (node (node (lf 40134926082057) (lf 13423370312) (lf 40134926082057) (lf 40134926082057)) (lf 59926672416805) (lf 14027399313) (lf 7986667575)) (node (lf 14295670941) (lf 32988906012708) (lf 123709622395033) (lf 3244303)) (node (lf 53328528793625) (lf 140200551833775) (lf 15504007331) (lf 3187075)) (node (lf 125905424130181) (lf 1646665) (lf 15906676909) (lf 15302099044))) (node (node (node (lf 385041) (lf 116561655005256) (lf 385041) (lf 385041)) (lf 7449468967) (lf 51132995625029) (lf 17114816731)) (node (lf 84023517438318590189256710) (lf 9076653869361651925142) (lf 53332555767885) (lf 3211559)) (node (lf 123705863938201) (lf 35738154827808) (lf 56631493189671) (lf 1597447)) (node (lf 88858040197222780681601030) (lf 8560262142083443769480) (lf 16040911023) (lf 126455112319016)))) (node (node (node (node (lf 1335443) (lf 13893009460) (lf 1335443) (lf 1335443)) (lf 468400752277372964) (lf 5167947789) (lf 1007715)) (node (node (lf 5436088337) (lf 126458065109076) (lf 5436088337) (lf 5436088337)) (lf 11215908654132681342992) (lf 1777753) (lf 9445881521099197104318)) (node (lf 14564139161) (lf 549472143243821082) (lf 140202833862815) (lf 3260747)) (node (lf 8338730055520019054755) (lf 55530505183301) (lf 7047258153) (lf 94568200896536))) (node (node (node (lf 188423) (lf 139650191573046) (lf 188423) (lf 188423)) (lf 3020251171) (lf 1958095) (lf 1728691)) (node (lf 12147957907) (lf 450611) (lf 53332287234073) (lf 3252619)) (node (lf 6375858207) (lf 69823350956063) (lf 1153045214162190496) (lf 3342687)) (node (lf 55528894275589) (lf 125908377182341) (lf 7449960491) (lf 11544002604))) (node (node (node (lf 110511187370117) (lf 14227767363) (lf 110511187370117) (lf 110511187370117)) (lf 3984766962290204688420) (lf 6107603027) (lf 16577781975)) (node (lf 954862087519223940) (lf 12416622757) (lf 1008925627905540248) (lf 3211543)) (node (lf 53330676293657) (lf 1144019871287656606) (lf 486445941139456036) (lf 1277959)) (node (lf 125906229436549) (lf 44535120437257) (lf 15906676941) (lf 98967321215016))) (node (node (node (lf 1187975) (lf 126457259802696) (lf 1187975) (lf 1187975)) (lf 12819243183) (lf 50583441154116) (lf 2097402)) (node (lf 100615985504407) (lf 106115288719541) (lf 1826911) (lf 3195179)) (node (lf 123705863905425) (lf 869299194036617376) (lf 4353900032388126785574) (lf 1695751)) (node (lf 127004935774371) (lf 12175328519692063703106) (lf 16040960177) (lf 105564659515436)))) (node (node (node (node (lf 2483101701) (lf 125356405981236) (lf 2483101701) (lf 2483101701)) (lf 97318121824421) (lf 15906480325) (lf 811059)) (node (node (lf 14026940553) (lf 126458199326806) (lf 14026940553) (lf 14026940553)) (lf 12953460911) (lf 48934106603545) (lf 17249067201)) (node (lf 1270064574955216914) (lf 4094074925) (lf 1843297) (lf 3211601)) (node (lf 55528088969251) (lf 55531042086981) (lf 128108608659657) (lf 10201096216))) (node (node (node (lf 1237127) (lf 12885549120) (lf 1237127) (lf 1237127)) (lf 96218878664867) (lf 53331750363153) (lf 974951)) (node (lf 14295670931) (lf 417811) (lf 119311441764553) (lf 3350935)) (node (lf 14966595743) (lf 8523341871) (lf 6778806307) (lf 3178861)) (node (lf 99517413499043) (lf 56630687899719) (lf 59930162339885) (lf 1278019))) (node (node (node (lf 110512261243017) (lf 15033172035) (lf 110512261243017) (lf 110512261243017)) (lf 1062946280693907596) (lf 6107586579) (lf 8523833451)) (node (lf 47830433718291) (lf 34638307581975) (lf 6241869907) (lf 3162395)) (node (lf 10625756967207516225552) (lf 35738356260897) (lf 130307766132901) (lf 11543085063)) (node (lf 1368103) (lf 3837319128084159954952) (lf 69826438324327) (lf 13087604776))) (node (node (node (lf 1433735) (lf 14362992726) (lf 1433735) (lf 1433735)) (lf 12819226791) (lf 52232641372183) (lf 69827243663455)) (node (lf 118209782210711) (lf 106115288719513) (lf 69825498701911) (lf 3178813)) (node (lf 8265006124671624741008) (lf 9445602264933327044768) (lf 8781695141208057757862) (lf 14228185172)) (node (lf 127005875298467) (lf 1925325) (lf 17248886961) (lf 13892943916))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139649520484396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1384489) (lf 1053962173398220994) (lf 1153052362329948336)) (node (node (lf 1187857) (lf 15435874383) (lf 1187857) (lf 1187857)) (lf 35737416622125) (lf 119311441748167) (lf 572024230804963390)) (node (lf 48380189523976) (lf 106115288604825) (lf 105784551419033653416149022) (lf 3211591)) (node (lf 3422871587) (lf 680003) (lf 7047274597) (lf 15301640199))) (node (node (node (lf 11074084997) (lf 109963377180726) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034123428) (lf 663631) (lf 2023635)) (node (node (lf 3422740499) (lf 126459138850916) (lf 3422740499) (lf 3422740499)) (lf 11879653521) (lf 53332287332425) (lf 17248821441)) (node (lf 2214846487) (lf 4362592303) (lf 436900847076180048) (lf 3195229)) (node (lf 55528357437477) (lf 117111747322053) (lf 15638241481) (lf 116558433779736))) (node (node (node (lf 40134925950981) (lf 125357211287616) (lf 40134925950981) (lf 40134925950981)) (lf 26941055131685) (lf 15101206733) (lf 8523800631)) (node (lf 14295670937) (lf 12282388627) (lf 123709622493385) (lf 3326221)) (node (lf 8191210140627843104918) (lf 106115691372703) (lf 15772459235) (lf 3309935)) (node (lf 125905692598437) (lf 7896134315035445444742) (lf 15906726061) (lf 14228357204))) (node (node (node (lf 95118293049477) (lf 17046683715) (lf 95118293049477) (lf 95118293049477)) (lf 7449485359) (lf 14430134419) (lf 2056427)) (node (lf 47832446984211) (lf 531458844581478422) (lf 14967070875) (lf 3244321)) (node (lf 123708011454623) (lf 35738289143840) (lf 1892455) (lf 12214919222)) (node (lf 56628540153895) (lf 7969930299079227113608) (lf 16040943847) (lf 117659019165736)))) (node (node (node (node (lf 1597573) (lf 13087703092) (lf 1597573) (lf 1597573)) (lf 57727112241161) (lf 7315529805) (lf 974947)) (node (node (lf 3288473609) (lf 117661971955796) (lf 3288473609) (lf 3288473609)) (lf 35737416605713) (lf 9076770979996205891734) (lf 9445881521099734106334)) (node (lf 12416393367) (lf 549473243426603050) (lf 140202833862875) (lf 3162443)) (node (lf 12013838499) (lf 1728707) (lf 7047274537) (lf 17046757502))) (node (node (node (lf 13221798021) (lf 123157516910646) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034107016) (lf 1712335) (lf 2056371)) (node (lf 1269907) (lf 434227) (lf 48933972287513) (lf 3195139)) (node (lf 6375596059) (lf 35738356211743) (lf 1153045214564909264) (lf 3211615)) (node (lf 29140078338053) (lf 117111478853765) (lf 7449976939) (lf 126454038577176))) (node (node (node (lf 79791760533807327459983364) (lf 1695811) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 59927477755949) (lf 8265082710607389065360) (lf 17114783975)) (node (lf 14295670917) (lf 4026966066) (lf 1008925627905638600) (lf 3260687)) (node (lf 53330676293663) (lf 140200551833759) (lf 1876069) (lf 3219847)) (node (lf 99517413499013) (lf 44535120453701) (lf 1941709) (lf 15436316774))) (node (node (node (lf 385055) (lf 117661166649416) (lf 385055) (lf 385055)) (lf 7449600047) (lf 414379549934633028) (lf 17249034477)) (node (lf 84023517546408279781031942) (lf 9076626847213796245654) (lf 12839366271999406669900) (lf 3227943)) (node (lf 106113677893777) (lf 141300197744817) (lf 61029808136231) (lf 1105987)) (node (lf 88859811084653856798556166) (lf 8560262142083443753096) (lf 17114718383) (lf 139649252048936)))) (node (node (node (node (lf 1597587) (lf 116560312827956) (lf 1597587) (lf 1597587)) (lf 468396903785332744) (lf 7315628109) (lf 1007699)) (node (node (lf 5436219409) (lf 139652204838996) (lf 5436219409) (lf 5436219409)) (lf 11879702701) (lf 53332287348821) (lf 9445881518900173848766)) (node (lf 119309428072601) (lf 549473242755448858) (lf 140202699612375) (lf 3293515)) (node (lf 1351717) (lf 55531042054213) (lf 57731139051561) (lf 98966247473176))) (node (node (node (lf 319495) (lf 12885450816) (lf 319495) (lf 319495)) (lf 7181017131) (lf 1712209) (lf 1126035161941164210)) (node (lf 14295441555) (lf 3691405347) (lf 6510288921) (lf 3260675)) (node (lf 3468267126628559306774) (lf 4228309039) (lf 1859683) (lf 3162467)) (node (lf 88253503491431971867082756) (lf 7822338331541218279556) (lf 4501501009324950700074) (lf 12080873524))) (node (node (node (lf 92919001391241) (lf 14228676692) (lf 92919001391241) (lf 92919001391241)) (lf 3984712917445207425036) (lf 5704933395) (lf 16577781943)) (node (lf 1237015) (lf 101167217918116) (lf 1008925627771322520) (lf 3227927)) (node (lf 53330676293649) (lf 1144019871287591070) (lf 468429893160960036) (lf 1278087)) (node (lf 6641602578041397330052) (lf 3837319128084159971396) (lf 15906676909) (lf 100066832859176))) (node (node (node (lf 1433745) (lf 139651399532616) (lf 1433745) (lf 1433745)) (lf 16040468655) (lf 118761551708356) (lf 2048236)) (node (lf 118208171548823) (lf 101717107974313) (lf 53332690034775) (lf 3178801)) (node (lf 123708011454617) (lf 1153027620231119024) (lf 131407143297191) (lf 1105999)) (node (lf 100617059377319) (lf 1695949) (lf 16040730801) (lf 11543273516)))) (node (node (node (node (lf 4630585349) (lf 126455917625396) (lf 4630585349) (lf 4630585349)) (lf 128104447402149) (lf 13758931085) (lf 679987)) (node (node (lf 11879587985) (lf 139652339056726) (lf 11879587985) (lf 11879587985)) (lf 11879686313) (lf 53332287348809) (lf 17249067201)) (node (lf 10537361549) (lf 35738221977645) (lf 53332690051153) (lf 3244369)) (node (lf 55528357404707) (lf 46734412128261) (lf 128108608659625) (lf 13087473688))) (node (node (node (lf 1368199) (lf 13893107776) (lf 1368199) (lf 1368199)) (lf 129204227498147) (lf 12396576851988690042896) (lf 974935)) (node (lf 10537345157) (lf 12282405043) (lf 119311441764505) (lf 3178761)) (node (lf 14966579355) (lf 8523341855) (lf 7181492323) (lf 3309933)) (node (lf 125905692565667) (lf 98530627489893313900199942) (lf 1639370194860736556) (lf 1597596))) (node (node (node (lf 6198790635083801870468) (lf 15033983072) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1062944631225090188) (lf 102157552558725185994768402) (lf 8523833435)) (node (lf 30238650343447) (lf 279253416822489110) (lf 8255152219) (lf 3195163)) (node (lf 88521357631641) (lf 35738356162593) (lf 1062977070778040516) (lf 11543830572)) (node (lf 30239321546787) (lf 114912455614661) (lf 69826438324271) (lf 109962437656616))) (node (node (node (lf 1433759) (lf 15033172047) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 4353854988144777773126) (lf 69827243663423)) (node (lf 6715326495144419672198) (lf 101717107875993) (lf 53332690001951) (lf 3350935)) (node (lf 1335331) (lf 1153027619828400288) (lf 9076843046387410583718) (lf 14362001415)) (node (lf 127005875364007) (lf 1794255) (lf 17248690353) (lf 116559775957036))))) (node (node (node (node (node (lf 1106053) (lf 100067638165556) (lf 1106053) (lf 1106053)) (lf 26940786663461) (lf 1679437) (lf 1153052362061512880)) (node (node (lf 2214731789) (lf 15436734566) (lf 2214731789) (lf 2214731789)) (lf 35737416622121) (lf 9076798002144061571270) (lf 572024230268092478)) (node (lf 396334361072549896) (lf 864792845495894168) (lf 105785658228184424664121374) (lf 3227975)) (node (lf 3615787041520735256611) (lf 811075) (lf 57731273498697) (lf 15301927012))) (node (node (node (lf 1155205) (lf 13893025846) (lf 1155205) (lf 1155205)) (lf 8560081976655523119240) (lf 647239) (lf 2023603)) (node (node (lf 5570224147) (lf 139653278580836) (lf 5570224147) (lf 5570224147)) (lf 12953460881) (lf 6510288981) (lf 17248821441)) (node (lf 4228128799) (lf 4362592287) (lf 436900847076180000) (lf 3244381)) (node (lf 29139809902597) (lf 125907840344261) (lf 15638241449) (lf 117657945423896))) (node (node (node (lf 22541666230281) (lf 126456722931776) (lf 22541666230281) (lf 22541666230281)) (lf 33538124898341) (lf 15101206729) (lf 7986798679)) (node (lf 12147990661) (lf 1482805) (lf 123709622493337) (lf 3162383)) (node (lf 1318945) (lf 140200686117047) (lf 15369789603) (lf 3342703)) (node (lf 99517145063557) (lf 8486430125394151096454) (lf 1941733) (lf 14362574934))) (node (node (node (lf 112711552966797) (lf 17047249022) (lf 112711552966797) (lf 112711552966797)) (lf 7449468971) (lf 14698569875) (lf 2056411)) (node (lf 47832447049751) (lf 7010591510958326464662) (lf 1126021967331868826) (lf 3277089)) (node (lf 88521223381137) (lf 292768064666468384) (lf 61029808365639) (lf 12885426183)) (node (lf 56628540137507) (lf 8560226109437932765320) (lf 17114718443) (lf 123156577386536)))) (node (node (node (node (lf 1204359) (lf 109963242962996) (lf 1204359) (lf 1204359)) (lf 26940786647049) (lf 6241755205) (lf 974931)) (node (node (lf 5435957257) (lf 123159530176596) (lf 5435957257) (lf 5435957257)) (lf 35737416572945) (lf 9076798002144061472918) (lf 9445881521099734106302)) (node (lf 14563877015) (lf 549473243426603034) (lf 140202833862871) (lf 3195211)) (node (lf 11476983971) (lf 1859779) (lf 57731273269289) (lf 10470227992))) (node (node (node (lf 1105927) (lf 125356540198966) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 1695943) (lf 1859795)) (node (lf 1728659) (lf 3557187619) (lf 5973385241) (lf 3219847)) (node (lf 4228112407) (lf 69823350956087) (lf 1153045214564909216) (lf 3277151)) (node (lf 55528894341157) (lf 125907571875973) (lf 7449960547) (lf 139648178307096))) (node (node (node (lf 79791760605864921497911300) (lf 1597519) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 33538124849165) (lf 1728595) (lf 17114783959)) (node (lf 954848893111255172) (lf 3557179428) (lf 1008925627905638552) (lf 3293455)) (node (lf 35736342700049) (lf 864796144030826654) (lf 55531981545509) (lf 10200743943)) (node (lf 125906229502117) (lf 40136939708425) (lf 1941677) (lf 17046929534))) (node (node (node (lf 647199) (lf 123158724870216) (lf 647199) (lf 647199)) (lf 11879702699) (lf 50583441154130) (lf 17181917420)) (node (lf 100615582834835) (lf 9076653869361651826838) (lf 1567305453124927564) (lf 3309863)) (node (lf 123708011454621) (lf 141300197695665) (lf 4353927054535982596166) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 876611) (lf 140203773485231) (lf 98967589650476)))) (node (node (node (node (lf 1597603) (lf 117659824472116) (lf 1597603) (lf 1597603)) (lf 468400752277372936) (lf 14027432133) (lf 1007667)) (node (node (lf 2951695242168969035784) (lf 123159664394326) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 106114751783081) (lf 48934106603593) (lf 2105599)) (node (lf 7969822190145161576584) (lf 4362575925) (lf 140202699579551) (lf 3342667)) (node (lf 24741763391523) (lf 46734143692805) (lf 7047028777) (lf 100065759117336))) (node (node (node (lf 581639) (lf 13087801408) (lf 581639) (lf 581639)) (lf 7181000739) (lf 53331750395977) (lf 2023543)) (node (lf 12147990675) (lf 3691405331) (lf 5973286937) (lf 3285391)) (node (lf 10805829783) (lf 4228309023) (lf 6913040483) (lf 3195235)) (node (lf 99517145063587) (lf 8412670172895966150788) (lf 1941613) (lf 12215091254))) (node (node (node (lf 110511187435657) (lf 14362001475) (lf 110511187435657) (lf 110511187435657)) (lf 3984766962290204688396) (lf 6107619411) (lf 16577650871)) (node (lf 17044108140563) (lf 1499191) (lf 1794139) (lf 3277079)) (node (lf 10625612834976808763408) (lf 1144019320927797406) (lf 486444291670442020) (lf 11274616839)) (node (lf 8412490009117514285188) (lf 3837319124235667931144) (lf 15906480301) (lf 105564391079976))) (node (node (node (lf 1695889) (lf 14227767375) (lf 1695889) (lf 1695889)) (lf 12819226795) (lf 1761367) (lf 2097388)) (node (lf 118209782161559) (lf 101717107974297) (lf 69825498701915) (lf 3260721)) (node (lf 123708011454609) (lf 1153027620231119008) (lf 9076870068535266394310) (lf 1695879)) (node (lf 127005338443943) (lf 1679555) (lf 17248919785) (lf 13087637548)))) (node (node (node (node (lf 2483134469) (lf 139650057355316) (lf 2483134469) (lf 2483134469)) (lf 101716705222823) (lf 15906480269) (lf 549504032302579762)) (node (node (lf 14027071633) (lf 125359358771296) (lf 14027071633) (lf 14027071633)) (lf 12953460909) (lf 6510288983) (lf 141304358772929)) (node (lf 10805813389) (lf 1423172670715232300) (lf 53332690051105) (lf 3293523)) (node (lf 55528894275619) (lf 55531042021381) (lf 15638257865) (lf 109961363914776))) (node (node (node (lf 1630343) (lf 116561118134336) (lf 1630343) (lf 1630343)) (lf 128654538801323) (lf 12396644407632502292496) (lf 974903)) (node (lf 12147990681) (lf 12148170915) (lf 123709622509769) (lf 3211529)) (node (lf 12819095703) (lf 69823216672815) (lf 6913024035) (lf 3211631)) (node (lf 125906229436579) (lf 98531217785703672605851654) (lf 15906726117) (lf 13423050824))) (node (node (node (lf 7379382255801213173892) (lf 15301640259) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1062946280693858444) (lf 14430150867) (lf 1040507)) (node (lf 47830836387863) (lf 531458844581576742) (lf 6376087635) (lf 3244315)) (node (lf 106113677910173) (lf 35738221944865) (lf 1062977070778040484) (lf 12080021511)) (node (lf 56627600613411) (lf 110514274869385) (lf 69826438291503) (lf 11274936360))) (node (node (node (lf 1695903) (lf 15034081376) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 4353854988144777773078) (lf 69826438225983)) (node (lf 7895918115861830975622) (lf 106115288703145) (lf 69825498701855) (lf 3178821)) (node (lf 2617548835) (lf 1597507) (lf 9076870068535266164902) (lf 14362402902)) (node (lf 6715398561535624495238) (lf 1925327) (lf 1153052362330144976) (lf 117659287601196))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cc06181b70031 0xeac23a48ab85aa 0x223424f888e915b 0x11fc30e82e0915f) (w 0x39c27e832d1163 0x15c430d82de9167 0x100c00c48b583ca 0x16840fc822a8807)) (q (w 0x6dc0e38018916f 0x22ee0e082d49173 0xa44363874b0de9 0x1aec35c48bd80e2) (w 0x1d2438846b9800a 0x22fe00283f30d62 0x1242460c2ab0599 0x1acc35848c388c6))) (q (q (w 0x1b22359c0050d63 0x1403886ad0e9a 0x2400981d6918b 0x231e0d285528013) (w 0xbfc1ba48c98a6e 0x23360a983649197 0x97c12d818b0481 0x234615682cc919f)) (q (w 0x22d2469c1a90595 0x73c2af48b58c92 0xe4423845cb8b96 0x235e0f282de91ab) (w 0xb2a46cc29f06f1 0x68416548db835e 0x1c435d86d091bb 0x1af2368c70b0d77)))) (q (q (q (w 0x1c402786c70e96 0x23862c6887291bf 0x62471c45f090d 0x149a472c1bf03a6) (w 0x169c2af48e789f6 0x117c24648e98392 0x23b6197836291d7 0x3fa477c6630ce1)) (q (w 0x3fe17482ed027e 0xfcc364874d0e1d 0xce434248f180e2 0x23d6151860691e7) (w 0x16a418181c90451 0x23e62d2881a91ef 0x23ee3bd88790105 0x23f640781c910e1))) (q (q (w 0x6247fc44707d5 0xc14404485590aa 0xe9c2b149018606 0x1bce3a686f29207) (w 0x241614e82a30fe5 0x1b4c36ec74d0db9 0xb5405988e4920f 0x126422884709213)) (q (w 0xfa420b83b69217 0x173c33843b787d6 0x243e15f82d4921b 0x22aa488c1b705a9) (w 0xa5c04148ab8606 0x24561a182e69227 0xb9a48bc1390105 0xbba48cc1f10586))))) (q (q (q (q (w 0x24541a1891b8c4e 0xb3a48ec1f5122b 0xe2c1f4491f8556 0x248e00c89218712) (w 0x24961a386510d1d 0x249e29b85850aa9 0x24a60f882c305d9 0x1232495c3ab0ac1)) (q (w 0xd82496c3c30ca6 0x17a434743618646 0x24c60fc8228925f 0xbaa499c41b0cdd) (w 0x182249ac651069a 0x157a49bc29d0b9e 0x6ec16a49398b8e 0x24f60dc82289277))) (q (q (w 0x20a49fc2990455 0x624116494183ea 0x132c29949438456 0x251e0b58945888e) (w 0x19944a4c6670809 0xb5405b88b89297 0x253627d86849173 0xdf24a7c5c71089)) (q (w 0x168c42349518546 0xf0c329857c92a7 0x255e38783f292ab 0x19ca4acc5470abd) (w 0xf0c248495b8d42 0x257e34d88ee92bb 0x15724b0c2ad059d 0x113c24549638756)))) (q (q (q (w 0x259e350890c92cb 0x25a6322833905c1 0x1a124b5c6a1111d 0xc324b6c6110c2e) (w 0x182c343496f8cbe 0x1874238460b8d12 0x23c1ea4687859a 0x114423f468987ae)) (q (w 0x4f4272851892e3 0x16b42d78550827b 0x234045836889cb 0x24b4317857c811b) (w 0x17344a449738786 0x19dc33989498b82 0xf242d183c492eb 0x25e63a686ac92ef))) (q (q (w 0xb2a4bdc5370aa5 0x15424bec2ad062e 0xfca235c61f08d6 0x20a355c6ab0e1a) (w 0x20a13ac09d04ea 0xa6c041470d8896 0x198c497429b854e 0xa6614c8082925f)) (q (w 0x121a4bfc46108e9 0x15da285c50b08c6 0x17fa4c0c5e50a92 0x171c33749838b82) (w 0x144407a848a930b 0xeac2cd85608a23 0x6f400c49878a86 0xc141bd498983a2)))))) (q (q (q (q (q (w 0x23b21bdc1710542 0x794109498b863a 0xd4171498d8b12 0x192446b498f8066) (w 0xf0c2cd857c91af 0x23724c8c5430ca6 0x16024c9c31b055a 0x40a4cac5d90772)) (q (w 0x2666176899781aa 0x4124cdc3af0ac1 0x228a4cec04b096e 0x26860a9899f8d42) (w 0x32c44a84af0206 0xbcc42487af0f9e 0x11d24d1c10d01aa 0x269631583a50976))) (q (q (w 0xcd60f0833505bd 0x20144d3c06704bd 0xd941b483190502 0x8bc12e88049353) (w 0x46418783150632 0x107423881210c3a 0x1adc38949ab8722 0x1c4e39486b787e6)) (q (w 0x19da4d6c31906c5 0x1a8c42449a19342 0x19dc3d789a1135f 0x7c417449b1817e) (w 0xea401384209367 0x219c4458948804f 0x15721d4c6770cc6 0x198c3e74949874e)))) (q (q (q (w 0x26de3518974936b 0x26e633188671116 0x23424ddc19512f9 0x26dc42449bd862e) (w 0x219c445881f137a 0xc5c16649b78cc6 0x18ec45449bf9092 0x27064de881e9153)) (q (w 0x422481c903114d 0xba24e1c4ad0096 0x3dc17549c58642 0x12941ca8472938f) (w 0x155430c84709393 0x12a40a981029397 0x273e0ed8212939b 0x12324e8c51f0205))) (q (q (w 0x18ac31089d381ee 0x275e29b855093ab 0x276612f80670f9d 0x20ca388c71107e5) (w 0x22e43e749db8c7e 0x219c3c6862d13bb 0x26a24efc9b70cc6 0x11ac2db87cf1342)) (q (w 0x196423884730c32 0x198c433888b1296 0x1ebc159863f0646 0xbd418188491066) (w 0x26dc33189df05fe 0xbb2235c4ab072a 0xc8c46649a181f2 0x212441988a30632))))) (q (q (q (q (w 0xbfc17a86a10f5e 0x16dc45c88ab0cee 0x70440285590f9e 0x1e34316846b032a) (w 0xe544db866310ce 0x22e61ca89ca88d7 0x1f3a4efc1950956 0x1a8c18389e1817e)) (q (w 0x198c4db862d05aa 0x27962e6867693c7 0x278c433888b1296 0x11ac16b866313be) (w 0x4240a480ec93bf 0x1abc025899d0da6 0xbdc35688490f5e 0x115416a800505e6))) (q (q (w 0x242c0ca819b0356 0x277c41989cb08e2 0x26dc432878b0c5a 0x11ac3f684ab072a) (w 0x235a235c5910cc6 0x2422357c2b30646 0x174c33b48658c5a 0x222c4a5846b114e)) (q (w 0x157a484c66310ce 0xa2410c49df8b32 0x73c3d788050096 0x18b416a8865032a) (w 0x1f3a432c78d10ce 0xbc40a383211356 0x76c2b189a30212 0x188410c8217032a)))) (q (q (q (w 0x174c32c862d0c52 0xc1c433888b1296 0x24242cb84ab10ca 0x8144db846b114e) (w 0x198c3d7804b06b2 0x107620e856290cb 0xa2440281cf04be 0x21924d5c6290502)) (q (w 0x174c4db89ab13c2 0x222c4a5846b114e 0x1fb2432c66310ce 0x26dc314886511d2) (w 0x252c23588a70ba6 0x11ae33188671116 0x18b40e482ff05a9 0x198c23589ae90cb))) (q (q (w 0x16942ae446b9212 0x114423748e9874e 0x222c43389749213 0x33c00982409357) (w 0x964301802704f2 0x70414e88ab134e 0x11a43c686650c5a 0x252c22185cd136e)) (q (w 0x21d42d588671116 0x19da013c66308d6 0x22ac3d742798d42 0x1e34316836502a6) (w 0x201418c8867136e 0x198c4dc8849004e 0x20cc17a89dc804f 0x9c13c88a28887))))))) (q (q (q (q (q (q (w 0x219c445894b0b9a 0x175c4d340278cc6 0x212419180269157 0x18b422186631372) (w 0x198c4db878d10ce 0x229c2e98948804f 0x252c31485830b26 0x11ac43a88671116)) (q (w 0x110e33180270fda 0x12a44cc83611065 0xa2418c862d0c42 0x173413c88a302a6) (w 0x1ebc0dd8189100a 0x2dc05f80c70032 0x219c445894b0f1a 0x9c3f689b91092))) (q (q (w 0xb4c4db89b50cc6 0x27644024361936e 0x222c4a582810512 0x1fb44dc884910ce) (w 0xd843368663004e 0x252c4d889a89293 0x26e442488671116 0x26664db83610cc6)) (q (w 0x240a12ec06704b9 0x84c12e8805034a 0xc8417881db031e 0x6418389a31332) (w 0x1f3c05b80bf018e 0x188433682d51292 0x252c3c6862d0c52 0x21d44db88671116)))) (q (q (q (w 0x1fb44dc836108d6 0xea42218663004e 0x63e0d4897c804f 0xf5a1b0c0cb0f9d) (w 0xa241b544438722 0x236e15688da88d7 0x2392364c6c900e1 0x2e43e748e58176)) (q (w 0x252618d82cc9207 0xab44818989100a 0xec42b188e5103e 0x22544a5878d0c52) (w 0x198c4458867004e 0x2252336c3a90cda 0x9c4db836186c2 0x240e1dd857291cb))) (q (q (w 0x252e070864b05c1 0x229a4c4c1f101fd 0x187423749998352 0x275a4d4c2cf1347) (w 0x6a448f49af872a 0x37406c88c49363 0x26de30a846e936b 0x26e629e853f117d)) (q (w 0xb524ebc05b07d1 0x18bc2c049d98c4e 0xbac13d891693bb 0x10ec1ec491785da) (w 0x279e2db867493c7 0x146238bc71707e5 0x27a6246848f08c6 0x15da48ec2f91239))))) (q (q (q (q (w 0x4124f5c64d0bd2 0x98416f49ed81c2 0x1c0e3a4870293df 0x1aa63a586a90009) (w 0x27c622b84f508f9 0xb324f9c1cb0abd 0x150c4f549f59346 0x27e630882cc93ef)) (q (w 0x12024fdc2a106f9 0x10b430349fd88a2 0xc144a849ff8866 0x16fc2a2855e92a3) (w 0x1a5431086928b7f 0x51606a81448d27 0x1a561a5834d0105 0x1f72489c2a11225))) (q (q (w 0x162c3f548e191c2 0x15fa470c8e10b2e 0x1fa2500c03d007e 0x235a501c1af0342) (w 0x1f8444386930642 0x28162198431104e 0x281e1a283430105 0x2502454c6391151)) (q (w 0x250617582e901e6 0x7fa504c1a9059d 0xa563018579052a 0x282e228849908d9) (w 0x28362cf85e90c0d 0x20aa507c2ab05bd 0x225a508c63d0c7e 0x235a509c4a70932)))) (q (q (q (w 0x6a44014a158556 0x129c25787a8942f 0x276e31c89da9433 0x1b3223dc47b0ae5) (w 0xf0c24746cd8e86 0x18942474a1b8ca6 0x1d2c37144898912 0x1c40ab848f8d8e)) (q (w 0x28762ec85808dc7 0x11f250fc5990af1 0x1c2510c525079a 0x16642ae448f891e) (w 0x14044784a238a86 0x3dc2444a258a06 0x26a625789a8944f 0xbaa514c62d0d21))) (q (q (w 0x1b9a515c65701f6 0x1cfa37bc6f70e86 0xfcc2f0870f0e9a 0xd4c03e83508e1f) (w 0x1435886de86a3 0x186c16743538236 0xbaa516c5530d63 0x186c2a94a2f81f2)) (q (w 0x28ce2a381929463 0x156251ac0ad0241 0xe541eb4a37872a 0x1ab635680049473) (w 0x25e600289790da5 0x1b5c366c6cd00e1 0x275e1e189d69477 0x28f622880e108fd)))))) (q (q (q (q (q (w 0x28fe32983c30aed 0x239209ec4310279 0xe2c1e348e58cc6 0xf161c583c4878f) (w 0x14621e4c38b0791 0x284c45745198862 0x80e01e8202915f 0x8020ffc03d03fd)) (q (w 0xec07e4201807a 0x1136216844c81fb 0x17202fc03900bd 0xe241da405d8072) (w 0x24ee15f893a876b 0x3aa13ac43304e9 0xcc07640eb8066 0x10fe212843e81db))) (q (q (w 0xefa1dec0370779 0xdc1e043bf806e 0x136018804c8783 0xe82027c031009d) (w 0x10a428343a18702 0x141621485048a0f 0x1782284c4290a11 0xe041d145e18856)) (q (w 0x10f6212843c8747 0x15022f1c42b0bc5 0xe1422e4541870e 0x7b601a81ec88bb) (w 0x7aa074c03301d1 0xd40f741eb806a 0x23de02d88f683df 0x25da4b4c2b312d1)))) (q (q (q (w 0x16144bd49778716 0x139e23084e692f7 0x4224b9c65312e5 0x126c51e4a13895e) (w 0x237e01888de947b 0xeda464c5891191 0xe244ba43b79242 0x25d61c389b89243)) (q (w 0x22ca387c42b0e1d 0xcc4da48b38c96 0x250617e8940936b 0xa524dcc49d1441) (w 0x1ad400242959402 0x1ad63658070800b 0x1c2363c6c700e1 0x1c541f940718d9e))) (q (q (w 0x1b2e390845c87e7 0x150222ec71f08b9 0x1ce42a046cf8e6e 0x150639a85408e2b) (w 0x1b1a36dc74b0db5 0x1d2c2a046c78e96 0x1b0e3a686c28a83 0x1c92380c74d0e01)) (q (w 0x1d34356471f8e9a 0x1c863a689568d5b 0x1c1a367c74d0d9d 0x1d2436a47078e92) (w 0x1bb63a486ec8dab 0x1c52002c7430009 0x1cc438447158e86 0x1c639880708e13))))) (q (q (q (q (w 0x11721f9c73107e5 0x1bf4362445d8e62 0x1b6637e86d88d8b 0x1bc2374c6fd0dd1) (w 0x1bf437c46f18dfa 0xe3e1c780188df3 0x621c4c3890031 0xe3400c43f787ee)) (q (w 0xdfe1bf8018871b 0x621c5c38b0031 0x1dac00c44018802 0x1c9642780188dfb) (w 0x62398c8510031 0x1fdc00c47359096 0x1ce63ed80188e6f 0x623a1c8670031))) (q (q (w 0x1ef400c474990c2 0x1d3643180188e97 0x623b5c8590031 0x20dc00c47bd901a) (w 0x1fde41180188fb7 0x623cec79d0031 0x54202401990ba 0x360068404802b)) (q (w 0x101200bc0170809 0xe0c1de44058ede 0xefe1c183be877b 0xef21e0c3830781) (w 0x109c1df43bd884e 0xf0621383c0877f 0xf1a398c7770e61 0x10bc1e243c7885e)))) (q (q (q (w 0xf2621783c8878b 0xe2a1bfc76d06fd 0xbc37e438b807e 0x1c963ba87248dfb) (w 0x25da202c7770809 0x199c273476f885e 0x1cd63b8873489cf 0x1ce239bc75d0e6d)) (q (w 0x1e343a147398eb2 0x1d263c387488e87 0x1d323a5c7550e95 0x1dfc3b5474d8f12) (w 0x1dae3bd88548eab 0x1f6a3bac7610f79 0x1d943fb47778ed2 0x1e763a8879c8ef7))) (q (q (w 0x28f200cc7830031 0x543bb47bd8c96 0x1fde00a876a8fb7 0x15ee2bd86230afd) (w 0x187a406c2ab05c1 0x7ec3a148238a76 0x1aca41bc6391152 0xf1a425c2af0562)) (q (w 0x213e244848b0ca6 0x21463d784b51145 0x215643484b110fd 0xdfe1bf87251189) (w 0x862392c64505bd 0x106c1da4859834a 0x1eca20dc5610abe 0x1b441e0485d8632)))))))) (q (q (q (q (q (q (q (w 0x7744da46d1884e 0x5c3fb486183c2 0x218e27989648fef 0x219e00b80150e95) (w 0x255e00b80150f39 0x25a4430c86105bd 0x259619c86450566 0x121a4bbc2891359)) (q (w 0x241c07549ad8c5e 0x1cda483c0a30236 0x324dac015002e 0x19dc33286670bae) (w 0x165451c4a018ce6 0x28f605b876a9443 0x1782520c8151276 0x16cc521c0710e8a))) (q (q (w 0x197c341831504ce 0x291e275852a948b 0x20f450080170fb5 0x199c33b85d70b8a) (w 0x343bb47db8ce6 0x1dd2500c017002a 0x292600b8015001a 0x19cc2e085cd0cce)) (q (w 0x11ba525c8130cee 0x543a44a4d88aa 0x26d600689b4949f 0x61a528c7fb0b9a) (w 0x124229fc2330a7e 0x54408449dd93ba 0x13fc4784a53808e 0x173c33b4a5589ee)))) (q (q (q (w 0x22e62ca88b894af 0x162452cc5370ae5 0xefa324c64903ca 0x1e7252dc6b50e0e) (w 0x6ec0e6878f016e 0x29764bb879305aa 0x29524a6c6431299 0x1c5a52fc43b086e)) (q (w 0x298e2748a6189d6 0xb52532c3950aa9 0x197c4a64a67857a 0x29ae13d820094d3) (w 0x29b607d8519090d 0x5c00680150ef5 0x204c5244a6f904e 0x197c194894c9493))) (q (q (w 0x174c2e18a4894e3 0x10f4355871894e7 0x14dc2c4855294eb 0xcc419986b494ef) (w 0x29ee1df847c94f3 0x1ddc00a80671469 0x15742af802d037a 0x19d431486650cce)) (q (w 0x15da51ac83d0baa 0x123253ec3b90bb2 0xc40824a6d94da 0x68450b4a7f8066) (w 0x219e0068866942f 0x1fda500c83d1401 0x170c33a47f7801a 0x166c2ae45c38cca))))) (q (q (q (q (w 0xcf43424a81874e 0x114c274846e9507 0x2a1e1a2829a950b 0x1ce2544c24512dd) (w 0x2a2e0068017002a 0x2872546c3290d09 0x17642bc4a1d83b6 0x2a2e3f08a8a951f)) (q (w 0x11bc23884eb0745 0x1b2438086ad08aa 0x2a4e35188089523 0x2a5632f84ff1505) (w 0xe1e1c283870c3d 0x2a5e21584290d01 0x7bc275853d0e41 0x115410b861f08de))) (q (q (w 0x1ab42cb804b0526 0x1b2454886f50dde 0x2a141c386c700e2 0x166451a4a91895e) (w 0x211c3f987b9108a 0xcec34185df0d46 0xb5c32f8a971522 0x6a40d381991326)) (q (w 0x2a5453f82ad059e 0x2a46257863914a6 0x56a54cc0a306a5 0x4a43424a9b891e) (w 0x1c5430f4a9d824e 0x1a0c22a85df0bba 0x1b94373833b0d66 0x2a5c54e815b1536)))) (q (q (q (w 0xe8a0adc65f070e 0x11542378471081e 0x1b1c36486ff0d5a 0x197c0988a828e2b) (w 0x138e2718a989507 0x1a1434185df148a 0x40c54187150676 0xe1c54b815b1386)) (q (w 0x85a0adca7f0cbe 0x1504340858d0ad2 0x1c9c27783f109b2 0x103c1d186ff0e06) (w 0x18e430f846f08e2 0x25e40764541895e 0x2a66228845512f3 0x1c7c36783f109dd))) (q (q (w 0x85c2b581ef0dd6 0x1504207859707b2 0x2a6430f846f08e2 0x41408480910126) (w 0x56c0358069008e 0x6a41c38a7f1522 0xab41678199034e 0xb5c25786390cbe)) (q (w 0x60418f831282b7 0x2a4a0c0c2b9032e 0x13ec076415b82b6 0x187c29b8a448a83) (w 0xaec22a80a30e2a 0x1b3436b80ed0006 0x4241b48043050e 0x54c53889cd1386)))))) (q (q (q (q (q (w 0x15ae194865f152e 0x1b3e22984d908dd 0x1d7c2b586a11031 0x12bc31c89bd1016) (w 0x52409881029523 0xa3c0a783689533 0x1a1454c8a909537 0x18e41948a9b0cbe)) (q (w 0xb5c0ad8a91895e 0x2594351882082b7 0xab41678387034e 0x18e4549865f152e) (w 0x2a7454181029527 0x46c5224a9f8cbe 0x78436486dd1543 0x235c16f86cf01b2))) (q (q (w 0x2a4434282b312d2 0x197c54b8a930652 0x12bc31c8a9f14fe 0x2084352882c9523) (w 0x1ab439685049527 0xe1c0cc81a71296 0x20621c3c2ad059e 0x1b3c1c388090d4a)) (q (w 0x2a4c19c80d90d0a 0x294c0828109029e 0x29fc54f8a91008e 0x56c25786390cbe) (w 0xe1e2ea867482b7 0x2a4635186971091 0x2a4e143832506c5 0x402180ed0209)))) (q (q (q (w 0x1b3437f86d70746 0xd92551ca7f0d8e 0x1a5c40f4aa5864e 0x56e0ad8a91137a) (w 0x2a9e1c2838108e1 0x2aa615c82bb0d59 0x147c39085af0d01 0x2a5c237861f09d6)) (q (w 0x2912555ca85154e 0x2a5c19c8aad91ae 0xa4c1094aaf8cbe 0x1c82149c2330306) (w 0x272c1cd85530b72 0x77c4238991108a 0xc4c0c3831f03b6 0xa4e0c08aa70526))) (q (q (w 0x61c51a82330fe5 0x160c2c9820d108a 0x20e43dc88410526 0x10c35681810d46) (w 0x2abc076899d020a 0x186422884550236 0x2a1455382c71556 0x1b7436386fb0dea)) (q (w 0x29fc36686d70d92 0x18e454f865f152e 0x176c53d4181895e 0xe7c3908aa30d02) (w 0x1ab4275851f072e 0xae415d846f08e2 0x1c1c0c0861d0566 0x197c54b86c90d6a))))) (q (q (q (q (w 0x2a145538a9f14fe 0x9520c0c4af0c72 0x104418f86b3032e 0x1adc37d839d0826) (w 0x46c36f86e10db6 0x187422a8a45061a 0x1774132847308de 0x1a0c28f85df04ce)) (q (w 0xb1c0c0833b0d0a 0x2a7c53f865f152e 0x12bc31c8a85154e 0xe6c29c87208303) (w 0x115438a84710c3e 0x8363648aa70006 0x187c3408567077d 0x3b422884fb08fa))) (q (q (w 0x1b3436b8a85041a 0x2aa454b86b50e0e 0x2a9c32f8a970d92 0x1b4c36e811a841b) (w 0x28e54280a301da 0xaec23786b914c1 0x28c18a861d0572 0x1a0c53482670bba)) (q (w 0x10c4b2820d0676 0x6044e181030212 0x29fc32f8a97150a 0x12bc31c8aa7153e) (w 0x1a8c35088428147 0x1baa051c0a30303 0x294c0c0420d8d5a 0x2592051c4af0146)))) (q (q (q (w 0x54c2b581090086 0x2a7c53f865f152e 0x6061948a9b154e 0x242c237840f09dd) (w 0x1c8c397850508a2 0xa4e36786c70d9a 0xc4e35b872909dd 0x1144485846f081e)) (q (w 0x103c238431f954e 0x1154550439d88de 0x1b74390839d0c3a 0x177418f85050e5a) (w 0x1b3c0c082930bbe 0xca434286831536 0x29fc54f8aa70146 0x12bc31c865f152e))) (q (q (w 0x36c15c86b28147 0x14a429c85090c3e 0xe74390843d0746 0x6065428aa708e2) (w 0x1154076832310c1 0x1c8218fc61d08a2 0xc7c1ce81810cc2 0x1bfc38c872f0dae)) (q (w 0x1b1c36486cd0d6a 0x6060a98a85154e 0xc7e21284290a51 0x270c4e68a7f0301) (w 0x54c18f81090086 0xc941b44181895e 0x54c0c08413850e 0x8dc18a41819522))))))) (q (q (q (q (q (q (w 0x1acc39082b90cc2 0x13ac21e871d0e36 0x4ac02185290a4e 0x424097813101ae) (w 0x1bc0a589c30206 0x2a145538a7f0302 0xe3c31a406f895e 0x142429440d7871a)) (q (w 0x1b3438c872f087a 0x12bc4e184130d8e 0x1a5c3c5418182a6 0x10e0218108846f) (w 0x2a1454882370301 0x1bc307839d0c7a 0x1a5c4444181895e 0x154c38183a2846f))) (q (q (w 0x19d421e85b70e3a 0x2a6410782110a52 0x52c1b489c30212 0x10c2578327004e) (w 0x604548814b095e 0x18343078471073a 0x10e257823700de 0x10c037c697133d)) (q (w 0x1bc2578a528087 0x10e0ad80a30086 0x28e0198031020d 0x1a0a0adc4e90a4d) (w 0xca44bb418184ca 0x2dc063879c8827 0x84c00d8216884b 0x141634b87ae89df)))) (q (q (q (w 0x11bc189c39d0625 0x17f4210456b8d9e 0xb4c00b8067134e 0x11cc1c887a3084a) (w 0xda452e851f0f1e 0x199431686a10f52 0x10862e786750cce 0x17f60dd89a7002d)) (q (w 0x199433387a3084a 0x1e5421086750502 0x1e4c3c785cf137a 0x1a8450c86850826) (w 0x141432f86390652 0x199433389568843 0x1a8c3cc45058f46 0x40a021c0430842))) (q (q (w 0xbcc16a4421825e 0x66c2a94661857a 0xd0419f86c88db7 0x1bd60a9836a8dbb) (w 0x292237dc7db0fe5 0x1fba397c6650cce 0x9c339478b8826 0x21862e387ca8fb7)) (q (w 0x14c24abc5c71005 0x18f44b8499f888e 0x8c40308254946b 0x1c5c36486c50506) (w 0x29fc2748a530e42 0x7bc145821284ab 0x1d043a386ed0d76 0x1a1419c833b0bc2))))) (q (q (q (q (w 0x11bc12a856b0d02 0xe7c30c853b0a72 0x272c4bd85530736 0x2a7c32f8a97034a) (w 0x12bc31c8aa714fe 0x5c0068a4e84ab 0x2942362c8830b9a 0x1b142db85cf04aa)) (q (w 0x19cc33286670b8e 0x111429842558cee 0x29761458218949f 0x199c362c5c70d89) (w 0x298633b86730cca 0x29ee33286671401 0x1f6c12a859314c1 0x3428242558086))) (q (q (w 0x141633386650f46 0x2a7e33b86730b9a 0x1fda021c04304aa 0x1a8c41f425590f2) (w 0x22542e787fd0826 0xb4c52047f78d2e 0x1f1414089a7039a 0x54c20983690ffa)) (q (w 0x25ac351883f0652 0x19d4332866704aa 0x1a5c44a82c70fee 0xca418b88cc8fef) (w 0x25ac351883f1483 0x1a5c44a87f7102a 0x2a8633382548fef 0x19ca551c5d9147d)))) (q (q (q (w 0x170412a8aa98cce 0x1fdc555c6770b9a 0xb82021c0430f4a 0x9ac10b4337866e) (w 0x8640bf82168fef 0x2ac62a38562955f 0xbcc1be8a8706ed 0x2576329895c950f)) (q (w 0x1ce433286670bf9 0x173c05b80c70cea 0x2ace14083190fa2 0x17342e086671515) (w 0x18d255ac6770ce6 0x2acc3d84ab788c6 0x26f43e9836906ca 0x1f9c3f681530652))) (q (q (w 0x2ace3f086a10d2e 0x2ad455986a30fad 0x1b6a559c0430f22 0x263c3b146db8a76) (w 0xe141c0846c8ec7 0x2ad6160877a931f 0x6255cc04b07b1 0x2aee3e480b7018e)) (q (w 0x1a0a389c71309d9 0xce418a4abd8bba 0x2b0619c8682957f 0x2b0e36481990d59) (w 0x272a55fc2b3157d 0x15e2562c39f0356 0x2b1e32a854b03f6 0x2b26143833106c5)))))) (q (q (q (q (q (w 0x23c2565c3b90921 0x15ca566c7530f76 0x37419b4acf8c32 0xacc19a43378566) (w 0x2b46132870e866b 0x84a091c123061d 0x187a569c26b04ca 0x208a56ac2bb08aa)) (q (w 0x31c51e48238572 0xb4e169825e947b 0x1bce379873f0bc1 0x48e193812306c9) (w 0xc9e09281310a4d 0x231a56bc2b70c3d 0x11542384ad98a72 0x2b762a185ca95b7))) (q (q (w 0x2b7e23382c10c69 0x187a570c33914d1 0x126c4844ae38b5e 0x3e4232892c8937) (w 0x1edc063877a9213 0x1ecc05b873695cb 0x154430c846c95cf 0x2bae13e81fe95d3)) (q (w 0x2bb632184fb0d01 0x1a12577c5d90add 0x1a3a578c32f0c8a 0x1c0435f45ef8bde) (w 0xadc35646bf8742 0x36c4624af3856a 0xb141c440df81be 0x116445f4af58586)))) (q (q (q (w 0xbdc1764af788ae 0x16e456c4af9857a 0x2bee30b868295b3 0x144631986270a21) (w 0x15521f6c44707d9 0x1c1c3884afd8352 0x27121dec3bd15ff 0x1ac457e4b0183b6)) (q (w 0x69c56146b18352 0x33e01480ce9587 0xb3a14cc2a50531 0x5341b24afd8366) (w 0x24e2582c32d1607 0x13cc42749398b4e 0x150c2be484f81aa 0x6f40e88402960f))) (q (q (w 0x2bbe577868c9613 0x19c449086290ab9 0xbd44c44b0b8b8e 0x5b44fd4989857e) (w 0x2c360a9836893f7 0xed2587c3bb0add 0x83c0844b11805a 0x29de0d48a76841f)) (q (w 0x12844a5861d08fd 0x19744784b1381c2 0x182c32d8a54962b 0x2c6622f8474962f) (w 0xb7a58dc0a501d1 0x114423e4b1d92da 0x2c5632d8b14963f 0x1b0636386c100c1))))) (q (q (q (q (w 0x28aa588cb110ab9 0x12344f486330286 0x2ac07e4b218912 0x2c8e24684870282) (w 0x2c9633a86290abd 0x2c9e33985f70ce9 0xb0c32a81fb05e1 0x28a651482ea9653)) (q (w 0x2cae317862313a5 0x8a601180290451 0x2cb6198833311e1 0x28a2597c3950d61) (w 0xb2a514c1370276 0x13cc5774b319462 0x13f427a88f095df 0xa3c0aa836a89eb))) (q (q (w 0xcac0aa88f09667 0xcae1b1836b160a 0xd8c16f82070595 0x191450742078556) (w 0x7744624b35865e 0x1cb428348c583c2 0x2cde1dd84828a0f 0x14a259cc3bb08f9)) (q (w 0x1a3a59dc08f0116 0x17a4326868d0286 0x27de2cc89f6967b 0xddc1ba8a2904e9) (w 0x1c3213ac3470ca2 0x181a386ca0d167a 0x57c0414a0d888e 0x2cfe14e89a69453)))) (q (q (q (w 0x2d062f285490af1 0x15262f28549147d 0x19d2514c16d1451 0x166456e4b438b9a) (w 0xb2c30d855495bb 0x24de3508936968b 0x24ba5a3c61b11a5 0x45a497c6970c9a)) (q (w 0x24c25a4c2fd01e6 0x1bfc1d0493185fa 0x16dc33b4b4b8d52 0x195c25e88ea969b) (w 0x3cc1774b4f81ee 0xa8414b8a070106 0x18642a842a1860a 0x193c46142ef88e2))) (q (q (w 0x10043aa838b0076 0x243e0df890e9187 0x257a20ec41f0839 0x2041ab441f8baa) (w 0x12cc084495f80fe 0xf0c2bf44b38096 0x23d22bfc6530b46 0x246c17348f58d46)) (q (w 0x1f0e3e1886685cf 0x72c0dc838b0af9 0xb144d041cb8a86 0x246e18b836490cf) (w 0xe2a4d0c595165d 0x12543f24b2f8586 0x45a5a8c7e30fce 0x7ec1764b538046))))))))) (q (q (q (q (q (q (q (q (w 0xf842c04b558586 0x54c25943e18af2 0x19c4314856296af 0x8b2490c5c71242) (w 0x10c43464b5980b6 0x13fc3424b5b8866 0x1b7632286dd0d92 0xd245aec5ed0d1d)) (q (w 0x11d405d83888693 0x2d862ec857a96bf 0x2d8e3a480b70f95 0x1d0a488c2bf1221) (w 0x1a0a5b2c1b7038e 0x19041988b678bbe 0x19060fc82ec8663 0x26ca567cacf0901))) (q (q (w 0x9411549b38586 0xf41764025844a 0x31c5b14b698076 0x4fc1744b638f96) (w 0x185423e4b6b85da 0x22fa5b6c4fb129a 0xf6a5b7c3930732 0x14dc4814b718876)) (q (w 0x14aa5b9c5871207 0x12425bac43b02aa 0x296207cc46501f2 0x7cc2bc4a598b0e) (w 0xa5c5144b778a96 0xe3a14bc37506ee 0x2de623a802b0156 0x3fa1e2c03f0789)))) (q (q (q (w 0xe441ea40ff96d2 0x2c1e2ce8b0696f7 0xa5e14b89fb140d 0x27ee06480b90ee9) (w 0xef25bec6590ce9 0x19da1dec4fb09ee 0x161c2a94b7f8b8a 0x543a14b818a6e)) (q (w 0x29925c1c88b002e 0x1f3a532c5370b0e 0x345c1416b82d6 0xfc1e34b839116) (w 0xf2601f83c8878f 0x26d23b7c03f0edd 0x1a8c52b49b58ff6 0x255e2e78956970b))) (q (q (w 0x28f2212c0bf0849 0x13042884a3d8196 0x288e2e38a228a23 0x3e22a4c59f0a91) (w 0x195c43340f98cae 0x20de41b89da90cf 0x1b42528c5cf14a1 0x126451a46d1806e)) (q (w 0x17262e488e8946b 0x277a474c5431501 0x195c4e949df8a86 0xd2634e834893a7) (w 0x14fa2c3c587135d 0x174459f453f8572 0x72e2ce81ca8ba3 0x29b248bcb69122d))))) (q (q (q (q (w 0x1f0456649af8cae 0xe161c28af68f83 0x2d2a4c4c0131311 0xbe414b4a6d8702) (w 0x2a063178b78852f 0x29521dec4290779 0x1bf41bf4a558852 0x1bf62148a2486ff)) (q (w 0x2c4a06fc03301bd 0xd44624a258c96 0x192e32588b0918b 0x2db227ac42909e9) (w 0x10a452f48b18c86 0x2b361c08b6e94bf 0xa4a2b5c4290ad5 0x2a9c38a42938852))) (q (q (w 0x10bc219857a8e2b 0xf401f857a95ef 0x262600889889627 0x15aa1dec3830779) (w 0x6bc402456b954e 0x2cfe2db85cf0aa6 0x2162547c1db151d 0x25b446b48598b2a)) (q (w 0x2db603381209697 0xbaa247c48f02b1 0x6643594b6f85f6 0x9dc1aa41a7834e) (w 0x64e5b582e90326 0x29ba13bc04b020d 0x1a8c33b4b798b82 0x17045548a6e970f)))) (q (q (q (w 0x2e263518b870b9a 0x1d125c5c19515a5 0x11c0834b8d80e2 0x9b43404b8f82a2) (w 0xafc55a4b918d0a 0x196032825e956b 0xb4a5c9c5c10ced 0x1064300411d823a)) (q (w 0xef42b742d38c0e 0xb5415f8ae4877b 0x2b96227846e8833 0x19d21b8c3711565) (w 0x1c925cac5d50cce 0x1244f147258672 0x175c2e2801693c7 0x9de0708276972f))) (q (q (w 0x154a5ccc2ab1295 0x183416f4b9b832a 0x164c4484b9d8c36 0x184416e4b9f8fc6) (w 0x164c3e942dd85ca 0xbfc48842e59036 0x1a940b785309743 0x1c9615987249747)) (q (w 0x27fa4eec65313b9 0x25ea5d2c5a70546 0x168457b4ba7835e 0x2eae4bd88869753) (w 0x154a5d1cba30f85 0x2e6c16a4bad835e 0x14dc5d64b9b85fe 0xaf45ad895e975f)))))) (q (q (q (q (q (w 0x204c4658b9b0c4e 0x1cc25cdc537175e 0x71c1768baf8156 0xbfc46582d512be) (w 0x2eb440948cb9742 0x18b431086631196 0xa8c2c185371736 0x10b421986a311ea)) (q (w 0x232e5d488870b6e 0xc341b1824512f5 0x1a4c47ac88b0cbe 0xb5c1598323069e) (w 0x20403f84310866 0x2d6a4afc83d0632 0xbd416a4bad8ca2 0x25ec0ca81af1026))) (q (q (w 0xbd45334bb18c4e 0x6540d788131767 0xbb40148bae976b 0xbd415e891105aa) (w 0x198c34b8b5a975f 0x2ebc5d3881296b7 0x2ea444385b71762 0x16dc34b88f4975f)) (q (w 0x209c19182b30632 0x20f45d7882712be 0xff41ff86c51196 0x232e5d488870b6e) (w 0x1c84142828d0d91 0x232e46587fa91eb 0x80a4ecc21b13b1 0x18c415e82bf0aee)))) (q (q (q (w 0xb5421780810866 0x80e4ff821b13b2 0x221c4af8a67104d 0xd642db85a1043a) (w 0xa044c542038406 0x16840fc89ff104e 0x86e0d7897b110e 0xea43498bad069d)) (q (w 0x1fc21884331116 0x87c4ff40818102 0x86c409421f8442 0x1fec2db80810406) (w 0xffc3628359043e 0x2e6a040c8cb07fa 0xb2a101c2d50c5a 0x6bc10dc2ad0636))) (q (q (w 0x221c10188130443 0x220c2c185a1043a 0x20f41518ba50c0e 0x10b4219821f0102) (w 0x20646587fb0b6e 0xcbc101c2b305bd 0x876445883d104e 0x8740fc8bb51755)) (q (w 0x1a5c445863903b6 0x16dc1fe83ff0d8a 0x232c04086a30ff6 0xd1c34940818fc2) (w 0x2062e78080843b 0x87e41382b31409 0x221c1a7c9cf15ed 0x1fec0d2828912f6))))) (q (q (q (q (w 0x20f444185930b6e 0x232e04085c70b9e 0x2eac4418593069d 0xa0414f87fb034a) (w 0x16dc21684330c0e 0x794392429f9106 0x232c351829e869f 0x87214fc0810b8e)) (q (w 0x1e8a10ec4310866 0x124c0a3887b04ee 0x14b429884b9098e 0x87a13bc42d0862) (w 0xb7210fcb5b0c9a 0x6945d548cb81aa 0xb6c1e7821492bf 0x13ec4a6847f08fa))) (q (q (w 0x21e413b887f1317 0x15643098619072a 0x21a443d84a3118e 0x160c4af859f0ca6) (w 0x222c413863f034a 0x273e06a849092bf 0x76c43d82e308be 0xe542c0898b10f2)) (q (w 0x14d430d86130c32 0x231c2ac886910aa 0x21fc4bd88870b3e 0x160c21784310866) (w 0x21e24c5c63f034a 0x9de4418a3704ee 0x9dc434859f1755 0x87c445895f1316)))) (q (q (q (w 0x6942c18205104e 0x2d3c43d421f9106 0xf3c52a87a308fa 0x854141828b0096) (w 0xe4c2c081db0426 0x231c2ac85350c32 0x10cc43f885515b2 0x19544268773085e)) (q (w 0x21a431c8a3710f2 0x221c2cf8ba3034a 0x87c10e888b1192 0x10b421883f514a2) (w 0x2042db83fd07fe 0x220c14f85f70b06 0x193432a895e843b 0x231c0ed85350b02))) (q (q (w 0xa244bd88870426 0x160c2db842f0866 0x1fec0d288830bee 0x220c10e883d0b9e) (w 0x2062e3829f0102 0x33c330421d970e 0x87610e883c843f 0x6ee0dd81cd0e61)) (q (w 0xb72032c1c300c9 0x55435d41c383ca 0xa7e4d6858084ef 0x9a4022884b0d69) (w 0x84c10c8155029a 0x2374144846b06c6 0x16943f088690342 0x21343b984230b4e))))))) (q (q (q (q (q (q (w 0x25f2022c31d0b06 0x1144418423835e 0x2fc3e1404590fe 0x14d61fe83ff07ea) (w 0x181434b83291115 0x10cc1b583650502 0x1e8a2fbc081085a 0x204c2fb81530a6a)) (q (w 0x21fc10e87fb008a 0x11610e87fb0632 0xbdc17a817b1565 0x3e40dd82d50196) (w 0xfd4538887b0f86 0x1fc03b83ff0862 0x21fc1ac842f07fa 0x19445ad4077857a))) (q (q (w 0x1fc03b888a80ff 0x1dc4de881280ef 0x1fe4de821c80ef 0xcbc44586970d25) (w 0x6ee21884330642 0x25a22fbc0810ce9 0x19644a6887b139e 0x222c2fb862b0c42)) (q (w 0xda414086050d2e 0x10c421987a302a6 0x21fc040842f085a 0x19c20ddc8270376) (w 0x10c6331842f8d2e 0x1fc40985350375 0x11610e804500ee 0x116022808104f1)))) (q (q (q (w 0xd8a03bc657138d 0x78c10b407f8652 0x2c3405f87a28377 0x1fc18b87c31026) (w 0xff41ff83f50652 0x21fc445883d0502 0x17fc35186970d42 0x20421684330c06)) (q (w 0x72449c4045808a 0x2060ca88b880ff 0x2aca10ec0d50905 0x1ae438543f5828e) (w 0xffe191836287fb 0x2a02216c39508e1 0x18bc25d892d0076 0xca448d44338a96))) (q (q (w 0x149c20585288a6b 0x18160158af48bef 0x1a4e2cf844707c5 0x22b2398c611059d) (w 0x279c2a847738976 0xdb407d82e68f47 0x11d207dc0451226 0x114041436d8056)) (q (w 0xa6e022829a8107 0x245a3f0c04513d1 0x1144a047fb808a 0x1a5602286949027) (w 0x5a413c045140d 0x11400a4017808a 0x36022800c802b 0x17f241ec045150d))))) (q (q (q (q (w 0x11414c45fd808a 0x212e0228b0a8533 0x2c82426c0451451 0x1143864855808a) (w 0xa5e02282968e1b 0xa82434c0451241 0x1145cb42a1808a 0x116022891290f3)) (q (w 0x14223b9c45f0ee5 0x285c3e8487b8e66 0x198c339487f9406 0x221e0a981069107) (w 0x15e2216c4ad0859 0x6240ff44ad8bd2 0x244e19082e69117 0x24343fc491783b6))) (q (q (w 0xea61d48672921b 0x1fb445389a11129 0xec01e82e69237 0x9d613a89249243) (w 0x121a48dc91b10e9 0x17b40414941878e 0x1a54348868f0a2e 0xec01f848c8bdb)) (q (w 0x257e0d487308d1f 0x265c42a498b914e 0x22a44ed86370786 0x404428863d113a) (w 0x18e442488a302a6 0x265e5ab887490a3 0x18e442488a310a2 0x2e0c57a8ab690a3)))) (q (q (q (w 0x288c2a185c9075e 0x229c4d0c5490f1a 0x12ec44a802712be 0x227445489db0c6e) (w 0x21444cb86390c7a 0x214631c88491146 0x152434983a51705 0x12fc28584bf0786)) (q (w 0x18f444e88a90786 0x1ac2285c6370c72 0x26841c888a70b26 0x276c31b80270d26) (w 0x227425f88a90786 0x142c44a86390c7a 0x150c4cc450b8c72 0x239457a86350e62))) (q (q (w 0x1e3431b8b1906da 0x12e422f88a913b6 0x214431c863d113a 0x1ac62cc884a8d27) (w 0x246c31c88a900de 0x214428d850b0d26 0xb1c18486390fda 0x1a5c33943098202)) (q (w 0xc24349c6630a17 0x1cc600b87348613 0x288a428c59f13d5 0x167c2ff491b8722) (w 0x7ec07f45ff8bd2 0x234e469889881ff 0x26124afc4470a59 0xdb43a149978cc6)))))) (q (q (q (q (q (w 0x12ec31a89090586 0x19ca219c45f0866 0x239418489998d46 0x1a6c33943098c72) (w 0x5c006874c9343 0x17a449249ad802a 0x5c1c449258d3a 0x273e20289c7802a)) (q (w 0x21c21d9c3b30762 0x624ecc5970b26 0x27a600a800d002e 0x12e431a86051631) (w 0x5c3aa460588be 0x2cba4f5c00d002a 0x119431a49ff858a 0x27cc57a81cb1407))) (q (q (w 0x19b42e38a231272 0x1e3431b859d0a86 0xc2445489db03f2 0x72e31c863d113a) (w 0x16443068b3f0ce9 0x22744ed843310ea 0x18e431b88a90c7a 0x239431c81cb114e)) (q (w 0x17c433a44338c72 0x7e431e889d0afe 0x10cc44a802713b6 0x19cc31c88a90612) (w 0x18e42198895004e 0x15fc21688748aff 0x72c4538433112a 0x20a0e5c6390c1e)))) (q (q (q (w 0xa6438641f583ea 0x15ec59e834b078a 0x7e43318697125e 0x16842f48b131422) (w 0x340ec8226885b 0x1804169809b0b9e 0x1a3415285150c0e 0x26e56386970bda)) (q (w 0xbe4174862d1249 0x226a0ecc1f9068e 0x2102113c63b0c7a 0x20fa219c63d062e) (w 0x2d0404d457f862e 0x16842f48697132e 0x7e421982c70c6e 0x1dda04dc1cb0612))) (q (q (w 0x3c0038011062e 0xc5c410409b8136 0x211a04dc63f0136 0x72c331809b062e) (w 0x2e2204dc9f90c76 0xc240e5809b03b2 0x1d320ecc63f0c6e 0x9d22f6c00f000e)) (q (w 0x17b413ac69b0cc6 0x20c41a382f91366 0x18ec31f809b03b2 0x26e18486370396) (w 0x15e20e5c3170f71 0x28320ecc5810ede 0x16542aa43098b56 0xee45b04595872a))))) (q (q (q (q (w 0x199c1d945ed83b6 0x181458c860f8cca 0x165630685948c0b 0x8a2306c0290445) (w 0x21aa114c2fd03f2 0x21b224ec88d093a 0x127624e8495094a 0x204a386c1f11279)) (q (w 0x15f23b7cb690d2a 0xf742ff493d83f6 0x27dc2e38a23078a 0x17fe14c88b687bb) (w 0x3400a80170e91 0x19ac28a868c916f 0x19ae0d485948a2b 0x5c60b881610105))) (q (q (w 0x265e24886670a31 0x28fc02b827d0105 0x9f62a1859b1322 0x20a4d9c2a70c11) (w 0x7e415045178a2e 0xf6636883d88543 0x27ce17e81f905cd 0xbb24fbc66b114d)) (q (w 0x281e42a8a0593fe 0x1d0a502ca05160d 0x283643382ed0586 0xb43a18af51405) (w 0x171c511866d13be 0x2372514c5430f1a 0x277c0de8805063a 0x184431b85c71452)))) (q (q (q (w 0x212431e889d13b6 0x8a45024a678c72 0xed2502c2fd03f2 0x19b451489330016) (w 0x1e3430286a11446 0x299c3f646058a86 0x3dc31b8599140a 0x1ebc31e889d13b6)) (q (w 0x229a499c6390136 0x18e44248639031e 0x16841148a06831f 0x1fb417e81f9140b) (w 0x276c07b8637031e 0x26c3d7863d113a 0x24cc4c5418f8c72 0x8a450649338c72))) (q (q (w 0x3dc17e81f90b42 0x18d4242857c9317 0x166451482c303f6 0x24cc3f644858a86) (w 0x1ebc4ed86371316 0x18e431e889d0136 0x20dc05887ce9267 0xbec42a89ff05da)) (q (w 0x22744ed80f70c6e 0x18e404d87af0c7a 0xd142888a2a906f 0x9f4302451185f6) (w 0x144408b878d0c6e 0x3dc17d8b53106e 0x1ebc31e889d1266 0x9f64ed86390136)))))))) (q (q (q (q (q (q (q (w 0x184413e8a09114d 0x154413427d8c72 0x45c13e87ed13e6 0x18f444e80f70f1a) (w 0x26c3d7893305f6 0x121213ec9db0c72 0x12f444a8485804e 0x22744ed863704fa)) (q (w 0x18e404d87af0c7a 0x21d425e889513ee 0x18f444e827d0986 0x9f631c809b0f5e) (w 0xb0c02a860d0e85 0x27cc43382ed104e 0x9f43f681f90542 0x1e3431b893305f6))) (q (q (w 0x18f444e89db01ee 0x9f631c809b0f5e 0x9f40b58a67031d 0x5ae31c809b0f5e) (w 0xbec0b881fd1229 0x225431b8484831f 0x9f40c7816b097a 0x1e3431e889d01ee)) (q (w 0x276c31c809b0f5e 0x130c44a887513ee 0x9f40c7816b097a 0x1e3431e889d01ee) (w 0x18e44ed809b0f5e 0x5ac4c587ec82d7 0x18dc4ed87af113a 0x5ae31e86390136)))) (q (q (q (w 0x1e640c7c31713f1 0x1a5c1ee41fd8136 0x255c217427d82d6 0x198c18e854d02d6) (w 0x255c4ef42a182d6 0x184416588dd032a 0x1ac2150c2a10a9a 0xa841eec6391522)) (q (w 0xf0c59588508543 0x3043dc448582d6 0x18fc24288208a23 0x63c0fe863d1082) (w 0x12142ca8838890b 0x6a40fe8511107e 0x7f6150818f108a 0x1844219827d11a5))) (q (q (w 0x63c1ee427d8c7a 0xa8433588448543 0x130c41c84bd107e 0x9f40fe809b0f32) (w 0x1a6c44141fd831e 0x7f60b581fd04fb 0x5aa150cb4d0aa5 0x24943cc43dd925e)) (q (w 0x5ac331809b031e 0x18f421687e48867 0x1f5a216c1fd02d6 0x17fa242c1fd031e) (w 0x63c3bb800700a2 0x7e443382ed0586 0xf741a6848505fa 0x5ac31b842d01ee))))) (q (q (q (q (w 0x5ac33189250866 0x8a62d0822887bb 0x2de4300442d8eee 0x2cf414c82d30a2a) (w 0x198c2f485a10d2e 0x145c34842d38eca 0xb4c3ea437b86f6 0x18fc31b83dd1422)) (q (w 0x211a0b5c1fd02d6 0x63e0b5863b031e 0x18b417383490401 0xd1c5b782fb0586) (w 0x3dc0c786371152 0x20c404d87ad044e 0x7f631d816b0c7e 0x7f448e869b06f5))) (q (q (w 0xbec5b789210c5a 0x22a431b818f068e 0x20c404d87ad01ee 0x5ac113863b0c7e) (w 0x3fe00980fe8137 0x64a0b5c54b1279 0x7e415e854b036e 0x59c3fd418f85ea)) (q (w 0x6844be4115822a 0x2c405e876a8327 0x2e44387868083fb 0x2dac08885fe844f) (w 0x16842be863105da 0x44617e81f90caa 0x171c1da802d13bd 0xc5c3e942d39446)))) (q (q (q (w 0xd262e78674868f 0x534293437b8fde 0xe5e1cb846c876b 0x1dd21eec1a91171) (w 0x171c33a4433862e 0xc5c18c87ee890b 0x145e32f86828a2b 0x23422cac65516a9)) (q (w 0x1654302c7750866 0x3dc08980b1017a 0x1f4a306c469099a 0x2942308c9bd0f16) (w 0x29c440b46378b82 0x26f440a84bd0cd7 0x30444a469b8c1a 0x1fda306c60d0d36))) (q (q (w 0x22c43058b1507a2 0xd7c0a6835b129a 0x2dd42928527086e 0xa1c1b4435f89f6) (w 0x1f1a1e8c6b514f2 0x26f43da469b94e2 0x1c42306c60d0d63 0x2534542839d0cb6)) (q (w 0x2bfa3c5c45106b6 0x196c32e83bf0812 0x25344588a0b0a4a 0x27f43be47f789f6) (w 0x215a3bec033006e 0x296a418c3831162 0x13ec58f4837884e 0x215e1998b0290a3)))))) (q (q (q (q (q (w 0x16bc1998b1b0c3d 0xcce32d8aed129a 0x149c2fb84e90e41 0x1e2c56488369153) (w 0xccc454814d02aa 0x1c1438587070db2 0x11444288a35077e 0x1f4c40b881509f6)) (q (w 0x1d7c4058811103e 0xf2c26184c9137a 0x124c16b81010c1a 0xc5c40c43338aca) (w 0xf0438486ee8c1b 0x24424741ef83de 0xca429a812306c6 0x21f408082ad0cbe))) (q (q (w 0x228c3f38ac90f02 0xccc384c819062e 0x14845bd8a228667 0x1c1c36683c11722) (w 0x2a540ab86e50dce 0x133423b85650cbe 0x20ec1ee884508d2 0x20e42cb88490ece)) (q (w 0x85a0abc4931086 0x1244f18aaf03de 0x165c0ab806b0122 0xb5c266883908ee) (w 0x11a442184930aca 0x29450483a282af 0x3a41ce890b0002 0x1c1438587010db2)))) (q (q (q (w 0x214451a83bf024a 0x130c42084fb08a2 0xb5c08081570796 0x210c42484930aca) (w 0x1a0c5c589de82af 0x23520f7c65f0676 0x6540d3856308aa 0x17540f786b512c2)) (q (w 0x21142a189930fe6 0x20d43b3883b07ba 0x20e42cb88091092 0x7be19984930fae) (w 0xccc4218a951091 0x10ec48d83da8747 0x21141d181ef0092 0x124c41c859707ba))) (q (q (w 0xccc40487d71086 0x4bc56a80e883df 0x196c576894d0b5e 0x1c1438588a90db2) (w 0x13ec4288a35077e 0x7bc1e584c31082 0x159416b810102ae 0x202424988351076)) (q (w 0xccc42188490fae 0x21142a1858082af 0x86410b81a903b6 0x1b8a0f7c0910092) (w 0x2e442ec81ef152a 0x1954080865f15da 0x210427d87671076 0x17820f7c8431092))))) (q (q (q (q (w 0x1cac3a384f107e2 0xe8c54a86ba8747 0x10ec32f8aed1722 0x7bc29385f70a52) (w 0x210441c84fb0b2e 0x20fc25e84c9078a 0x1d9c41d856502ae 0x21243eb88090926)) (q (w 0x27120abc3331086 0xa0416583630552 0x168c498822b032a 0xbf40fc865500b6) (w 0xba431881d883df 0x253434083210bb2 0xcce27d81f90caa 0x1dd2088c3c50221))) (q (q (w 0x3dc43385950452 0x1dd2114c2fd03f2 0x8a433543a3817a 0x8a60ab89bd103e) (w 0x219c2ca80bd0031 0x44417e81f901ee 0x1e0c0ab860d03de 0x8a43e482291032)) (q (w 0x219c2ca842c8223 0x7be17e81f901ee 0x8a6420865f0665 0x21240ab82fd03de) (w 0x2fc088c1111086 0x7be061874a82af 0xf162ca83338166 0x4460ab811105ee)))) (q (q (q (w 0x1f1c0abc4fb1469 0x43c088442d8f8a 0x2cc06187768223 0xe3c13f81d88a43) (w 0x1836144836283b3 0x26f440a4631863a 0x1c062ea8ab08dcb 0x18d423188790ce9)) (q (w 0xd540a184910c56 0x64426183c70c22 0x444175827b0402 0x1c2e32b811305da) (w 0x1842395c65f0d09 0x1c2e385862d0692 0x1e2e2e385a50abd 0x29d2433c5cd1491))) (q (q (w 0xda42fb8529051e 0x234e1ce8b149153 0x234a46ac9bd102d 0x2352469c14d02aa) (w 0x18841a4491594e2 0x1c2e38589149237 0x22a414383bb0e1d 0x247621383690bee)) (q (w 0x196c32e85df11a6 0x114427d894d0c16 0x120a469c4270706 0x1efa492c033006e) (w 0x24ce3e689318776 0xd8a385c70b1381 0x48c24783290122 0xab418b85351526))))))) (q (q (q (q (q (q (w 0x22c24741238cbe 0x21f408081228a6b 0x1c2249ec7e70f02 0x55c3ff47098e16) (w 0x1c2608787088e17 0x255e3eb89931011 0x1244500813d16d9 0x18ac3328667022a)) (q (w 0x255c3f983870c5a 0xf1c41c83dd108a 0x3dc25e84c3107e 0x1f5c40484930cae) (w 0x2bb42b3861e822b 0x1144428865f055a 0x4f64218849108e 0x159e09e80c1107d))) (q (q (w 0x124c08881151082 0x1c243dc87091012 0x1c2658a861e822b 0x2a74371c0930dc5) (w 0x262e5c885270a4a 0xb524b8c0d512e1 0xbac13d82010312 0xbdc15e80f715f2)) (q (w 0x1f1a100c0bf0f8e 0x80605f82010cae 0x1d2c46981891225 0xb5405980c30f9a) (w 0x35405f82f7057a 0x13ec428877d146a 0x444249820108ee 0x2fc3e34201822a)))) (q (q (q (w 0x244e25e87c48efb 0x2fc4e0c0c50f89 0x1ec2100c1150402 0x80408a89c5817e) (w 0x278e05f87c88403 0x2be2100c201022a 0x2fc3dc49f394d6 0x806100811513ef)) (q (w 0x45610089e10229 0x1812100c65f1519 0x27e632b82ed03e2 0x2f44fc82c30c09) (w 0x133407b82fd0162 0x176c52a460588d2 0x1ac24fcc6830662 0xb9a302c1150c0a))) (q (q (w 0x23520fac92103ea 0x130c503c20109f6 0x24a40fe46058c0a 0x235417e8657097a) (w 0x80427d8605022a 0x13ec48987c683fb 0x7f6302820103fa 0x7f60fe80f7140d)) (q (w 0x1ddc100c0bd0f71 0xc8417582c50c0b 0xbf432b89290e56 0x2c43bb4913822a) (w 0xc8448c8a07817a 0xbf4489884114d2 0x15ca489c1fd022a 0x185430c8685122e))))) (q (q (q (q (w 0x244c3dc491788fa 0x28d4420491383fa 0x132459b88389233 0x3dc4208919107e) (w 0x211c249891301aa 0xe32489c1fd0222 0xf1c24880f90402 0x195c07b84c31252)) (q (w 0x244c27984fb1082 0xbf408881fd0ed2 0x24441994111822a 0x45405f82fd03fb) (w 0x71c3aa41118222 0x71c3b54115836e 0x1bac0f54201836e 0xa1424743338d5a))) (q (q (w 0x244e1b283630122 0x246642189bd1031 0x30c00c4a098222 0x4444f18a08941b) (w 0x282618b87b48223 0x444508c9bd1091 0x27864f0881e9453 0x274a088c1111452)) (q (w 0x56a4ffc63313fe 0x1cec2de415b89ee 0x28ae1cd8a298d56 0x170c31485c91401) (w 0x29dc4228b95090a 0x13a4355873b0b7a 0x1a044c585db09d6 0x129c3b388351076)))) (q (q (q (w 0x2c245004a5b8fe6 0x14dc4228b430f16 0x113c31584630c3e 0x296c279848b0c5e) (w 0x118e32b87f30ed2 0x195c245862b0691 0x1a143f7881709e6 0x197c194841314e2)) (q (w 0xbdc08889bd0fa6 0x27545934a5b821a 0x151c231855f078e 0x21143bb88410baa) (w 0x6a405e80b1027a 0x1fcc16787b9032a 0x129c32f8993055a 0x43452d88090fae))) (q (q (w 0xbdc2b281110202 0x4f604a8528821b 0x26f440a80c10f69 0x29b24eac10d05ee) (w 0x13ec23f4a5b8822 0x29ae0e588d094cf 0x4344ea8511107d 0x206c1ef8560821b)) (q (w 0x57429b811711f2 0x6242c683550ae6 0x1f4c13d81db0322 0x27fc4de82eb05da) (w 0x1ac405e80b10716 0xf1c1dc80f70cae 0x104c3d941918aca 0x30c1c5893b0f62)))))) (q (q (q (q (q (w 0x21540c880bf0166 0x64608880f70cae 0x64448a80bf0d35 0x118c41f4191821a) (w 0x264c53580c10162 0x4440808809055a 0xf1c4fb865f01ee 0x44432b80f710aa)) (q (w 0x6443eb810d0aca 0x20242b387b8821b 0x434420849f13ee 0x2062086c5650322) (w 0x1e04091819193c6 0x210c3f3810110fa 0x13cc546410d821a 0xd2431586590916))) (q (q (w 0x4444de84130fde 0x1f4a13dc0f70cae 0x26e450542ed937a 0x26f440e43df88a2) (w 0x9ee13d891488c7 0x3dc42a85950715 0x3541e245618caa 0x3143e68561085a)) (q (w 0xbdc05980bf0186 0x9ee086811104f6 0x9ee13d89c505da 0x20e41c383dd1089) (w 0x129c2458a1b0c56 0x2ca43bb43c5907e 0x1a1419080bd0162 0x44407b83c509e6)))) (q (q (q (w 0x89a1e2c65f0caa 0x187c27584e90b5e 0x13ec2288aed1316 0x20ec08083c51082) (w 0x197c4238767106a 0x129c4c987f3055a 0x4343dc8809107e 0x11fa086c27b0fae)) (q (w 0x1444086412f825e 0x30c1c5410d84f6 0x16541e2c0b3044f 0xbdc32a80f710aa) (w 0x9ec4fb810c885b 0x9ee49e8842821b 0x4344f1810d1032 0x158607b8854821b))) (q (q (w 0x245a2b3c44b07d5 0x162c1dd821d843a 0x1ec1aa89208b2b 0x2f41c5485580f2) (w 0xbf407b85611252 0x45c04f87fa91f3 0xebc4918af501de 0x16a438683eb07d2)) (q (w 0x87204fc05b05fa 0x16142d4c3bb09f6 0x2c447c8914922f 0x24f6358810d0222) (w 0x24522d4c58b0b51 0x87248ac93d0cae 0x8763df89330b16 0x281247cc0b111f1))))) (q (q (q (q (w 0x7e432a82fd01ee 0x195c47c87b89267 0xc8453448f98222 0x59c0ae81f5127b) (w 0x165441c805b022e 0x25c417e84fb093e 0x13ec24f80c1107e 0x211c47c88410f72)) (q (w 0x8a20aec10d0222 0x44448a815d1266 0x57648c810d05fa 0x127444c85a910e1) (w 0x654532820082cf 0x240a0fac1db0446 0x7d2114caf903b6 0x8a40798b730532))) (q (q (w 0x2fc3df82fd0166 0x160c17e81670efa 0xe5448541678b4e 0x8a6449887303eb) (w 0x169c0b388a51136 0x3cc3fd8b4882cf 0x3ce17e8299054a 0x1d343a489170e69)) (q (w 0x250c0e381c9022a 0xaf40b380f3045a 0x57424e82fd0166 0xbf41e3856110aa) (w 0x283208ac111021a 0xeec4fe80d51252 0x223c4378897115e 0x2cc2b081151142)))) (w 0x44408682fd02ba 0x195c3be4115878e 0x169c061841a82cf 0x41b8392)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372529668),(4,1026915284316102803),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(18,8560118009301034123397),(19,16845357141),(33,116558971207721),(34,869292046204256390),(38,9740205143287027277828),(39,9740205152083120300036),(46,756688309946753156),(47,900803498022609028),(50,8707655931444424056965),(55,17248010336),(56,14942214005766452543494),(59,7932955736791659724953),(63,125909249466537),(64,6087880456270732927017),(65,95668115996806),(70,35738288791561),(77,974901),(79,4990039804325714370577877165088902),(81,48380659310599),(103,954853841182064786),(107,75566940325728392431321220),(111,1764762774112797123438590556241924),(116,10256632915856673923090),(117,10256777031044749778962),(118,10256777044239291965458),(121,4990007607910206294059358627102854),(124,999917328065290387),(125,5213111640692832034953682929107078),(126,819742003801809042),(127,609136322690525066581593317528),(134,628941246887245574288060702838),(136,76775054664260659010805878),(138,2832529516282288005937663533755407112535531638),(142,71333449467818695030186139),(145,314465787076142179538849431558),(151,35666780062882019517390879),(158,3579091737046426058769),(162,8191210140627843104791),(171,572010484829167638),(173,4685909893919766388768),(174,628941246887245580885130469494),(179,1112489725422411862),(181,9076843046385531412643),(184,869290396399902854),(192,4686022498752112500783),(199,628947897418140033142729547939),(200,123155570753588),(201,35737685041193),(211,119988322805682997972582406),(221,3837386664484639416328),(225,463904850170945558),(229,105563585749045),(236,334876234849490338666995552454997361868932),(245,10846928735012546469922),(246,10847144907794660253730),(247,815240603466145938),(250,55531176370249),(254,828761848581161113),(255,819750800968704162),(256,7822234731705210650708),(257,64875347238950),(259,35665710034617308832768041),(262,10883876259756947587076),(263,3246847655897093898265),(269,3557138468),(270,313093011999574509562206010647288306401367),(271,64080189707046046227693714),(272,6778429485),(275,896315842521931922),(276,8486457146985404997719),(283,17248010319),(298,1053962173800874068),(302,8707786535833684967581),(314,1148524020201087110),(315,1012664271464551554390421651462),(316,1933537),(317,67706930204832396812746805),(318,2089153),(329,237713202778018648455519535110),(330,334877398370301189759007086386948976476322),(331,9445602261084029558918),(332,97318121750662),(333,106114751643782),(335,609138438938069845619039060134),(336,1152978685990289444),(361,1040457422232715464),(366,34088551759894),(370,1026919682362122292),(371,855785096552431766),(374,98967321321512),(375,3984965149813753159748),(388,9445804946159153053865),(393,2150173130585465974288087255728194),(399,53332220174368),(403,436899747295649815),(405,144295842289536806560234485352461299482630),(408,572024229798092847),(409,1338772745269375909803418336673796),(410,64874877411369),(411,64874877280281),(419,810740296265998376),(420,2048173),(423,69825901027369),(424,139650863194294),(425,222849155601905810708910620676),(431,11601829017109211777988228838293073516571255971846),(432,139650124464212),(438,118761551708293),(440,9482581323123000672408),(445,137451033493548),(447,3286111874179291240596150509764612),(450,262469585527588075253608267780),(451,16779092141),(452,887298196832829572),(453,109412279795844),(454,950348591616016516),(455,1022406185653944452),(459,3394597273064513806341),(462,48384216547405),(464,11953868503918762827780),(465,6641557535997004234804),(468,2097278),(473,1053968221517553861),(474,3579091739248066830367),(475,574473094970082794893887996036),(478,172883050740102098074403659647592524513352),(479,179227241021511),(480,179227241136199),(482,109413554995353),(483,15436677319),(484,15436792007),(488,8032148663392491718352965956927494),(492,17282032968886920589289217169884839944),(494,3726638666390681591849),(495,35666890770370808653717577),(496,74357719596934553291792550),(502,8560302678878136598664),(505,14942340130748496445506),(506,116559508078625),(507,923326993851793540),(510,12064467880474358890500),(511,35738154885168),(512,986377388634980484),(513,1058434982672908420),(514,128657491853447),(521,69823350808617),(524,6789221573774105788470),(525,69219342056131921282670745),(526,1031448573240443021),(527,140203102052525),(528,396351403972616217),(529,55529699713069),(530,99516675235864),(534,628943363688170165234767929497),(535,17114808556),(536,2089196),(537,6641557529948280332349),(542,1513254010118275088),(543,1513262256791060496),(545,7268485587786221010952),(550,1008921229187940496),(558,14942268070955837972498),(561,126455917625409),(565,292766964148150304),(573,292185285143130409415026720791),(578,2048229),(580,999917878962077846),(583,237708063293524588112805756934),(589,50583374045209),(590,963886881912397913),(598,9408947490659057287334),(601,436889298781077529),(625,235228555994759613458237407236),(626,499958389490360388),(627,122060489269402),(631,468400752277372933),(634,2150175607069896720337866078683142),(642,138002400739352),(643,14462814860124271362078),(644,12913288357382577635358),(645,2089210),(648,117110874513472),(650,98967589756989),(651,69826908110910),(652,1144037465621479582),(656,864790645130338368),(666,237708063293524588112805699590),(671,463895503181217827),(672,688333048816540419273290604562),(676,129208120172745),(688,5152341173534668555019712390946969),(691,8560262138234951311496),(693,3911142141423361106002),(701,1071984270166769830),(703,954868679756455989),(707,486445391383535689),(714,3732416491514034475475223639154761),(735,129208187396260),(737,1925349),(740,125909249663177),(741,1044961022799421613),(744,923333042709495965),(752,1648378493627318318),(753,1648386740300103726),(758,1044962114592628775),(759,77380661420849021597499567),(763,436900846807654432),(766,584378428746742609997659922589),(767,69822255308815611099938950),(770,864780199165837376),(773,69826371108926),(774,292768064666443817),(775,138004078960837),(776,810742502202007617),(792,292768064196681769),(795,15906586668),(800,74357461130824696754151574),(804,463926291654434857),(805,3468384250457521315862),(816,106115154485412),(821,7896017181306113237044),(822,16846200958),(835,396363501016678453),(836,3837319124235667931153),(839,1108004270019068039),(841,255),(842,1148522920622030982),(845,963856090687873089),(852,14351864145614343290884),(853,14352044320389790793794),(854,14499438098204019703812),(855,56629211357225),(856,12080873537),(857,14647012050793696116740),(858,14610172612439680614406),(859,14794766178158820032578),(860,15089733908562725355524),(861,15089787958356128956422),(863,9777152703221035737092),(864,193141617416327572405648146436),(865,3219725),(866,130307833151588),(867,14351918195407746891782),(868,14462598659850004201478),(869,15052948535398095282194),(870,14794640053176776130566),(871,52232909946965),(872,3763523139640452431888),(874,3252503),(876,3350807),(877,486445941138989091),(878,7951019038277249810684646955024390),(881,200569862779104514964201865222),(882,116560312827969),(884,3350821),(886,3252519),(888,3350823),(889,1346637318593495086),(890,436884902009765913),(891,2498849),(892,3350833),(893,140750373781548),(894,2576128491667288936085706539925510),(896,1031432078418542755),(897,3252549),(899,3252551),(900,1416257949668587551536609857461702753658208262),(901,64683877601354501627150358),(902,70126146975197199200444552),(903,33551602663466231138893870),(904,14610298737421724516418),(905,262472305979671137239970709570),(906,136127570000526976178834296865758493327364),(907,15053020595190753755202),(911,3219805),(912,14499618272979467206722),(914,8523276326),(917,69826907979838),(919,138002400968756),(920,70730204146716229030150216),(922,900808995714924616),(923,774708206148550700),(924,756693807639068712),(929,1144003375592931454),(932,1026909785281298532),(933,89070912028804),(934,1035916984536039526),(938,963859390498111574),(945,100063477383175),(949,954852191243370580),(951,631423775762676315617599103120),(953,125908511531209),(954,810737003167514676),(955,864780198695960640),(957,819744202422255670),(958,117659892129878),(965,125909249630372),(974,729666712316706840),(977,1125957088226066500),(990,423386199433338905),(992,47152018080079915230937104),(993,128657491853468),(1005,17180901461),(1008,628947897159993720095179522198),(1019,172880392020404536237792513048343057285182),(1030,531458844581601302),(1033,609123930057148854766536884358),(1041,549504032503906339),(1043,869299743725060230),(1048,7895778474032584220734),(1051,30830265051100522454581254),(1054,9445602261084834889862),(1061,17181769957),(1062,869290396399935622),(1063,65289927305007552445276183),(1064,38387748641263419956830278),(1066,1144019870817902727),(1067,572010483352567839),(1068,3726571092053426774024),(1070,94568469504061),(1072,15906078820),(1073,9076770979992178516051),(1074,1130529413504868521),(1075,1067481769178464308),(1076,17181745316),(1084,130306759041187),(1085,15053110669932885622814),(1087,1026915284315185189),(1089,2097407),(1091,3579064702802667421704),(1093,819750800968704165),(1108,1182071540700742935863330639093768475816304672),(1109,923334692245373085),(1110,1031443076219551945),(1111,123159665344601),(1112,4685909892270431715390),(1113,3579064714899979952159),(1114,4058752127206357917737),(1115,1053967671761666148),(1116,3726638666390681493540),(1117,828761849185280169),(1118,193133457167108237248782532614),(1119,2150158270771006118228631549427716),(1120,4026982453),(1121,77077212341178725563400278),(1122,1582191373794258791636246970105860),(1123,3984965149814423920681),(1124,486445391383207977),(1125,83017289097254),(1126,436884902144081945),(1127,8707917141872414662796),(1128,491573),(1129,172880558173894105529657038044531987390470),(1130,117659824472129),(1131,463904850171019305),(1132,1153027620231028896),(1133,55529364168749),(1134,270245118056177705),(1135,193140408490553001469529890820),(1136,126457260343401),(1137,9076798002144061595846),(1138,2056318),(1139,4685909894469522219040),(1140,1062976521022054601),(1141,9076770979996407218326),(1142,571992890830938160),(1143,17181958380),(1144,2150158270771006118235229424582662),(1145,572024230804963383),(1146,17614096554156082120668578286408024070),(1147,8449514108801221181593),(1149,954858789118541908),(1150,7379458828537267028020),(1151,8560302678878136615048),(1152,833258850064269364),(1154,97318120980524),(1155,3320801259330159706135),(1156,8523368657784315240595),(1157,5839167556),(1158,1153058956982681644),(1159,125906430894243),(1160,101167217844387),(1161,1947304460244021115265403127529478),(1165,2023597),(1166,10140349680523839737973929577654507862107072307232),(1167,3691421732),(1168,104465954168967),(1169,574469467638996418572978274436),(1170,531476438982516743),(1171,56631627382820),(1172,9076626847213192241302),(1173,8560320698775009566884),(1174,8523368657784919367830),(1175,17114652862),(1176,900805694293991495),(1178,9408668240540568117398),(1179,1044958822568140969),(1180,125909249368228),(1181,101167217877155),(1182,105011884073047),(1183,8560118008751278309512),(1184,74357424408491479600349384),(1186,1153045213155164313),(1187,1153045213155139737),(1188,3557179437),(1189,391847256133091353),(1190,572024229395619902),(1191,130305013612608),(1192,1153027618821636249),(1193,8597088067438211022912),(1194,8560329705974398525606),(1195,864790095776448557),(1196,1062977070777532579),(1197,2048225),(1198,8523395679382683590806),(1199,1153045214564909257),(1200,434212),(1201,8707908163813708046537),(1202,314460346467187013344116736004),(1203,16779059373),(1204,8523276310),(1205,141301472034900),(1206,69825297104947),(1207,571991241563455530),(1209,70126220906306276448059542),(1210,255045572327589054522597621764),(1211,35738289020969),(1212,1744450650320982405170890815881220),(1213,59380540940324),(1214,4362510372),(1215,120411020501188),(1216,1108014716520554694),(1217,1153052362263036112),(1218,17181917413),(1219,1040457422299799716),(1220,74356833937021490886369432),(1222,3800484172986323378212),(1223,50583441154115),(1224,1040457422434017446),(1225,3557138473),(1226,9076838540034976899143),(1227,5152353559584448564614699204984982),(1228,2048193),(1229,8560320698774203957381),(1230,40134926082070),(1231,1153045214564786336),(1232,17114808513),(1233,50583441154099),(1234,1130521718265848009),(1235,8707786537483153735837),(1236,414377898519330841),(1237,17181950078),(1238,1053968771273293926),(1239,628941247846624910751009652919),(1240,55529028624425),(1241,9445795942808658911377),(1242,1053962173263740972),(1243,67626139844693),(1245,11073495093),(1246,532533),(1247,1144019866924523570),(1248,99516272549972),(1249,382846103252631577),(1251,8634058123378244501636),(1252,454916894853079113),(1253,3837377679278167588900),(1254,436895897461399574),(1255,1053962173263945860),(1256,3579096243397449687062),(1257,7969961829224420925593),(1259,574474001664461016664517189785),(1260,125357748199465),(1261,17047142519),(1262,71939609662749817773015190),(1263,129757876101284),(1264,139648245415988),(1265,123157450268768),(1266,2097357),(1267,2048109),(1268,1053965472738410592),(1269,1053962173935091798),(1270,396364599655604232),(1271,4353710854812276760623),(1272,4353868500592994476102),(1273,4990042272649342409390900605296790),(1274,414379549934452789),(1276,1416263397509954253663455898288411655410941958),(1277,959365687549337652),(1278,4353827965997123420182),(1279,7969961814379738636420),(1280,1053962173263904832),(1281,9224480046622352752787),(1283,864780199434330176),(1284,98966516015165),(1285,50583374045252),(1287,531458844581601318),(1288,139650862661685),(1289,46731391868936),(1290,463904850171043881),(1291,1026915276597567525),(1292,123155503587413),(1293,8523395679932774949014),(1294,9076838540037124382759),(1295,9076870067985376362662),(1296,30528623955072464741277704),(1297,15504023748),(1298,3579091736497542848537),(1299,8191327264457341984921),(1300,32947139699609123953328172),(1301,2211045120615058318880037296160812),(1302,486445941139087396),(1303,74356870862036485904154771),(1304,486445941139071012),(1305,8449410519962276364451),(1306,51682885672982),(1307,3984965149813551734820),(1308,31435797948646749224091656),(1309,10293634499191645536262),(1310,99516675235924),(1311,8781695141208057897161),(1312,572010483352510489),(1313,274854729019061305799199555590),(1314,21103888009982114734779485821702635526),(1315,3579064713801475137568),(1316,1053962173263806516),(1317,17181343796),(1318,50583441154067),(1319,1153045214564819104),(1320,130307833151532),(1321,436897545118228497),(1322,2576128492272046993798200480104454),(1323,2097325),(1324,4353895527687310065702),(1325,269896318663066720822047588356),(1326,3837125451857222836232),(1327,2576128492272047016320048250077190),(1328,2097252),(1329,123314344747336099095494722),(1330,463926292661215268),(1331,38387748641263419956805654),(1332,69825498636350),(1333,12886179893),(1335,1053962173263822902),(1336,69825498636353),(1337,1067479020399394868),(1340,119688341966159519812812806),(1341,138002401067072),(1342,9076843046387409870919),(1343,5905784839),(1345,69826907463703),(1346,53332421574741),(1348,38385682439273085002948645),(1349,1053962173263708200),(1350,572024230804963393),(1351,9076843046387409870887),(1352,17248010304),(1353,35738154819625),(1354,69826908004383),(1355,69827176611919),(1356,427890347474149401),(1357,292768063391211537),(1358,572024230804463647),(1359,17181114392),(1360,1130532163559194708),(1361,8560329705974398525551),(1362,35738154696735),(1363,5906276419),(1364,2097371),(1365,17181605972),(1366,172883050090956037222796190724051727155206),(1369,116559508144280),(1370,819754649997312054),(1372,31435318297265438485454873),(1373,123157450342496),(1374,4686022498755132506159),(1375,572024226576678938),(1376,572024230805094455),(1377,12961311729172319095035640455412973574),(1378,3837377679278167367685),(1379,1071984270166646947),(1381,9076798001593969721415),(1382,2150185509078721673959301611405318),(1383,292185285143085369019565654038),(1384,33551602663466231138893873),(1385,499956736397221924),(1386,549504032302604307),(1387,4501537032622733451283),(1388,481942341511651369),(1389,48384216432659),(1390,127008962420909),(1391,9224480046622621212819),(1392,69825498636343),(1393,4501537039771236974642),(1394,116004651466837),(1395,815246101426765868),(1396,32644834507276465109377092),(1397,1076460377775333538),(1398,572024230268117079),(1399,42540468498610612043376402009982492742),(1400,572024229194113079),(1401,14499438109751106387972),(1402,887309743919513732),(1404,9076622342513851834518),(1405,572022031244574771),(1406,55528894382085),(1408,9076626847213795401767),(1410,436884902009823263),(1414,436884902143983641),(1415,35667370430758769427931209),(1416,584377824689863854081204355237),(1417,130857454854279),(1418,2576170576490284032236265043787782),(1419,172883881507577172867102991872554245947398),(1420,118761685950660),(1422,4686004471159463534630),(1423,4353854988144777797702),(1425,74356907868128918665347224),(1426,129757943210148),(1427,2048233),(1430,21103644591356310488466182758950109190),(1432,3984965149811873849380),(1433,436884902009708561),(1434,571992890495377446),(1436,35667112131297494145056841),(1437,436900846807162889),(1441,2048205),(1442,3837377668281373466660),(1443,454917992216961065),(1445,4685936917165052977193),(1446,2097261),(1448,8265105231901643972648),(1449,7969822190145161576581),(1451,436889300391763993),(1452,70125113957525223174865049),(1454,9445881521099733713071),(1455,65289853518020814125973636),(1457,125356473598052),(1458,9371761233896812986494),(1459,4686022498754864070703),(1460,1107986675685277831),(1461,9076626847213796245663),(1464,31435650374687562141933576),(1465,4353895527688249614374),(1466,3579082729848782200849),(1467,9076870068535265927331),(1468,1067472972145934390),(1470,1933435),(1471,17181794477),(1472,486445391383437348),(1474,1581229),(1475,1933505),(1476,12953501750),(1478,13540261456164526620678),(1479,3579064689608527888401),(1480,572024230804963375),(1481,2097387),(1482,15369724077),(1484,391847256133115929),(1486,54429986775078),(1487,1026937274548166740),(1488,106115020169379),(1491,486445391383273517),(1497,100617462030500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2448026,get4 s2448026 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2448026 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87627d80bf0439 0x22922d4c49d05fa 0x59c20d85a90452 0x4544f186570c46) (w 0x89a08ac10d02ba 0xbf407b85611252 0xedc0e3822c82cf 0xaf417e85ab01e6)) (q (w 0x21540b383c9013e 0x43417e815d0166 0xe2204fc1150222 0x23dc38683af007a) (w 0x2cc1f483b705fa 0xf2406185ab01e7 0x57408a809f0cae 0x17fa04fc111021a))) (q (q (w 0x19540fc885516d6 0x43417e80c5013e 0xb5204fc15d057a 0x45615e82fd0392) (w 0xbf43aa810b1251 0x24f4409410b80a2 0x15401c810b057a 0x16141dd8a388217)) (q (w 0x21bc44b889f115e 0x42c0b3c8a1111e 0x1584020815d022a 0xbf404f805b078e) (w 0x5740598111021a 0x188c02d841a8217 0x874488874c822b 0x59c17e849d0efa)))) (q (q (q (w 0x16c0288041022a 0x57408580b30cae 0x762085c10d013e 0x2dac0778083031e) (w 0x10b40fc881315f2 0x154062810b0caa 0x44404f803900a2 0x57415e810d05fa)) (q (w 0x42e0a68aa4813f 0x2842086ca931585 0x27e04f89e1013e 0x446366828f09dd) (w 0x3ac36986d715e6 0x10ac2ef838309fe 0x15cc15b896d0066 0x235c0e188b5173a))) (q (q (w 0x1884242411583ca 0xcbc470811482bb 0x4520b3c8250fba 0x1f940ecc58d065e) (w 0x4040b384c31056 0x87632f8af082cf 0x20a2113c49109e6 0x22c44b688d711a6)) (q (w 0x182a114c4fb124a 0x185c16f88510ada 0x1f543f1832f15e2 0x78438743b789f6) (w 0x13ac30582df0837 0x10b630b865b0cba 0xda4569828f0d91 0x13ac28f86830e42))))) (q (q (q (q (w 0x15544e486130a72 0x127627f84f7072a 0x13be4c78a4d0d59 0xe541ea851d1391) (w 0x16a61cf85548ac3 0x196c3b1842b1485 0x188e578896d0c16 0x189c55a838b044d)) (q (w 0x89e15f82c10c66 0x1fdc38284eb0e41 0x109c1df865b0cba 0x11dc4188851129a) (w 0x9ac37681ec884f 0x14ec5ce87110d06 0x105427486130a72 0xe542ac89c90aaa))) (q (q (w 0x2e7420d86828a77 0x155427584e90c26 0xe540d28ad91392 0xb7c0f085e08837) (w 0x25344b6860b0cb6 0x24409e462789f6 0x1b5c08886ac827b 0x4c42ef80eb0da6)) (q (w 0x70c45a82b5056e 0xcbc0f288d71696 0x15e40ed87248223 0x70c5ce847a8e0b) (w 0x11ee0f2858d1696 0x15f42bb818915d5 0x282c20a85588e1b 0x26f440347638736)))) (q (q (q (w 0x1b5400080ea8fef 0xc9c36486b509de 0x45423144ef96ea 0x2292409c1010ff7) (w 0x45440e887307ba 0x133423b8812822b 0x204e470809f0fee 0x109a0b3c1671135)) (q (w 0x1024236486f8452 0x1aec58a8a630a4a 0x8a4449489782aa 0xf2c261816710de) (w 0x59e249809f1026 0x1764409c6590d05 0x166416985791686 0x15e62a18a0f03b6))) (q (q (w 0x18442ec81bd0529 0x105c5a186590d06 0x288c2e382d30abe 0x194c04f85430b32) (w 0x127214ac167099a 0x1cbc4d38af1032a 0x292c59385fb0cb2 0x2044405875f0b9e)) (q (w 0x29f42b044179036 0x18a432c8af10d06 0x106c3f784170692 0xa544de880b1036) (w 0x1fdc26686530aca 0xa5604f849302ce 0xa5614a89bd101d 0x3542798acb0ac1)))))) (q (q (q (q (q (w 0x105e16f82dd12da 0x27642cb8579101d 0x194c04f87f7052a 0xda214ac167099a) (w 0xf5c1ea820b0a46 0xa5614a86e487af 0xf2c2b2842711a9 0xff61fe83be8ac3)) (q (w 0x184626184930ac1 0x78444fc1550c45 0x197450788b31152 0x223427d8af10cb6) (w 0x20a440a885310ee 0xa541e584c30c22 0x124c04f81670aca 0x1a0c2ec8a1e82cf))) (q (q (w 0x264c3f983870cb2 0x211c2a18a0f03b6 0x20e41ee8845142a 0x133414ac653107e) (w 0x18462498a15108e 0xefc38387410c4d 0xf2c261884110a2 0x202441f8a150c22)) (q (w 0x124c04f81671042 0x18461948167817e 0x189e29386e30a49 0x1844410833902cd) (w 0xbb43eb4167813e 0x249c29d416782ce 0x1b8e2c883950c23 0x20620b3c0bf02cd)))) (q (q (q (w 0x21f408080bf0246 0x59c42187e70f02 0x55448e41238182 0x1eda0b3c1e10c46) (w 0xcbc4bb48a1813e 0x30c49d874a914b 0x1ecc08988b58166 0x228635888a1114a)) (q (w 0x2296019803505b9 0x9da450c1231141 0x22843d84277829a 0x48e09187b90246) (w 0x20c423e891d0c15 0x2bc430a865b0cba 0x225a450c4fb065e 0x19742ef88a9029a))) (q (q (w 0x1a1430586150cb6 0x1fde04f87f6912f 0x22a64bd8a2b124d 0x166c2a1870d0f15) (w 0x1fda469c3c30ca6 0x1fde04f87b7017e 0x203c43986530af1 0x176438248f7865e)) (q (w 0x121432c86830b32 0x165c3fd86530a86 0x11dc0ec832f11ee 0x1c1446984628e0b) (w 0x40423b81d9013e 0x206c20d837a8e0b 0x276419789bd1016 0x203c4d8887086f7))))) (q (q (q (q (w 0xf5c0ed89948837 0xe544e484170d06 0x206c314862b0cb2 0x194c20d89bd06f6) (w 0x40423b81d9022a 0x1fdc38289d9065e 0x176414f41158dca 0x185c4b6868309e6)) (q (w 0x194c16e82e103b6 0x182c50e82de853f 0x24b4279862f12da 0xf0c14f80d51436) (w 0x76408a84630ca6 0x11dc19781230202 0x129c37241158fee 0x1b4c0754115822a))) (q (q (w 0x45608a82ec86f7 0x1974176c4eb0e1d 0x25341af860b0cb6 0x226c442887309f6) (w 0x15e21afc83111c2 0x283c0f0835f02ba 0xcbc4528207142a 0x226a0aec66b115e)) (q (w 0xf2c2b0886f03b2 0x22bc197809f0202 0x22cc44f88a0840f 0x26c40f0889909f6) (w 0xd7e1978a15141e 0x13ec4a682290859 0xd7c40b881b1392 0x27c103815d0836)))) (q (q (q (w 0xcbc08a88af1062 0x19740b3415d8fee 0x8a4507860b0cb6 0x13ec45988b1129a) (w 0xcbc418888d102a 0x1fdc04f88af02ba 0x9ac176415d822a 0x197450783df0c16)) (q (w 0xedc2138af10cb6 0x1f943e98b5109f6 0x4540ae87d90fc6 0x4563fb832f013e) (w 0x2bc40aec6590909 0x2bcc30e839682cf 0x2dd427786c905c2 0x82c1ec4207914a))) (q (q (w 0x147c28e8369051e 0x82c4c782068417 0x13fc39281e103ba 0x59e2cb81670852) (w 0x7840ee820b040d 0x35414f42298852 0x45214fc3c31436 0x263c1144115817e)) (q (w 0x82e39281e10416 0x1a0c2aa85ad1599 0x186c15a82b71462 0x6ac2d442298c2e) (w 0x12241dc85728357 0x16240f281c301aa 0x57434241c38a6e 0x25ea1afc32f02bb))))))) (q (q (q (q (q (q (w 0x19ec1de439793ce 0xa341b443b78cb6 0x176c45483bd82aa 0xe6c1db868313f2) (w 0x161427b8927072a 0xbb423743b78a6e 0x196c32e82df03c2 0x2d2c4b6860b0c2a)) (q (w 0xbb619788310d0a 0x27c46981670f7d 0x7643e684a7065e 0x1fdc3d887c508ee) (w 0x1efa0b3c1150202 0x13cc27f829f0416 0x59c3e58593043a 0x40423b81d90f9a))) (q (q (w 0x1ec43e284a7065e 0x59e09187f7022a 0x59c3e384fb05d9 0x1f143d884a70fee) (w 0x25445e4115822a 0x76657d82de82cf 0x2854423829f0529 0x2104279883f094e)) (q (w 0x2fc404420b89f6 0x57404f88210416 0xcd4368415d8f72 0x14741ea83db0092) (w 0xa7c41c89c9072a 0x13ec42081c3108e 0x164c39584f309fe 0x129c410815d108a)))) (q (q (q (w 0x48c19c883f013e 0x45404f87d71042 0x21442f6860a822b 0x170412a4123941e) (w 0x70e25283dc82bb 0x82e228845501d5 0x28a2091c4950245 0x3143da421d881a)) (q (w 0x95608a89bd0182 0x1c3c3a384390d75 0x9ac2b682958bc2 0x22cc23e860b0a52) (w 0x185432d865d05be 0x13ec1978af10c2e 0x30408a42ed893e 0xf5e4278684822b))) (q (q (w 0x45612a81150f71 0xcbc2c6847b0221 0x1f9c20988428223 0x64408a827a84ab) (w 0x17044f44115822a 0xf664de882084f7 0xf763db80b70831 0x2dc0db81c70ef5)) (q (w 0xc0c0e3c7b707ba 0x27c1ec43dd900e 0xf6604f811507ba 0x1fca1eec5910c21) (w 0xaac4a443df937a 0x48c2b68846882f 0x48e27d8a0f0c16 0x182c091856d12a5))))) (q (q (q (q (w 0xf7a20cc4fb141e 0x2c9220dc3d9082e 0x17540e2842d8b4e 0x10ac214860a8873) (w 0x1b7432d8a628853 0x3ac0368069064e 0x1ae400286ad0dae 0x6cc56d8969064f)) (q (w 0x10e44228395033e 0x11dc2618839059e 0x20ec15581150202 0x12962498767106a) (w 0x210442883390831 0x4544de84a5099a 0x106e20d849307b2 0x106e20d89bd107d))) (q (q (w 0x13ba252c30305a9 0xd9414282330a3e 0xc641ff896f15e2 0x23f43f7865f0566) (w 0x229423b81010392 0x13be2a6832f0852 0x1a0c36b826b0d99 0x10a423786150416)) (q (w 0x199c2528a728a3b 0x13bc242842d0c5a 0x8a2252c11512d2 0x8a6407881b0b22) (w 0x13ac128824b0655 0x81c1ca855109ca 0x203c40d82290b22 0x10a4452880b0fde)))) (q (q (q (w 0x13fc27b82b50c36 0x185c341826b12da 0x2fc19782dd05c2 0x2b6c19342298202) (w 0xe541ee819d0362 0x202c3f7880f1036 0x8a405f8429114a 0x11dc19782050202)) (q (w 0x7f618181fc8453 0x89e16a80c3044d 0x129411481fd0f69 0x124c2618229822a) (w 0xb7a15ac3d90836 0x2144305896d0ada 0x129619784fb084e 0xf2c252877d102d))) (q (q (w 0x106c24982b5099a 0x23435d42b587b2 0x81c52f8a6307b6 0x1a0c0bf826b09ca) (w 0x197c3928a9515e2 0xe541978429114a 0x206c1ca83dd0b22 0x45410281010872)) (q (w 0xcbc21482b50926 0x203c405847707b2 0x89a103c4c30836 0x81c18181c1021e) (w 0x43e15a8115013e 0x205c18180bf1169 0x43c26683cb094a 0xf6420d8493022a)))))) (q (q (q (q (q (w 0x2444290410f856a 0x89e4808809040f 0x43e20d8115021e 0x244405980c30ed5) (w 0xf7640a82b58606 0x43e08a841b021e 0x5541b480950a55 0xda409e8290812b)) (q (w 0x10a453186f904ee 0xeec1358622827b 0x22cc428860b02aa 0x229427d82ed094a) (w 0xbb619784a70852 0xa341428a3b01d5 0x59a20dc363160a 0x59e1b4852b04ca))) (q (q (w 0x106a1dac4ff0769 0x4044b4841b8a2a 0xcbc3f788110ebe 0x147417044a588ee) (w 0xadc25244cd85be 0x1d7c08083b5099a 0xcbc25387ef077a 0x147c28a8364894b)) (q (w 0x20721afc32f06be 0x27e4279829f853e 0x1d7c197861712da 0x6c449344ef9016) (w 0x1d7c197841a8a3b 0x106e23b87ef1022 0x158629b81e90e11 0x158440e85a313ad)))) (q (q (q (w 0x115407184710722 0x13bc16f82e10836 0x1294275835f1036 0x1d7c08a81010452) (w 0x1fbc1de88111016 0x2c72071c32f094e 0x8a619784fb05da 0xbb604a83b50999)) (q (w 0x129c3af89a3065e 0x2bc4431861e86bf 0x4f220dc65b0a72 0x4f2252c06d09fe) (w 0xa7a09ec60b04d6 0x203c09e84f3076e 0x40da8471072a 0x1294075820b0006))) (q (q (w 0x106c53186d90dd2 0xcbc16f82e101aa 0x129c408880b0ebe 0x10e440d82b3102e) (w 0x38c121835f1236 0x26f44058229102e 0x454102809f0202 0x7f2000c3d9021e)) (q (w 0x229417640e3817e 0x452075c32f094e 0xb3a000c00101c6 0x187a071c2ab02fe) (w 0x2b6c48f854f0cbe 0x211457e832708aa 0x1d9c41a883b0872 0x38c3f984a70556))))) (q (q (q (q (w 0x283c08a8101082e 0x5fc0f640e3901a 0x298c42286f10a76 0x160c42386270b3a) (w 0x15b432d826b1072 0x39c30584190246 0x38c27d8851129a 0x8140808a0f101a)) (q (w 0x1d9c41a883b022a 0x41ec8339094e 0x608a8001044e 0x441f82b50dc9) (w 0xc5c4604001822a 0x1ed4060800081c7 0x31400040e7937a 0x144400040e781ce))) (q (q (w 0x9ac58a400181ce 0x43e2c884e481cf 0x123a08ac303040d 0xd941308091024a) (w 0x2cc00c412386c6 0x2cd418b8122827b 0x1e0443e8101101a 0x44168843065e)) (q (w 0x60008191013e 0x27c41982ab137d 0xc6440241238002 0x21240c8c0270692) (w 0x6d600088950002 0x2012103c28907fd 0x6d401382070692 0x27c4198849112a)))) (q (q (q (w 0x207c3f680c50002 0x1d0a04fc0010246 0xc0c48880b30186 0x48c40f809f036b) (w 0x23d419540018002 0x6a4516409f960a 0x13dc34241238b26 0x150459d42078cba)) (q (w 0x185432d856a8417 0x59e0b38682844f 0x98622984550235 0x25e214fc5dd0e21) (w 0x147c5098103003a 0x25b44a6847109fe 0x185c30e82af0562 0x20d44d482cf123e))) (q (q (w 0x1e6442184a90ece 0xbb64de883f0002 0x68442285d50fe5 0x342091c5b70246) (w 0x9bc12080130016 0x1994500825d134e 0x2b6a005c6750cce 0x211a193cad50a9e)) (q (w 0x211435a8a230bbe 0x20ec0d48a53034e 0x9820d3c767106a 0x67c18a86b30dbe) (w 0x10e412c8845045e 0xc6c3f989050b9e 0x1a1427f81a70fae 0x18541c880210d06)))))))) (q (q (q (q (q (q (q (w 0x11bc2398a4d0592 0x6543b3883513ea 0x43cc88430952 0x48c00587f2834f) (w 0x1ee40ca82c70342 0xc9c1a983148017 0x2114117801b033e 0x173c21c82590212)) (q (w 0x1a143f989050a3e 0x1f5c32f831b152a 0x1d9c41a82c90016 0x1e642548a85032a) (w 0x20fc00082ed034e 0x48e46889bd1086 0x15c20d3c5d71401 0x82c081422f84d2))) (q (q (w 0x1b4c36481510212 0x67c0d983270d5a 0x2c3eb8439108a 0xcf4468831b0fe6) (w 0x20ec32f83390676 0x1e642548767106a 0x44de8843107e 0x225a005c9610246)) (q (w 0x184c3424123876e 0x67e1ca849d0aaa 0x13541e389af0f4d 0xc1c4ef878b129a) (w 0x151c31586590cce 0x171c242890f037e 0x1c3416a41b38f52 0x194c1e1816b060e)))) (q (q (q (w 0x109c2cf854b0f4e 0x22e43cf81230f5a 0x109415f81b30f56 0x1d3c3cd87a10f1e) (w 0x1ea450c800b0f2a 0x6ce19482050002 0x82e2e381c90859 0xedc2db8b7d0d09)) (q (w 0x25543cf426192f6 0x1e5c11486e30f4e 0xbd42d081f30a96 0x109413089110f5a) (w 0x1e84105878f0f56 0xca43c8874f0f36 0x2c3ca87a90366 0x244421241b38002))) (q (q (w 0x3b41598aac8417 0x1b54370811b139a 0x25414383d10d9a 0x56c408875f161a) (w 0x54c29384fb076a 0x12a452683290952 0x176458b86828453 0x207440b859f147e)) (q (w 0xa1c147880f084e 0x1d7c586819f0246 0x48e25488111016 0x1cbc09185c91035) (w 0x8443f783490c52 0x8a42758b0d0512 0x42440783291032 0x20640a984a90966))))) (q (q (q (q (w 0x1452091c1b30016 0x16444e5419f8872 0xd940cf881b072a 0xca440c81530952) (w 0x197c18c81668423 0x16b410e4167876a 0xedc12685290c16 0x8761b2815b12f6)) (q (w 0xd2434186291545 0x109c40b85150cbe 0x67c40d821d103a 0x202c3af836506d2) (w 0x203c2d588191022 0x12a410883290fa6 0x6cc09187d302a6 0x28a091c00b1032))) (q (q (w 0x12a408440a38952 0x25ea0cfc04b02a6 0xfbc42f85e10b7a 0x102425484728423) (w 0x1b1c38c819f087a 0xc7c05183b50a56 0xda414782870952 0x1fd4531419f82a6)) (q (w 0x87632c865b0692 0x1b1a114cb570365 0x14a421e8719152a 0x2b744a04261863e) (w 0xb2626a87f910da 0x16942e485cb1369 0x18ac31086670592 0xb2624285c30c52)))) (q (q (q (w 0x291415980ed0205 0x27e42d78ad50236 0x1b5427d815b14aa 0x13fc36686e10d6a) (w 0x1a0c0a984a9063e 0x1d14363873b0422 0x12a418f84ff00e2 0x54c051868302a6)) (q (w 0x13ec35d821d0592 0x8a413084f309fe 0xa1c147819f09d6 0x48c00083690512) (w 0x54c254831f0146 0xa2442c40ed8366 0x1b1c32d8abc8237 0x10f438d87190e42))) (q (q (w 0x1d5c3ef8166833f 0x12141cb87e882cf 0x99432c865b0e1e 0x13ac3ec860b0d0a) (w 0x35404681068423 0x18ac132848b117a 0x197c1a4891b0d06 0xda43ab87df0fa2)) (q (w 0x13fc27d87e50632 0x13540b3821109e6 0xda41b280010796 0x54c25480ed02b6) (w 0x169430141678366 0x155c2ec87e90b8e 0x11b430a86190d06 0x10d40cf8409081a)))))) (q (q (q (q (q (w 0x1f7c1da852b012a 0xa040ad87d90eae 0x22f20cfc7dd06d2 0xc640c0c65f0302) (w 0x1faa10ec7570fbe 0x35431583b712ba 0xb2408383490fd2 0x8741de808d0fa2)) (q (w 0x13cc27f84fb0fca 0x59c3ee819f0422 0x1f641b2836902b6 0x407687df0eae) (w 0x6cc0a984a90246 0x22f4046810881db 0x1a1434184ff04ca 0x10a405184a90cbe))) (q (q (w 0x81418c815306d2 0x6cc0a9836501da 0xaf417a88ba81db 0x3b619480ec82b7) (w 0x6020b3c2f51221 0x2a64149419f8852 0x1f9c3c0828f050e 0x197c342880102b6)) (q (w 0x51c02142119432 0x6cc000821106d2 0x48c400815b0fce 0x2aea10ec32901da) (w 0x23414942299276 0x98650c87810212 0x9ac130814f0525 0xcdc39286830d0a)))) (q (q (q (w 0x20b419782618cbe 0x450c8781043a 0x26da10ec0ed0366 0x244455d428f8626) (w 0x95612a82c985ea 0x20b4197831906c9 0xe74073860a85db 0x185c30a822705be)) (q (w 0xb7c30e856a81cf 0x1a14149826b0bba 0x53c0a480e70d06 0x954416832f05da) (w 0x216c43e8123043a 0x6cc0008a190f02 0x165c10c40e781da 0x11a407340ed8096))) (q (q (w 0xa7a091c67906b2 0x1acc3d586c90736 0x8422a87010d5a 0x254239846f0722) (w 0x1e843cd874f032a 0x17f204ac17d150a 0x1994333828110f2 0x25428f834906d2)) (q (w 0x25dc34286830f26 0x1e3c212865f152a 0x409183291432 0x3aa04ac3590cf2) (w 0xd22075c46f0c3a 0xc643c985d10a0a 0x197c342851f06ca 0x82c17a879701d6))))) (q (q (q (q (w 0x28643c8878f032a 0x419480950246 0x2c3204ac3590cf2 0x2542548153041e) (w 0x67a075c1230652 0x23432f868509fe 0x54c25483690212 0x23341248368833f)) (q (w 0x28c0cfc19f02a6 0xca404a80eb02a6 0x83c1b440958246 0x12a40a981230652) (w 0x11a400580950f2a 0x28e1ac86790002 0x1d7c0518329033d 0x409180950f2a))) (q (q (w 0x19e41ac84690016 0x28e0df8958812b 0x3ae3928a8f0d05 0xc1c10883f506d1) (w 0x2c40c88010452 0x1ea4194820508d2 0xd6433c8001012a 0x20b2091c32912ee)) (q (w 0x2864194815b04c2 0x43d487811002 0xd64234800b1032 0x25409187e70cf2) (w 0xacc54483fe833f 0x39c164882d0632 0x2c40c819f0652 0x1f9c33c835908d2)))) (q (q (q (w 0xfb204ac0950246 0x181a011c0230056 0x2dac14c808304fe 0x17c223885505d2) (w 0xa64012835500ea 0x215435085a10bfe 0xaf40fc8b6b05d2 0x125c59c40e78caa)) (q (w 0x16ac47f412388a2 0x1144255856a833f 0x25428d86830bb6 0x184c33d856e8367) (w 0x1df42ca83bb0366 0xe320d9c58b0956 0x215449480c30166 0x130432b80f713a6))) (q (q (w 0x82c49483c48417 0x562105c65701ee 0x2c41d1406b80d6 0x8460258216841f) (w 0x123a0c1c18303d9 0x175c33b41ed8252 0x199433387c2842f 0x217410b8673043b)) (q (w 0x540068730844f 0x199433382170453 0x14d212ac90d0ff2 0x185414740318062) (w 0xb82130c65b0cba 0xac4166427f95e6 0xa7e02a8222851f 0xb2605f82f71169))))))) (q (q (q (q (q (q (w 0x5aa176c2bd1569 0x2fc107416b8caa 0xc7e3238b728627 0x48a193c037106d) (w 0xb0c07f41238c8e 0xcae17e876e81ff 0x3ea19ec64310a1 0x19540c740fb86de)) (q (w 0x82e17b820a831f 0x9521a9c6a114ad 0x8141b842558d42 0x3ce06280f286bf) (w 0xa521b7c64308f5 0x6f438042958856 0xe8e351884a872f 0xcaa07fc65501fd))) (q (q (w 0x125419e432b8ca2 0xede2c88a36867b 0x7b2079c05b01e5 0x7b61b283630122) (w 0xb2605f82c910b9 0x4b4095896d05c1 0x2a7430b82e0825b 0x72c3da4125824a)) (q (w 0x3400b80d685c3 0xbd432a8640878b 0xdc01a857287a3 0x16ac01180f2806f) (w 0x2c0410940238996 0x1ec40c7874a81e7 0x63e05f80b30186 0xf6606680bb0f39)))) (q (q (q (w 0xe221f6c5cd16f1 0x16ac49b43ef805a 0xb5415f8a3c881b 0x197c1eb8968882f) (w 0x2e04d800a87af 0x10fa04dc64501d5 0x2a82075c6c70e32 0xe944e744198cca)) (q (w 0x28921b6c36d08ea 0x1284473441b89f6 0x14a42fb843c884b 0xaf417b8076884f) (w 0x404a87a4885b 0x10e631c867906b2 0xa860d48b470541 0x1e7221ec6a1128d))) (q (q (w 0x56221fc00f000e 0x39a0acc2910dee 0x92c53240e785ea 0xc243cf42918b0e) (w 0x1e4407387ad0522 0xd8c20985d90502 0x1e4c32f83190d06 0x18e433c835906a6)) (q (w 0x185c54e40e78d42 0x6bc48983650596 0x295c3c9831d0613 0x1eac35080e70f2a) (w 0x10e428d874f0f42 0x2512073c6390652 0x11563508365028e 0xbdc15e808105a9))))) (q (q (q (q (w 0xb2422a40818956 0x20605f80810f7e 0xe540d28b4d0ab1 0x10f452b880f0fde) (w 0x1a842c980810f6a 0x6cc01187be8103 0x82c0c787cd0792 0xd6417b80bf0f62)) (q (w 0x2a72011c6390cf2 0x18e41b289130cbe 0x1fbc28a875f0852 0x146c040802314ae) (w 0x2d341db40818d42 0x1a84150418f8352 0x10f40e541b38b26 0x18c40c781b304aa))) (q (q (w 0xbba0c7c6a106b2 0x2d341ca84ab0b22 0x115412a41b38d42 0x10343d9420b91b6) (w 0x954223843d0f62 0x63c0d9820b063a 0x39c19484390102 0x295c31888028103)) (q (w 0x1a843e580bf1036 0xd941308a9c831f 0x200c255831d1226 0x206c21e8a5710e2) (w 0x1a840c780230f96 0x2043c2885f1102 0xca421c851b01ce 0x1a8454f40238c72)))) (q (q (q (w 0xe0c32440818872 0xda2073c6390222 0x2b4438786e700d6 0x10a428085030d6e) (w 0xf6c1048b9c80d7 0x1d8c20a840b0aa2 0x2294073806b1416 0x139434284ab0852)) (q (w 0x18e42c983950d06 0x954265895e80d7 0x104c3f841118d42 0xc20c7c6a114ae) (w 0xda410c81e1024a 0x18e40d282890426 0x1aea018c4290b26 0xf0434489691506))) (q (q (w 0x17843a087470e0e 0x12ac1ca806b09ca 0xcd421488a501ce 0xc408886390b26) (w 0x10e428d8081031e 0x1ae31c868509e6 0x1aa073c3530fe9 0x63c01880e70cbe)) (q (w 0x18e428b84390a36 0x10f40d988248063 0x8c04084390f6e 0x2a74132815880d7) (w 0x244a073c0910d06 0x10a431c8365024a 0x10e428d8111914a 0x123a0acc06b0652)))))) (q (q (q (q (q (w 0x39c092861713de 0x10a41b183650122 0x146c0ac8639114a 0xca401180310872) (w 0x2fc113403180d6 0x1a8452b87ee80d7 0xc64350806b062e 0xc621c80810062)) (q (w 0x295c40183190221 0xca421c851b0d42 0x8e0188023105e 0x25ac4b382170831) (w 0x2fc40a40318a36 0x1f143d283290c62 0xc421c406b8046 0xc6011806b0ffa))) (q (q (w 0x10e428d86390611 0x22443bc88770652 0xc43f182b5102a 0x295a035c0230f4a) (w 0x146c03587fd12d6 0x20542bf80230872 0x1e9401887e3056a 0xb42011c3590046)) (q (w 0x16944254031835a 0x10e42e3827880d7 0x2c442af40e78046 0x4960a389c28223) (w 0x2e4c333831914a1 0x25435086730cee 0xfd41b241598c72 0x56423481010652)))) (q (q (q (w 0x9841498684831f 0x1d6c0c041ad8c72 0x6b20c0c42906a6 0x25ba0d6c429154e) (w 0x6b20d9c2b90466 0x52428d8181050a 0x25410283650122 0x12bc0c7832906c6)) (q (w 0x12bc53f81590c72 0x25617a87b68123 0x1820a4c4f30f79 0x7e12b8253003e) (w 0x1082030c63d163d 0x541e24127824e 0x1a5c3484159880a 0x1f6a0c0ca3509e6))) (q (q (w 0x1a5c52b418f8d32 0x8262e687c2835b 0x2012105c3231065 0x207a10bc5cf08d6) (w 0x9c33a422791a2 0x2d9416a42538122 0x95615e82f5016e 0x1fb45598147042d)) (q (w 0x1f3c129820b04aa 0x1a4c04884690202 0x6443498091044e 0x562105c6930122) (w 0x56634685e7149e 0x14ba105c20b1199 0x1eca10bc99f09a2 0x1641f3422782b6))))) (q (q (q (q (w 0x15c42d9818680b3 0x1704362418792ea 0x82c03787da84a7 0x89c3d8406f8122) (w 0x89e0638ae68417 0x18e46780630105 0x95606380b70e85 0x244349819100dd)) (q (w 0x2460d78b8080df 0x28ba0c8c1b90449 0x2e342f14261858a 0xbcc17442658856) (w 0x6341744279857a 0x16143a4418d8312 0x6fc1c642938e9a 0x6943eb42a183a6))) (q (q (w 0x1dda15ac8450fe6 0xff2164c0c90172 0x114451a847d01ca 0xefc24043098932) (w 0x1c4445f870701ca 0x126422883090a02 0xc2625c8b1881cb 0x25821a9c0cb0f71)) (q (w 0xd4e1a98809032a 0x16841dfc64d0959 0xc341338682878b 0xd4c2b142678676) (w 0xc363148a7b0ba6 0x120a1fac6a310d1 0x2c424440b89f6 0x8462c782108017)))) (q (q (q (w 0x4cc19380470209 0xb8c4a581e503c2 0x38422884810f7a 0x69e2e281a683c3) (w 0xf5a206c65f1581 0x23944ad43d78672 0xe241c68474882b 0x101400b800d002a)) (q (w 0x69e0d387f28833 0x271a210c6690bdd 0x12321d6c3ad074a 0x1ce2078c46501e2) (w 0x10a605880bd1362 0xff2215c5a512c5 0x36e23f847d01b6 0x7760ee86f30471))) (q (q (w 0x211c03780cb1125 0xff634980008473 0x8e611c80bf0f59 0xb0c0f8829f0655) (w 0x27cc175429f85fa 0xbdc15e801301de 0xddc1a280448027 0x17344d6404586fa)) (q (w 0x19cc33b86670cca 0x171c33b44398d46 0x49c094864a887b 0x25a2093c0dd0206) (w 0x197c479445581c2 0x1f3421c823888d7 0x2ccc086423988c6 0x118e2e38b86821b))))))))) (q (q (q (q (q (q (q (q (w 0x211a0c8c1f10321 0xb4211cc2390872 0x10e634382d18042 0x28b2237c49f14cd) (w 0x39a238c593169a 0xbcc5b440e780de 0x11ce3b2800705da 0x1d0c1d4c6970751)) (q (w 0x11ee0088007001e 0xaf43b084330599 0x19e41aa82f10552 0xec007877708f6) (w 0x1e401e8011000e 0x1d82154c76500f6 0x11ee154847311a2 0x2dfc33385d70809))) (q (q (w 0x1e1a23ec6730cee 0x2e1439b448b87ea 0x1c007847b0636 0xaa423987610022) (w 0xaa431086728553 0x26f43bb44738d46 0x3c003847308f7 0x32c3a5448f8022)) (q (w 0x10fc03788fb092b 0x1cc247876105ee 0x4400780070eee 0x1e423983551242) (w 0x1d9403d82a90ca2 0xfc01c819e8553 0xd5629b87a2833f 0x1dcc1c887870526)))) (q (q (q (w 0x24b431082391632 0x1dfc3b8845f11d6 0x3c00c849f0962 0xfc00880070076) (w 0xd5411c42938926 0xc2449686210722 0xfc01d845f11d6 0x11ac23c89688613)) (q (w 0xaa431f83090efe 0xc2614984150926 0x118422085c30809 0xe41d588ad07ca) (w 0x1d621aac493007e 0x1e1c184819f0b26 0x67e149849306aa 0x1d44149c0c10e95))) (q (q (w 0x3c0cf8771096e 0x1e320cfc011000e 0x13cc287830988d6 0x1dfc3c183558912) (w 0x67c3b58499094e 0x44003803b001e 0x124c154863f007e 0x1c0078292833f)) (q (w 0xc4c3a542938022 0xb1c008800f000e 0x5a421987768757 0xeac3b080d31182) (w 0x4400780070526 0x6b439b43e58552 0x1d8420ac8c1063a 0x4400780070756))))) (q (q (q (q (w 0x97420244338552 0x170c5ca85d50482 0x10a40d087870e6e 0x44003800f0eb2) (w 0x6860ca82a900f6 0xc143bb84330001 0x45c069891f0342 0xa4c1d5876107ca)) (q (w 0xaa431f80390076 0x34e0088007001e 0x90606e814b0205 0x9763de80e113a1) (w 0x189431589a10fc1 0xa4e03c803f0076 0x247c00d817f06fd 0xb8c1348a3d0ec2))) (q (q (w 0x11fc325861d08b2 0x40c3a5808b0a3e 0x384093825d020a 0x18fc0088007001e) (w 0x18fc235425d8552 0xc221f2c2a90757 0x13cc15488eb0c9e 0xc2601f803b0912)) (q (w 0x1a3c202c6211331 0x1dac03787690526 0x44003800f0612 0xa4c12e877e8527) (w 0x10fc003800f0032 0x18fc0cf801101a6 0x2b843c6425d8552 0x1c007801904fa)))) (q (q (q (w 0x1e1a149c0110552 0x2c4c1e6810f0b32 0x15b43c48295064e 0x185422b8aed0bb2) (w 0x1094292847f02a2 0xbc27d840b0682 0xaac17182690eda 0x18fc0cf8b9901c2)) (q (w 0x2b943b5402f8552 0x3c475848d02a3 0xfc00880070076 0xbc184877e884b) (w 0x1c00780190f1a 0x18fc00880d3087e 0x1092017c25d0552 0x116405443098c9e))) (q (q (w 0x22c00d837f0616 0x414081826902fe 0x3840938b9905c6 0x247c01783090efe) (w 0x1d8406882ab1182 0x34c21f8007001e 0xaa431f819f0022 0x28f43a5401b84ba)) (q (w 0x1c007849b005f 0x544591408b8022 0x1c01d800f11d6 0xaa416b803f0022) (w 0x193c1f2878c8153 0x1dfc24484f30152 0xfc01d801b0116 0x67c00880d3087e)))))) (q (q (q (q (q (w 0x168c3ac401b84ba 0x1e241938b13171e 0xb8c576856d0bb2 0xcfc1a0861d0c2a) (w 0x13ec20d840b08fe 0x22e1e582a901c2 0x864bd80210aa1 0x2a60a9827d0ed1)) (q (w 0x40a068c5b70861 0x134c04587430152 0x3c00c847701c2 0x4421f801b000e) (w 0x22e154863f033e 0x44003800f0929 0x19d431089968153 0x1e401f803b0862))) (q (q (w 0x34e045877f08be 0x1e1c082c1af123d 0x34c2e785c70eba 0x34e05487610552) (w 0x3c3a180271341 0x1242093c011000e 0x54601f803b080a 0xf8430f85690471)) (q (w 0x544317844f0c4a 0x103423585d909e6 0xf409387250cbe 0x6c26a808b0efe) (w 0x34c3b5806f0ed2 0x3c21f82a90c7e 0xaa41598011000e 0x34e27d846a8117)))) (q (q (q (w 0x22c154863f07f9 0x9f4069878c824f 0x12f43bf81270552 0x3c00c82a90c7e) (w 0x22c00d8011000e 0x49e008831281a7 0x22c09381a1123d 0xa8c11141518552)) (q (w 0xe448f819502a2 0x22c1548127007a 0x1d640e1848a82a3 0x49c00c8151060a) (w 0x3c00380d30ed6 0x6c26187710022 0xd5c46c419f8116 0x67c0ea841f0d46))) (q (q (w 0xc143ac81c30f0e 0x1dfc261877102a2 0x5a409382c70526 0xaa416b807b00f2) (w 0x1dac045801b0032 0x3c008874b01a6 0x6b40004019800e 0x1054189401b8c7e)) (q (w 0x18fc00c87770002 0x443a5808b0552 0x85c00cc007001e 0x1ef4279847708d2) (w 0x1a9c1548011087e 0x1d2c163812702de 0x64003800f0022 0x640c787428117))))) (q (q (q (q (w 0x39c008800f000e 0x1c007808b0eee 0x45a045c4690022 0xec26081750602) (w 0x79410840398072 0xde414082a30eb2 0x562069c2a90d4e 0x230c24886330c56)) (q (w 0x1d0c287864f0d3e 0x44003803b001e 0x49e0b7877f007e 0xfc01e803b13b9) (w 0xf40698238807b 0x176424484bf0ee2 0xd5c235840d09e6 0x1ec03c803f0076))) (q (q (w 0x49c33c82a905ae 0x1c007874b02de 0x1da40088039087e 0x18fc00c808b0efe) (w 0x13041aa40398552 0x1dfc01c806f0ea2 0x18fc01f803b0116 0x23ea01cc0190552)) (q (w 0x1ec03c80390152 0x1a9423e403980e6 0x23043b4831b0e6e 0xe43b08019137a) (w 0x44003800f0552 0x3e2cc8238800f 0xf22008c565078d 0x150c11c40198aca)))) (q (q (q (w 0xee2f482388073 0x8e201ec5770471 0x15ec11c403f8afa 0x1e62c0823880e7) (w 0x8e203dc59f0471 0x195411c408b8b36 0x34e2d182388153 0x8e2093c5a10471)) (q (w 0x193411c41518ca6 0x5be0fc823882b3 0x8e20c7c54b0471 0x17ac11c419f8bca) (w 0x6b61e182388343 0x8e20e1c1fb0471 0x15d411c41d583e6 0x7de0fb823883e7))) (q (q (w 0x8e20fcc92d0471 0x25cc11c41fb9322 0x85e4c382388423 0x8e2111c56511c1) (w 0x23a411c425d958e 0x9f6484823884d3 0x8e2149ca230471 0x277c11c42a9925e)) (q (w 0xc162a4823885c7 0x8e2184ca3f0471 0x5ac11c430b92ba 0x3fe07f823882d7) (w 0x8e2169c2d30471 0x1c3411c432791a6 0xd561e88238867f 0x8e21abcb770471))))))) (q (q (q (q (q (q (w 0x26c11c437f9302 0xefe1df82388137 0x4a11cc3c50471 0x11d43b540138aca) (w 0xe241c68493095e 0x1a2a1e1c0070f3a 0x1d5424885d909e6 0x252c0ed80d500f2)) (q (w 0xe2c392896911ae 0xce4159838d071e 0xdf21e2c0070cbe 0x5bc01f43c785fe) (w 0x1620b7c1270152 0x1dd202cc5ab0896 0x131c20c43c988f6 0x1bc01783c887a3))) (q (q (w 0x39c3b5402f86b2 0xfdc200840307a2 0x1e7431c86790002 0x60038359005e) (w 0x1dec176865101ad 0xf143ce40d7800e 0x1dec17f83010e72 0x1ddc31c866105aa)) (q (w 0xbb6310862d0002 0x149a1e2c4bb090d 0x20821e8c4ff153a 0xcc4bc43e19712) (w 0xc9414283628067 0xf961568948864b 0x27fc07b82fb16a5 0x20e003808287fb)))) (q (q (q (w 0x1a5214dc0070535 0x1c4134405800e 0xfde00383f68817 0x100a1c6c0070719) (w 0x1c4914403800e 0x10060038400882b 0xe221c7c007071d 0x1c41e4389800e)) (q (w 0xa6600382988837 0x213220fc00715e9 0x1c14b4425800e 0x10a60038b5e852f) (w 0x5c207dc00701f5 0x1c13a4171800e 0x18e003806284eb 0xf5a1f7c00707dd))) (q (q (w 0x1c1d643d7800e 0xa8600382a0875b 0x18d2003c0070089 0x20a022c45f02a2) (w 0xddc1388137013a 0x10ce1dc8442813b 0xddc1be82a70815 0xd0c0b842a785f6)) (q (w 0xde20b8c2a706ea 0x3f607e813f026e 0xa8c2e0819f0c01 0x27a209bc1270d46) (w 0x1a8c339866513ca 0x12ec58c413f9086 0x4fe4de813e887f 0x210c221c6671331))))) (q (q (q (q (w 0x4f209fc9bd027e 0x4f609f88190186 0x4fc40c8ba11575 0x1fe2a3807e889f) (w 0x4fc40c80cb0f91 0x115e3d4806f111e 0x7e2227c44f1086 0x278c22744618976)) (q (w 0x10ba227c13f1032 0x104c451442f8b6e 0x25da227c44f0fce 0x113a079c28901e6) (w 0x171c171444f8d26 0x11ae328801285c7 0x206417b893b0279 0x6b4078413d827e))) (q (q (w 0x4f400d882c827f 0x115c227880106b2 0x4f635189e48037 0x9ea1afc30106bd) (w 0x4f433986770cce 0x6e00d88430d46 0xa6a13dc00f0745 0x18d20b0c17102c2)) (q (w 0xe41df41718072 0x9c4445444f801e 0x1e62ec807888af 0x8e60c781d50471) (w 0x2d62239c5a51255 0x6b459144798b56 0x19fc293447b82a2 0x32405c83c888fb)))) (q (q (q (w 0x19c455825b0316 0x1214307830c8173 0x6a414e87d68193 0x1fcc0d382cf0172) (w 0x29ec0e5831b055a 0x26f400582c70cce 0x97416440b991a2 0x17c448f87b91042)) (q (w 0x16dc0d7897b164e 0xd2433a86730fe6 0x2c06488450172 0xce404d400b937a) (w 0x2e62518b388137 0x3262cb84b71571 0xfa0c5c65f152d 0xdb20d3c151035a))) (q (q (w 0x97631586650cce 0x2e34b86a10015 0x6a0cfc19f1305 0x1a9400d42c9898a) (w 0xdb634c801a861b 0x6a1e4c6a10035 0x110400d447f898e 0x1116222801a8883)) (q (w 0x6a243c50f0035 0x144c00d44898a1a 0x111e223801a8917 0x6a224c4490035) (w 0x12fc00d448d8996 0x1256260801a891f 0x6a24bc4b90035 0x59400d417582ea)))))) (q (q (q (q (q (w 0x58e0b1801a82cb 0x6a0bbc1770035 0x14cc00d417382e6 0x1276296801a8937) (w 0x6a250c52f0035 0x146c28c401b8a62 0x113628d844c894b 0x5e20bdc51b02f5)) (q (w 0x146c26741798a36 0x2e351800a8953 0x1a12ec2c904b9 0x1914206400785f2) (w 0x4fe261813e881b 0x582256c6471671 0x1914096416185f6 0xd601a8332825b))) (q (q (w 0x99a199c6470171 0xc0c342678cbe 0x12340ba849a8007 0xa6c0d08606830f) (w 0x121c51344b38106 0x62e31c818a890f 0x22243318673046e 0x111c304418b8316)) (q (w 0xf160d683c4846f 0x12de3c9806f0fe5 0x15720b0c161054d 0x18a42d382a78b8e) (w 0x12e633286670766 0x199c1d98629054d 0x3400042a78cca 0x12f65008015002e)))) (q (q (q (w 0x5c0008b870eed 0xa9c2ad866d002a 0x12fe33286670052 0x1fbc1cb89fb0f69) (w 0x199c1d9866d0826 0xd4c0ca897d0cca 0x6fc05d83f686a7 0xe5c3518352872f)) (q (w 0x156c25f86770052 0xd1c16542a7854e 0x1f4c15684630fae 0xa425f8397054e) (w 0x158a153c4b9032a 0x15341d982a70d8a 0xa9e33386650c52 0x5400b800d05d9))) (q (q (w 0xbb633686670cca 0x97a1a3c62d05a9 0xca44bb87fd0bf6 0x19dc1af841d107e) (w 0x19b4153855f068e 0xd4e17686290ba6 0xbdc08983d71041 0x1e6409280428227)) (q (w 0x39c41c88410226 0x19dc1af83531216 0xe4431c862b068e 0x174c3148563074e) (w 0x10e33682a705da 0x1f8a089c9390fad 0x18a402182a71272 0xa9c0738112824b))))) (q (q (q (q (w 0x19b431481250086 0x219418083708087 0xa9c1a386770086 0x1b92021c2ed0ba6) (w 0xa9c021866d01ce 0x49600586768227 0x44c50088090ba6 0xfd402186670cca)) (q (w 0x44e18686768087 0x237a176c9bb0085 0x62c4b243478316 0xd7e0c586b486a7) (w 0x1b1a1b8c18b0e21 0x62c03843978316 0xe9e0c586c880e3 0x1c5a1d9c18b0d75))) (q (q (w 0x62c39043d78316 0x10760c586b687eb 0xfca25cc18b0d55 0x62c38943f38316) (w 0x13060c588f0897f 0x1c52262c18b14f1 0x62c06f44c78316 0xe160c5838481bf)) (q (w 0x2312265c18b0d81 0x62c53144cd8316 0x13460c58acc899f 0x27a13bc18b04ed) (w 0x62c45e409f8316 0x7b60c581ec89a7 0x3aa26ac18b1659 0x62c45f40eb8316)))) (q (q (q (w 0xe0c5800289df 0x432072c18b01c9 0x39c40a410d8316 0x140e33682a70317) (w 0xa9c07384130ff9 0x140c02181cf0cda 0x72407387e28a07 0xa9c02185030316)) (q (w 0x21020c5c66d05da 0x13cc2ed80f90dfa 0x20d43b386850d06 0xbc406a899c81f3) (w 0x8540ed80f90642 0x3b402582830516 0x163431c80111072 0x1e642e4834f1042))) (q (q (w 0x101c1a788210026 0x18a40e787f3040a 0x65432c86210c5a 0x199c33684bd0086) (w 0x2022009c4630cca 0x171c00980ed824a 0x199433384bd07ee 0x4e231818b0cda)) (q (w 0x3e63f9821b1011 0x1f5c092c1c50392 0x62c02181950026 0x654092401388c6) (w 0xfa092c4630086 0x76c00782930866 0x1884314804b042a 0x165c2558043032a)))))))) (q (q (q (q (q (q (q (w 0x19b425e82691072 0x20fc2e386650cce 0x2cc3cc41c5854e 0x4943eb80ed038a) (w 0x19b425e801307ee 0x118c2e386650cce 0x25f440a40138316 0x7440e980f901ce)) (q (w 0x118c0218195054e 0x64c3fe40f98cda 0x49607388150fc6 0x6f409289570fe5) (w 0x3e400981bf0372 0x10c153866d08c6 0x10e0e388068027 0x3e611e85c504b1))) (q (q (w 0xf12027c6bf009d 0x18d2092c15108be 0x12ca0c5c2bd0152 0x64e186817702ca) (w 0x111c03d848f0936 0x7162238192837b 0x1da0e3c1bf0715 0x45c1fe80570816)) (q (w 0x15e07b82fb02ea 0x1de00983c91309 0x11320e7c5ab046d 0x111c1f541d180ea) (w 0x5762e6815c842b 0x86e0b281770105 0x8de1a6848b0d21 0x80620b80b70401)))) (q (q (q (w 0x1e2058177000d 0x19ba11ec58b161d 0x7dc49f42698792 0xbfc488825483ef) (w 0x6d43d7806f1092 0x1eba0dac3610f9e 0x2c40f806f017e 0x225212ac9ab1522)) (q (w 0x2c40f82550196 0x4c24242559356 0xa2e1608a028507 0xa9e05d80cd0e95) (w 0xdd2003c30d000d 0xbe41518007061a 0xb06005884a800f 0x1492176c93b054d))) (q (q (w 0x22429440938126 0x13c42934087810e 0x21145c288028113 0x24c29342f18b26) (w 0xbee57080768127 0xbee17d89b10f95 0xb8413381ed0755 0x2b8431f87b9065e)) (q (w 0x7b615582c70ea6 0x2c0f6817512a1 0xbec3d8810115c2 0x7d41cf80e483db) (w 0x1d2c0be890f0f96 0x18fc06180b31216 0x7b43da87530f76 0x1ec45d081ee81cb))))) (q (q (q (q (w 0x2b6407241ef8166 0xe740ca8593131a 0x114416a87b30f96 0xafc49d890f0932) (w 0x30c062874b0f8a 0x2cc1be828103de 0x2b841808175061a 0xb8a072c1ed0f6a)) (q (w 0x2cc3a58023037e 0xdbc08080c3018a 0x1ee419781ed0f6a 0x30c00041f581ca) (w 0x1ec418189110166 0x1ed407287b903ea 0x11543c740e583da 0x111c24d40e581ca))) (q (q (w 0x7540d341ed8592 0x4c01141d5831e 0x9e0378469004e 0x58e0b981630105) (w 0xeec2c5863b159d 0x1a8c0b041738946 0xa742df823e83eb 0x6e4519819104de)) (q (w 0x64617e82c303e2 0x2d40dcc0e710d5 0x1cd4162832b10ea 0x7d441c805100aa) (w 0x26ec11640518322 0x6e443a89350532 0xb14077880f016a 0x1440fa88390166)))) (q (q (q (w 0x161443882fd0b06 0x2f43df40518b16 0x21c40c880510e6a 0x1462c1858b0b0a) (w 0xb0c14f82a50655 0x2d624a848680ab 0x7d4420877d11a9 0x81405f820a81df)) (q (w 0x6441078a088323 0x3dc49483170632 0x72a0c8c2fd0cae 0x3dc49481f5140e) (w 0x20240c882fd0cae 0x64408a819103ea 0x2c43dc411583ea 0x24a40fa860503ea))) (q (q (w 0x3bc17e865701ee 0x30c05e81918d62 0x1d2c4688312817b 0x45417e8929017a) (w 0x2f607780f70cae 0x2f405980b10321 0x186c309830e8163 0x16c2468214817b)) (q (w 0x1b3c1fa850681df 0xf2433940f7873a 0x3be2d580ee822b 0x1ff20c8c30d078d) (w 0x89c3d941b981ce 0x50425241cb8fde 0x5060d681f911c6 0x1e4c3ff80570ff1)))))) (q (q (q (q (q (w 0x1eca02bc4990956 0x7c63f784b7017e 0x7520fac32906c9 0x32c3d941d581a6) (w 0x1272107c7fd03f3 0x13ec16483c9088e 0x1ec0d3421589e6 0x83a113c1c3031e)) (q (w 0x20120f8c7ef03e2 0xf7c0f8420f8d26 0xac41688a5a83e3 0xb2c5a28b31055e) (w 0x15cc13581ea845b 0x125c58c423f8ade 0x9be186867284cf 0x50622f84bb0281))) (q (q (w 0x2c0f882970f65 0x118c43f8960852f 0x1fba14bc1f1052e 0x7e63fe829703f2) (w 0xdda14bc66103e1 0x5a60f881690016 0xdd41bb82710849 0x1c2a138c1f10016)) (q (w 0xdcc1bb800701f6 0x35408181471566 0x5a43c9827105ce 0x20143f781f908d2) (w 0xa6a003c1f104ea 0x1c3d940fb82ca 0x27604e8374800f 0xdf2081c297000d)))) (q (q (q (w 0x1a8c0f841658536 0x40c0b4c34502ca 0x5b43d9427583e2 0x9d40f8840b02db) (w 0x129c02b41038206 0x7e40f88493095e 0xddc07d837480af 0x59207dc1f1061a)) (q (w 0xd0c1a2821b061a 0x7c207dc1f101f6 0x7c4205816d02d2 0x59402b800682cb) (w 0x6340148736800f 0x15c081865704c2 0x1a7404e416982ca 0x7c451a84fb100a))) (q (q (w 0x1ffc0b280fb03f2 0x7c413c80d502d2 0x11bc402409d82ca 0x7e4228863d0ca2) (w 0x5b404e800682db 0x3540b487ff01f6 0xb9c13887b2800f 0x6240e58165000e)) (q (w 0x15c081800705ce 0x285c238400782ca 0xbe43e8843d1006 0x1c0f882f30fde) (w 0x10f2003c1f10d46 0x6e410740578016 0x3ee0378022813b 0x27407180cb0fdd))))) (q (q (q (q (w 0x1e00387f10f66 0x761d0801d0211 0x37409684ff0269 0x3762d88ae2813b) (w 0x38e35181c503d9 0x18da081c45f08f5 0x4b633b86730cce 0x2760a583410139)) (q (w 0x1fcc09ac6a30259 0x197c04d4007800e 0x52e00983868137 0x99439f84f907e9) (w 0x15bc1358a550bc6 0x59629b803714b2 0x263c3dd80cb10a5 0xe042aa81af1016))) (q (q (w 0x5a62c884b10a6e 0x10c41b383290369 0x1f6440581690a46 0x6940d7824b04a2) (w 0xe0c1c0855507aa 0x16dc2c884b10a6e 0x944125836a82d3 0x16442a8855502db)) (q (w 0x9b4117418d8a6e 0x10e02187d4836b 0x1e3a0dcc3a90f5d 0x1e940e2c7950196) (w 0xe9c0da83628397 0x5540a6863b006e 0x7e605881ca83e3 0x1e443d880c10fc5)))) (q (q (q (w 0x8be06083dc841f 0x8be11783ff0f6d 0x8bc3cb88ed0371 0x11b20dcc20f03f2) (w 0xeec4f841f989d2 0x1ab422d81f90372 0x6340a981f107ea 0x9442dc85bb02d2)) (q (w 0x6bc0d8819d0496 0xdc2aa8551034a 0x14dc2c8863b0962 0x6365ba84d482d3) (w 0x9dc2f184f106ce 0x10741eb873f0e52 0x55426541f187ea 0x1202117c8b306d6))) (q (q (w 0xd422c80dd014a 0x25ec12b819d045e 0xdc0f885b90b66 0xe641c983950702) (w 0x15bc13589f102d2 0x12c418f85370776 0x2e2117c63b0b22 0x1c405cc4810262)) (q (w 0x8fc01a86ef08b2 0xeec2b7826b006e 0x116406e40718c76 0xe9c3568af30497) (w 0xdc03888b3013e 0xeec2b7826b13e2 0x22204fc63b0962 0xf5c27a872904ee))))))) (q (w 0x5fc4bd85b9083a 0xdc117828d013e 0xe641c983950702 0x15bc13589f102d2) (w 0x12c418f85370776 0x44c63b0b22 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,729663412842258497),(1,1315889624848402183258230679008083862689464324),(2,14794586003383372529668),(3,1409068),(4,1026915284316102803),(5,2105397),(6,128657491853445),(7,15638241382),(8,13423403111),(9,2056421),(10,128657491853459),(11,128657491853475),(12,14362927207),(13,1153043564357484640),(14,802211744924353257518410235929),(15,663568504858268763906441035792),(16,3984965150914137309189),(17,1026937271796375576),(18,8560118009301034123397),(19,16845021249),(23,729663412841750553),(24,32988905971717),(25,212945636025510547506212257796),(26,163424407381515613989675089924),(27,531481937547378695),(28,15369789542),(29,17114718310),(30,9076870068534930620518),(31,9076843043636752203878),(33,828762390618603560),(34,9224389968582357172326),(38,9740205143287027277828),(39,207996898847158481117142654980),(40,7379521881134630510695),(42,9408663729243419861145),(43,1876021),(44,905332389907341457),(46,756688309946753156),(47,900803498022609028),(48,423386749323616326),(49,71335257226218820917772445),(50,8707655931444424056965),(53,17181745353),(55,5704785945),(56,9500909264433904401127646967091113579613343842308),(57,1071984267951915110),(59,1876064),(60,9076816006643677257830),(61,15638012006),(63,125906229469347),(64,954846692409614360),(65,11678236816),(67,436900846807162893),(68,2089338282383718888404190407008296),(69,128108474212454),(70,35738288791561),(72,3984960646213118894125),(73,436900847076179985),(74,833265448208531510),(77,9076843043631986950199),(78,572010482681241625),(81,1062977070777671843),(84,16577388646),(88,100616656592982),(90,9408807860375689306208),(92,292184982358223636802780577823),(94,54429986816026),(100,360328107062009881),(103,954853841182064786),(104,2089069),(105,128106594902118),(107,77078245187710067458211894),(109,1315882817539224526187935760129796420176756740),(110,531485786106380338),(111,215421515808933400127878594564),(113,8560248627435733303392),(114,85770430505015),(115,116556756066369),(116,10256632915856673923090),(117,29017208385589903601303558),(118,129755258454080),(119,905332388095271008),(120,9076770979995400216723),(121,4989928379747691700901810431926308),(123,2555846082366163922524239240380446),(124,1058442681066487971),(125,1026937271796539457),(126,77378373718300618474578066),(127,7896035226495378194534),(129,65289927318518904304894054),(130,55529028624429),(133,53330676514847),(134,16118228248876286919139836039903985670),(135,499958389288804420),(136,71335183677961896250147016),(137,15839273056),(138,2048096),(141,3726571101399275610120),(142,71333449467818695030186139),(145,463922444504834121),(146,999917329072070758),(147,15637749862),(150,2097196),(151,35666780062882019517390879),(154,1581100),(155,129205569658982),(158,1679553),(159,9076766468696171503718),(160,628947896938628286511726772321),(162,8191210140627843104791),(164,1004350551364132889),(165,1876141),(168,16577650790),(171,572010484829167638),(172,17114783846),(173,100617462063273),(174,130306759360596),(176,140750441865369),(177,95668317397088),(178,1315888263718934526745406210719120749578698768),(179,100617462030499),(180,31133566534268891171397677),(181,1044943977483362406),(182,490928096531488800),(183,1017922379719188582),(184,9224480048271284650086),(185,463918595274227734),(186,106113677860960),(187,106113677795424),(188,5940563246247708852321),(189,7084274890716094791777),(192,77078245480459432440274966),(193,10847144907794861588519),(195,9445669824975655346272),(197,9224389965831564861542),(198,1416241615949024700827473737418255366951002118),(199,15235047526),(200,7121258460752806936672),(201,8560226105037402456160),(207,1153050712794071142),(208,16040452198),(211,8560307181928007909478),(213,3837377684775725506565),(214,118210990497894),(217,571991241563414563),(218,4353900032388126728239),(220,212951076597644288645726011416),(221,3837386664484639416328),(222,9445701350173046521952),(225,100616522457190),(226,117108189331480),(227,8449505101601697841284),(229,83568521281560),(231,9445795925764081000544),(232,941364485729673313),(234,968384432145981542),(236,4686004479955556556838),(238,2251609940123301666887350513639463),(240,2393542236975084184354286167466009),(245,10846928735012546469922),(246,1153038616085397600),(247,869294244355055656),(248,83069744582845850283223540266010338136454841739100166),(249,131404995551334),(250,69823350931488),(251,8560118008751278063718),(252,3579078226249960276036),(253,1031442525658071142),(254,99517144989849),(255,819750800968704162),(256,7822248249101431054420),(257,64875347238950),(259,572022030372397118),(260,130307833151644),(261,824258248080457768),(262,10883876259756947587076),(263,92364614205464),(264,70125667499472766603804774),(266,959377230072111191),(267,1031441426146426982),(269,106114550341728),(270,16845996188),(271,64080189707046046227693714),(272,6778429485),(273,109962437927015),(275,968384433085505638),(276,1053962173263970376),(278,257522056647681663110960414726),(283,77380661420849018107584608),(284,140199075274854),(286,4353927053985891147849),(287,5963320608758734235036160794886178),(288,436897546057801753),(293,4353931559783803273235),(297,15906586724),(298,17046937726),(302,138003005120608),(306,38085258972452033805811718),(307,118211795779680),(308,16779149408),(311,16778797152),(315,15089873537195483340806),(317,15369511014),(318,7969961824275611672678),(319,973056536625236998775969464324),(321,229),(325,9224480046622352777363),(327,4026966035),(328,3800484189480675581997),(329,15369535590),(330,18445188629502782599727253331441336326),(336,1031440325292630162),(339,117110136389788),(340,17114316902),(346,8412580083309285474341),(352,15571132469),(356,119311307448416),(361,1031440876592234598),(366,34088551759894),(368,105565197140029),(369,15369273446),(370,1026919682362122292),(374,959367887847792796),(375,3984965149813753159748),(376,1026878443696259113),(386,129207046316134),(388,8781695138458540515430),(389,8191322758109136601190),(390,17248559200),(399,463926292795432998),(402,35738154819629),(403,8449577170191993077862),(405,9408663734191557648528),(408,572024229798092847),(409,463922444504809545),(410,64874877411369),(411,64874877280281),(414,572010484829167686),(415,609136625364764877852272533606),(419,21762362033678585266511876),(420,2048173),(423,69825901027369),(424,139650863194294),(425,38385829990702727129333764),(426,6752323580378127450214),(427,9076870068531105128550),(431,1783450743219552262),(438,17249067104),(440,1783483732595408962),(445,14462634679850527547410),(447,1108014716520284262),(450,32039744327097051387052036),(452,108312768168068),(453,109412279795844),(454,116009349562500),(455,124805442584708),(459,1751925545827958790),(464,11953868503918762827780),(465,15571132609),(467,1765436344710070278),(469,8523595831),(470,1053962173867958469),(473,1841997538375368710),(474,4685909894469522038815),(475,486444290798067748),(478,436884902143959057),(479,1148545463496261734),(480,179227241136199),(481,729666712316706905),(483,9445602259984987791520),(484,2105440),(488,38387896309796549945917471),(491,1837526928123854914),(492,959366237305110552),(496,12214337590),(498,434221),(502,130306759114806),(503,108312969625746),(505,1824016129241743426),(506,1769972933713297474),(507,112710814679172),(512,120407396073604),(513,129203489095812),(514,140200551833744),(517,106115691372688),(518,8523726903),(521,69823350808617),(522,70125667436400930001584260),(524,1053962174069383372),(525,1153027619761332384),(526,1806001730732261442),(527,108314177724548),(528,9445881518899972260015),(529,55529699713069),(531,101553347939365898644881424),(532,7969952822024025161860),(533,1062975421309165769),(534,968378385771700377),(535,17114808429),(540,396363500479750149),(542,2097381),(543,118211795820740),(544,114912724066400),(545,1794241),(546,14027432032),(547,14027399264),(548,114912455172192),(551,140203101831270),(555,819752450236145829),(558,14942268070955837972498),(560,7933059333877948137574),(561,1876161),(565,77075773324007489383063655),(569,1031448573777617060),(572,7416419876731041906841),(574,38387490386848587113291808),(575,119311307055200),(578,2048229),(580,140202699612256),(582,119310501748832),(587,119311441764448),(589,1153040265822601312),(590,1153043564894748768),(592,1153043564894355552),(596,977398781111894113),(598,3800452665933491224649),(604,1751958535203815490),(606,1053962173263904895),(607,32040076413534074370097218),(608,262470491963644309505084358662),(610,14610393299268996825094),(611,16617135009828138798816199331970859012),(614,163424709428498568361369796612),(615,15053020599040051159106),(616,262473817026188621641226010630),(617,14811038588914364519153670),(625,235228555994759613458237407236),(626,499958389490360388),(627,122060489269402),(631,262470491963644302907209203716),(644,12913288357382577635358),(645,2089210),(650,98967589756989),(654,463926291520135173),(656,864790645130338368),(671,463895503181217827),(691,8560262138234951311496),(693,3911142141423361106002),(703,954868679756455989),(707,486445391383535689),(740,125909249663177),(741,1044961022799421613),(753,1648386740300103726),(766,584378428746742609997659922589),(773,69826371108926),(774,292768064666443817),(816,106115154485412),(836,3837319124235667931153),(841,255),(845,963856090687873089),(852,14351864145614343290884),(854,14499438098204019703812),(855,56629211357225),(856,12080873537),(857,14647012050793696116740),(860,15089733908562725355524),(865,3219725),(866,130307833151588),(869,15052948535398095282194),(872,3763523139640452431888),(877,486445941138989091),(886,3252519),(888,3350823),(890,436884902009765913),(893,140750373781548),(897,3252549),(899,3252551),(903,33551602663466231138893870),(911,3219805),(914,8523276326),(919,138002400968756),(922,900808995714924616),(932,1026909785281298532),(933,89070912028804),(954,810737003167514676),(955,864780198695960640),(965,125909249630372),(974,729666712316706840),(992,47152018080079915230937104),(993,128657491853468),(1033,1130473333378105406),(1041,549504032503906339),(1061,17181769957),(1067,572010483352567839),(1068,3726571092053426774024),(1072,15906078820),(1075,1067481769178464308),(1085,15053110669932885622814),(1089,2097407),(1091,3579064702802667421704),(1093,819750800968704165),(1109,923334692245373085),(1112,4685909892270431715390),(1113,3579064714899979952159),(1115,1053967671761666148),(1116,3726638666390681493540),(1120,4026982453),(1123,3984965149814423920681),(1124,486445391383207977),(1125,83017289097254),(1126,436884902144081945),(1127,8707917141872414662796),(1134,270245118056177705),(1138,2056318),(1143,17181958380),(1154,97318120980524),(1155,3320801259330159706135),(1160,101167217844387),(1170,531476438982516743),(1171,56631627382820),(1176,900805694293991495),(1181,101167217877155),(1190,572024229395619902),(1191,130305013612608),(1200,434212),(1204,8523276310),(1205,141301472034900),(1207,571991241563455530),(1211,35738289020969),(1213,59380540940324),(1215,120411020501188),(1220,74356833937021490886369432),(1225,3557138473),(1229,8560320698774203957381),(1234,1130521718265848009),(1240,55529028624425),(1241,9445795942808658911377),(1246,532533),(1248,99516272549972),(1253,3837377679278167588900),(1260,125357748199465),(1261,17047142519),(1266,2097357),(1269,1053962173935091798),(1270,396364599655604232),(1272,4353868500592994476102),(1274,414379549934452789),(1278,4353827965997123420182),(1280,1053962173263904832),(1296,30528623955072464741277704),(1304,486445941139071012),(1306,51682885672982),(1312,572010483352510489),(1315,3579064713801475137568),(1316,1053962173263806516),(1317,17181343796),(1322,2576128492272046993798200480104454),(1324,4353895527687310065702),(1326,3837125451857222836232),(1327,2576128492272047016320048250077190),(1328,2097252),(1332,69825498636350),(1333,12886179893),(1335,1053962173263822902),(1336,69825498636353),(1341,138002401067072),(1346,53332421574741),(1349,1053962173263708200),(1350,572024230804963393),(1353,35738154819625),(1354,69826908004383),(1357,292768063391211537),(1359,17181114392),(1363,5906276419),(1364,2097371),(1365,17181605972),(1375,572024226576678938),(1378,3837377679278167367685),(1386,549504032302604307),(1387,4501537032622733451283),(1388,481942341511651369),(1391,9224480046622621212819),(1392,69825498636343),(1396,32644834507276465109377092),(1398,572024230268117079),(1399,42540468498610612043376402009982492742),(1400,572024229194113079),(1401,14499438109751106387972),(1410,436884902009823263),(1414,436884902143983641),(1420,118761685950660),(1433,436884902009708561),(1437,436900846807162889),(1446,2097261),(1451,436889300391763993),(1454,9445881521099733713071),(1457,125356473598052),(1459,4686022498754864070703),(1464,31435650374687562141933576),(1466,3579082729848782200849),(1479,3579064689608527888401),(1480,572024230804963375),(1481,2097387),(1487,1026937274548166740),(1491,486445391383273517),(1497,100617462030500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2448026 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x27e126824912f5 0x178c278847d1161 0xf5c39f872904ee 0xe9a0bfc3f5083a) (w 0xd445982db077a 0x12b424184590d5a 0xd61dd84b10c76 0x1c9c16c824b0d65)) (q (w 0x2dd40aa84f106d2 0x12c437583a703d6 0xadc038422f84d6 0x13c422c8b7501ba) (w 0x13f4117871f0d5a 0xe64044809f006a 0x5fc2dc897b033a 0x15bc4f8831f04d6))) (q (q (w 0xe041ca83930776 0x12c429b803702d2 0x5fc56c863b0b22 0xe4c1ca8381006e) (w 0x15bc13589f102d2 0x12c418f85370776 0x130201ac63b0b22 0xa342f184f1076a)) (q (w 0x10740f8873f0e52 0x4cc1b2407187ea 0x8fc1e685290113 0x18ec258814d160a) (w 0x10ec59d809682ff 0x21c146815503e3 0x1cb40bf8509074e 0x18ec25880370dd6)))) (q (q (q (w 0x9fc05380dc810f 0x5fe1e6823f15e6 0x1424293852506ba 0xecc1af87330dda) (w 0xdc1c086ad0bb6 0x224293422f96ea 0x2dd400f822f029a 0x21c361871f09e2)) (q (w 0xd41cc897b033a 0xe4c03885b30bb6 0xdc0b48381072a 0x12c431d85910a6e) (w 0x14dc01b80710b72 0x5a41c08393072a 0x7e31d85910962 0xda409983b310f5))) (q (q (w 0x5fc29240718a4e 0xd7c39986ed0a12 0x1c41ad814d04ee 0x1c7c35684f116ea) (w 0x1c62ed8381006e 0x21e0a68155074d 0xcb429483cd047d 0x14240f840898266)) (q (w 0x21c1b48089074e 0x93c03886eb0e5a 0x16e42ed897b033a 0x27c1cc8537006e) (w 0x16442588393003e 0x5a41ca80350c76 0xda4278818c80e3 0x1cfc04387290bc6))))) (q (q (q (q (w 0x27c03883f5083a 0xe5429b8037003e 0x12c40b483810726 0x14a200fc63b0b22) (w 0x2dd421d807189b2 0x1d0426285e282ff 0x187c0c28a58831b 0x14a426e84db079a)) (q (w 0x14dc27c80890a4e 0x7c631d85910962 0x187c52c8185047d 0x149c29484db079a) (w 0x99433f867d065e 0xdc0c686ed03e2 0x16440bf83f10a6e 0xd920bfc4b10c76))) (q (q (w 0x5a40bf8369013e 0x13dc32e8a8c82ff 0x5340aa8265031b 0xdc00f83f102fe) (w 0x7e31d85910a6e 0x14a40a6841304c9 0x15b402483d302ca 0x2b64144821310b2)) (q (w 0x12c401b801f034a 0xe0429b85910c76 0x149200fc1690726 0x7aa024c4e109ba) (w 0x14920b2c18515e6 0x21ea0bfc4df09b6 0x14ac292814d04ee 0x1241fa865b09e2)))) (q (q (q (w 0x1bd40dc40498e3e 0x2444bd8247048a 0x5fc1fa85b90b6a 0x15c41cc81650c3e) (w 0xf3402483cf0236 0xe4c01a801f0ade 0xdc0b48381072a 0x12c431d85910a6e)) (q (w 0x91444381b88123 0x108c0b2c97b048e 0xfd405385b90b6a 0x29e29b817f08ba) (w 0x14dc2dc81650b69 0x1c6038852a82cb 0x1c40a6815506bd 0xac4052816507ae))) (q (q (w 0x29c30f81850d5a 0x24437786ed0de2 0xe541c080370092 0x15c401a83990726) (w 0x15bc1e7811b079a 0x12c40b48537003e 0xe9a024c63b0b22 0x21c1b58b05051a)) (q (w 0x25c04483a68123 0x24404f824f06d2 0x16e44bd819d03d6 0x1c42788729083a) (w 0x12437580870a56 0x15c41e683cf0236 0x12c401b801f0ade 0xe0429b85910c76)))))) (q (q (q (q (q (w 0x7e0b48393072a 0x1e5c0218303100d 0x294579837a8087 0x10c0f482dd05be) (w 0xd8c18e81cb0162 0xe641c08037041e 0x6d41b4815300da 0xd400f82850a6e)) (q (w 0x18ec2c88169072a 0x6940f18212806b 0x164400f8285006a 0x15c42ed8508803f) (w 0x25ec0ce81eb063e 0xecc39984c10b72 0x18ec01b835f0dda 0xfd201ac5370b22))) (q (q (w 0x220a021c5b90b76 0xf24555404986da 0xe1405c80ea80db 0x15441ea810f0b76) (w 0x18ec2c880370ade 0x7c1dd84a30a6e 0x14dc2b7826b033a 0xc7c1dd85910c76)) (q (w 0xeec25185910d12 0x2982038c51d124e 0x1f3a044c8450d46 0x2444153409184aa) (w 0x5d41868376812f 0x2b8442440a58602 0x219a053c8211082 0x2bbc09140b98b82)))) (q (q (q (w 0xe9a075c6470776 0x25ba049cb910126 0x249a087c2b30672 0x1644407411b834a) (w 0xdb424e41239036 0x13f40974165888e 0x5a60c7838e825f 0x227445381fb10e9)) (q (w 0x6b401d807282ff 0x160c22788711132 0x541c5403b8b2e 0x61a0c2c017001a) (w 0x160c1d14187888e 0xec206817e836b 0x6b403985d90b2e 0x6d44ec85931132))) (q (q (w 0x6d60ed858303ca 0x164c4ec81ad1131 0x2e7c25d81028373 0x2764422889900de) (w 0x4042c982050506 0x40e0f282d7036a 0x3d402985670105 0x8440c781a10e92)) (q (w 0x5440d3807301e2 0x1eac44c81b90986 0x14e2c9858313b2 0x2c407828b038d) (w 0xb8c149802d087a 0x5440fd803f0026 0x25dc00340f18072 0x210440b832f0b96))))) (q (q (q (q (w 0x3c442586a30016 0x5fc08180530072 0x160c0f281db0076 0x24201dc5930b2e) (w 0xefc01d83c915c2 0x79401c81db0b06 0x18a42854053887a 0x160c0f281db077e)) (q (w 0x40e07d8b9e81eb 0x3d44538ae10229 0x97401d859300a6 0x2b844ec82050206) (w 0x164c02980f5114e 0x5245cf41038076 0x61c0f6801b0f56 0x64c570830d088e))) (q (q (w 0x2b842238103108a 0x14c4ec80f5114e 0x8142c185930076 0x24ec003403b83ca) (w 0x3d61a4800680a7 0x20604089bd0389 0x40e2e085cd0979 0x22e0e9808b1335)) (q (w 0x8b208ac07b0611 0x161400f81af063a 0x5fe1e486768293 0x2a7a088c5a70221) (w 0x1ec0c941878792 0x2d344bd4193888e 0x1a8c54f41b58d46 0x71604087988373)))) (q (q (q (w 0x1c9434181db00f1 0x76c2ec81d880f3 0x6b40a8803f0612 0x4c1298674807f) (w 0x20e44a7842a838f 0x3843e341cb8a9a 0x11c52e40e18f1e 0x7060e08006808f)) (q (w 0x1a0e9c29d000d 0x173c00341cd839a 0x78e12f800683b3 0x1a0f2c259000d) (w 0x19c00341eb8bae 0x7c612d800680cf 0x75a0fdc8cf000d 0x8ec00341d78486))) (q (q (w 0x8462fe8006841f 0x145208ec11d000d 0x56c00342138486 0x196032800682b7) (w 0xad2031c063000d 0x90c004422d8486 0x8be45580068013 0x1a07cc0f9000d)) (q (w 0x52c003423b85da 0x52e0e6874a800f 0x54006802f0f39 0x90e1cf89ca839b) (w 0x33a0e6c0170399 0x74430140098012 0x7460298520819f 0xc2de83f30e79))))))) (q (q (q (q (q (q (w 0x114c4e584110a7e 0x1b6c15c81df0336 0xe29b81ab1046 0x1a8c33081610011) (w 0x1ed411081348013 0x173410e419b83de 0x6ae35186730cee 0x3da0b2c48d02c9)) (q (w 0x3ac4fe81310a7a 0x1efc49880510666 0x1944013863b0f76 0x114424c87cf06da) (w 0x1bc3c787b70162 0x6407781ab0f72 0x1bc3c780b108ee 0x1ee423480e70f6e))) (q (q (w 0x194411b40198356 0x58c1a58b5c80a3 0x110424d40f78ca2 0x108434884890f86) (w 0x4c61b686510696 0x4c404184490935 0x1bc3c7848d01ee 0x39c3e7836d00a2)) (q (w 0x6ac3dc802708d2 0x3ac30d82cc80a3 0x4405a87c701ef 0x1ec42c680510f7e) (w 0x1bc3c7836d0032 0x1f3c3db8651004e 0x6ac3dc846901ce 0x194401380f68033)))) (q (q (q (w 0x11a407387cf0f6e 0x1efc2c581ab0f72 0x66415782ca81ef 0xb2c085810c8263) (w 0xa3c15687bb0ea6 0x1ec2086c1ab0f72 0x1e3c07b810d0162 0x1edc0d587b900de)) (q (w 0x6ea07bc00b0032 0x4cc213410d850e 0x43404383a706ca 0x1ab438e86bd009a) (w 0x2ccc09886b30d52 0x136253806f0b1a 0xd94131812f074d 0x27d2086c75306d6))) (q (q (w 0x5340748a350a3e 0x114431d86d3021a 0xf2c02687b10162 0x64253843901ee) (w 0x1edc3a987bb051e 0x6ac3dc806f0f1e 0x4be15782cc821b 0x21407484050301)) (q (w 0x1ab436b810d00d2 0x1ec4058812f000a 0x10e407b83cb009a 0x1d4c1478019094e) (w 0x9c037878f0f76 0x39c3e787b70ca2 0x160d587b908d2 0xcac0428325074d))))) (q (q (q (q (w 0xe9a00cc2bd02b6 0x643d88b331526 0x131a00cc10b0ea6 0x1f1c06a81db02e6) (w 0x65c21682eb05d2 0x3cc19081a50346 0xbdc15e875312ee 0x1ee4253806f0f1e)) (q (w 0x52a026c58d0356 0x2a4c02682d500a6 0x19443d8846b1666 0x1e3c17b810b057a) (w 0x1f3c00287b500de 0x1ee43db846901ce 0x2a14021404d8356 0x6540e487cb12f6))) (q (q (w 0x10e25387b50f76 0x10c059805501ad 0x6402680c302b6 0x1ed4037878f004e) (w 0x11a407387cf000a 0x663db81ab0f72 0x2cc06b81b700a9 0x1bc3c780270186)) (q (w 0x1363db81ab0f72 0xccc075853d0ad5 0x12ac05a87c708a2 0x163402887bf0022) (w 0x641b6804d0f62 0x1edc32880050f6a 0x1f3c013806f0f1e 0x6ac3dc846901ce)))) (q (q (q (w 0xdb40138670800b 0x1ee423480e70f9e 0x5943df40118356 0x21843e185870912) (w 0x1bc3c785c10b9a 0x1ee423480e70f9e 0x4600885b70356 0x169c3df82910f95)) (q (w 0x134c021822508f2 0x1d4c0ed81e9010e 0x5541028005160a 0x1ed418182810022) (w 0x6ac3dc806f0f1e 0xd941b188c10406 0x6ac3dc80050c76 0x1ee419180048023))) (q (q (w 0x1ec2008c0110356 0x1400880198d5e 0x1ee2002c1ab0f72 0x1d2a008c1ab0032) (w 0xbdc06180b300a6 0x1edc3dc831905c2 0x1ee4037878f0022 0xb82008c0050356)) (q (w 0x1e3c002801103fa 0x160d587b900de 0x11a407386930f9d 0x6605782a08023) (w 0xe400986610316 0x240558354804f 0x9c15e812d043e 0x1a8c0b0800508d2)))))) (q (q (q (q (q (w 0x1ed2004c0110f72 0x1ee409a800907ca 0x8340c140098022 0x2374018828f0462) (w 0xc6c392810f0366 0xce400287bb0ea6 0x5e40c940278566 0xdd404c805f0272)) (q (w 0xbfc012822b078e 0x1ec40cd81270546 0x9613d87cb0d46 0x3640238ac50999) (w 0x6942c984af066e 0xa54523870e8063 0x129c54a8207081a 0xce431c814702ea))) (q (q (w 0x130c45c87be8087 0x86402081170926 0xc04021837d0502 0x69456c80310f1e) (w 0x76c0128593066a 0x1d4c4b4872501aa 0x1f1c35186390f76 0x1ed413d87cb01ca)) (q (w 0x4d400487b7004e 0x443dc86930f9e 0x11940b84005800a 0x1f3c07287c68013) (w 0x1052008c15902a2 0x34c02d81d5027e 0x1404b87c4804b 0x33401783d8804f)))) (q (q (q (w 0x70c017c0c50176 0xba43dc80050f8a 0x1f3c3db8159057a 0x183419083290646) (w 0x9c3d887b90632 0x9e00287c50476 0x1f1c4a6825d04d1 0x13cc00287c5024a)) (q (w 0x1f12018c6390d0a 0x1f3a020c005005e 0x183419083290552 0x1043dc40438632) (w 0x1f3c008809a8083 0xbd409382390f6e 0x144e0404d831e 0xca401887be80a3))) (q (q (w 0xf243e7865916ae 0x76409686930cea 0x1343d880510f1e 0xc602080270f72) (w 0xc601880430f71 0x1f1c2ec88130089 0x4419780e506ae 0x8e43db89db0f9e)) (q (w 0xc43d882f5024e 0x9c020818f057e 0x1ac43dc80050f8a 0x11cc3df40118f72) (w 0xbc0df854716ae 0x1f14062878f0f72 0x1dc02b87b5000a 0x9c03f87b0804f))))) (q (q (q (q (w 0x1ed400287c5005e 0x1ed2013c7b900ae 0x269434d403194d6 0x1efc07a821d11ca) (w 0x1f14062878f16ae 0x82c3dc8031000a 0x2343e040418062 0x101c20682070bb6)) (q (w 0x87447283230662 0x9040ec86750cb2 0x54c08480410f6e 0x18ec062878f096a) (w 0xc400287c50022 0xc60ec817f0f72 0x1a5c47785c10411 0xba021c4d70083))) (q (q (w 0xbe32880c51312 0xe84381872709e1 0x15440d88045881e 0x1ee4002801f0aa6) (w 0x1f2c00885370b0a 0x2b5a026c031004e 0x1acc11f85b108b2 0x1c9c498823d0dda)) (q (w 0x12fc27683cb0f8e 0xe44207804504ce 0x154c2a88021033a 0x1f143dd87531192) (w 0x14dc2c2863b000a 0xc401387cb0022 0x10e02180d1009a 0x143e2897f0081)))) (q (q (q (w 0x14dc2c285510722 0x10601387cb0022 0x14ac204808f009d 0x1e3c0708153020e) (w 0x143e280410992 0x6c42a888c90086 0x1efc29b85850aa6 0x9c3e58011003e)) (q (w 0x1f1c24f87b90062 0xbc3db40418092 0x1ec400287c50082 0x445d387b51192) (w 0x1ee401880270f96 0xc400f87bf087e 0x15441c880050f8a 0x14dc2c287b90092))) (q (q (w 0x10bc01387cb0022 0x27043da402f8cc6 0xc43a980050292 0x9c3e580110f72) (w 0x7438184c48083 0x46c58680470b76 0x16140d288c70512 0x54c25a801f0a6e)) (q (w 0x1bfc0c684b88087 0xbc3e7863b0f76 0x16e42dd87b90022 0x11601387cb0062) (w 0x11400e816d124d 0x4400f80050b76 0x12d401880270f96 0x1ee4020878f02a6)))))))) (q (q (q (q (q (q (q (w 0xcbc04a8096803b 0x5243da87c506d2 0x1e3c02187b102a6 0xc401787cf0082) (w 0x1ee400880270f96 0x422022c753000a 0xa141468857068e 0x740108045013e)) (q (w 0x1e3c25a81530086 0x143a9801f0082 0x1f2c00885370b0a 0xbc3e78031004e) (w 0x27c0fa401d8f72 0xbc3e780310022 0x7e3dc80270f96 0xdac3dc83190061))) (q (q (w 0x1f3a00fc7b9003e 0x863dc802f0652 0x13cc3e384970941 0x14dc31d860b047a) (w 0x1f140f687bf0042 0x1f3c00883c9000a 0x51c01387cb005e 0xd2020c01d003e)) (q (w 0x14040a783930192 0x1e3c07280710776 0x125c23f84350f8e 0x13cc09484a10036) (w 0x1f140f687bf0f76 0x1f2c01883c9000a 0x7c0a387b9004e 0x1f3c02085df003a)))) (q (q (q (w 0x19ca002c011005e 0x18ec00286850cb2 0x7400883c90042 0x160d5802f0f9e) (w 0x54401240118196 0x304002401b8986 0x7e05f8004803b 0x1062010c3c91725)) (q (w 0x12341f1402588fe 0x25ec114844700f6 0x7642db81af076e 0x541c4838b0d8a) (w 0x940ae8017001a 0xd3c03940258b9a 0x9cc1518a8b03fe 0xdf41f685f30bf2))) (q (q (w 0x292405283010836 0x12404883c9004a 0x3400b80150716 0x9ba012c1750b9a) (w 0x292417f82d50c5a 0x23240ca81af1516 0x1b140ec85b712f6 0xb3c05c40278b9a)) (q (w 0x75c0d286611462 0x171c2db816f1516 0xe2c1c786c503b2 0x17340068017002a) (w 0x27ac02589ec805f 0x10a416484970452 0x5400b800d071a 0x8a40de89ea8063))))) (q (q (q (q (w 0xc40ae83b703c2 0x69451882cf1492 0x1b140ec85b70792 0xf0c013802f07da) (w 0x17340068017002a 0x24431c8025030e 0x17c0fb40318092 0x6440c9821b02ee)) (q (w 0xd609382a305fe 0x2a2c01a81050171 0x9c01783ed0062 0x764362800d004a) (w 0x154a012c17f0b9a 0x73a013c5390b72 0x1ec0cf40318546 0x15140884041888e))) (q (q (w 0x102021c5c107f6 0x8401240418792 0x11140218228804b 0x94c018860910e2) (w 0x160c1e4858b0b0a 0x8a2021c2a3004a 0x111445b80458b22 0xf24018860900ee)) (q (w 0x4dc15180250b06 0xd43ba404d8086 0x5bc07783ed020a 0xe2c0ec85910e6a) (w 0x5c006801502d2 0x4dc02685cd0d8a 0x1b1201ac0250086 0x38c33b85cd008a)))) (q (q (q (w 0xd40128583026e 0xc443840358792 0xd42c5858504a6 0xc601283c9087a) (w 0xd62c2858d0fd1 0x10454585cd0225 0x942c985910fba 0x94c33b40418062)) (q (w 0xd2020c3c90082 0xc4020822300d6 0x2242012c0250792 0x4b2018c84501f6) (w 0x279425e40358792 0x24401283c90042 0x861e48aa90092 0x96119823509dd))) (q (q (w 0xaec2a8823509a1 0x46418780bd0622 0x6cc34284f309ce 0x1e2020c65f09ae) (w 0x10e312862f0cbe 0x11616983f9038d 0x20944158327105d 0x164c2c68597040a)) (q (w 0x25fc01584008093 0x12ec113814104fa 0x24401888710042 0x107c004402b8152) (w 0xb8c0c4802d07de 0xac00980f10526 0x164c2cb83590b06 0x5c2004c58d0152)))))) (q (q (q (q (q (w 0x2c20f88170032 0x1e2c009884b075e 0x21b405485830526 0x2444c80390b2e) (w 0x2262004c58d0b26 0xfa00cc5930506 0x160c02280390c72 0xae2c6832f0b26)) (q (w 0x115c44581f3019d 0x171c17183b1067e 0x81401080f10526 0x85a016c03902a2) (w 0xac01681ad067e 0x5442cb8583040a 0xe400480490032 0x1182015c0910b1a))) (q (q (w 0xc4438845f1196 0xec19780190056 0x165c1ac80090092 0x2604885930b1a) (w 0x66417803b0e49 0x2440048a710041 0x244c982f08013 0x1a8c0b080188057)) (q (w 0x242c988450f56 0x3fc5b1402d8122 0xc6179810108ee 0xc444c822716c5) (w 0x164c2cb88710b1a 0xb400c820505ca 0x164c00488450056 0xae23180198122)))) (q (q (q (w 0x29a016c3b90679 0x119c56f818b02a2 0x171c00980a30eee 0x17240458a010042) (w 0xee403040318072 0x29c27d80a906fe 0xc1442084990122 0xc641f80310042)) (q (w 0x20e401882c11011 0x165c00485830056 0x72a015c0190b1a 0x6401584630072) (w 0x2600485970b1a 0x25aa00cc44b1365 0x199c25e402b919a 0x13c433a84070cca))) (q (q (w 0x16b451880dc8063 0x28452a81950d96 0x7340008407045e 0x199433380c70422) (w 0x224433a81010c72 0xe60ec88530ef2 0x16942ed8a5f10d5 0x10d43018039001e)) (q (w 0xecc39180310a56 0x17641408287072e 0x2a541038a9b161a 0x12d4546868314d2) (w 0x1de44b581d902a6 0x197c31c8aab10a6 0xc6433c80090652 0xd642bf8815000a))))) (q (q (q (q (w 0x261948aab0056 0x2aac005801f1029 0xca403688cd0102 0x47c0a28062801f) (w 0x3e41078969023a 0x194578800109e6 0x74c0ec81e503c6 0x56c1a881c10cbe)) (q (w 0x20a405b867906b2 0x243f1815b0402 0x141ac857f102a 0x8a000c00f0632) (w 0x3c18c8001000e 0x1e09589068003 0x242004c0c70009 0x2aac000800f8d2e))) (q (q (w 0xd452080908003 0x20fa011c3e50d26 0x3ec000402b8002 0xc622981f88003) (w 0x36a01ac6390d01 0xf440494039924a 0xfe03380048077 0x12022c0b70009)) (q (w 0x484002404982be 0x240228776800b 0x11601f81e28013 0x13627980d50615) (w 0x197c18a84e30d09 0x19dc2db82ee809f 0x8a41ca85910962 0x84555813d116e)))) (q (q (q (w 0x1a8c5c986a3087a 0x88404440518886 0x4d43518359087a 0x1540088a4a80ab) (w 0xd2028c6a300a2 0x12ec2ec89eb042a 0x196423a8185007a 0x1734314862b0c42)) (q (w 0x2e4c33b8673075a 0x1443518aa900f6 0xfa4225805c806b 0x5840b784a907c6) (w 0x1a8c4f58ae114de 0xd4028807b0042 0x1242fa8378806b 0x102c02e808307ce))) (q (q (w 0x2a2c2c9802f0032 0x1ec351816102de 0x4ec1bc40198342 0x20c07e84910286) (w 0x7fc02c82a30036 0x4540d381a10032 0xfdc3a4803502a2 0x100c0b4838b0712)) (q (w 0x1a8c035807b071a 0x2794006401980a2 0x3635180191726 0x1a8c5c989e5002d) (w 0x2e4c4f28014802f 0x110c00b800d0d46 0xe540d289ca801b 0x5e0088000802b))))))) (q (q (q (q (q (q (w 0x6633a866503f5 0x19d200dc01d0001 0x2c641d281d90e5e 0xd9440b82130976) (w 0x8c0a9832914d2 0x400b801b0102 0x2c096401b8042 0xfdc05680048047)) (q (w 0x1f4107802902f6 0x640f881e300ea 0x2040a983690502 0x1cbc194803f06b2) (w 0xca446640058cea 0x7404080050426 0xca402040058042 0x16dc0ec81030426))) (q (q (w 0x206c3af880f000a 0xd6400d89bd0246 0x1600b86390002 0x52007c00f0ce5) (w 0x239400740158b2e 0x5e0448005001f 0x13ba00cc1eb0089 0xbdc0e8401b83ce)) (q (w 0x20240298008803b 0x40441083071362 0xbe1cd8ae88053 0x5a01ac1a912c1) (w 0x1a8c525403d8442 0xfe00780051012 0xbe27585bb005d 0x71201ec03d007d)))) (q (q (q (w 0xfe007803d003e 0xfc0dc801f0079 0x25a4012804e803f 0x197c159833915aa) (w 0x1c94103801a804b 0x90c32f833915aa 0x1d9c41a8639004e 0x12d42c2802f0a6e)) (q (w 0x9200dc017001e 0x6740d88339040e 0x14dc2c2802f0036 0x1d9c41a84b50c72) (w 0x6e0078017013a 0xeac4b480430099 0x63c04d403f8672 0x2b8442081510012))) (q (q (w 0x6e00d8127001e 0x6c020c0110055 0x12d456283528037 0x3c1168047106a) (w 0x6c3eb80170b26 0x196456a401b8082 0x25ec27785b70cea 0x1d9c41a80270486)) (q (w 0x8b2013c5850a6e 0x9a021c1951766 0x16ec0048a8502fa 0x18e400b84b512f6) (w 0x9e01e8043001e 0x89c0b5802d1081 0x1f5c00a883900f6 0x3c00b800902ce))))) (q (q (q (q (w 0x6c1f084b5004e 0xf40078005003e 0x9200ac03d0082 0x6c433083e1013a) (w 0x2a140da8195033a 0xbc00a8005154e 0x14dc00f84b5006e 0x5c2c2800f0c72)) (q (w 0x54007800d007a 0x1a8c0088aaa801b 0x3601e8015001a 0x8200ac1ad007d) (w 0x6e011800d801a 0x70400c8a7b0ce9 0x34482880903b2 0x7e00681348033))) (q (q (w 0x4d43eb40198032 0x4006801b0032 0xd400b4019801e 0x10340ee8abe8037) (w 0x8e006800f0e4a 0x1392012c5db099d 0x1c41c8023072a 0xd3c19a8015040e)) (q (w 0x197c206833912d2 0x20840148ae11082 0x8400c8593040a 0x400f8639002e) (w 0x1e006800f08d2 0x7640e2801d01d9 0x3c2348001003e 0x2dc200ac007001a)))) (q (q (q (w 0xe406f83950096 0x13ec0ab88231722 0x197c2c98ac508a2 0x5431c8017094e) (w 0x441a80210032 0x76007801f08d2 0x202400382270011 0x7442080190036)) (q (w 0x3c2348001003e 0xdc427286828013 0x1b4421b87070676 0x28845b883db0782) (w 0x20e41ca804b0062 0x197c2c9801d0012 0x441a8015152a 0x129c2348019003e))) (q (q (w 0x3c31c80170042 0x2bb4012803a8013 0x2b5435686b909f6 0x240018ac50a6e) (w 0x6432f85930ece 0x18e400b8021094e 0x11a4000801f106a 0xcec5b3401b801e)) (q (w 0x6c0198b8f074e 0x14dc0018ad50d5a 0x2b1432f8a950012 0x164c00382d7002a) (w 0x5c01084a70032 0x43b388350c72 0x6234801f001e 0x1bec00580111011)))))) (q (w 0xac006800f000a 0x1214000c001003e 0xc00980008007 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h14 h28 h29 h56 h58 h60 h62 h64 h74 h93 h94 h110 h120 h122 h126 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u37 := Z1871
  have u101 := Z1872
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2448026 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4010,(R u1 Z5 1),(R u1 Z5 1)⟩,Z966,(R u101 Z1898 101),(R u120 Z2907 120)⟩,⟨⟨(R u71 Z332 71),Z4120,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1182,(R Z2194 u171 171),(R (R Z3232 u64 64) u191 191)⟩,⟨Z546,Z1432,Z2394,Z3633⟩,⟨(R u1 Z817 1),(R u37 (R u1 Z1666 1) 37),Z2646,Z3925⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4035,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1005,(R Z1957 u110 110),(R u121 Z2935 121)⟩,⟨⟨Z387,Z4148,Z387,Z387⟩,Z1225,Z2230,(R u126 (R u120 Z3304 120) 126)⟩,⟨(R (R Z702 u94 94) u110 110),Z1553,Z2444,Z3706⟩,⟨Z875,Z1734,(R u120 Z2680 120),Z3949⟩⟩,⟨⟨⟨Z141,Z4071,Z141,Z141⟩,(R (R Z1075 u69 69) u93 93),Z2048,(R u57 Z3010 57)⟩,⟨(R u74 Z479 74),(R u121 Z1271 121),Z2256,Z3372⟩,⟨(R u71 Z749 71),Z1572,Z2511,Z3821⟩,⟨Z901,Z1791,(R u126 (R u120 Z2781 120) 126),(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4092,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u7 Z1135 7),(R u121 Z2096 121),(R u57 (R u29 Z3123 29) 57)⟩,⟨Z503,(R (R Z1364 u28 28) u155 155),(R u37 Z2290 37),Z3446⟩,⟨Z790,(R (R Z1627 u28 28) u160 160),(R Z2591 u122 122),Z3904⟩,⟨Z922,Z1852,(R Z2829 u56 56),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4019,(R u65 Z21 65),(R u65 Z21 65)⟩,Z973,(R u37 Z1906 37),(R u120 Z2911 120)⟩,⟨⟨(R u7 Z338 7),Z4130,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1193,Z2218,(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R Z1446 u124 124),Z2408,Z3649⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1692 65) 101),Z2651,Z3930⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4041,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1020,(R u37 (R u7 Z1973 7) 37),(R u121 Z2939 121)⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4161,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,Z1235,Z2236,Z3317⟩,⟨(R u7 Z714 7),(R u29 Z1557 29),(R (R Z2460 u64 64) u176 176),Z3746⟩,⟨Z879,Z1751,Z2689,Z3953⟩⟩,⟨⟨⟨Z160,Z4078,Z160,Z160⟩,Z1087,Z2055,(R u57 Z3014 57)⟩,⟨(R u74 Z484 74),Z1293,Z2264,Z3384⟩,⟨Z764,Z1588,(R u121 Z2525 121),Z3854⟩,⟨Z905,Z1817,(R u120 Z2791 120),(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4104,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1146 7),Z2117,(R u121 Z3142 121)⟩,⟨Z514,Z1389,Z2330,Z3496⟩,⟨Z796,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2607,Z3910⟩,⟨Z935,Z1868,(R u120 Z2837 120),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4023,(R u65 Z26 65),(R u65 Z26 65)⟩,Z989,(R u37 Z1911 37),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z342 7),Z4134,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1205 u56 56),Z2222,Z3260⟩,⟨Z581,(R (R u29 Z1471 29) u157 157),Z2415,Z3665⟩,⟨(R u65 Z853 65),Z1712,(R u60 Z2661 60),Z3940⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4045,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u29 Z1025 29),(R u101 (R u71 Z1999 71) 101),(R u121 Z2943 121)⟩,⟨(R u74 Z467 74),(R u57 Z1245 57),(R u60 Z2240 60),Z3321⟩,⟨(R u7 Z723 7),Z1562,(R Z2485 u110 110),Z3756⟩,⟨Z883,Z1755,(R u37 Z2714 37),(R Z3960 u14 14)⟩⟩,⟨⟨⟨Z181,Z4084,Z181,Z181⟩,Z1094,(R u57 Z2067 57),(R u121 Z3038 121)⟩,⟨(R u74 Z490 74),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R Z2273 u124 124),Z3390⟩,⟨Z776,(R Z1601 u93 93),(R (R Z2562 u58 58) u178 178),Z3896⟩,⟨Z909,Z1825,(R u120 Z2795 120),Z3980⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4108,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1161 71),(R (R (R Z2141 u10 10) u58 58) u170 170),(R u126 (R (R Z3206 u94 94) u122 122) 126)⟩,⟨Z523,Z1393,(R (R Z2354 u14 14) u62 62),Z3506⟩,⟨Z801,Z1651,(R Z2616 u179 179),Z3916⟩,⟨Z945,(R u37 Z1885 37),(R u120 Z2887 120),Z4000⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4027,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z996 u28 28) u148 148),(R u101 Z1934 101),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z365 71),Z4141,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u120 Z1215 120),(R u60 Z2226 60),(R u126 Z3293 126)⟩,⟨Z599,(R u29 Z1502 29),Z2432,Z3689⟩,⟨Z866,Z1728,(R u120 Z2674 120),Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4067,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1046 u5 5),Z2026,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u74 Z473 74),(R u57 (R u29 Z1253 29) 57),Z2250,Z3327⟩,⟨(R u71 Z739 71),(R u29 Z1566 29),(R u57 Z2493 57),Z3771⟩,⟨Z894,Z1765,Z2760,(R Z3965 u14 14)⟩⟩,⟨⟨⟨Z186,Z4088,Z186,Z186⟩,(R Z1124 u94 94),(R u57 Z2080 57),Z3105⟩,⟨Z496,Z1352,(R u37 Z2278 37),Z3430⟩,⟨(R Z780 u14 14),Z1606,(R (R Z2567 u58 58) u178 178),Z3900⟩,⟨Z915,(R Z1843 u164 164),Z2806,Z3985⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4115,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1171 71),Z2177,Z3211⟩,⟨Z535,Z1425,Z2386,Z3551⟩,⟨Z806,(R Z1656 u94 94),Z2642,Z3921⟩,⟨Z952,(R u101 Z1891 101),(R u120 Z2898 120),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4011,(R u1 Z15 1),(R u1 Z15 1)⟩,Z969,(R u101 Z1899 101),(R u120 Z2908 120)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4121,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1183,(R Z2195 u171 171),(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1434,Z2401,Z3635⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1672 1) 37),Z2647,Z3926⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4037,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1017,Z1958,(R u121 Z2936 121)⟩,⟨⟨(R u1 Z398 1),Z4152,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u120 Z1226 120),(R u60 Z2231 60),(R u126 (R u120 Z3305 120) 126)⟩,⟨(R u7 Z707 7),(R u29 Z1554 29),Z2450,Z3742⟩,⟨Z876,Z1735,Z2683,Z3950⟩⟩,⟨⟨⟨Z155,Z4072,Z155,Z155⟩,Z1076,(R u120 Z2049 120),(R u57 Z3011 57)⟩,⟨(R u74 Z480 74),(R u121 Z1276 121),Z2258,Z3373⟩,⟨(R u71 Z751 71),Z1584,(R u121 Z2516 121),Z3823⟩,⟨Z902,Z1799,(R u126 Z2784 126),(R Z3970 u14 14)⟩⟩,⟨⟨⟨Z287,Z4094,Z287,Z287⟩,(R u7 Z1137 7),(R u121 Z2102 121),(R u126 (R u121 Z3132 121) 126)⟩,⟨Z505,(R (R Z1365 u28 28) u155 155),(R u37 Z2291 37),Z3469⟩,⟨Z791,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2592 u122 122),Z3905⟩,⟨Z924,Z1865,(R Z2830 u56 56),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4020,(R u65 Z22 65),(R u65 Z22 65)⟩,Z976,(R u37 Z1907 37),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z339 7),Z4131,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1194,Z2219,(R Z3237 u191 191)⟩,⟨(R u74 Z574 74),(R u29 Z1450 29),Z2409,Z3651⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1698 65) 101),(R u60 Z2655 60),Z3937⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4042,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1021,(R u37 (R u7 Z1974 7) 37),(R u121 Z2940 121)⟩,⟨(R u74 (R u65 Z415 65) 74),(R u57 Z1239 57),(R u60 Z2237 60),Z3318⟩,⟨(R u7 Z716 7),Z1558,(R (R Z2461 u64 64) u176 176),Z3749⟩,⟨Z880,Z1752,(R u120 Z2692 120),Z3954⟩⟩,⟨⟨⟨Z161,Z4080,Z161,Z161⟩,Z1089,(R u120 Z2056 120),(R u57 Z3015 57)⟩,⟨(R u74 Z485 74),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2267,Z3385⟩,⟨Z765,Z1597,(R u121 Z2529 121),Z3866⟩,⟨Z906,Z1818,(R u120 Z2792 120),(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4105,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1148 7),Z2122,(R u121 Z3143 121)⟩,⟨Z515,Z1390,Z2340,Z3500⟩,⟨Z797,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2610,Z3912⟩,⟨Z938,Z1869,(R u120 Z2839 120),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4024,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1912 37),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z343 7),Z4135,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1206 u56 56),Z2223,Z3261⟩,⟨(R u74 Z588 74),(R (R u29 Z1472 29) u157 157),Z2418,Z3666⟩,⟨Z859,Z1724,(R u60 Z2662 60),Z3941⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4049,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u29 Z1028 29),(R u101 (R u71 Z2000 71) 101),(R u121 Z2944 121)⟩,⟨(R u74 Z469 74),(R u57 (R u29 Z1248 29) 57),Z2241,Z3322⟩,⟨(R u7 Z725 7),Z1563,(R Z2487 u110 110),Z3757⟩,⟨Z884,Z1758,(R u37 Z2716 37),(R Z3961 u14 14)⟩⟩,⟨⟨⟨Z182,Z4085,Z182,Z182⟩,(R Z1098 u150 150),(R u57 Z2070 57),(R u121 Z3039 121)⟩,⟨(R u74 Z491 74),(R u74 Z1328 74),(R Z2274 u124 124),Z3424⟩,⟨Z777,(R Z1602 u93 93),(R (R Z2563 u58 58) u178 178),(R Z3897 u14 14)⟩,⟨Z910,Z1831,(R u126 Z2796 126),Z3981⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4109,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1163 71),(R (R (R Z2143 u10 10) u58 58) u170 170),(R u126 (R (R (R Z3207 u94 94) u110 110) u122 122) 126)⟩,⟨Z525,Z1421,Z2382,Z3519⟩,⟨Z802,(R Z1653 u94 94),(R Z2618 u179 179),Z3918⟩,⟨Z947,(R u37 (R Z1888 u5 5) 37),(R u120 Z2889 120),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4028,(R u1 Z38 1),(R u1 Z38 1)⟩,Z997,(R u101 Z1937 101),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z367 71),Z4142,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u120 Z1217 120),Z2227,(R u126 Z3294 126)⟩,⟨(R (R Z621 u5 5) u14 14),(R u29 Z1505 29),Z2435,Z3690⟩,⟨Z868,Z1729,Z2676,Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4068,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1050,Z2029,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u74 Z476 74),(R u57 (R u29 Z1254 29) 57),Z2251,Z3328⟩,⟨(R u71 Z740 71),(R u29 Z1568 29),(R u57 Z2497 57),Z3810⟩,⟨Z895,Z1773,Z2772,(R Z3966 u14 14)⟩⟩,⟨⟨⟨Z187,Z4089,Z187,Z187⟩,(R Z1126 u94 94),(R u57 Z2083 57),(R u57 Z3116 57)⟩,⟨Z497,Z1358,(R u37 Z2281 37),Z3441⟩,⟨(R Z782 u14 14),Z1609,Z2580,Z3901⟩,⟨Z917,(R Z1844 u164 164),Z2817,Z3986⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4117,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1172 71),Z2188,Z3225⟩,⟨Z538,Z1426,Z2388,Z3598⟩,⟨Z809,Z1657,Z2643,Z3922⟩,⟨Z958,(R u101 Z1892 101),(R u120 Z2903 120),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4016,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z970,(R u101 (R Z1904 u69 69) 101),(R u120 Z2909 120)⟩,⟨⟨Z334,Z4122,Z334,Z334⟩,Z1184,Z2198,(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1437,Z2404,Z3644⟩,⟨(R u1 Z825 1),(R u37 (R u1 Z1677 1) 37),(R u60 Z2649 60),Z3927⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4038,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1018,(R u37 (R u7 Z1962 7) 37),(R u121 Z2937 121)⟩,⟨⟨(R u1 Z401 1),Z4153,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u120 Z1227 120),Z2234,(R u126 Z3306 126)⟩,⟨(R u7 Z710 7),(R u29 Z1555 29),(R (R Z2456 u64 64) u176 176),Z3743⟩,⟨Z877,Z1749,(R u120 Z2685 120),Z3951⟩⟩,⟨⟨⟨Z157,Z4073,Z157,Z157⟩,Z1077,(R u120 Z2051 120),(R u57 Z3012 57)⟩,⟨(R u74 Z482 74),(R u121 Z1277 121),Z2260,Z3380⟩,⟨Z754,Z1585,(R u121 Z2519 121),Z3824⟩,⟨Z903,Z1813,(R u126 Z2788 126),(R Z3971 u14 14)⟩⟩,⟨⟨⟨Z290,Z4101,Z290,Z290⟩,(R u7 Z1139 7),(R u121 Z2106 121),(R u126 (R u121 Z3136 121) 126)⟩,⟨Z509,(R (R Z1366 u28 28) u155 155),(R u101 Z2317 101),Z3471⟩,⟨Z794,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2594,Z3906⟩,⟨Z926,Z1866,(R u120 Z2833 120),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4021,(R u65 Z23 65),(R u65 Z23 65)⟩,Z980,(R u37 Z1908 37),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z340 7),Z4132,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1196,Z2220,Z3258⟩,⟨(R u74 Z575 74),(R (R u29 Z1469 29) u157 157),Z2411,Z3661⟩,⟨(R u65 Z845 65),(R u101 (R u65 Z1703 65) 101),(R u60 Z2656 60),Z3938⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4043,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1022,(R u101 (R u71 Z1988 71) 101),(R u121 Z2941 121)⟩,⟨(R u74 (R u65 Z418 65) 74),(R u57 (R u29 Z1242 29) 57),Z2238,Z3319⟩,⟨(R u7 Z720 7),Z1559,(R Z2482 u110 110),Z3752⟩,⟨Z881,Z1753,(R u37 Z2703 37),Z3955⟩⟩,⟨⟨⟨Z163,Z4082,Z163,Z163⟩,Z1091,Z2059,(R u121 Z3036 121)⟩,⟨(R u74 Z486 74),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R Z2270 u124 124),Z3386⟩,⟨Z768,Z1598,Z2541,Z3868⟩,⟨Z907,Z1819,(R u126 (R u120 Z2793 120) 126),(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4106,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1149 7),(R (R Z2138 u58 58) u170 170),(R u126 Z3186 126)⟩,⟨Z519,Z1391,(R Z2351 u14 14),Z3501⟩,⟨Z798,Z1641,Z2613,Z3913⟩,⟨Z940,Z1870,(R u120 Z2841 120),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4025,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1913 37),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z344 7),Z4139,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u120 Z1212 120),Z2224,Z3262⟩,⟨Z591,(R (R u29 Z1473 29) u157 157),Z2420,Z3668⟩,⟨Z864,Z1726,Z2663,Z3942⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4065,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u29 Z1032 29),Z2011,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u74 Z470 74),(R u57 Z1250 57),(R u60 Z2242 60),Z3323⟩,⟨(R Z728 u143 143),(R u29 Z1564 29),Z2488,Z3765⟩,⟨Z885,Z1760,(R Z2722 u181 181),(R Z3962 u14 14)⟩⟩,⟨⟨⟨Z184,Z4086,Z184,Z184⟩,(R Z1099 u150 150),(R u57 Z2074 57),(R u121 Z3040 121)⟩,⟨Z493,(R (R Z1336 u94 94) u122 122),(R Z2275 u124 124),Z3425⟩,⟨Z778,(R Z1603 u93 93),(R (R Z2565 u58 58) u178 178),(R Z3898 u14 14)⟩,⟨Z911,(R Z1839 u164 164),(R u126 Z2797 126),Z3982⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4113,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1165 71),(R (R Z2164 u110 110) u122 122),(R u126 (R (R (R Z3209 u94 94) u110 110) u122 122) 126)⟩,⟨Z526,Z1422,Z2383,Z3545⟩,⟨Z803,(R Z1654 u94 94),Z2639,Z3919⟩,⟨Z948,(R u101 Z1889 101),(R u120 Z2895 120),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4029,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1000,(R u101 Z1938 101),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z368 71),Z4146,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u120 Z1221 120),Z2228,(R u120 Z3299 120)⟩,⟨(R u74 Z683 74),Z1511,Z2437,Z3691⟩,⟨Z871,Z1730,Z2677,Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4069,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1056,(R Z2034 u56 56),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u74 Z477 74),(R u121 Z1265 121),Z2253,Z3351⟩,⟨(R u71 Z746 71),(R u29 Z1569 29),(R u57 Z2499 57),Z3816⟩,⟨Z897,Z1787,(R (R Z2777 u56 56) u62 62),(R Z3967 u14 14)⟩⟩,⟨⟨⟨Z188,Z4090,Z188,Z188⟩,(R Z1127 u94 94),Z2086,(R u57 Z3117 57)⟩,⟨Z499,(R (R Z1362 u28 28) u155 155),(R u37 Z2284 37),Z3443⟩,⟨Z785,Z1614,(R Z2588 u122 122),Z3902⟩,⟨Z919,Z1845,Z2821,Z3987⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4118,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1174 71),(R Z2191 u171 171),Z3226⟩,⟨Z540,Z1428,Z2389,Z3613⟩,⟨Z811,(R Z1658 u94 94),Z2644,Z3923⟩,⟨Z961,(R u101 Z1895 101),(R u120 Z2905 120),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4017,(R u65 Z19 65),(R u65 Z19 65)⟩,Z971,Z1905,(R u120 Z2910 120)⟩,⟨⟨(R u7 Z336 7),Z4123,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1187,Z2217,(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R Z571 u28 28) u140 140),(R Z1445 u124 124),Z2406,Z3645⟩,⟨(R Z833 u145 145),(R u37 (R u1 Z1678 1) 37),Z2650,Z3928⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4040,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1019,(R u37 (R u7 Z1971 7) 37),(R u121 Z2938 121)⟩,⟨⟨(R u1 Z402 1),Z4157,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u120 Z1228 120),(R u60 Z2235 60),(R u120 Z3310 120)⟩,⟨(R u7 Z713 7),(R u29 Z1556 29),(R (R Z2458 u64 64) u176 176),Z3745⟩,⟨Z878,Z1750,(R u120 Z2686 120),Z3952⟩⟩,⟨⟨⟨Z158,Z4074,Z158,Z158⟩,Z1081,(R u120 Z2054 120),(R u57 Z3013 57)⟩,⟨(R u74 Z483 74),Z1288,Z2262,Z3382⟩,⟨Z758,Z1586,(R u121 Z2523 121),Z3825⟩,⟨Z904,Z1814,(R u126 (R u120 Z2790 120) 126),(R Z3972 u14 14)⟩⟩,⟨⟨⟨Z293,Z4102,Z293,Z293⟩,(R u7 Z1145 7),(R u121 Z2109 121),(R u126 (R u121 Z3137 121) 126)⟩,⟨Z512,Z1388,(R Z2325 u110 110),Z3472⟩,⟨Z795,(R (R Z1630 u64 64) u160 160),Z2606,Z3909⟩,⟨Z932,Z1867,(R u120 Z2834 120),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4022,(R u65 Z25 65),(R u65 Z25 65)⟩,Z982,(R u37 Z1910 37),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z341 7),Z4133,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1199,Z2221,Z3259⟩,⟨(R u74 Z576 74),(R (R u29 Z1470 29) u157 157),Z2414,Z3663⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1704 65) 101),Z2657,(R Z3939 u14 14)⟩⟩,⟨⟨⟨Z88,Z4044,Z88,Z88⟩,Z1023,(R u101 (R u71 Z1997 71) 101),(R u121 Z2942 121)⟩,⟨(R u74 (R u65 Z422 65) 74),(R u57 Z1244 57),(R u60 Z2239 60),Z3320⟩,⟨(R u7 Z722 7),Z1560,(R Z2484 u110 110),Z3754⟩,⟨Z882,Z1754,(R u37 Z2712 37),Z3959⟩⟩,⟨⟨⟨Z164,Z4083,Z164,Z164⟩,Z1093,Z2064,(R u121 Z3037 121)⟩,⟨(R u74 Z488 74),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R Z2272 u124 124),Z3388⟩,⟨Z775,(R Z1600 u93 93),Z2551,Z3895⟩,⟨Z908,Z1822,(R u126 (R u120 Z2794 120) 126),(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4107,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1158 71),(R (R (R Z2140 u10 10) u58 58) u170 170),(R u126 (R (R Z3205 u110 110) u122 122) 126)⟩,⟨Z522,Z1392,(R (R Z2353 u14 14) u62 62),Z3505⟩,⟨Z800,Z1650,(R Z2615 u179 179),Z3914⟩,⟨Z943,(R u37 Z1883 37),Z2847,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4026,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1932 101),(R u57 Z2925 57)⟩,⟨⟨(R Z360 u136 136),Z4140,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1213,Z2225,(R u126 (R u120 Z3292 120) 126)⟩,⟨Z597,(R u29 Z1501 29),Z2427,Z3670⟩,⟨Z865,Z1727,(R u60 Z2667 60),Z3943⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4066,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u29 Z1041 29),Z2022,Z2999⟩,⟨(R u74 Z472 74),(R u57 Z1251 57),(R u60 Z2243 60),Z3324⟩,⟨(R u71 Z736 71),(R u29 Z1565 29),(R u57 Z2490 57),Z3767⟩,⟨Z892,Z1763,Z2753,(R Z3963 u14 14)⟩⟩,⟨⟨⟨Z185,Z4087,Z185,Z185⟩,(R Z1100 u150 150),(R u57 Z2076 57),(R u121 Z3041 121)⟩,⟨Z494,Z1341,Z2276,Z3427⟩,⟨(R Z779 u14 14),(R Z1605 u93 93),(R (R Z2566 u58 58) u178 178),Z3899⟩,⟨Z913,(R Z1842 u164 164),(R u126 Z2799 126),Z3984⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4114,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1169 71),Z2170,(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126)⟩,⟨Z529,Z1423,Z2385,Z3548⟩,⟨Z804,(R Z1655 u94 94),Z2641,Z3920⟩,⟨Z950,(R u101 Z1890 101),(R u120 Z2896 120),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4033,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1001,(R u101 Z1941 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u71 Z369 71),Z4147,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u120 Z1223 120),(R u60 Z2229 60),Z3300⟩,⟨(R u74 Z689 74),(R (R Z1526 u14 14) u62 62),Z2439,Z3704⟩,⟨Z873,Z1732,(R u120 Z2679 120),Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4070,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1073 u69 69) u93 93),(R Z2035 u56 56),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u74 Z478 74),(R u121 Z1270 121),Z2254,Z3352⟩,⟨(R u71 Z748 71),Z1571,(R u57 Z2503 57),Z3820⟩,⟨Z899,Z1788,(R u120 Z2780 120),(R Z3968 u14 14)⟩⟩,⟨⟨⟨Z189,Z4091,Z189,Z189⟩,(R Z1128 u94 94),(R u121 Z2093 121),(R u57 (R u29 Z3118 29) 57)⟩,⟨Z500,(R (R Z1363 u28 28) u155 155),(R u37 Z2287 37),Z3445⟩,⟨Z787,Z1620,(R Z2589 u122 122),Z3903⟩,⟨Z921,Z1848,Z2824,Z3988⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4119,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1175 71),(R Z2193 u171 171),Z3231⟩,⟨Z541,Z1431,Z2392,Z3632⟩,⟨(R u1 Z814 1),Z1659,Z2645,Z3924⟩,⟨Z964,(R u101 Z1896 101),(R u120 Z2906 120),Z4009⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
