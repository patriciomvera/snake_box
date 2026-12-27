import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2331633 : Store4 := (node (node (node (node (node (lf 155653) (lf 12416524441) (lf 7449976939) (lf 94569274638376)) (node (lf 1253401) (lf 6778691653) (lf 1144046262788374702) (lf 1253401)) (node (lf 1335331) (lf 51132995625029) (lf 140754468946140) (lf 1335331)) (node (lf 1062946280693907596) (lf 140202833862871) (lf 3244315) (lf 1062946280693907596))) (node (node (lf 1155085) (lf 1126004372998078618) (lf 68726792478765) (lf 131952938975276)) (node (lf 120409073868947) (lf 5436383241) (lf 811091) (lf 120409073868947)) (node (lf 10773096719422698307588) (lf 9076798002144061571222) (lf 9445881521099733975230) (lf 10773096719422698307588)) (node (lf 12819226791) (lf 123710025113761) (lf 3260715) (lf 12819226791))) (node (node (lf 5435957257) (lf 69823216705583) (lf 132507057873069) (lf 117660227125306)) (node (lf 6375612447) (lf 7315529805) (lf 141303956299961) (lf 6375612447)) (node (lf 1400875) (lf 9224371956933029675162) (lf 141304224686273) (lf 1400875)) (node (lf 62126769446929) (lf 468429893160960036) (lf 3195211) (lf 62126769446929))) (node (node (lf 46730922074117) (lf 35738356260897) (lf 62129856929895) (lf 136354475212896)) (node (lf 53330676293663) (lf 6510223377) (lf 16980599019) (lf 53330676293663)) (node (lf 1053937981860438178) (lf 16980386013) (lf 3178765) (lf 1053937981860438178)) (node (lf 1466419) (lf 7047274597) (lf 3244399) (lf 1466419)))) (node (node (node (lf 872488965) (lf 1531963) (lf 7449960491) (lf 117659019165736)) (node (lf 13745371906056) (lf 55531042021381) (lf 508967238281003088) (lf 13745371906056)) (node (lf 2886000675) (lf 50583239802948) (lf 69826438225983) (lf 2886000675)) (node (lf 4228259887) (lf 1144037465621479582) (lf 3211553) (lf 4228259887))) (node (node (lf 13758734477) (lf 68723839311931) (lf 68727060930637) (lf 1523770)) (node (lf 10403094669) (lf 43985163288584) (lf 2023635) (lf 10403094669)) (node (lf 56628003282983) (lf 136904298930391) (lf 141304359002361) (lf 56628003282983)) (node (lf 35737416622125) (lf 9445746397716005126304) (lf 3195187) (lf 35737416622125))) (node (node (lf 2951695242168969035784) (lf 106115691405487) (lf 139104396091621) (lf 138550948364346)) (node (lf 6375596055) (lf 7315628109) (lf 140754200232120) (lf 6375596055)) (node (lf 58827831861283) (lf 53332555767885) (lf 141303956119745) (lf 58827831861283)) (node (lf 132503030849709) (lf 1933541) (lf 3342667) (lf 132503030849709))) (node (node (lf 14295408787) (lf 35738289045536) (lf 69826572574767) (lf 139653278580836)) (node (lf 53330676293649) (lf 132506252353741) (lf 17114816731) (lf 53330676293649)) (node (lf 59926403964965) (lf 1826911) (lf 3162383) (lf 59926403964965)) (node (lf 1532083) (lf 7047274537) (lf 3252619) (lf 1532083)))) (node (node (node (lf 4630618117) (lf 4501284810151336230954) (lf 15906726059) (lf 131952670539816)) (node (lf 119309428072601) (lf 1630279) (lf 1153054011731837104) (lf 119309428072601)) (node (lf 11476983971) (lf 990910679573217428) (lf 69826371108926) (lf 11476983971)) (node (lf 4228243495) (lf 53332690051105) (lf 3326245) (lf 4228243495))) (node (node (lf 148437157003280) (lf 1423205656064114732) (lf 59930162339885) (lf 1835104)) (node (lf 14832279693) (lf 876635) (lf 1728691) (lf 14832279693)) (node (lf 126455515512999) (lf 1117012018962530456) (lf 141304358969569) (lf 126455515512999)) (node (lf 35737416605737) (lf 7181492323) (lf 3326269) (lf 35737416605737))) (node (node (lf 1543675923) (lf 140200686117023) (lf 139104396091565) (lf 136352327729216)) (node (lf 12819095707) (lf 15906480325) (lf 8389615707) (lf 12819095707)) (node (lf 96218878664867) (lf 139103322218715) (lf 3162371) (lf 96218878664867)) (node (lf 132503030833321) (lf 61029808365607) (lf 3211615) (lf 132503030833321))) (node (node (lf 1745045) (lf 141300197695649) (lf 13503521126143666995246) (lf 1745045)) (node (lf 15100813471) (lf 5839167571) (lf 2072701) (lf 15100813471)) (node (lf 2213825486369090469900) (lf 53332690001951) (lf 3293455) (lf 2213825486369090469900)) (node (lf 12550824083) (lf 8121032805) (lf 94568200896536) (lf 12550824083)))) (node (node (node (lf 2751537157) (lf 4501284809600976371738) (lf 62129722712165) (lf 102266124582956)) (node (lf 12550660251) (lf 1884359) (lf 1153054011597390000) (lf 12550660251)) (node (lf 24741763391493) (lf 51682885648454) (lf 140204310257855) (lf 24741763391493)) (node (lf 11879702695) (lf 53332622934048) (lf 3309863) (lf 11879702695))) (node (node (lf 1187857) (lf 35738356244511) (lf 110016824881924623630434348) (lf 2031736)) (node (lf 1302559) (lf 15705260236) (lf 16712130775) (lf 1302559)) (node (lf 468400752277372964) (lf 6376087579) (lf 141304224751857) (lf 468400752277372964)) (node (lf 62126769446957) (lf 55531981545509) (lf 3211591) (lf 62126769446957))) (node (node (lf 14161240211) (lf 1144019871287591070) (lf 130307497500845) (lf 131955757547606)) (node (lf 8191210140627843104918) (lf 1712209) (lf 8523833403) (lf 8191210140627843104918)) (node (lf 129205167038635) (lf 139103322218709) (lf 3252619) (lf 129205167038635)) (node (lf 106114751733905) (lf 135255904018598) (lf 3195235) (lf 106114751733905))) (node (node (lf 1252047977422446610) (lf 1153027620231053472) (lf 140203907735787) (lf 1252047977422446610)) (node (lf 12953329809) (lf 14698602707) (lf 68727664771132) (lf 12953329809)) (node (lf 3984766960640735870988) (lf 12913288357932669026334) (lf 3277079) (lf 3984766960640735870988)) (node (lf 1507476) (lf 66528037642281) (lf 125354526933016) (lf 1507476))))) (node (node (node (node (lf 286739) (lf 16711622825) (lf 7315742819) (lf 1376296)) (node (lf 18143619768341) (lf 5704818693) (lf 1974385) (lf 18143619768341)) (node (lf 2617548835) (lf 51132995624981) (lf 139105000063196) (lf 2617548835)) (node (lf 129753983303820) (lf 140202833862815) (lf 3277083) (lf 129753983303820))) (node (node (lf 1207006482650996740) (lf 1126004372998013082) (lf 68727060930661) (lf 136350985551916)) (node (lf 981886983952621714) (lf 7046995977) (lf 679987) (lf 981886983952621714)) (node (lf 10773348923200854310916) (lf 9076798002144061472918) (lf 9445881521099197104318) (lf 10773348923200854310916)) (node (lf 16040583343) (lf 141302345474257) (lf 3309867) (lf 16040583343))) (node (node (lf 3288604689) (lf 69823216705567) (lf 139104127639781) (lf 123157785346106)) (node (lf 2080595991) (lf 6241755205) (lf 140754200477912) (lf 2080595991)) (node (lf 32438747504683) (lf 1810525) (lf 141304224555201) (lf 32438747504683)) (node (lf 91882494582086001678942224) (lf 486444291670442020) (lf 3244363) (lf 91882494582086001678942224))) (node (node (lf 10268876947) (lf 35738356162593) (lf 69826572574827) (lf 139653010145376)) (node (lf 35736342700049) (lf 7583965201) (lf 16980599003) (lf 35736342700049)) (node (lf 1053944579064430763) (lf 16980353237) (lf 3195149) (lf 1053944579064430763)) (node (lf 3959840803) (lf 57731273498665) (lf 3285391) (lf 3959840803)))) (node (node (node (lf 1409359877) (lf 34638710399027) (lf 7181459499) (lf 123156577386536)) (node (lf 17593863946248) (lf 125908377247941) (lf 508967238281003056) (lf 17593863946248)) (node (lf 3422871587) (lf 50583239802900) (lf 69827176546398) (lf 3422871587)) (node (lf 7449485359) (lf 1144036915530088606) (lf 3326241) (lf 7449485359))) (node (node (lf 112161729937549) (lf 68723570860077) (lf 68727060930605) (lf 1572928)) (node (lf 14832328853) (lf 57179302821896) (lf 2023603) (lf 14832328853)) (node (lf 1324114368627277863) (lf 136904298930389) (lf 141304359002353) (lf 1324114368627277863)) (node (lf 35737416622121) (lf 6913040483) (lf 3178813) (lf 35737416622121))) (node (node (lf 11879587985) (lf 106115691405471) (lf 132507057823949) (lf 123158187999296)) (node (lf 6375858207) (lf 14832771277) (lf 2056315) (lf 6375858207)) (node (lf 10994520702001000833058) (lf 68725987057749) (lf 141303419248833) (lf 10994520702001000833058)) (node (lf 106114751783081) (lf 15839568068) (lf 3211601) (lf 106114751783081))) (node (node (lf 1253525) (lf 35738154827808) (lf 69826438324327) (lf 136355548954736)) (node (lf 10625756950164884619280) (lf 132505178579089) (lf 17114816699) (lf 10625756950164884619280)) (node (lf 33538393350181) (lf 53332690034775) (lf 3211535) (lf 33538393350181)) (node (lf 1466531) (lf 66528037642341) (lf 3187075) (lf 1466531)))) (node (node (node (lf 2483200005) (lf 4501284810151336230938) (lf 16040943787) (lf 136350717116456)) (node (lf 1269787) (lf 6912925767) (lf 1085498367919390896) (lf 1269787)) (node (lf 97867944738979) (lf 990909030104334484) (lf 140204578824415) (lf 97867944738979)) (node (lf 7449468967) (lf 53332689952801) (lf 3162407) (lf 7449468967))) (node (node (lf 1302673) (lf 1423205656265465900) (lf 68726792233005) (lf 1867876)) (node (lf 120957017735316) (lf 181426532859980) (lf 137455463973042) (lf 120957017735316)) (node (lf 1384489) (lf 1117015867454554264) (lf 141304358904033) (lf 1384489)) (node (lf 26941055115281) (lf 7181459491) (lf 3277119) (lf 26941055115281))) (node (node (lf 1812127763) (lf 140200551866543) (lf 132507057627309) (lf 138551351017536)) (node (lf 14966579355) (lf 13758931085) (lf 8389615675) (lf 14966579355)) (node (lf 102816082665643) (lf 15101305051) (lf 3187075) (lf 102816082665643)) (node (lf 106114751766673) (lf 495453140528414790) (lf 3277151) (lf 106114751766673))) (node (node (lf 1237015) (lf 869299194036617376) (lf 13503584177088541573166) (lf 1237015)) (node (lf 123708011454623) (lf 6107603027) (lf 68726792364093) (lf 123708011454623)) (node (lf 3984766962290204688420) (lf 69825498701855) (lf 3326223) (lf 3984766962290204688420)) (node (lf 1507506) (lf 66527500738601) (lf 1245208) (lf 1507506)))) (node (node (node (lf 22541666230281) (lf 105015911211163) (lf 68727060930667) (lf 105564659515436)) (node (lf 14698143899) (lf 15436792007) (lf 1007715) (lf 14698143899)) (node (lf 55528357437477) (lf 51682885648406) (lf 140203773386943) (lf 55528357437477)) (node (lf 12819243183) (lf 53332622835744) (lf 3326247) (lf 12819243183))) (node (node (lf 1140957193) (lf 69823350956091) (lf 110016824868412175078228012) (lf 2064508)) (node (lf 2214846491) (lf 1679437) (lf 17114783975) (lf 2214846491)) (node (lf 468396903785332744) (lf 14832853147) (lf 141304224751841) (lf 468396903785332744)) (node (lf 35737416572945) (lf 59930162274341) (lf 3227975) (lf 35737416572945))) (node (node (lf 7748434236364146507923) (lf 1144019321196232862) (lf 139104127393965) (lf 136353804124246)) (node (lf 1318945) (lf 6510223437) (lf 8255266875) (lf 1318945)) (node (lf 102816082649251) (lf 15101305045) (lf 3285391) (lf 102816082649251)) (node (lf 132504104607913) (lf 1108016365720617126) (lf 3195245) (lf 132504104607913))) (node (node (lf 118207768879251) (lf 1153027619828400288) (lf 140203907735783) (lf 118207768879251)) (node (lf 15100813457) (lf 14430134419) (lf 563017030879117372) (lf 15100813457)) (node (lf 3984766962290204639244) (lf 12913288357382577635358) (lf 3326231) (lf 3984766962290204639244)) (node (lf 12953526441) (lf 7584161833) (lf 131951596797976) (lf 12953526441))))) (node (node (node (node (lf 141839281831940) (lf 16711622809) (lf 7315742763) (lf 102265856147496)) (node (lf 18143619768329) (lf 55531042086981) (lf 62129856946225) (lf 18143619768329)) (node (lf 2885984291) (lf 46734814781461) (lf 140754468831452) (lf 2885984291)) (node (lf 129754184654988) (lf 140202699612375) (lf 3326235) (lf 129754184654988))) (node (node (lf 1207006484530044932) (lf 1126002723126591642) (lf 62129722662989) (lf 138550008840236)) (node (lf 10805797013) (lf 7047094281) (lf 67076786634802) (lf 10805797013)) (node (lf 1368103) (lf 9076798001593970114710) (lf 9445881518900173848766) (lf 1368103)) (node (lf 1450033) (lf 141302345441441) (lf 3178801) (lf 1450033))) (node (node (lf 5436088337) (lf 11732696719620923834398) (lf 130307900350637) (lf 125356808634426)) (node (lf 4228112411) (lf 7315497029) (lf 140754200477880) (lf 4228112411)) (node (lf 32438613270563) (lf 53332555817045) (lf 141303956250849) (lf 32438613270563)) (node (lf 97318524526761) (lf 486445941139210276) (lf 3260747) (lf 97318524526761))) (node (node (lf 10268876947) (lf 35738289143856) (lf 62129856929839) (lf 131956697071716)) (node (lf 53328528744465) (lf 62128917192721) (lf 16980598971) (lf 53328528744465)) (node (lf 1417261) (lf 16980353229) (lf 3260685) (lf 1417261)) (node (lf 3959840787) (lf 66528037642343) (lf 3309935) (lf 3959840787)))) (node (node (node (lf 4630585349) (lf 67624193466427) (lf 4501501009324950700074) (lf 125355600674856)) (node (lf 17593863929864) (lf 14228750533) (lf 508967238012370992) (lf 17593863929864)) (node (lf 6644129827) (lf 46734747664404) (lf 69827176546366) (lf 6644129827)) (node (lf 4228243499) (lf 1843297) (lf 3178789) (lf 4228243499))) (node (node (lf 253969) (lf 68723839311917) (lf 68726792429645) (lf 1736788)) (node (lf 10805747853) (lf 57179973926920) (lf 2056403) (lf 10805747853)) (node (lf 1324114368627269666) (lf 123709622493337) (lf 141304359002337) (lf 1324114368627269666)) (node (lf 62125695688745) (lf 7181475939) (lf 3195197) (lf 62125695688745))) (node (node (lf 14027071633) (lf 140200686117051) (lf 132507057823917) (lf 125357211287616)) (node (lf 12819112095) (lf 15906513101) (lf 8523849851) (lf 12819112095)) (node (lf 10994736874783114616866) (lf 68725718556749) (lf 9482770506747171569856) (lf 10994736874783114616866)) (node (lf 132504104607919) (lf 1876164) (lf 3178845) (lf 132504104607919))) (node (node (lf 14295441557) (lf 141300197744825) (lf 69826438324271) (lf 139654083887216)) (node (lf 10625756967207516225552) (lf 132506252353681) (lf 16846250171) (lf 10625756967207516225552)) (node (lf 59926672416805) (lf 69825498701915) (lf 3244303) (lf 59926672416805)) (node (lf 1466515) (lf 7584161893) (lf 3219847) (lf 1466515)))) (node (node (node (lf 4630814725) (lf 4501284810151336165402) (lf 1126030764565946538) (lf 138549740404776)) (node (lf 1270064574955216914) (lf 179227241136199) (lf 9445818464107209818288) (lf 1270064574955216914)) (node (lf 24741763391523) (lf 990910679573102740) (lf 140204578824383) (lf 24741763391523)) (node (lf 7449600047) (lf 53332555735073) (lf 3211559) (lf 7449600047))) (node (node (lf 1433745) (lf 1564735) (lf 110016824881924623630630988) (lf 1884262)) (node (lf 120957017735308) (lf 1925325) (lf 17114800375) (lf 120957017735308)) (node (lf 26940786663433) (lf 6376104027) (lf 141304358904001) (lf 26940786663433)) (node (lf 62125695672361) (lf 13060772241828668530722) (lf 3309887) (lf 62125695672361))) (node (node (lf 10403094675) (lf 140200551866527) (lf 139104127590605) (lf 139650862661696)) (node (lf 12819095703) (lf 15906611405) (lf 8523833451) (lf 12819095703)) (node (lf 102815948431523) (lf 14832853205) (lf 3195139) (lf 102815948431523)) (node (lf 132504104607917) (lf 495453140528414758) (lf 3318163) (lf 132504104607917))) (node (node (lf 47830433718291) (lf 1153027620231119024) (lf 13503584176538450182190) (lf 47830433718291)) (node (lf 12953329817) (lf 5704933395) (lf 68727664902236) (lf 12953329817)) (node (lf 3984712917445207425036) (lf 69825364418591) (lf 3211543) (lf 3984712917445207425036)) (node (lf 12349489300) (lf 7047258153) (lf 102264782405656) (lf 12349489300)))) (node (node (node (lf 1677860873) (lf 855786745484361882) (lf 68726792478821) (lf 123156845821996)) (node (lf 12550627475) (lf 4765294601) (lf 1007699) (lf 12550627475)) (node (lf 55528088969221) (lf 9076798002144061571270) (lf 9445881521099734106334) (lf 55528088969221)) (node (lf 12819226795) (lf 53332488618016) (lf 3195179) (lf 12819226795))) (node (node (lf 2214731785) (lf 69823350956079) (lf 132507057873125) (lf 2080894)) (node (lf 2214846487) (lf 5436448837) (lf 17114783959) (lf 2214846487)) (node (lf 468400752277372936) (lf 14967070875) (lf 141304224751809) (lf 468400752277372936)) (node (lf 62126769446953) (lf 486445941139456068) (lf 3260743) (lf 62126769446953))) (node (node (lf 1220629) (lf 1581121) (lf 8855504637150434525356) (lf 125359358771296)) (node (lf 35736342749209) (lf 62128917192781) (lf 8255135803) (lf 35736342749209)) (node (lf 129205167055019) (lf 139103322218701) (lf 3326211) (lf 129205167055019)) (node (lf 132504104607889) (lf 62129454243941) (lf 3309933) (lf 132504104607889))) (node (node (lf 86871620378770) (lf 1613893) (lf 132507192058031) (lf 86871620378770)) (node (lf 15101075617) (lf 981902380739747986) (lf 68726725247036) (lf 15101075617)) (node (lf 96768634470540) (lf 140202833862875) (lf 3162395) (lf 96768634470540)) (node (lf 12953526425) (lf 8121032745) (lf 136349643374616) (lf 12953526425))))) (node (node (node (node (lf 1327250) (lf 1116998273120665752) (lf 7449960547) (lf 105564391079976)) (node (lf 17593863946260) (lf 46734412128261) (lf 62129856716849) (lf 17593863946260)) (node (lf 3422855203) (lf 51132995510293) (lf 2089087) (lf 3422855203)) (node (lf 1433647) (lf 1008928926708973726) (lf 3178785) (lf 1433647))) (node (node (lf 11611021453) (lf 35738222026797) (lf 62129722662957) (lf 139649520484396)) (node (lf 10805797005) (lf 57179973926980) (lf 2056439) (lf 10805797005)) (node (lf 56627600613411) (lf 123709622509781) (lf 9408965512754617893054) (lf 56627600613411)) (node (lf 26941189365801) (lf 9445746397716005191840) (lf 3309873) (lf 26941189365801))) (node (node (lf 5436219409) (lf 11732696719070832476190) (lf 139104127639725) (lf 131953878499386)) (node (lf 4228112407) (lf 5167947789) (lf 136905708208312) (lf 4228112407)) (node (lf 58826892337187) (lf 68725718605909) (lf 141303956250817) (lf 58826892337187)) (node (lf 106114751783085) (lf 15839568068) (lf 3293515) (lf 106114751783085))) (node (node (lf 1220755) (lf 35738289143840) (lf 69826572574823) (lf 136354743648356)) (node (lf 53330676293657) (lf 12396716473473078755344) (lf 17114816747) (lf 53330676293657)) (node (lf 59926672416811) (lf 9298167940976811344076) (lf 3326221) (lf 59926672416811)) (node (lf 1378133375235407890) (lf 8121032807) (lf 3342703) (lf 1378133375235407890)))) (node (node (node (lf 2483134469) (lf 33539064487979) (lf 16040960235) (lf 126455112319016)) (node (lf 119309428007061) (lf 15302492357) (lf 508966138500743216) (lf 119309428007061)) (node (lf 3615787041520735256611) (lf 50583239688212) (lf 69827176415294) (lf 3615787041520735256611)) (node (lf 7449468971) (lf 53332690051153) (lf 3309861) (lf 7449468971))) (node (node (lf 385041) (lf 1423172670715281452) (lf 68726792429613) (lf 1753174)) (node (lf 14832378005) (lf 57179973910536) (lf 2056371) (lf 14832378005)) (node (lf 127004935774371) (lf 136904298930329) (lf 141304359002305) (lf 127004935774371)) (node (lf 62126769446959) (lf 6778806307) (lf 3277117) (lf 62126769446959))) (node (node (lf 1204243) (lf 140200686117039) (lf 139104396091597) (lf 131954281152576)) (node (lf 10671579287) (lf 14832738501) (lf 8389615723) (lf 10671579287)) (node (lf 10994736881380318601250) (lf 12839492374438441861196) (lf 9482770504547611443392) (lf 10994736881380318601250)) (node (lf 97318390276241) (lf 15839568068) (lf 3277149) (lf 97318390276241))) (node (node (lf 14295441557) (lf 141300197744801) (lf 69826438291503) (lf 14295441557)) (node (lf 12953329823) (lf 123159329734800) (lf 16846119099) (lf 12953329823)) (node (lf 59927477755949) (lf 69825498701911) (lf 3260687) (lf 59927477755949)) (node (lf 12550824099) (lf 62129454227497) (lf 92369177608216) (lf 12550824099)))) (node (node (node (lf 22541666164741) (lf 4501275802401721630746) (lf 1941613) (lf 1409068)) (node (lf 10671579283) (lf 1753287) (lf 1153054011731607728) (lf 10671579283)) (node (lf 55528088969251) (lf 1761367) (lf 140204578693311) (lf 55528088969251)) (node (lf 11879702699) (lf 53332622934096) (lf 3227943) (lf 11879702699))) (node (node (lf 11678236816) (lf 35738356244527) (lf 110016382146554406048989228) (lf 1966192)) (node (lf 120957017686156) (lf 1925339) (lf 16712130791) (lf 120957017686156)) (node (lf 26940786647049) (lf 6241869851) (lf 141304358772929) (lf 26940786647049)) (node (lf 35737416605713) (lf 1876069) (lf 3350935) (lf 35737416605713))) (node (node (lf 10403111059) (lf 864796144299262110) (lf 139104127590573) (lf 125358687682646)) (node (lf 14966841503) (lf 15906480269) (lf 8523833435) (lf 14966841503)) (node (lf 129204227498147) (lf 16980353243) (lf 3227907) (lf 129204227498147)) (node (lf 132503030833297) (lf 135255904018630) (lf 3342687) (lf 132503030833297))) (node (node (lf 47830836387863) (lf 1153027620231119008) (lf 132507192090855) (lf 47830836387863)) (node (lf 15100813465) (lf 14698586323) (lf 68727664902204) (lf 15100813465)) (node (lf 3984766962290204688396) (lf 12913153249393756520478) (lf 3227927) (lf 3984766962290204688396)) (node (lf 1458324) (lf 8121098345) (lf 116558433779736) (lf 1458324)))) (node (node (node (lf 2751668233) (lf 1126004372998078634) (lf 59930565189677) (lf 125355869110316)) (node (lf 14698373275) (lf 5436399625) (lf 1007667) (lf 14698373275)) (node (lf 55528357404677) (lf 8191327264458147414166) (lf 9445881521099734106302) (lf 55528357404677)) (node (lf 16040452267) (lf 123710025212113) (lf 3244331) (lf 16040452267))) (node (node (lf 3288473609) (lf 69823350956063) (lf 139104396091627) (lf 105565599039546)) (node (lf 4228128799) (lf 6241787981) (lf 2039929) (lf 4228128799)) (node (lf 468400752277356552) (lf 14698569883) (lf 141304224686305) (lf 468400752277356552)) (node (lf 62125695639569) (lf 486445941139456036) (lf 3162443) (lf 62125695639569))) (node (node (lf 46730922074131) (lf 35738356260913) (lf 1957999) (lf 131956428636256)) (node (lf 53328528793625) (lf 7584096337) (lf 17114833147) (lf 53328528793625)) (node (lf 129205167022243) (lf 15101305037) (lf 3350935) (lf 129205167022243)) (node (lf 8855301943827497287824) (lf 66527500755045) (lf 3211631) (lf 8855301943827497287824))) (node (node (lf 117657945956498) (lf 5704884293) (lf 140203907735727) (lf 117657945956498)) (node (lf 123708011454609) (lf 1744981) (lf 140754468946156) (lf 123708011454609)) (node (lf 129754184655018) (lf 123710025195679) (lf 3195163) (lf 129754184655018)) (node (lf 16711688377) (lf 1925227) (lf 138548666662936) (lf 16711688377))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18da337c1b904c9 0x18da338c63307d6 0xc221f2c63507ca 0x3c401b46738502) (w 0x86c0c040f181f6 0x15a42f585a481f7 0x10c10dc0310386 0x134c11484f68b4b)) (q (w 0x142af855c8ceb 0x19de26984f68abb 0x170a33cc4170791 0x1415985570bd2) (w 0x19f602e81f68cf7 0x19fe019803504ad 0xc92340c4490791 0x15642ab468385f2))) (q (q (w 0x17b42b54557800a 0x156600280310aaa 0xeac342c11b077d 0x1a2610184c48d0f) (w 0x99a345c2ed0751 0x69424c468d81ce 0x1a4622683c88d1f 0x9e227dc41709f5)) (q (w 0x157c2b9469383aa 0x8040fc455f8062 0x1c40fb457380de 0x1a5e03581f68d2b) (w 0x1a661af83530571 0x15e067805700f9 0x7d2067c4e50965 0x1702034c1ed00d2)))) (q (q (q (w 0xc4159856b0bda 0x1a760f581f28d37 0x181a34fc1eb03ed 0x1682350c1fd0402) (w 0x14b432545a18bc6 0x1a9629d84c88d47 0x140a353c1e903e5 0x17b42ce46a9895e)) (q (w 0x1aae22b84fe8b3b 0xc322bfc5ed0afd 0x114427f46ad85e2 0x72e0e580368d5f) (w 0x66e0cd80cd006d 0xf02358c24b006d 0xa6a359c3ab07be 0x13e214dc4b70972))) (q (q (w 0x10bc27b46b589a6 0x178c2de46b7899a 0x1a9619786a48b7b 0xda35cc4570791) (w 0x5540bf46bb833a 0x93c12880368d7b 0x1b0627182b88d7f 0x80c0f946c389c2)) (q (w 0x5ec202814e8d8b 0x71401b46c782e2 0x89406686ba838b 0xdbc28740cd8442) (w 0x92612486b08d77 0x1482358c1550449 0x14b4364c381097a 0x94c12a80368d97))))) (q (q (q (q (w 0x1b3e11386488d9b 0x1222368c5c10565 0x127c27c46d388ce 0x1b5626c8210893f) (w 0xe2236bc2f10635 0xef2069c0d3067a 0x9a219ec401080e 0x1b021c4c03f007a)) (q (w 0x1414280843f089e 0x68c0cf821e8d83 0x13da240c40f0902 0xb9424746d9899a) (w 0x17b42aa46db8382 0x1b7e1d583be8dbb 0x154e2a985bf0565 0x16fe0ee81cd006d))) (q (q (w 0x16ca370c42309ed 0xc4123856f0bc6 0x16ce2158676848f 0x612371c01f0111) (w 0x156c2e246e58052 0x89c132455b8566 0x1b9e08c813e8b8b 0xc3a374c01f0119)) (q (w 0xa0418746eb84fa 0x1bbe14086ac8ddb 0x1bc61e084a10619 0xf12379c0e7010d) (w 0xef237ac28107da 0x170c15946f78756 0x1be626f863c8b87 0x1bc237dc2df0739)))) (q (q (q (w 0xb7c15746fd8502 0x1c0616983ce8dff 0x1312381c2f10615 0x58a262c4a70a7a) (w 0x6c41354197832e 0x15ae2b580308e0b 0xda383c1b904d5 0x872384c1d3038e)) (q (w 0x1bda125c24b0132 0x127418546f78502 0x1c361a5830a8e17 0x13e2387c4b103ed) (w 0x140a388c4d30452 0x7a40fb4713882e 0x17262e482b28e2b 0xf5a38bc4bb0965))) (q (q (w 0x1238cc4bb08f6 0x143a2a8c5eb0aa2 0x274059471b899a 0x1c7e0aa81128e3b) (w 0x582390c15502f9 0x133427c41618826 0x1c9616f848e8e47 0x13e4393c49d0611)) (q (w 0x149425385228e53 0x72e0ec81ca8a47 0xe7c1c185bf0929 0x117c286439f8a6e) (w 0x128418283c08a4b 0x1cae13e83ca860b 0x9e2396c1570829 0x114c24a472f849a)))))) (q (q (q (q (q (w 0x88c257821c8e63 0x88e2f1856e843b 0xc7e18f84a90645 0x96e01a803304b5) (w 0x161a191c44d0795 0xf2e01885690bd6 0x12ac0f781610a3d 0x16fc04c821d0442)) (q (w 0x13ac12681cd0a6a 0x12a61828308839b 0x12520e6c1cd0e5d 0x148c35f81dd05da) (w 0x133427a439f873e 0x13b40ac821e8adf 0x17042f685de8e67 0x87a2e0c2b308e2))) (q (q (w 0x55410f45df89da 0x1cde04a82168e6b 0x7260eb81c9006d 0x13d20cdc04b0335) (w 0x6fc34d47398696 0x1cee244848f08c6 0x1206cc37f01b1 0x14d4397437f8aaa)) (q (w 0x1436e85748aab 0x88e1118030800b 0xf5236ec4010a15 0x5821eac4670756) (w 0xf7c36f4161833e 0x15560ea85548dbf 0x16ca1f1c3e30d0d 0x15540e645b3845a)))) (q (q (q (w 0x15562b68030839b 0xc22b4c5690061 0x16a40f340318ae2 0xace2e382b283cf) (w 0x15f21dac5d90769 0x17ac2c9456d8bd6 0x15a62f585688ae3 0x16b22b1c5ed0ac5)) (q (w 0x17b42ed457d8bda 0xdfe2f6837e8b27 0xed22d4c5ed0da1 0x17b40f343b58bda) (w 0x16b62f485ba83cf 0x165a2bbc5e90aed 0x178c2b245978bd2 0xc62ea80308acb))) (q (q (w 0x159a159c5d50565 0x16dc2bd45678b6e 0x16162db85848af7 0x16422c5c5b70b15) (w 0x16dc2cd45918b6e 0x16c62db85b08b37 0xae20e6c5350399 0x28400345b78882)) (q (w 0x2840f882248143 0xc4a050c4ef000e 0x7bc11245bb8962 0xcec27780a10b8f) (w 0xdc04c821c8143 0x108c30845d58492 0xeb425245d98c1a 0x71c0e985d48bb7))))) (q (q (q (q (w 0xb541688312838f 0x7c40f7800683a7 0x178e27783408bab 0x17a60ea854b04f1) (w 0x17ae0aa85df0571 0xddc021855f0bad 0x99427c80c1066a 0x17b6266871b04ce)) (q (w 0x1a1e0d7841b0d35 0x4fa368c4ad0621 0x1314280472f8236 0xa32262c1ff0a7a) (w 0xb461e683c905a2 0x18aa1e6c6f90a01 0x116c15c44c5898a 0x140428284e109c6))) (q (q (w 0x1cfe0de82688e7b 0x7b40f9474181ce 0x1d1634e8743800e 0x11723a3c1ff0991) (w 0x6c42e2445d85ae 0x1d2607382688b8b 0x2dc05a80670145 0x1d2e16e869a8147)) (q (w 0x1a3a6c1eb000d 0x1794238474f8d3a 0x8640c784090062 0x1bd23a8c4d90a1a) (w 0x19c00346f5884e 0x1d5602e81f88ea7 0xae219cc3390129 0x1d6622d8757888e)))) (q (q (q (w 0x14043adc4af03ed 0xbd4185475d80ba 0x1d8622782b88ebf 0xbe425947638c42) (w 0x7c1fd813e8967 0x6c072808c8ecb 0xdb41b9869a8ecf 0x1dae22885048ed3)) (q (w 0xae43b6c4e30a01 0x1dc61fa86fc8edf 0x1da23b9c4670a19 0x9923bac2e105b6) (w 0xd242e447778476 0x109c3924779868a 0x8ec134477b836a 0x14ec318863d01ce))) (q (q (w 0x18ac2f981bd0a52 0x14e431b86290a7a 0x116c2e286168a7b 0x138c37c823b0572) (w 0x1df6282850109c2 0x1dfe26c823b0d75 0x14f4262877d0c51 0x8f411f8554898b)) (q (w 0x12d625a863c8a7b 0x1dbe223845b0edd 0x110e27084430a05 0x143a3bec23b0b89) (w 0x106424542438486 0xd14185478188c6 0xeb41df478385e6 0x121c28847858832))))))) (q (q (q (q (q (q (w 0x131431c47878736 0x1e26073826a898b 0x7da262c4c50c75 0x1a7c3c5c00703da) (w 0x131626286028d3f 0x1e141e282850b51 0x12941dc830c8f1b 0x45c08e837f05ea)) (q (w 0x904234850c8773 0xc14252478f89b2 0x90a3c8c117075e 0x1e423c9c4d906e6) (w 0xec42d4479183c6 0x1e5e1e580ec8f2b 0x1e6605f80c10a1d 0x90e26c80c90485))) (q (q (w 0xbc417a800500f1 0x1e6e07386e8800b 0xcd617983350615 0xddc38182c30d59) (w 0x21a3cec5a90ba6 0x9a23cfc0dd0192 0x21a3d0c1bb01c6 0x90e26c87990486)) (q (w 0x18c23ccc0950ea1 0x1e5425247a38a86 0xbd403a827f052a 0x1b8c16f82af055a) (w 0x15541bf85ad003e 0x9fe1fc87830ad6 0x19b22d6c4570a05 0x193a3cac52f0a82)))) (q (q (q (w 0x1e563ca86550a56 0x1e960d5823704c9 0x1e9e00b80790111 0x1ea606e823904cd) (w 0xe4439d86dd0b51 0x1e0c1858349072a 0x1cee03c86e28dbb 0xbc43d5c2230af2)) (q (w 0x15ac36e87ad85ea 0x90c26c878f07f2 0xcd41bb46dd8dd2 0x161e2c380ec8f5f) (w 0x1ba4121878f0f2d 0x101c28547b18dba 0x12941a483910b52 0x1cea3d9c7830616))) (q (q (w 0x15ac3d982f105ea 0x90c26c82230af2 0xc34141837e8e77 0x1cec25181e303ca) (w 0x5d2141c2430ad6 0xb141198557022a 0x156c2d58287058e 0x2542c085830ada)) (q (w 0x128c17a87510422 0x11b40c5830f0616 0x14341c8846f031e 0x136414182410a1e) (w 0xa0e37487830486 0xa1e2a185410cbd 0xa1c325853f0c9d 0xa0e3d88283050f))))) (q (q (q (q (w 0x4b41dd83b50b29 0x40c17a830d094a 0xe462ca812c858f 0x46418782c90875) (w 0x164c1dc837f002a 0x40c26c82c70722 0x541bf8594858f 0x128c0f2830d025a)) (q (w 0x10042338103058e 0x123c09e848d027e 0x114021802f07f2 0xa1c163c01b011a) (w 0x1e72141c2830ece 0x153c2b58223071a 0x12fc241878f08c6 0xb0c1a742878a0e))) (q (q (w 0xddc17886ad0616 0x15a411185cd0ba6 0x173c1a743b5866a 0xc2c16183b98ab6) (w 0xc3221dc2f10d5a 0x1e62161c30b0586 0x16a416184a305ea 0x10ec1bb85d10afe)) (q (w 0x1e6c1da846f08da 0x14343d08335050e 0xa0c12e823b0a1e 0x9fa141c4d90486) (w 0x9fe001800103ca 0x85c24581b50465 0x16a4203840b0806 0x1e0c25282c3012a)))) (q (q (q (w 0xd241cb42878afe 0x91410c443b85ba 0x1e0c1bf8149012a 0x10ec2d487a70afe) (w 0x1e0c14382f106f6 0x101410a414987f2 0xe5423082330912 0x4fc046812d036a)) (q (w 0x2542d480170276 0xb0c122837f002a 0x128c0f1830b061a 0xfe43c1827f0292) (w 0x16d42cc85690b56 0x174c2b5857f0062 0x16a20a4c2230af2 0x127426d82158586))) (q (q (w 0x5263c1856b0292 0x8ce20384030915 0x5600b8015027d 0x1232122c7130915) (w 0x7c16f813d0326 0x5241fc827f835a 0x1ba20a4c79b0f2a 0x156a0a4c14901be)) (q (w 0xd3c2e7822308ca 0x122a122c1bd048a 0x129410b83d102d2 0xdfc096812303ca) (w 0xa043b2813d0206 0x15ac2c68599003e 0x8dc13085690062 0x48a143c1bd002a)))))) (q (q (q (q (q (w 0x1d9423a813d024e 0x16342f2801f0502 0x49e00a85690062 0x64c1a7c01f0279) (w 0x140c20b848b024e 0x137419b82870b8a 0xc2c18682450562 0x252093c1bd0df2)) (q (w 0x63c2e482190b0a 0x140c20b848b08ca 0xbcc17a87ad046e 0x1ba409384a3093a) (w 0x49e1fc81bd0df2 0x123c15f82bd061d 0x1be40938503082e 0x1cfa093c3f9037a))) (q (q (w 0x49c0c7c23901ba 0x14b4295865e824f 0x19b429f8662848b 0x1a8c32a4245848a) (w 0x14bc2a18662850f 0xac409382868563 0x232093c149048a 0xac4143814981c6)) (q (w 0xa0c093801b0ece 0x81c0fc4127898a 0x1a7a141c25d048b 0x7c045428780ba) (w 0x22a19bc0790563 0xd141cc439580f2 0x10ee00f813a87a3 0x49a230c18b0a19)))) (q (q (q (w 0x1741224127850e 0xee616183b88913 0x17ca2a1c3350616 0x6c0a44127824e) (w 0x143423483b48293 0x31c043456d8a1e 0xefa2d5c0df0b03 0x49c31445b5822e)) (q (w 0x173639e861a824f 0x1ba22e7c2c70db9 0xbc410a466d8f2e 0x143419a837708c6) (w 0x8ec33642158a1e 0x175c2b585cf042a 0x90c3c782c70abe 0x8561e6875d09b2))) (q (q (w 0x69c0a1802302e9 0x16a42e4856b0ace 0x4e20a1c3450ece 0x165c2af812d0366) (w 0x90423885e10bce 0x50c2a1850b0a1e 0x12841d783ad0616 0x1b7c1df82850512)) (q (w 0x90c26c811b0de2 0x69e3b086648287 0x1d8a0d9c4550571 0x69c20b876f0286) (w 0x140427084e30366 0xba41d441438a0a 0xdde1e4864c858f 0x69a0a1c75d0285))))) (q (q (q (q (w 0x138427181a78366 0x50c1f985050a02 0x1d920a1c215079a 0x191c32281b50236) (w 0x1cf422784550c32 0x138427182b90a0a 0x49c26281430a02 0x7ca093c62d0be6)) (q (w 0x1c0f58143840e 0x12fc10ac24500ce 0xbd402f830c88ab 0x10641dd85c90aba) (w 0x14c10b4471884a 0x1e3421285a880a7 0x1e442ab44c58f0a 0x173e0f6874c8a87))) (q (q (w 0x4f2093c1270c75 0xa142e445e1825a 0x1e441e084db09ba 0x15542ab83af022e) (w 0xed428744dd8abe 0x4fc081813c8d47 0x5c08e813e8207 0xdc01380a28dbb)) (q (w 0xf3a051c38306fa 0x155239dc6e5051a 0x5c373473f81c6 0x1d3635680788dcf) (w 0x78c3aec3b30949 0x49c301476f8ab2 0x106c1a3869a8f0b 0x1e9427b84f90852)))) (q (q (q (w 0x134c0c7826b01c6 0x63e3168229037a 0x1e5c2c484650b51 0x1bac1e7446581da) (w 0x1b8a375c41709e6 0x114232878d817a 0x1e5a232c48f0916 0x11940d681bf0f1a)) (q (w 0x16d61d785b48f2b 0xc1c1de83ad0cf5 0x1ba43ccc05f00c2 0x13d41a3834d0b6a) (w 0x1e7631984d30846 0xd342da87990f29 0x108c27a834b068e 0x9fc34d479989a6))) (q (q (w 0x1e743cc86328f43 0x31c06182188f33 0x14de29b863c8187 0x32406386310a22) (w 0x1e76243801f0116 0x15623d3c1e103ed 0x48c3b281ad0f3a 0x1d741db85510b1a)) (q (w 0x1e9c00f82af05c6 0x424082813a8ebb 0x40c0d6869b0186 0x7c04582af05c6) (w 0x1e9c3ae85c90aba 0x17c03083070606 0xd1c1a686e900ba 0x8ac26984f50696)))))))) (q (q (q (q (q (q (q (w 0xb8e080878a820b 0x1d7602e85c90aba 0x6fc2b5814d0185 0x16340918765035a) (w 0x155c2a8837f0b3e 0x7c04582e30187 0x1e9c030805f076e 0x41420d86e900ba)) (q (w 0x1e82082c22b09a6 0xb8c1bf459f8f06 0x17c02e827f0ad6 0x10a420d859f00c2) (w 0xd2c06f80e509ea 0x14dc318427f89a6 0x6b43cb824305c7 0x2fc05d82188a6f))) (q (q (w 0x86629b84648177 0x11960df8045091d 0x134c27a83470432 0x1e363c680ec8433) (w 0x22408180150185 0x1e34061c01b037e 0xbcc17a85c90b16 0x13cc187830b0946)) (q (w 0x134c11582190836 0xd3421484f48433 0x154405d85868f3b 0x12943ae83b30816) (w 0x13d423283470606 0x18402f84d30f3a 0xc2205dc05d0f4e 0x13cc3ae82f30e56)))) (q (q (q (w 0x18405d84170836 0x41413f821900be 0x1e7422a8799076e 0x37c2cf40bb89a6) (w 0x1d92082c7670dd2 0xc091878d037e 0x8660df85368007 0x40413fc7530f15)) (q (w 0x162c001855c876f 0x2f403c40038b22 0x5c00a80890d5a 0x8641db80030002) (w 0x85437485c90af6 0x1843ae4003897e 0xd2c1a3800300be 0x13dc27c842b0836))) (q (q (w 0x134c3ce80bb0dc2 0xe3c2818f0c5a 0x19a205dc23b0a19 0xf24332865d0a66) (w 0x134c200841d0176 0x38c13540bb882e 0x1a6c10ac1bb031f 0xb241a380bb0f52)) (q (w 0x1e9427b84f90696 0x143205dc4d30452 0x19b410cc24108da 0x11ac09642418486) (w 0x83c1bf840d0b2a 0xef418084a503ca 0x1932107c3ad0dba 0x40c09e820f0d22))))) (q (q (q (q (w 0x90400d808d0086 0x1ba2107c2190c9e 0x17242c5824301da 0x12941d5839081db) (w 0x1b742ab81e505ea 0x400a874c8723 0x4fc1c883b78246 0x2240218103027a)) (q (w 0x3b4017801b011a 0x16a42e1857b0b22 0x1224121820f0b92 0xd3432585330caa) (w 0x12fc27a834b068e 0x8ac30d864f09a6 0x91402e86ea841f 0x11e4273872c8487))) (q (q (w 0x26c04b82b9000e 0xe6406482b0812f 0x18402f84dd01be 0xbcc184409b8dda) (w 0x15741dd85c90193 0xe740238103027e 0x61c04d801b01ca 0x9c0148097006e)) (q (w 0x17c03080b70166 0xe342a686ed00ba 0x25e20b864f097e 0x6c08180430119) (w 0xa242e480ed0aba 0xc2c18782f305ea 0x172417986728137 0x18406fc7910aba)))) (q (q (q (w 0x14cc32a809b00be 0x107421680970c96 0x83c27982430c9a 0x12fc278822b0c36) (w 0xdda04bc64f09a6 0x14a04dc417083a 0x4642ae805383ca 0x4fc1c8843702d2)) (q (w 0x2240218103027a 0x3b4017801b011a 0x17742e185a90b92 0x31404a40e58566) (w 0x129408682170422 0x184181855d03c6 0x17242c280e500be 0x192c29986550136))) (q (q (w 0x13e41a582c9068e 0x2ec327809709ee 0x152c31b409789a6 0x13d404dc34b0c62) (w 0xf3c33240bb89a6 0x19a41918626818b 0x1e4c10c87aa81cb 0x9f4062853501ca)) (q (w 0xc3c381876705ea 0x1bac32e40e58616 0x39413e80c50a96 0x107434f805d061e) (w 0x13cc115841709a6 0x1bb421b40c58176 0xbcc16282b30bba 0x1772072c30b061e)))))) (q (q (q (q (q (w 0x83e21b810d8566 0x13cc062828701c9 0x18c205dc0bb0456 0x26c27c40c58a96) (w 0x18b426980970176 0x1bc2001c7850006 0x17ca04bc289023a 0x2f400240038006)) (q (w 0xa0437186e9061a 0x26e2da8097000b 0x2ee0d5823d04c9 0x118c0d6814b0819) (w 0x1c8a072c3ad0f02 0xc314414b8696 0x6b63ca86e88007 0x84625182f50e6d))) (q (q (w 0x90e2e183af0aad 0xd1c1a5825d0359 0xa1c26984f5069a 0xa262c4878c835b) (w 0xac61d682810779 0x1ba2162c25d0cd9 0x1afa05ec6e3017a 0x18c405185e90d16)) (q (w 0x28e31e86370c2e 0x90405e82c5030e 0xec4252424184ba 0x15c42a8812d03ca) (w 0xc0400a81230b1a 0x4f409f8103055e 0x6c04680450086 0xac4120813d805e)))) (q (q (q (w 0xac61d683bc8483 0x8660c382190145 0x1a6a120c2870481 0x3b405e80a3030e) (w 0xedc09f40a384ba 0x15d42c780430206 0x16a41598089011a 0x26c051802d0036)) (q (w 0xd340d68241050e 0x13d4115834b068e 0x1ba204dc4d309ee 0xc32051c5a90512) (w 0x5340918211002a 0x6c0df8103027e 0x163c2c1802f005a 0xacc2ad80a30b46))) (q (q (w 0x134c279834b068e 0x10ac211841b04ba 0x30c05140158852 0xc3c25182f305ea) (w 0x134c00a81050616 0x10ac211841b04ba 0xf3c31940158852 0x561438014805b)) (q (w 0x25c00281170ee1 0x17c2a185c2800b 0x1074269834700c2 0x62c09c402f885a) (w 0x107406f40c38326 0xbc030842d00be 0x1600284d30136 0xbe0f282f50949))))) (q (q (q (q (w 0x1dbc2b5857f0421 0x8643cb40df8432 0x97406f8017011a 0x100c202802f027a) (w 0x155a00bc0bd041e 0x2240b4811900a6 0x10c00d8103027e 0x10842e186e90146)) (q (w 0xd2c1a3834d002e 0x26c12e84d309e6 0x1bac3194017800a 0x134c00b84f900a7) (w 0x5414380050136 0x1e1400184550136 0xe31485f30c5a 0x13e2002c3ad0d09))) (q (q (w 0x108434d40158696 0x10841a385c8802f 0xa04dc55f0866 0x20c1cc400387fa) (w 0xbc41b7870d0636 0x108c39c40a38696 0x37e1a58710817b 0x13da076c06703ed)) (q (w 0xd1c27c41058856 0xef425083088233 0x4f614083f50247 0x5a625c83290985) (w 0x142a0c9c1d504f5 0x126c1de41ad86de 0x75c17587308423 0x1dc03a85588433)))) (q (q (q (w 0x1620f800480ef 0x882120c5450985 0x1cd2144c1f1013a 0x134c31d42c583de) (w 0xf8437b42c98c52 0xc0617f82d085d7 0x9ea185c4e109fd 0x1cf430c41d983b2)) (q (w 0xc8e213848a8637 0xdde16f83fb0919 0xc6614982f10631 0x142a1c8c2e50e95) (w 0x135c34d43b789ae 0x144426a8768879f 0x9a2205c4670ee6 0xf3a206c23d035e))) (q (q (w 0x70413443cf89aa 0x8a21bc0e7083f 0x1432232c5690ac2 0xe46243839109aa) (w 0x992236c2df0735 0x126c27a4487845a 0xf561ee83d48973 0x130e23484630d35)) (q (w 0x1a6c26ec4cf09ed 0x137229bc1af0d0e 0x12e41de441b8836 0xdc41b5869a8973) (w 0xdc616f839686d7 0x13221cbc1bd04c9 0xaf434d44c98a8a 0x17c030837e89bb))))))) (q (q (q (q (q (q (w 0x5a22a8c0890a87 0x15140b445598a62 0x107408b867a82d3 0xf5e29283d68a8b) (w 0x1496073834b0731 0xbec03e80d50a41 0xe0418e831f095a 0x15762e8837880fb)) (q (w 0x1086267842109ed 0x14722b8c1d10921 0x13da2bdc3810a66 0xd9415c42118422) (w 0x161e0fd87448b0b 0x1b922c4c0ef006d 0xd5c2c2458b83a2 0x162607c85888b1f))) (q (q (w 0x16461b2844f0a05 0xef2121c3ad0485 0x1c021d6c30d0942 0x12f4259459f85ae) (w 0x68408944b389d2 0x10fc15c41a1833a 0x882325c44f0bbb 0x13a4290464f83d2)) (q (w 0xf741df465586fa 0x11fc28f43ab8756 0x8b435b43bf849e 0x19761a1850087bb) (w 0x1b62327c4e50c9d 0x1a9c31446698846 0x8f4237850c8cdb 0x19ce21586d888df)))) (q (q (q (w 0x9ec13a824f0b11 0xb3402682ee8d0b 0x1b62026c491092e 0x3a41ce42ef8cf2) (w 0x12c418e468785c2 0x1b761b285048963 0x13fa372c4170e71 0x56411246eb888e)) (q (w 0x1abe29c86ae8def 0x1c0e059809d000d 0xf1a386c5410ed5 0x1d643b147118892) (w 0x3b60f680ec8e5b 0xefa0f6c4bd0af5 0x134408c43bf8a6a 0x15ee229858a8233))) (q (q (w 0x16da2c5c1ef0bd5 0x4cc09345b788a6 0x17ae1fd877a824f 0xae229bc1c10a6d) (w 0x902398c4e709d2 0x27c2f142418536 0x110423b84148537 0xfd4397415982b2)) (q (w 0x178e0f7871e88ef 0x3aa38fc05d0e29 0x15e403c40eb8796 0x7a434a43cb8446) (w 0x19407b871c8e5f 0x16441ab85dc8e3b 0x15042eec50109fe 0xae41ab85008e6b))))) (q (q (q (q (w 0x13942a0844f087e 0x177e20885de8e6f 0xe1a3a5c271092d 0xe1e1df8523097a) (w 0x1d36277809f0441 0x2843aec1550ea5 0x61416a84410572 0x6123b1c1d50162)) (q (w 0x18ea3b2c1d50162 0xd5431684510dca 0x110415c83530c62 0x1d9422882c905aa) (w 0x13b42e343558ec6 0x1cd427082b88b8f 0x18f2372c35706ca 0x1d9627387638e46))) (q (q (w 0x1d8c23c84fb0829 0x18a4164822b0eca 0x105631d83430b8e 0x18a4164822b09f1) (w 0xd5430b83430142 0xae2050c6e50c76 0x8ac35a4415882a 0x1a74136849889f7)) (q (w 0x18a410e824b0b7e 0x105416a82cb09f6 0x7ac372863b0142 0x2ac1a18067000e) (w 0x14a050c3550c2e 0x18f4391856f085e 0x65c0ce827880a7 0xe7c1b3416382c6)))) (q (q (q (w 0xad415b84110826 0x14c29a81cd02c6 0x1c4372862d0c76 0x185c057805d0686) (w 0x1a050c0a106aa 0x2be144821f02be 0x576124815d0439 0x1afa057c4ed015d)) (q (w 0x57e13d827703ba 0x2862e780a103ed 0x16fa0b1c3c90c65 0x14d4342815f01de) (w 0x65e2dd81f682bf 0x18e20f5c43f0a09 0x150436e424b83fe 0xad6038862c84db))) (q (q (w 0x18c411582b7802a 0xb2e2a0854b0c76 0xada1aac63d09b2 0xade31e863109b2) (w 0xb4217811b02f5 0xb5c136863b0456 0x2d4010802b05a6 0x180c1aa827701a2)) (q (w 0x2840d281db0b7e 0x860af869f0c2e 0x136401082cb04f5 0x57c31e869f0c2e) (w 0x46c37e40218cda 0x18b431c860307e6 0x17403881ff03f6 0x150439b8504805b)))))) (q (q (q (q (q (w 0x167c015426d8142 0xb2e2df8099016a 0xb5e05a87010055 0x18b41aac34b061d) (w 0xae41e3827d0516 0xdc0ad821f09da 0x17416b8099013e 0x27c05a428b83de)) (q (w 0x10f4225802b0572 0x152c31887530516 0xb431982cb04f2 0x284124826d0c76) (w 0xae010869f0c2e 0x180a016c0710d3d 0x7fc0fd86390006 0x9b6050802d00d6))) (q (q (w 0xac010828b8d3e 0xae427187348043 0xae28281eb089e 0xfc40f5c2810759) (w 0x2842a0802a8597 0xda411a871a85af 0x7742a5868b04f2 0x18c41a5805283bb)) (q (w 0xa029c50703ba 0x180c029863d039a 0x7fc0fd862d0c72 0x185c050807100d6) (w 0xb5c31d805d0042 0x84033874e8043 0x27c05782b88043 0x86010869e80a7)))) (q (q (q (w 0x2cc2e7826d03e5 0x6740be40678142 0x3440fc80370152 0xa2c0af827304b6) (w 0x19e01081d500ce 0x2d407d809f0b6d 0x7540508249004e 0x872057c0670042)) (q (w 0x61207dc0b30eba 0xa402940a98152 0x105c07d80a9016e 0x7a4397862d0e72) (w 0x133405785e90c62 0x18ec03381cd0c7a 0x28401081d50e1a 0x29c2db81808043))) (q (q (w 0x14e0a9821d013e 0x9d2033c1e90bbd 0x1d2a053c54703fe 0x46c36f863508fa) (w 0x18e40fc81fb0c06 0xb342258633014e 0x19c15c80a5082e 0x3bc2df80530c2e)) (q (w 0x19e04f80210b12 0x29601080a503f1 0x29e23f84eb070d 0x12b425382990649) (w 0x11f40d6821f0c5e 0x7a4248845f033e 0x3d402b85bf0c62 0x29c31e84cd01a6))))) (q (q (q (q (w 0x3bc07e8589013e 0x29413885050c76 0x15e05080670042 0x19e24b82cd0921) (w 0xae2052c1e90199 0x9c405284ef00ce 0x56c0b080f902ba 0x3bc2df8053043a)) (q (w 0x1d0c010858900ae 0x162402b821d02b6 0xadc34f40538042 0xefa02bc22b0a0e) (w 0x1c40fb84ab095e 0x18f427c834b0c5a 0x1624269822b00ae 0x3f402986290c62))) (q (q (w 0x28401540538042 0x1d4c0a8817c8057 0x14c30b869f015a 0x1d14138802b0c76) (w 0x842c480ef0b7e 0x9bc0d1804c8057 0x3f42c485bf0056 0xf32010c02101de)) (q (w 0x1740f5402b86c2 0x110c0d98502809b 0x17c3af405389ca 0x19e030809680af) (w 0x27c27785d50d61 0x115c2718502812f 0x29635481f68143 0x29e27f82d50a01)))) (q (q (q (w 0xf12057c52909be 0xfd433240cd8846 0x116415c40d387f6 0x3440d0825881df) (w 0xae412486cd0b8e 0x25c0f78029004e 0x111407740f582aa 0x73c0e240ef8306)) (q (w 0x4bc2f140f98e42 0xa407a858a81f7 0x7bc34a40f5812e 0x3d40e3817c825f) (w 0x1d6431d415d82aa 0x25c0aa80f50306 0x55407a818282bf 0x6b616a80b48303))) (q (q (w 0x17e4069c0d3069d 0x16dc092871500d6 0x5f40c18113034a 0x55407a80ef03de) (w 0xd3c2f941b3812e 0x44c05b812500d6 0x5f40de83ef0096 0xcc12c858b05aa)) (q (w 0x6cc0ae81ef006a 0xce04b815501ea 0x5f4089819903bd 0x5540f78033006b) (w 0xce0ae80fb01ea 0x1ac2f981bd069d 0x2dc1a1813c838b 0x44c0258125038a))))))))) (q (q (q (q (q (q (q (q (w 0x108c1f7862d02fa 0x3d4097815f0366 0x554275821f0d9a 0x3d40c1803303de) (w 0x4c2019c48302aa 0x5540f781130342 0x171c04c80f90b16 0x25c15c80f502aa)) (q (w 0x1ac0fc40338066 0x3e40198602825f 0x3d40aa85c70132 0x17ea019c0970572) (w 0x18440fb806b01a6 0x5f40d280ef0066 0x3e42208113024a 0x25c15c85c70132))) (q (q (w 0x18ac0f7815501ea 0x3d40aa817d038e 0xce0aa80f50306 0x5f408981990261) (w 0x25e0aa80f503de 0x3e430140d38266 0x55407a821d0132 0x2640d640d381a6)) (q (w 0x66c04b80f90306 0x55407a80d30e42 0x1ac0a140978066 0x114c01a804b016e) (w 0x7bc0be818305aa 0x3ec019815501ea 0xd3a01ac09702ba 0x69431b85f307de)))) (q (q (q (w 0x6042298113024a 0x3d40be80330366 0x7bc0f9820502aa 0x25c07d8603006a) (w 0xd6101869c8067 0x12e116834b09f9 0x1402069c329052d 0x1a72077c53b06c2)) (q (w 0xd5c15c40f583f6 0x3ee0db869a81f3 0x44e269822b09ed 0xf1203ec4bd00f9) (w 0x3a42af41318502 0x5f60f4869682bb 0x140a0c0c3610a09 0x105c0ba419989ca))) (q (q (w 0x6861a1871282eb 0x13f20a6c14d042d 0xa741e941ad8852 0x7160e0826a8367) (w 0x71e1cc82bf0735 0xa6a0e6c4e10dd5 0xd0c28141cf85f2 0x566276815883bb)) (q (w 0x183a0efc3570ead 0x22a0f7c3f507c2 0xa6418e4217818e 0x96e0de826a843b) (w 0x7b2136c2d90559 0xbe41a0426f88f6 0x9ce295850084e3 0x1872145c1bd06ed))))) (q (q (q (q (w 0x77c300429b8eae 0xa76275828883bf 0x140a02dc09d00b5 0x19400342ad8c96) (w 0xa36146871080cb 0x1aaa15bc0e10731 0x1bb215fc7110a9e 0x153a166c2810952)) (q (w 0xa3a16bc50308a2 0xb5c28042d385a6 0xafc167828c85af 0x14f40d58268851b) (w 0xa342d642bf8aaa 0x71c1a285a8851b 0x129c16b41c78732 0xc7604f82b8859f))) (q (q (w 0x153a01ec03d01d5 0xc9628185010892 0x1c6c1a0c2610731 0x99c0dd80ea869f) (w 0xd2c1a7436784ca 0x11ac3b443778296 0xaaa1c3c50d08de 0xdbc1bb439f8526)) (q (w 0xeb61b683d086ef 0xe6a1dfc2d90739 0xa342a7439b808e 0xcfc17e428d8d56) (w 0xcfe0de877685fb 0x8ec1e3c7150c51 0x16e17d805a879b 0x18a217dc2810d65)))) (q (q (q (w 0x52c31d43d18476 0x7741cc43e18c5a 0x23e04781f683bb 0xb321fdc2810c3d) (w 0xe4c1c78269026e 0xaae14082a70556 0x23a1c9c033000d 0x10c1cd408f8b9e)) (q (w 0x33e0f480ce8737 0xa360fb84af0519 0x121a022c04501d5 0xaf418444158362) (w 0x16e03d805a857b 0x16a03dc08f025d 0x3840ae405b83e2 0x38608d86f4811f))) (q (q (w 0x12c202dc06300b5 0xf1a031c1f70956 0x576035850f09b2 0xa3430b85c5078d) (w 0xa44031428d80d6 0xda414686330556 0x18b431c83fd02ba 0x10e2031c06b0c5e)) (q (w 0x1b7c3598285021a 0x180c03d8062821b 0x18c0be83d080c7 0x185c02d839280c7) (w 0xf84114822d0c52 0x16e31780630c76 0x16c3bf817d0c51 0xd0c047839880b7)))))) (q (q (q (q (q (w 0x105c21885030b92 0x13c423386df021a 0x3a40db826880c7 0xb1403281f680f7) (w 0xe442d381c280cb 0x18aa018c0470062 0x8140fc405b80b6 0x14e42ee408f80d6)) (q (w 0x57610284c6821b 0xae202dc08f00b5 0x23e0f8809d0dee 0x14320aec4b702b9) (w 0x1a7a0e1c4c3079e 0x16e02d81f180de 0xa3631282290c31 0x18c2155c6af0c6d))) (q (q (w 0x8043a2405b80b6 0xe7202dc05b0403 0x3a60748269008e 0x9a41ce818b0061) (w 0xade1b982b68723 0x52a1f0c3f10599 0xb443194431845a 0x110e1f8833c8873)) (q (w 0x143a02dc05b0c79 0xd0626b836d0682 0x1a222c3910a19 0x13c40af84578512) (w 0x116c281446b89ca 0xdcc261436586ca 0x70c1b9878688df 0xe720e1c40d04d2)))) (q (q (q (w 0xc3a16ec34905ba 0x108407d440d850a 0x1434237850e81f7 0x11f6272850088df) (w 0xc3c1ce82a10119 0x125e21484c2890f 0x1412258c05b0be5 0xd5c0e744c3889e)) (q (w 0x9a40e081c2839f 0x70e07386fa8383 0x1124286845f0925 0x131e0738269034a) (w 0x187c27dc3fd0261 0xbc1ca45358c46 0x14d422884928a83 0x6c40d287750802))) (q (q (w 0x143422f81ab05b2 0x9a416c84c709b2 0x16bc11884d901ce 0xadc1cc839d0446) (w 0x6ac0d8868d09e2 0x131e07382690376 0x13c419284e5024d 0x13543bc453580b6)) (q (w 0x152e2d8850f0a8f 0x152c28784d90461 0xc1c157454b89e2 0x162600f83fd0f36) (w 0x1da41fa82810679 0x151c28685890cce 0x152c1b9838f0abe 0x6ac0d8868d0a6a))))) (q (q (q (q (w 0xd0c07382690376 0xcf625884c70692 0x78c03c8543010d 0x101c01780950ea2) (w 0xdbc1d68769070e 0x160c2aa85770ad6 0x143407383730446 0x2560d88476805f)) (q (w 0x8c41c3c5b10b91 0xfd626c84d509ae 0x11de15b83910a1a 0xffc263c5910571) (w 0x1dd429ac4e5039e 0x89c0d486050a8f 0xdbc16d860908ee 0x13c41cc839d06d2))) (q (q (w 0x18c306454b84d2 0x132c26a85c1064a 0x184c288850f0316 0x22a2aac3490686) (w 0xc8410d80730712 0xb3c28684ad0316 0x13c430083f505ae 0x14d434d42cf84d2)) (q (w 0x1ec11381a90c0a 0xdcc1b78609059e 0xd0c1a4855506d2 0x120c02d83330a96) (w 0xcf41d6826904ce 0x86a167c4b101ce 0xcf61fa832188c2 0x131a224c4490925)))) (q (q (q (w 0x195c32284e5039e 0x143422f844908c3 0x6a43ba83cf07fe 0x9a40d2833d044e) (w 0x120c278826707c2 0xda434382b70266 0xb6c16c839906de 0x151c31442d9873a)) (q (w 0x9a423b82270352 0xb6c1b484f10d1a 0xe641b7865b073a 0x4cc1d682d901ce) (w 0xb6625880e7059e 0xfd21cac5770729 0xc7c32b444989e2 0xabc15483f10522))) (q (q (w 0x234045830700e6 0xe3c0c5821b0712 0x1aec286836906e6 0x99c1a484490a1e) (w 0x962039c0e704d2 0x27c3278225033a 0xd2434d80b90572 0x143c26a84cb068a)) (q (w 0x18c322419d83d2 0x140c21f85c1033a 0x143c26584d50b22 0xd141a484830a22) (w 0xef2031c3430d02 0x101c230828107e2 0xdcc1b4869b07fe 0xdcc1e7850d06de))))))) (q (q (q (q (q (q (w 0x89c0b781a900c6 0x16c199807300f6 0xd141a481330906 0x99c16782d90d02) (w 0x18e25880e704d2 0x1ce16b857b0d85 0x126c28184170785 0x1ee34086670996)) (q (w 0x18a427281cf0559 0xda432d868d044e 0xa0403d850f0d76 0x188c1a186810cce) (w 0xd0c03180730962 0xfd2031c2cf05b2 0x1502039c49d057a 0x7c3ba8231080e))) (q (q (w 0xafc2b585770afa 0x1cc28683910316 0x3a41d6826904ce 0xe641b7839d056e) (w 0x69c27f407b81ce 0xf8427281cf07fe 0x6a432c86470eea 0xdbc03d81b9044e)) (q (w 0x13c41cc839d06d2 0x5be073826904ce 0x191a0cec1c10e59 0x13840ce81b9044e) (w 0x140423e850509c6 0xeb40b783430692 0x153c073826704d2 0x1cf40e6858e82df)))) (q (q (q (w 0x7360dc8748833b 0x5bc335819d0c46 0x18e25880630a9e 0x9ac0e1801f0435) (w 0x16bc03c82310116 0x8ec29e82230aee 0xdbc02b823d047e 0x15d20b7c0e70732)) (q (w 0x9ac03c82310afa 0x5bc02080470116 0xe7402b823f0476 0x13c4073839906de) (w 0x12220b7c4b100c6 0x39c374813300b6 0x139418d419d8962 0x8c413541cf8a02))) (q (q (w 0x966111821b0b5e 0x94170801d0091 0x16bc2b2834900c2 0x232012c4f10462) (w 0x9641358025003a 0x73c2a78483033a 0x8fc11e816f0686 0x12c407380630476)) (q (w 0xf9c14a401d89e2 0x15e42de82a9055e 0x22c02f830700f2 0xe6c01f836f011a) (w 0x67412c801d008e 0x39c11e823f09e2 0x73c2a784830962 0x18c11d816f0686))))) (q (q (q (q (w 0x18a42358622803b 0x18c11d8235003a 0x128c095810e803b 0xa94012c30907a6) (w 0xecc00f82a1053e 0xe7416d8769028e 0x150c04585970a12 0x14f42bb80790de6)) (q (w 0x15ac02b839906de 0x1a1c073823f047a 0x12600e84b100c6 0x87c281814102e9) (w 0x51e1e884e503d2 0xd0c11a80610046 0x8fc11e85690ac2 0x26004846482df))) (q (q (w 0x8d40b7808d028e 0xd241a1823d047e 0xec0a3416f81ce 0x5bc1e6805d011a) (w 0x51e1a1823501ce 0x140c0a0841702f1 0xf4427281e9043e 0x8d4030802302df)) (q (w 0x234004816e82eb 0x6dc2b4856102ea 0x8d4073814704be 0xd241a1823d047e) (w 0x18c258801d0092 0x1261558616803b 0x6ac11185af0461 0x6bc018406389e2)))) (q (q (q (w 0x18c30086af0c22 0x39c1d6839d0d1a 0x7a427282090d8a 0xfc04640318e92) (w 0x1d2438f82b70062 0x14e4282403181ce 0x11da031c6370b1e 0x143c1b681bd05ba)) (q (w 0x39c134868d09b2 0x13843968062828f 0x51c024c04909c6 0xc6018862909e2) (w 0x51e27184e10b09 0x18040b7c0330ea5 0xf1c0de86c502eb 0x39c134862903d2))) (q (q (w 0x676019827e82f3 0x73c29c81790c42 0x11ba0bcc3430c52 0xd240bc804909b2) (w 0x12c400e8031068a 0xc421b80488063 0x1a018c01d0962 0x154024c617058a)) (q (w 0x5e6272864f0e2a 0xc411a823b0c52 0x73e08686368063 0x9a2086c10d0c21) (w 0x6c413442598372 0x1b14086829181ce 0xaa627281e9039a 0x138c270876100c5)))))) (q (q (q (q (q (w 0x99a031c1cf0c6e 0xaa431480e7044e 0xf641d58634839f 0x7cc02984c10c66) (w 0x44420b8481013e 0x2ac00381990a02 0x193c241871500aa 0x18c0f484e5043e)) (q (w 0x73c11a823b0c52 0x7600e84b10062 0xc62c784c30571 0x446019875303ed) (w 0x1c2a00ec01d0c61 0x80c3a141cf8772 0xadc22242a9806a 0x7a408885f08557))) (q (q (w 0xab60a585f5045a 0x702157c5ff01be 0x1ce4287842906da 0x39c3a08615099a) (w 0x1ec1a483f4857b 0xefc24a42bf899a 0xb3e1a58739082e 0x10043b482c10739)) (q (w 0x6ac0dd80e70e72 0xd2c287850d0e92 0xdcc11185af0462 0x6ec34682bf0a1e) (w 0xb6610487490356 0x1ec1188349005d 0x143c1b982230b5e 0xb3c323402f857e)))) (q (q (q (w 0x143422f802f0452 0x6ac16c80e7057e 0x1a343a481a50376 0xdb4155402f857a) (w 0x13341a5807b8a1e 0x39c01786150463 0xaae116868c805f 0xbc15582910c29)) (q (w 0x16c00e854d055e 0x8ec15685fe805f 0x14f42bb83368523 0x1741e642ad847e) (w 0x28c02b82ad0ece 0x13d2051c34b01ce 0x107427a42ad885a 0xeb4156869b055f))) (q (q (w 0x18ea15ec34b099a 0xe542e140a38146 0xaf4216841d0082 0x7da15fc3ad073a) (w 0x28c30142cf82ea 0x7c1fe813e8147 0xb6e218863a85b3 0x7401780a30521)) (q (w 0x15c42fd402f80b6 0xd0415b845f092e 0x1ce420b850d01d2 0x17c4266834b0296) (w 0x8c431d40a38bfe 0x28e09980a301ce 0x18ea074c4310bfd 0x28e05180e90556))))) (q (q (q (q (w 0xa9414f80250a85 0x1e404586f30542 0x14f42b585770b2e 0x15c073823d047e) (w 0x10438f808c804b 0x83c2018405004a 0x39c1ce82c1075a 0x1061a582be804b)) (q (w 0x1424020802507a1 0xd3c1bb80570386 0x8fc099814b0e72 0xd2c26680e7047a) (w 0x28c16d85f30c76 0x16c00e854d005e 0xbe3a98714804b 0x187a00ec01d0c75))) (q (q (w 0x7a417f811105a2 0x1d240dd81ab057a 0x18a428783730556 0x39c266868d0452) (w 0x7a41558203059e 0x9434682290c52 0x7cc283825d05fe 0x1a34114862903d2)) (q (w 0x96283825d0962 0xaf431b86910c65 0x12c16080168083 0x8fc11e8040802f) (w 0x8f400b861701ce 0x39c1ce83ad047e 0xe7416f86870696 0x12c401280e70696)))) (q (q (q (w 0x17e200bc50704ba 0x5c00e402585a2 0x5e283825d05fe 0x188a00ec1370e91) (w 0x6742fa404182de 0x16c07485f101be 0x12e278850704ba 0x8b40fb816f0c2d)) (q (w 0x1e61e881e90296 0x5d400ec01d0119 0x18a40f481f700ba 0x1e434682ab0452) (w 0x185a051c0e70406 0x17400e40df833a 0x4cc073825d048a 0x1040fb40a38146))) (q (q (w 0x28c03d404183d2 0x12c07380790556 0x974283805b0e8a 0x12e1a584cd002e) (w 0x18ca03cc44d0e75 0x2ac0bc80530236 0x7dc11a864f013e 0x80c31d860303d2)) (q (w 0x27e11d86290d4e 0x121a051c25d0961 0x177c18e40e981ce 0x1404281854f089e) (w 0x141c12e80e90686 0x7dc02e84e5046a 0x7a4051863b0c9e 0x5c025809f046a)))))))) (q (q (q (q (q (q (q (w 0x9204fc3d10a0e 0x1d4c0af85f10236 0x5c17f81e903ee 0x1d1410185ef0096) (w 0x9612e850700b6 0x163c3ac81570305 0x49c051c0b106ae 0xbfc3a985c50be2)) (q (w 0x9434f86290bfe 0x80c2f7804b013e 0x974283805b0e8a 0x174073801c804b) (w 0x2c6025863a803b 0x27c058874100c5 0xb740e04063804a 0x2c6287836d01ce))) (q (q (w 0x7dc086825902e9 0x185407381e909ca 0x27c10180630096 0xc2074c745004a) (w 0x184427084e30a72 0x185404f80b1021a 0x3a431484d90096 0x18c3a28203004a)) (q (w 0x97428384b0804b 0x4cc00e82448063 0xc412e850700b6 0x7600b809f004a) (w 0xcf2031c70b00f5 0xfd40e0850f06e6 0x2341c480630692 0x18e07383ad04d2)))) (q (q (q (w 0x1ce03d80730739 0x39c346816b04d1 0x39c133806300f7 0xc400e805d00c7) (w 0x2c600b804b013e 0xc9425282430c3d 0xd2418182d70892 0x1ec1d680730686)) (q (w 0x99c031805f00c2 0x39c0fb81e1095e 0x94018801d0c76 0x97400b804b013e) (w 0x5e31880b10a0e 0x19ca00ec0e30ad5 0xa040664025845a 0x12e08d81728063))) (q (q (w 0xc2a031c1b90645 0xd741a882b90c96 0xfb401840738d82 0x99c06083668063) (w 0x25c017407b8176 0x25e19f802f8c52 0x185c04b8229005d 0x13b415c4025804a)) (q (w 0xbe1a9835f011e 0x1c52012c0250c6d 0x8a4314808f82ea 0x18ec0128602812f) (w 0x17cc197815c804b 0x2ca012c025002e 0x18ca017c09d005e 0x37a04ec66905de))))) (q (q (q (q (w 0x18a404e809f845a 0x157a058c23b013b 0x172413480dd01c6 0x6f43ce84f5068e) (w 0x1334286846308d2 0x3a60ce861e819b 0x3a607484230199 0x18a407486790199)) (q (w 0x2c41cb822d0452 0x176427b4025804a 0x25a066c2ef099a 0x99204bc0cd045a) (w 0x9404b40cd890a 0x1782012c63b0c6e 0x37439f40978206 0xcbc10284c881d3))) (q (q (w 0x3aa086c0170be6 0x43401240eb8182 0x18cc1ee80de821b 0x7c1cf411187a2) (w 0x7bc31786350502 0x9400b81690c66 0x1dc2a84137821a 0x1b9c10a81030ad6)) (q (w 0x7c34886170362 0x8f411f863507d2 0x185c0d2807880ef 0x1dc17f841504ca) (w 0x1de00b81690c5e 0x1dc11686910c2d 0x1de0868025026e 0xa5c25b84cd07ad)))) (q (q (q (w 0x5a417f82d10222 0x42c09d4079802e 0x2ec2b581e7020e 0x1e403b40bb842a) (w 0x9631d8603004a 0x11f203bc2050d49 0x1dc2f9407986c2 0x1e1203bc017004a)) (q (w 0x13c417f836108fa 0xae2081c0810a76 0x13fc053833b0822 0x7a4327821f0a02) (w 0x41e11a83d109ca 0x1dc0128103002d 0x1de1b08784804b 0x72012c2a90049))) (q (q (w 0x38c34d401d81ba 0x42e1a682ac8207 0x18e2086c19d0c51 0x43430b4111804a) (w 0x1ee03d850e821b 0x135426b849d039d 0x52e10085f2826f 0x133428680cd09ed)) (q (w 0x576071841e819b 0x57e3cf83350d35 0x2c406682290139 0x3ec2d2409d8c6e) (w 0x99413383750316 0xd34266871b0a1a 0x17b2058c723068e 0xe3405882650316)))))) (q (q (q (q (q (w 0x2c6266850d002e 0x15b204ec09d0c75 0x192066c50f0f3e 0x1172032c4e503d2) (w 0x140c02980b70bbe 0xd84272806500d6 0x7a42f9874d01ee 0x5c11a823b0c52)) (q (w 0x34c1204065813a 0x2861ab80a081a7 0x77a0b4c4df04e5 0x14fc039416b85aa) (w 0xe099800280e7 0x220b7c0330e05 0x133409b40098076 0x3ee11680fa8077))) (q (q (w 0x3ea09bc3f10261 0x10c07540fb8352 0x17ca075c26704ca 0x105c052417582fa) (w 0x304022806b091e 0x1364287878f04d2 0x17cc314836107f2 0x19404e80250c72)) (q (w 0x6f400b838d0906 0x17cc100860302ea 0x196241809c808b 0x166067805905f9) (w 0x18cc338804d03ed 0xd843a6871300a6 0x44400b8483046a 0x13603284e503d2)))) (q (q (q (w 0x194278803b0199 0x1140ae8017071a 0x7a4026867d008b 0xf441438044809b) (w 0x10b41de4045809a 0x1962cd85e6809b 0x602052c70f0621 0x9431640c188a2)) (q (w 0x1a40034025805a 0x336169831480d3 0x18da067c4530309 0x1a343184111872e) (w 0x96012863882eb 0x25631980950c2d 0x16ea0bcc4110449 0x1a5403880b705a6))) (q (q (w 0x606040828282fb 0xe4a0c1c6b70c75 0x17cc1e886170e3a 0x7020c1c1830383) (w 0x18cc0c1863b045a 0x16c00b85f68307 0xae202dc50704ba 0xd4c1af86170e66)) (q (w 0xd0c11a8723045a 0x18ec1e881e907a2 0x41a0c1c05b0306 0x16c02286370a7e) (w 0x2c2083c62d0306 0x1ee266804500f6 0x1ac019802f000d 0x3dc30b82290c52))))) (q (q (q (q (w 0xe3431d841500f6 0x1ee1a380c8805f 0x185c3be80790c51 0x18dc29f83610ed6) (w 0x14fc06040b1808a 0x16c058802e8183 0x804301402f8be6 0x18b4083802f0be6)) (q (w 0x16e0198616805f 0x2c6146822d0d9d 0x90c1e085450779 0x13cc0f540c980f6) (w 0x187c1fd830f07e2 0x94180871500ba 0x5e2083c22d033a 0x41c31d417989da))) (q (q (w 0x1e429f8636820f 0x41c0c1c017008a 0x41c1148628820f 0x1cc31b41078c76) (w 0x1ce0228017020e 0x12a03cc53f00f1 0x1d3410f81a70282 0x66411a84170bbe)) (q (w 0x18440d8836104ca 0x1e40f484e50c42 0x1cc00b8045033a 0x13c404080768097) (w 0x12e00b82ff0096 0xc8203bc03b0d45 0x1e6060861909b2 0x18a40f181450da9)))) (q (q (q (w 0x13c400e80770a86 0xe3431b80790352 0x4cc133804301ba 0xf441328045002e) (w 0x12e03981830096 0x8fc02286e90435 0x9ac046803f047a 0x12fc0c0407980e6)) (q (w 0xf02060c05d004a 0x30403c41078486 0x30610a808e80f3 0x21403a83fd0175) (w 0x23c371823f004a 0x142c3d782f1094a 0x88c20184010ba6 0x8f411f838d0d36))) (q (q (w 0xd1c36c84cd0182 0x18ec0398723069a 0x5c025820900f2 0x26c36c40798e3e) (w 0x6dc30a80858e46 0x12c039826b0e0a 0x53a047c23d047e 0x5ec0bb81150812)) (q (w 0x4e408486c68137 0x10d41f9811b02e2 0xf2a04dc09b0802 0x400880890d5a) (w 0x604d80230012 0x142c00087ad0585 0x164c2b1803b076a 0x45416c40018b3a))))))) (q (q (q (q (q (w 0x185400e80010a86 0x1cc00b838d008a 0x8fc10480250096 0x23c13180e3047a) (w 0x8fc039808500f2 0x1e404780e3047a 0x74435e827e8003 0x18ec36c84170c2e)) (q (w 0x12c000809d00e6 0x40c07d826a8003 0x10841a3834d0013 0x8f411f80730e46) (w 0x6025863b0002 0xd340c584010d35 0x1c8c36c850d068e 0x3741328043099a))) (q (q (w 0x1cc000801184ce 0xf44000c04b0c76 0x4603980110077 0x15fc0f183390425) (w 0x7402f80610aae 0x143c0c5807701d2 0xe3432484d90a1a 0x10c000804b002e)) (q (w 0xec13380dd04ca 0x6b2000c01100e6 0x43c33d4011869a 0x14da00bc119093e) (w 0x46401f821b0022 0x7638f826b011a 0x400e8149048d 0x1c7c2c0871f0412)))) (q (q (q (w 0xee29886c8803b 0x7401fc18904d5 0x18c40f6862e803b 0x4040b0863d0c6e) (w 0x7a410f85c30aae 0x17c030842102ca 0x21c1a6834b0232 0x116275863c8087)) (q (w 0x31c06586d70085 0x1141048235048e 0x11cc15181b28087 0x5c2cc85e50256) (w 0x21c02b82b30016 0x91c39480c70116 0x126c219816d02ce 0x108402184f909fa))) (q (q (w 0x6dc0d882090232 0x9ac00e80010372 0xaa43054017807e 0xfe21984fc803b) (w 0x5dc0b9800f0045 0x8e1628456801f 0x5bc05a8055000d 0xae4019835f0052)) (q (w 0x13b427786630c4e 0xd3401f402989d6 0x3c21586368067 0x46421085c90ace) (w 0x14cc20982b90576 0x5041c086c90a4e 0x12f40f4874d043e 0x18bc11a8631007f))))) (q (q (q (q (w 0x5c13180e701c6 0xc32021c0010c7a 0x10bc04186330e56 0xde400786d7082e) (w 0x16a42e485d10ace 0xcc210811905e2 0x39c07180dd0002 0x40218247031a)) (q (w 0x98c07180dd0412 0x3e0008045002e 0x430b80290045 0x5c00780db01ce) (w 0x8b4024400f846a 0x5e11a800f0512 0x5c275819d0c4d 0x3e000800f045a))) (q (q (w 0x5e23d83190c69 0x134c00b81050c6d 0x9c06740178452 0x11e40e480370572) (w 0x108c0b1402388fe 0x8c31b84f7082e 0x8a431780170c2e 0x19541b4838309a6)) (q (w 0xec29885210a3e 0x18c200bc001096a 0x134c1148029802a 0x18e411a80170077) (w 0x18f200bc00f0c52 0x5e00b80438002 0x106c29b818f0d35 0x18a2024c0110232)))) (q (q (q (w 0x12431b404b801e 0x12c11482370472 0x15611a86c90a66 0x8a004c4210011) (w 0x148428f86550706 0x36401b40238a66 0x54405680270572 0x2a4003807f02ae)) (q (w 0x7dc076817f030a 0x50c02bc1d10af6 0x2430b80230956 0x105c1a680490c6e) (w 0x8e408c84f709f2 0x12c11484d3046e 0x8d412e808100aa 0x137200bc017097e))) (w 0x13e43948047099e 0xd2c1ce87890232 0x2381ce 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,69824693149721),(1,66498742336049359281397801),(2,481942341511651369),(4,2535524052635519091091694244053017),(7,6899645280254400389145),(8,563012081533165628),(10,563017030140862524),(11,631424986200867684378298802201),(14,136904230830120),(16,1974465),(17,309514329408709982977106624537),(18,8523808833),(20,1008875044195704892),(21,140754468741246),(22,213),(23,1026937271796375576),(24,563012082606972964),(25,562996687833366573),(26,16711491747),(29,1008875041712513083),(30,3541982045879048273929),(31,2843685332568473958998548311511165849504686096),(32,136351992184876),(33,139643681513497),(34,16845856894),(37,4612068860134070632473),(38,4612154448320548937796),(41,1139536614571851963),(43,4888645090188568687229276058362008),(44,9335160504467339042971),(45,12550692908),(49,4169459613798752591917),(50,3006759),(51,3837377677625947004933),(52,14295695522),(61,68725584339012),(62,77380661308242536896708760),(74,1026915277402873864),(75,88859885123836129285840904),(79,102812726337597),(80,139103590637741),(81,1139532213370773653),(82,120960776315028),(83,140754468946125),(87,140204713124045),(88,1135009372222005309),(94,4612235519711112863829),(97,499956736397221924),(98,141303418986592),(100,2535558722513143396163460540809220),(102,8412706208291128246413),(105,136905372737735),(111,1531948),(112,508962288934690857),(114,3322983918296477800260832206160638402688786466),(117,29017724844893169674207256),(118,147),(119,139105000169697),(120,15100919969),(122,12953395363),(124,139103926198476),(125,37782252619199738525622302),(130,563017031214399533),(131,257522056869060610790890029060),(133,563017030409297997),(134,475180),(136,1080899648858062889),(137,68726724976685),(140,68725584339004),(145,3984965149814021595204),(147,8117522257817988202537),(151,1507481),(152,486445941139349540),(155,544994935318421540),(158,486444291267928105),(163,16980599005),(165,1384472),(166,49516217559421186162194378247150780442),(172,1085496718316232877),(174,508942496181723153),(175,2150170652287019151859979508678672),(180,140204713058524),(181,9335119975916029444136),(186,1008842054820134937),(188,1067482316853887130),(190,125359091261600),(201,9445818439364708245664),(203,120960574849172),(205,12819243169),(208,139104999022685),(226,508942496047562769),(227,14499618276828831719456),(228,132503030833310),(229,106114751733918),(230,4169401045560502624281),(233,1067470223769706644),(236,9445602261633785397393),(238,9335178530952758149152),(245,486445941139349524),(246,9408965510005838848215),(248,1745049),(256,1384601),(264,4612172464368527114300),(267,283744370790965256),(268,9445818464105129156753),(269,33851730937318615227285520),(270,9076834034239682568402),(281,508965588745084976),(289,3726688208735562776580),(290,1116998271979683988),(291,4648863265240255807504),(292,106115691405456),(293,12953526392),(301,508942496047636512),(310,114905944997896),(311,9408965510005369086167),(312,9224371956933029716122),(324,137451705688211),(325,508967237542486057),(333,76473302856242410617045036),(334,140200484757651),(343,563017030812082268),(344,486447590608248900),(345,222658218901580),(346,1220692),(355,77380144799411771899748512),(356,16912957563),(357,544994935318421524),(358,468429892758446116),(360,1876180),(361,15302434957),(366,508960089911697440),(369,141300197212256),(373,59380540940373),(381,544992186539352100),(386,3837377677628765667349),(396,56631157776469),(401,4169459613798752452653),(426,563003285440069652),(434,139104999809197),(437,32040113316027771239383056),(440,62128917299292),(447,216056316706820),(451,174279707279436),(475,69826371108955),(488,102263104741439),(490,572019281996062758),(494,572025878931316781),(496,544991086423744548),(497,486445391383207977),(498,131956831363177),(517,314470925933356873232188555280),(518,454914145604182036),(525,68727060914236),(540,1736804),(541,468396903785332761),(545,544996584988647492),(554,105564391800953),(566,62128917299232),(568,2292182186669900712834933358534660),(574,140754468700347),(596,31435797966661147397750805),(601,140202431144114),(602,16712130686),(604,4612172464368527310916),(610,118781131209727867397775396),(637,4464598510128509296676),(657,1153061708313116862),(658,4612122919273994133529),(667,309519165296505424576520790046),(681,213862125879372),(684,140204444491991),(685,220459195646028),(686,14462814860124271362078),(687,224853215133712),(693,215507366297616),(695,69827377856604),(697,14295572633),(701,132504909881513),(707,1581225),(711,16980459741),(720,3285291),(724,216061149134924),(725,436883800551792660),(729,563012080190840877),(730,486445941138989091),(735,132504104607902),(742,9445872497404179644460),(743,179),(749,549497985189953586),(750,140754468946161),(757,508962289739997225),(805,139104396091610),(807,139100973129882),(814,140754468946013),(823,508942496182009901),(824,131956697145449),(826,68726725025851),(827,68726724984891),(829,3911115109376611991556),(831,105565935583377),(833,9076798003793328914582),(836,140754200477865),(837,77380144799411771899379857),(838,436884902144081945),(839,1153054011597389873),(841,9445818439365110898848),(844,15705317597),(845,3911115109377417396240),(847,148),(848,101715093749800),(854,47834460618772),(860,16980418733),(868,9445881521098324631742),(869,9408979025751650787518),(870,140200551866512),(872,1130524467246309524),(873,4685981960860727042128),(875,51682885672982),(876,69827377856572),(877,4169450606599229415441),(879,544994935452770340),(880,563017031214735420),(885,1153060609606901933),(887,55531176370196),(888,3837377677627759034388),(889,436884899660742676),(892,16980598910),(893,62128917282848),(895,508963939007627272),(899,508942496047669280),(900,106114751766686),(903,1728660),(905,139104999932013),(906,1532052),(907,1148555359436816562),(908,140203907670214),(909,69827377741886),(914,508966138500882480),(915,67626139820100),(916,563000536661000252),(918,9335119983066211024940),(919,1745083),(920,17114816716),(928,4169401045560502591513),(929,1507490),(930,184),(931,140754200232129),(934,120409275457714),(938,1507349),(940,139104127500461),(941,2056340),(949,1153060609002799277),(950,140754468700379),(961,53332421550100),(964,436884902009765913),(967,69826572148783),(969,69825498406943),(977,141304224292960),(978,292766965087723561),(980,292766965087592473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2331633,get4 s2331633 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2331633 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x18f400b803b0095 0x1a3c13540178002 0x18dc17484f7082e 0x11e301825b0a62) (w 0x12631a83690631 0x34c17487190752 0x1a6a02ac5310c6e 0x38c02a81190836)) (q (w 0x18bc1af804701b6 0x129c29886890ab2 0x8e411b82290996 0x139c27482b90576) (w 0x132c31c8029002e 0x3c3148229002e 0x3c41af868a8053 0xea423f80f0808f))) (q (q (w 0xca403e40558a46 0xba41af805480c3 0x18bc18c836900ab 0x34c38c863500c2) (w 0x18604082b90c6e 0x1ce30b81c90929 0x2420b83830a26 0xba408c84f700aa)) (q (w 0x8dc11c82b90576 0x8d429986290452 0x139c27484cb001e 0x81a004c637002e) (w 0x5405887450af6 0x13c412e87310c86 0x20401d84bf0996 0x240148017001e)))) (q (q (q (w 0x8dc11c8022802b 0x54323865f0452 0xf22004c00f0012 0x18cc2d9861708b2) (w 0x12c11486e10572 0x5c27384e90996 0x26000863d0012 0x3e06380cb0dad)) (q (w 0x5626f84eb0c91 0x103200bc4790571 0x11e42c740238692 0xa6295851f02d2) (w 0x18ea01dc0e70c61 0x19741cc40098012 0x4e2025c52106d2 0x12a03bc3ef0236))) (q (q (w 0x18dc318852b01ce 0x437c86cb097a 0x1c1c30b404b846a 0x1e203ec45b00f3) (w 0x12cc15c4079888e 0x39c281807d00f2 0x1bea03cc6cb0c62 0x18c407380790686)) (q (w 0x19c203cc5cf0d96 0x1be403c407d8d72 0x2411a804b0002 0x1e6296802a8097) (w 0x712025c04b0c5d 0x103c2c7407f81c6 0xaa041c50109fe 0x20c291402b8002))))) (q (q (q (q (w 0x39c32e839906d2 0x21600086f90c62 0x18da015c2350056 0x16432740878a56) (w 0x1ab4006837e80b3 0x1c02e8101011a 0x1bca006c0ed03ee 0x7dc006805d00ea)) (q (w 0x1e240c4856b0b9e 0x3c296863101ce 0x36015808700fe 0x71a015c0830a3d) (w 0x34004407586d6 0x654245400d8096 0x19c401c85ab048e 0x56c0298713006e))) (q (q (w 0x7dc02e80070156 0x2640f4874d043e 0x12e31b82350c9e 0x14a429586390c62) (w 0x1be412f829d0056 0x8d4006800900f2 0x6841ce40538002 0x11b203fc2e50db6)) (q (w 0x18a2041c78306f6 0x12f4317405380a6 0x174041405380a6 0x1fc0fb855f0bae) (w 0x18dc294863900fa 0x18c425e80290056 0x437c86170c5e 0x8dc11c85cf046a)))) (q (q (q (w 0x1e41308053044e 0xa6000800d0012 0xae25a85290055 0x18e2029c52b0bb9) (w 0x8d400486f90056 0x1e4318402b8002 0x212044c0010107 0x403c8235010e)) (q (w 0x15ac1198074810b 0x129430b807d00fe 0x834113820b046e 0x437c825f0c52) (w 0x120c007800905e2 0x34130802905ba 0x22418b82ff00b2 0xa411a802b010a))) (q (q (w 0xa7402540598012 0x224042848304be 0x2400082350df2 0x12e314800d0056) (w 0xec403f80750ad5 0x8dc252863507ca 0x12ec025820d0416 0x21424182dd00b2)) (q (w 0x984015800f0112 0x2437c802905e2 0x431e8001001a 0x3605581f68013) (w 0x3e019811901f5 0x4600881190a6d 0x148431883690a49 0xfa014c4bd0d92)))))) (q (q (q (q (q (w 0x1c0aa86170372 0x18dc0cf80370072 0x18c41c085330a4e 0x88404c8289043e) (w 0x1a3401484bd03d2 0xa6004863b0c5e 0x1a2c1a98047002d 0xd7c163401781e2)) (q (w 0x18dc33780de8057 0xe0428e80170067 0x1b340ba862f097a 0xca00bc2530012) (w 0x1a32019c5330012 0x240ba40398012 0x1a6413882b8807f 0xe0428e84790056))) (q (q (w 0x19fc01b4047897a 0x11c36481a301a2 0x44323853303da 0x99c13280db01ba) (w 0x192432080390c86 0xfa023c00904ba 0x11c01480170066 0x191c299802a802f)) (q (w 0x46406d80dd0a6e 0x190c1c0826704ca 0x1cc434686410576 0x2400b84eb002a) (w 0x5e364862e802b 0xac14c86830571 0x4431b826f08f2 0x3c405c80d504ca)))) (q (q (q (w 0xe0428e81a304ae 0x97400b862f097a 0x5e00a82090012 0xa631b86e10871) (w 0x18bc15c838100aa 0x13a400a84d305fe 0x1252019c01709ce 0x11e01582e90336)) (q (w 0xae427b84170052 0x139c01985150a2e 0x134c17f801709d2 0x243468631002a) (w 0x1ea400840178c76 0x14cc31b800904ca 0x54004868d0c62 0xe9a00ac63b002e))) (q (q (w 0x15c01b80d70662 0x61c0c285cf004e 0xd0c00186030436 0xb2427b84f9082e) (w 0x18dc30b853301be 0x6943188011001e 0x36c06e80e301ce 0x20431c826704ca)) (q (w 0x5418b800905fe 0x1a24301400f8c76 0x4600084b50a62 0x4600880390039) (w 0x5e00084b50d11 0x122008c011001d 0xea200ec0d30e32 0xac15c835304da))))) (q (q (q (q (w 0x147423c847f01e2 0x114c2258094804f 0xae40308515008e 0x7401384e909ce) (w 0x18d400f829307d2 0x12d424180d30e32 0x2408885310002 0xfc00a8011001e)) (q (w 0x4608b837e801f 0xfc0008079001d 0x56199821c801f 0x27c007c00f0085) (w 0x18ec00782290c52 0x19840e6866a803b 0x2403c80530082 0x7e00e80010df2))) (q (q (w 0xbe41c287170029 0x1c05185030eb2 0x5625e80ed03ee 0x5402e86ef0cb5) (w 0x1ae433385cf03ee 0x18a4113862300f2 0x3c17f8081003e 0x56000801d0df2)) (q (w 0x7400a8529002d 0xae40068178802f 0xd5c27f80af03d2 0x14a400086f90a02) (w 0x1882006c01d002a 0x1d043ac872d087e 0x18a4113816b0536 0x2bc00b8009001a)))) (q (q (q (w 0x14041ab80ef09fe 0x437c800f0a52 0x18da006c01d002a 0x7400086f900a6) (w 0x9a40dc8616801f 0x20c00e40158012 0x57c0ee40178002 0x437c83ff088e)) (q (w 0x105c0f58632803f 0xae405083570a06 0x7dc02e801f00fa 0x57400086f906ca) (w 0xb740048269035e 0x5c2e78483002a 0xec006800f003a 0x10c000801d00f2))) (q (q (w 0x2605f82168003 0x194c30d822b0c7d 0x46c303400d8162 0x19da007c64d0c36) (w 0x194c30d863f085e 0x6d403b40158c9a 0x7621784f4802f 0xa3a00fc4cf055d)) (q (w 0xa6189802783a6 0xf2015c7590c35 0x4e409f80bf0322 0x9f41e2403384ca) (w 0x8b421782108073 0xf611581048077 0xfe17281bf091d 0x11d201ec4d30079))))))) (q (q (q (q (q (q (w 0xfac246404180ca 0x11e2d7822e8087 0x18d2024c06f0629 0xf6c31a404b88f6) (w 0x15625d863480a7 0x18da02bc1590c69 0x16631580218042 0x14a02dc05b0c51)) (q (w 0x12c28e4053824a 0x18611686d880bb 0x18c2032c0fd0c61 0x152431840758656) (w 0x1e6296863080ef 0x18c203ec53f0c61 0xcb4318407f86b2 0x2161b086308107))) (q (q (w 0x18c2043c0f70c61 0x14cc318408986b6 0x2361c086308117 0x18c2047c37d0c61) (w 0xe8431840958706 0x27617686308137 0x18c204fc3a30c61 0xc9c31840a1874a)) (q (w 0x2a61a886308147 0x18c2055c3530c61 0x3fc31840ad81e6 0x2c61d48630815f) (w 0x5205ac38d0a9d 0x1fc280400d801a 0x1fe00085f2802b 0xda02ec05500b9)))) (q (q (q (w 0x123a05cc0ad015e 0x6d409f83c50542 0x72a05dc4270236 0x7ec13a8277015a) (w 0x2ee1f580ba815b 0x64a02ec08f00b9 0x82400140bf818a 0x31e2d4855c8183)) (q (w 0x10ea067c09d0161 0x16fc13c40d187fa 0x2c009813a81a7 0xbd402680c88017) (w 0x4017404d8942 0x28605080b6805f 0xc2417a82f30cf5 0x35e1b683b681ab))) (q (q (w 0x7206cc1fd0e89 0x185a00ec4cd0696 0xd3412140db83aa 0x1dac30b40dd80be) (w 0xa14393810a81bf 0x3a610c861681c7 0x185a076c1b50645 0xdb41b840bf817e)) (q (w 0x3c60a9861681df 0x31e07580cb018d 0xd52064c2810191 0x185a065c34b0952) (w 0x114c30b40eb88a2 0x3de220861681e7 0x185a07dc1850c2d 0x1c2430b40fd83ae))))) (q (q (q (q (w 0x406349861681ff 0x32007c165001d 0x15c30b400d82ca 0x1384375861680af) (w 0x416016862c8207 0x18ac03fc07f0c59 0x1d1410281ff0213 0xfcc064410f805a)) (q (w 0x3ce07982b88193 0x13fc270858f01bd 0x2434d40df81d6 0x4d420c84250816) (w 0x4a402186d3037e 0x119c1ea82df01ae 0xe1c117400987be 0x35e26d85da8087))) (q (q (w 0x3ae1f5875503d5 0x142da80410259 0x109c08d80170186 0xc2408e804c800b) (w 0x18f200bc34b0196 0x94328404180ba 0x192c0428504809b 0x2a43b6405d80fa)) (q (w 0x18e202ec07d00ba 0xd14077407d821e 0x236046863c8153 0x12045c08b0c79) (w 0x16031811b0dbe 0x17f2031c0790c79 0x23c31e4079821e 0x1260418048811f)))) (q (q (q (w 0x1432017c02f0c59 0xfbc07640c3899a 0x3b61fb86fe8197 0x18f2071c34d01c5) (w 0x14a431e405580aa 0x446297863c81df 0x18f208ac52b0c79 0x12c31e41258a36)) (q (w 0x4a623f863c8097 0x18f2095c5190c79 0x93c31e4135849a 0x4ee128863c8273) (w 0x18f209fc2550c79 0x25431e414184a6 0x50e291863c812b 0xe2a0a2c51f0c79))) (q (q (w 0x141c05a41498a0e 0x3de07b8072816b 0xc520a7c45f0285 0xda0a8c06d0112) (w 0x9ea09cc13b0272 0x4328415380ca 0xae203cc10f00f2 0x54a055c2d50156)) (q (w 0x54e06281fb03b6 0x105c1a181230c59 0x554140862c82ab 0x18cc03e83f10112) (w 0x55421e80aa82ab 0x124404f84928157 0x2ac24c409f8156 0x55e16980b682ab)))))) (q (q (q (q (q (w 0x2920acc08902f9 0xf420adc0710112 0x3ea0aec02f0e5e 0x65c38782d3004e) (w 0x1a341348227034a 0x39c017807106c6 0xa60388028804f 0xbdc280864b0169)) (q (w 0x12fc12e8029095a 0xa60178363004a 0x7d4189809102ad 0x140c25784ad0da2) (w 0x18a401385f30052 0x9e017807106c6 0xc4c18882d30141 0xd8c3ad80150e1e))) (q (q (w 0x1c54017802700e2 0x18ec0ae802f00e2 0x9e0ab8150802b 0x28c03280cd016d) (w 0x3c410f40298112 0x28e04c82208143 0x282066c11501bd 0x28a050c0450282)) (q (w 0x762051c045027e 0x7a405040df815e 0x26403280d28143 0x2c4055849481a7) (w 0x39e04285008157 0x224041806d004d 0xce019826a804f 0x10a013c0270c59)))) (q (q (q (w 0x7c14284d109a6 0xda00fc4b909ea 0x1a01bc0a10146 0x19d4064804f00b6) (w 0xc408e842301c6 0x1f431586370c66 0x10407482b8800f 0x7a40228057006e)) (q (w 0x1262018c04b0116 0x7a401b809d01fa 0x14436b40378116 0xa9c0838295018e) (w 0x6ec09682e70016 0x16542e580330356 0xc242d484f30b72 0x1ec1e08305075e))) (q (q (w 0x20414082fb0de2 0x13ec216841d07e6 0x18a2005c4830c66 0x18cc17586750062) (w 0x1e94049814c8063 0x19ec05985a303ca 0x1ca408c83430566 0xdc31482c90452)) (q (w 0x105c20e842d0776 0x2c08e81170062 0x18cc278808700d6 0x1e315807d000e) (w 0xebc2a9858d0241 0xf141de82b10026 0x2e14083f10596 0x56a003c0070c05))))) (q (q (q (q (w 0x1e003862d0106 0x1c1f882810075 0x9c319862b00fa 0x18c0734007810e) (w 0x109406a40138df2 0x1c009863a804f 0x1c40878244800f 0x4e00380790c5a)) (q (w 0x4a00fc01f09f9 0x342003c00708aa 0x122009c29700a6 0x1a840fc40318072) (w 0xd34005403380d6 0xa041f8812300f6 0xef408f80dc8017 0x1ec09b82cb0246))) (q (q (w 0xde14083f1085e 0x1a006c7150019 0xb4315807f0402 0x1c0328158800f) (w 0x1c12587448073 0x10605c82788077 0x10bc08d80890061 0x122c04a814e8063)) (q (w 0x1a021c1a501fe 0x19413c404981b2 0x12602485f2809f 0x18b40018343003d) (w 0x2bc09a825d0072 0x108c1f980070272 0xec02480810c66 0xb8c021804e80a3)))) (q (q (q (w 0x14431983f3000e 0x10e31984230076 0x14607480f70571 0x14e04e808f024a) (w 0x14c02bc1550161 0x3fc0578637013a 0x1c171813b0272 0x1cc07b80f280a7)) (q (w 0x26c31b805b8252 0x23c07f82790172 0x18da031c2e3012a 0x36c31b406d8252) (w 0x50c03680b904f2 0x1c171805300c6 0x2c31640438086 0x2e31984230072))) (q (q (w 0x4e4092809d00a1 0xe6047809505c6 0xb8c05c809b00b5 0xe413c808f012a) (w 0x2c31b80db05c6 0x27402b4039800e 0x1c1718139015e 0x50c094804080a3)) (q (w 0x18dc06d803900a2 0x1c17180430016 0x4d4314400b8076 0x18a201cc42f0226) (w 0x117c01c8145008a 0x1b7c02a81130196 0xe608d842f05c6 0x46c21783e30025)))))))) (q (q (q (q (q (q (w 0x10604681250256 0x27402585bf0155 0x2bc02083e30c6e 0x10bc171813b0272) (w 0x12c00940418072 0x23431b83e300aa 0x1c01c811b085e 0xe431b40138c66)) (q (w 0x12a01cc0070c66 0x4c0a1803907c6 0x1c020842f05c6 0x2c024803b0c66) (w 0x37a005c63b0c06 0x1c171813903f6 0x2c17180ad0016 0xb8c073400b800e))) (q (q (w 0x1e00586f9000e 0x1f41f98281002d 0x18ec319862d000e 0x244097400b8c06) (w 0x29418982d3016e 0x2a009c06f0e1e 0x412005c5f303e2 0x2c31580018002)) (q (w 0x3bc08a866a8017 0xfcc20b8724802f 0x45c0134039837a 0xa2c07684430032) (w 0xfcc14082cd027a 0x1be401c85030686 0x18dc3158633000e 0x6603e800b019a)))) (q (q (q (w 0xd8c03880130489 0x2c00c862d021e 0x662f586328027 0x18da013c0070026) (w 0x140427f83570c96 0x2c01386f9002e 0xfcc2138004802f 0x14041a183e0800b)) (q (w 0x1be43168637022a 0x140408a8636804f 0x5c002802706c6 0x4c08d862b0df2) (w 0xaa002c00b0c66 0x2e28084ff06ae 0x40a580050c05 0x161c30140018c56))) (q (q (w 0x2009c001000b 0x6400940178042 0x3e2013c007002e 0x1be428080a70206) (w 0x18ec00080270222 0xad41a5801e8057 0x1a7c12e83f30846 0xac0008027002e)) (q (w 0x1c03e80130c66 0x1e00e86328003 0x4e000801500b1 0x32003c001000e) (w 0x1c431984f107ba 0x36009862d0002 0x1c42fb4007800e 0x3642f9401380d6))))) (q (q (q (q (w 0x1e0108006802f 0x7600083dd0c65 0x18dc003805d0c75 0xbfc0178032803f) (w 0x15cc31640278002 0x18b2013c133004e 0x3c30381310062 0x17cc01383f1003a)) (q (w 0x10bc0038001009a 0x3e0878633003e 0x3c08780d90bf9 0x3c0038152803b) (w 0xae06c800e804f 0x2641248149019d 0xc4c2fa82f701a6 0x2cc27b82d30456))) (q (q (w 0x4c0448029016e 0x4c431684cd00ca 0x17bc08d83f30002 0x10bc00e80270056) (w 0x3c0628633003e 0xdc3194007800e 0x40268007003e 0x18dc010800d021e)) (q (w 0x7fc01a8742800f 0x180c31c80250c56 0x1c00c800d8002 0x1d4070862c801f) (w 0x18ac00780770e8e 0x3431c8001004a 0x18b2006c0070c66 0x3e0fd80f500d2)))) (q (q (q (w 0x4e00080150c55 0x109c0fd80eb001d 0x3e0068633000e 0x18cc05d80130c06) (w 0x18aa009c007001a 0x18fa00ac001005e 0x54030803d0e5e 0x4c0038633084e)) (q (w 0x2ec301800f0002 0x1e3198007001a 0x422006c2490201 0xb401786070402) (w 0x18ea007c001000a 0x3c0168127010a 0x1e8c042847c8027 0x4e06c80130c76))) (q (q (w 0x156a00cc02f00b1 0x431985a101ca 0x760038047000e 0xd1c00e80d90181) (w 0x1b842b785b50686 0x194016802f0846 0x18cc00783f30216 0x760098001099a)) (q (w 0x8d4061845f013d 0x18dc06d80c5009e 0x194003802d0006 0x740098001001e) (w 0x7f405f86368007 0x1c032801d0006 0x117c1b480aa8007 0x8d404e80c30e36)))))) (q (q (q (w 0x36c0628279001a 0x18dc0008065000e 0x54001801d0026 0x18e4016862d005a) (w 0xbfc00c4003821e 0x431984cd017a 0x5c315400d8006 0x3e00082ff005e)) (q (w 0x432008c0110989 0x6fc04b4013800e 0x562ca856b0036 0xfc06b80230d35) (w 0x11c417a805f03ca 0x542628011022e 0x2a4033878f0f26 0xc1f5800f0012))) (q (q (w 0x4c000807d0c66 0x51c0054005800a 0x1432980b50b9a 0x3417f802f000e) (w 0x1f40018483097e 0x417f80190002 0x1682d1020a 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h14 h27 h28 h44 h58 h59 h64 h66 h82 h90 h91 h94 h100 h113 h116 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u3 := (R (R Z3905 u27 27) u91 91)
  have u67 := (R (R Z3906 u27 27) u91 91)
  have u78 := (R (R (R Z3963 u14 14) u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u36 := (R (R (R Z4038 u27 27) u91 91) u100 100)
  have u39 := (R (R Z4039 u27 27) u91 91)
  have u103 := (R (R Z4040 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2331633 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u90 Z1434 90),(R u37 Z2703 37),Z3980⟩,⟨Z546,(R u36 Z1726 36),(R Z2856 u103 103),Z546⟩,⟨Z811,Z2122,(R (R Z3207 u94 94) u122 122),Z811⟩,⟨(R Z1126 u94 94),Z2414,Z3445,(R Z1126 u94 94)⟩⟩,⟨⟨Z247,(R Z1496 u94 94),Z2762,Z4013⟩,⟨Z644,(R u36 Z1831 36),(R u57 Z2926 57),Z644⟩,⟨(R Z885 u26 26),Z2219,Z3260,(R Z885 u26 26)⟩,⟨(R u71 Z1172 71),Z2470,Z3522,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z341 7),Z1568,Z2783,Z4057⟩,⟨(R u7 Z714 7),(R u37 Z1908 37),Z3085,(R u7 Z714 7)⟩,⟨Z1023,Z2325,Z3305,Z1023⟩,⟨Z1202,(R (R Z2565 u58 58) u178 178),Z3663,Z1202⟩⟩,⟨⟨Z455,Z1609,Z2807,Z4150⟩,⟨Z768,(R u36 Z2029 36),(R u121 Z3136 121),Z768⟩,⟨(R Z1072 u69 69),(R u78 Z2371 78),Z3372,(R Z1072 u69 69)⟩,⟨Z1235,(R u36 Z2650 36),Z3821,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1447,(R u37 Z2716 37),Z3991⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1732,(R (R Z2880 u64 64) u184 184),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨(R u1 Z823 1),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3231,(R u1 Z823 1)⟩,⟨(R u7 Z1137 7),(R Z2432 u103 103),Z3470,(R u7 Z1137 7)⟩⟩,⟨⟨(R u78 Z293 78),Z1504,Z2767,(R (R Z4034 u27 27) u91 91)⟩,⟨(R u78 Z683 78),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u121 Z2937 121),(R u78 Z683 78)⟩,⟨Z924,Z2255,Z3291,Z924⟩,⟨Z1184,Z2485,Z3555,Z1184⟩⟩,⟨⟨(R Z360 u136 136),Z1581,Z2790,Z4063⟩,⟨(R u7 Z723 7),(R u37 Z1913 37),(R (R Z3104 u116 116) u122 122),(R u7 Z723 7)⟩,⟨Z1041,Z2340,Z3309,Z1041⟩,⟨Z1212,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3670,Z1212⟩⟩,⟨⟨(R u90 Z476 90),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2815,Z4157⟩,⟨Z778,Z2051,(R u121 Z3143 121),Z778⟩,⟨Z1083,Z2382,Z3382,Z1083⟩,⟨(R u121 (R u90 Z1268 90) 121),(R u36 Z2657 36),Z3854,(R u121 (R u90 Z1268 90) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1469 u157 157),(R u101 Z2736 101),Z3995⟩,⟨Z591,Z1765,(R Z2907 u116 116),Z591⟩,⟨(R u65 Z849 65),(R Z2166 u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z849 65)⟩,⟨(R u7 Z1146 7),Z2439,Z3496,(R u7 Z1146 7)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z1525 u14 14) u26 26),Z2772,(R (R Z4043 u27 27) u91 91)⟩,⟨(R u78 Z696 78),(R u37 Z1885 37),(R u121 Z2944 121),(R u78 Z696 78)⟩,⟨(R (R Z968 u67 67) u91 91),(R Z2273 u100 100),Z3296,(R (R Z968 u67 67) u91 91)⟩,⟨Z1193,(R u57 Z2499 57),Z3604,Z1193⟩⟩,⟨⟨(R u1 Z389 1),Z1589,Z2794,Z4076⟩,⟨(R u71 Z745 71),(R u101 Z1937 101),(R u57 Z3111 57),(R u71 Z745 71)⟩,⟨Z1050,Z2358,Z3317,Z1050⟩,⟨Z1221,Z2607,Z3752,Z1221⟩⟩,⟨⟨(R u90 (R u78 Z485 78) 90),Z1651,(R Z2829 u39 39),(R u90 (R u78 Z485 78) 90)⟩,⟨(R u78 Z788 78),(R u57 Z2067 57),Z3158,(R u78 Z788 78)⟩,⟨(R Z1097 u150 150),Z2389,Z3388,(R Z1097 u150 150)⟩,⟨(R u121 Z1280 121),(R u36 Z2661 36),Z3941,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z1473 u157 157),Z2754,Z4001⟩,⟨(R u78 Z628 78),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R Z2911 u116 116),(R u78 Z628 78)⟩,⟨Z876,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3256,Z876⟩,⟨(R u71 Z1161 71),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3505,(R u71 Z1161 71)⟩⟩,⟨⟨Z334,Z1556,Z2777,(R (R Z4047 u27 27) u91 91)⟩,⟨Z705,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z3028 121),Z705⟩,⟨(R (R Z992 u28 28) u148 148),(R u37 Z2291 37),Z3301,(R (R Z992 u28 28) u148 148)⟩,⟨Z1197,Z2551,Z3644,Z1197⟩⟩,⟨⟨(R u65 Z431 65),(R Z1604 u91 91),Z2798,Z4143⟩,⟨Z754,Z2011,(R u57 Z3118 57),Z754⟩,⟨Z1058,Z2367,Z3322,Z1058⟩,⟨Z1225,(R (R Z2642 u113 113) u116 116),Z3767,Z1225⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R Z1656 u94 94),Z2834,(R (R Z519 u3 3) u27 27)⟩,⟨(R u78 Z798 78),(R u121 Z2102 121),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u78 Z798 78)⟩,⟨(R Z1101 u150 150),(R Z2406 u39 39),Z3427,(R Z1101 u150 150)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z2665,Z3954,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u90 Z1435 90),(R u37 Z2706 37),(R (R Z3982 u27 27) u91 91)⟩,⟨Z547,(R u36 Z1727 36),Z2859,Z547⟩,⟨(R u1 Z814 1),Z2124,(R (R Z3209 u94 94) u122 122),(R u1 Z814 1)⟩,⟨(R (R Z1127 u82 82) u94 94),Z2418,Z3446,(R (R Z1127 u82 82) u94 94)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R Z1497 u94 94),Z2764,Z4014⟩,⟨(R Z651 u69 69),(R u36 Z1834 36),(R u57 Z2928 57),(R Z651 u69 69)⟩,⟨(R Z889 u26 26),Z2221,Z3261,(R Z889 u26 26)⟩,⟨(R u71 Z1175 71),Z2475,Z3524,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 Z342 7),Z1569,Z2784,Z4058⟩,⟨(R u7 Z716 7),(R u37 Z1910 37),(R (R Z3099 u116 116) u122 122),(R u7 Z716 7)⟩,⟨Z1025,Z2329,Z3306,Z1025⟩,⟨Z1205,(R (R Z2566 u58 58) u178 178),Z3665,Z1205⟩⟩,⟨⟨(R u78 Z467 78),Z1614,Z2808,Z4152⟩,⟨Z775,(R u36 Z2030 36),(R u121 Z3137 121),Z775⟩,⟨(R Z1073 u69 69),(R u78 Z2374 78),Z3373,(R Z1073 u69 69)⟩,⟨(R u57 Z1253 57),Z2651,Z3823,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1448,(R u37 Z2719 37),Z3992⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1755,(R (R Z2881 u64 64) u184 184),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R u1 Z825 1),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u1 Z825 1)⟩,⟨(R u7 Z1139 7),(R Z2434 u103 103),Z3475,(R u7 Z1139 7)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1509,Z2768,(R (R Z4035 u27 27) u91 91)⟩,⟨(R u78 Z685 78),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u121 Z2938 121),(R u78 Z685 78)⟩,⟨(R (R Z942 u3 3) u27 27),Z2261,Z3292,(R (R Z942 u3 3) u27 27)⟩,⟨Z1187,(R u57 Z2490 57),Z3598,Z1187⟩⟩,⟨⟨(R u71 Z368 71),Z1582,Z2791,Z4072⟩,⟨(R u7 Z725 7),(R u101 Z1933 101),Z3105,(R u7 Z725 7)⟩,⟨(R Z1044 u5 5),Z2341,Z3310,(R Z1044 u5 5)⟩,⟨Z1213,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3690,Z1213⟩⟩,⟨⟨(R u90 (R u78 Z478 78) 90),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2817,Z4162⟩,⟨(R Z780 u14 14),Z2053,(R u121 Z3144 121),(R Z780 u14 14)⟩,⟨Z1087,Z2383,Z3384,Z1087⟩,⟨(R u121 (R u90 Z1270 90) 121),Z2658,Z3866,(R u121 (R u90 Z1270 90) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1470 u157 157),(R u101 Z2742 101),Z3996⟩,⟨Z599,(R u36 Z1773 36),(R Z2908 u116 116),Z599⟩,⟨(R (R Z859 u82 82) u113 113),(R Z2168 u122 122),Z3251,(R (R Z859 u82 82) u113 113)⟩,⟨(R u7 Z1148 7),Z2444,Z3498,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1526 u14 14) u26 26),Z2773,(R (R Z4044 u27 27) u91 91)⟩,⟨(R (R u78 Z701 78) u94 94),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u78 Z701 78) u94 94)⟩,⟨Z970,(R Z2275 u100 100),Z3298,Z970⟩,⟨Z1194,(R u57 Z2506 57),Z3610,Z1194⟩⟩,⟨⟨(R u1 Z398 1),Z1594,Z2795,Z4077⟩,⟨(R u71 Z746 71),(R u101 Z1938 101),(R u57 Z3112 57),(R u71 Z746 71)⟩,⟨Z1051,(R u78 Z2359 78),Z3318,Z1051⟩,⟨Z1222,(R (R Z2615 u59 59) u179 179),Z3754,Z1222⟩⟩,⟨⟨Z493,(R Z1653 u94 94),(R Z2830 u39 39),Z493⟩,⟨Z794,(R u57 Z2070 57),Z3178,Z794⟩,⟨(R Z1098 u150 150),Z2392,Z3390,(R Z1098 u150 150)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z2662,(R (R Z3943 u27 27) u91 91),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨Z158,Z1487,Z2755,Z4002⟩,⟨(R u78 Z629 78),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2923 57),(R u78 Z629 78)⟩,⟨Z877,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3257,Z877⟩,⟨(R u71 Z1163 71),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3506,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z335 7),Z1557,Z2778,(R (R Z4048 u27 27) u91 91)⟩,⟨(R u7 Z707 7),Z1905,(R u121 Z3036 121),(R u7 Z707 7)⟩,⟨(R (R Z994 u28 28) u148 148),(R u101 Z2311 101),Z3302,(R (R Z994 u28 28) u148 148)⟩,⟨Z1199,Z2560,Z3645,Z1199⟩⟩,⟨⟨Z436,(R Z1605 u91 91),Z2799,Z4144⟩,⟨Z758,(R u36 Z2022 36),(R u57 Z3123 57),Z758⟩,⟨Z1060,(R u78 Z2368 78),Z3324,Z1060⟩,⟨Z1226,(R Z2646 u113 113),Z3811,Z1226⟩⟩,⟨⟨Z523,(R Z1658 u94 94),Z2837,Z523⟩,⟨(R u78 Z799 78),(R u121 Z2106 121),(R (R Z3183 u58 58) u190 190),(R u78 Z799 78)⟩,⟨(R Z1102 u150 150),(R Z2408 u39 39),Z3430,(R Z1102 u150 150)⟩,⟨(R u90 Z1431 90),(R u36 Z2666 36),Z3956,(R u90 Z1431 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u90 Z1436 90),(R u37 Z2710 37),Z3983⟩,⟨Z551,Z1729,Z2863,Z551⟩,⟨(R u1 Z817 1),Z2126,(R (R Z3210 u94 94) u122 122),(R u1 Z817 1)⟩,⟨(R (R Z1128 u82 82) u94 94),Z2420,Z3449,(R (R Z1128 u82 82) u94 94)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R Z1498 u94 94),Z2765,Z4015⟩,⟨(R u78 Z679 78),(R u36 Z1837 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u78 Z679 78)⟩,⟨Z917,Z2222,Z3262,Z917⟩,⟨Z1182,Z2480,Z3545,Z1182⟩⟩,⟨⟨(R u7 Z343 7),(R Z1578 u27 27),Z2786,Z4059⟩,⟨(R u7 Z719 7),(R u37 Z1911 37),(R (R Z3100 u116 116) u122 122),(R u7 Z719 7)⟩,⟨Z1028,Z2330,Z3307,Z1028⟩,⟨Z1209,(R (R Z2567 u58 58) u178 178),Z3666,Z1209⟩⟩,⟨⟨(R u90 Z469 90),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2810,Z4154⟩,⟨Z776,Z2031,(R u121 Z3138 121),Z776⟩,⟨Z1076,(R u78 Z2375 78),Z3376,Z1076⟩,⟨(R u57 Z1254 57),Z2652,Z3824,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1451,(R Z2722 u181 181),Z3993⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R Z2884 u64 64) u184 184),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u1 Z830 1),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u1 Z830 1)⟩,⟨(R u7 Z1143 7),Z2435,Z3488,(R u7 Z1143 7)⟩⟩,⟨⟨(R u7 Z304 7),Z1515,Z2770,(R (R Z4041 u27 27) u91 91)⟩,⟨(R u78 Z689 78),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u121 Z2940 121),(R u78 Z689 78)⟩,⟨(R (R Z943 u3 3) u27 27),Z2262,Z3293,(R (R Z943 u3 3) u27 27)⟩,⟨Z1189,(R u57 Z2493 57),Z3599,Z1189⟩⟩,⟨⟨(R u71 Z369 71),Z1583,Z2792,Z4073⟩,⟨(R u71 Z739 71),(R u101 Z1934 101),(R u57 Z3106 57),(R u71 Z739 71)⟩,⟨(R Z1046 u5 5),Z2346,Z3313,(R Z1046 u5 5)⟩,⟨Z1217,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3742,Z1217⟩⟩,⟨⟨(R u78 Z479 78),Z1639,Z2821,Z4164⟩,⟨(R Z782 u14 14),Z2057,(R u121 Z3149 121),(R Z782 u14 14)⟩,⟨Z1089,Z2385,Z3385,Z1089⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u36 Z2659 36),Z3868,(R u121 (R u90 Z1271 90) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1471 u157 157),(R Z2748 u113 113),Z3997⟩,⟨(R (R Z621 u5 5) u14 14),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2909,(R (R Z621 u5 5) u14 14)⟩,⟨Z865,(R Z2169 u122 122),Z3252,Z865⟩,⟨(R u7 Z1149 7),Z2450,Z3500,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z321 71),Z1553,Z2774,(R (R Z4045 u27 27) u91 91)⟩,⟨(R (R u78 Z702 78) u94 94),(R u101 Z1892 101),(R u121 Z3026 121),(R (R u78 Z702 78) u94 94)⟩,⟨Z976,(R u37 Z2278 37),Z3299,Z976⟩,⟨Z1195,(R Z2511 u33 33),Z3611,Z1195⟩⟩,⟨⟨(R u65 Z418 65),Z1595,Z2796,Z4078⟩,⟨(R u71 Z748 71),(R u101 Z1939 101),(R u57 Z3116 57),(R u71 Z748 71)⟩,⟨Z1054,(R u78 Z2362 78),Z3319,Z1054⟩,⟨Z1223,(R (R Z2616 u59 59) u179 179),Z3756,Z1223⟩⟩,⟨⟨Z497,(R Z1654 u94 94),(R Z2832 u39 39),Z497⟩,⟨(R u78 Z796 78),(R u57 Z2074 57),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u78 Z796 78)⟩,⟨(R Z1099 u150 150),Z2401,Z3424,(R Z1099 u150 150)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R u36 Z2663 36),Z3944,(R (R (R u90 Z1337 90) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z1494 u94 94),Z2758,Z4010⟩,⟨(R u78 Z631 78),(R u36 Z1822 36),(R u57 Z2924 57),(R u78 Z631 78)⟩,⟨Z880,Z2217,Z3258,Z880⟩,⟨(R u71 Z1169 71),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3519,(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 Z339 7),Z1562,Z2780,(R (R Z4049 u27 27) u91 91)⟩,⟨(R u7 Z710 7),(R u37 Z1906 37),(R u121 Z3037 121),(R u7 Z710 7)⟩,⟨(R (R Z995 u28 28) u148 148),(R u101 Z2317 101),Z3303,(R (R Z995 u28 28) u148 148)⟩,⟨Z1200,(R (R Z2562 u58 58) u178 178),Z3647,Z1200⟩⟩,⟨⟨Z440,Z1606,Z2802,Z4147⟩,⟨Z764,Z2025,(R u57 Z3124 57),Z764⟩,⟨Z1064,Z2369,Z3327,Z1064⟩,⟨Z1228,Z2648,Z3816,Z1228⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z1712,Z2839,(R (R Z540 u67 67) u91 91)⟩,⟨(R u78 Z800 78),(R Z2112 u97 97),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u78 Z800 78)⟩,⟨(R (R Z1123 u82 82) u94 94),Z2411,Z3441,(R (R Z1123 u82 82) u94 94)⟩,⟨(R u90 Z1432 90),(R u36 Z2667 36),Z3957,(R u90 Z1432 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R Z1445 u91 91),(R u37 Z2712 37),Z3984⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1730,Z2869,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R u1 Z819 1),Z2135,Z3211,(R u1 Z819 1)⟩,⟨Z1129,(R Z2430 u103 103),Z3469,Z1129⟩⟩,⟨⟨(R u78 Z287 78),Z1502,Z2766,Z4016⟩,⟨(R u78 Z680 78),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u121 Z2935 121),(R u78 Z680 78)⟩,⟨Z921,Z2250,Z3263,Z921⟩,⟨Z1183,Z2484,Z3550,Z1183⟩⟩,⟨⟨(R u7 Z344 7),(R Z1579 u27 27),Z2788,Z4061⟩,⟨(R u7 Z722 7),(R u37 Z1912 37),(R (R Z3102 u116 116) u122 122),(R u7 Z722 7)⟩,⟨Z1030,Z2335,Z3308,Z1030⟩,⟨Z1210,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3668,Z1210⟩⟩,⟨⟨(R u90 (R u78 Z472 78) 90),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2811,Z4155⟩,⟨Z777,(R Z2035 u39 39),(R u121 Z3142 121),Z777⟩,⟨Z1080,Z2376,Z3380,Z1080⟩,⟨(R (R Z1256 u26 26) u27 27),(R u36 Z2655 36),Z3825,(R (R Z1256 u26 26) u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1452,(R u101 Z2729 101),Z3994⟩,⟨Z588,(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R Z2885 u64 64) u184 184),Z588⟩,⟨(R Z833 u145 145),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z833 u145 145)⟩,⟨(R u7 Z1145 7),Z2437,Z3495,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1521 u14 14) u26 26),Z2771,(R (R Z4042 u27 27) u91 91)⟩,⟨(R u78 Z691 78),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u121 Z2941 121),(R u78 Z691 78)⟩,⟨Z947,Z2268,Z3294,Z947⟩,⟨Z1191,(R u57 Z2497 57),Z3602,Z1191⟩⟩,⟨⟨Z387,Z1588,Z2793,Z4075⟩,⟨(R u71 Z742 71),(R u101 Z1936 101),(R u57 Z3110 57),(R u71 Z742 71)⟩,⟨(R Z1049 u5 5),(R Z2353 u14 14),Z3315,(R Z1049 u5 5)⟩,⟨Z1220,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3746,Z1220⟩⟩,⟨⟨(R u90 Z482 90),Z1642,Z2824,(R u90 Z482 90)⟩,⟨(R u78 Z787 78),(R (R Z2059 u100 100) u103 103),(R u121 Z3150 121),(R u78 Z787 78)⟩,⟨Z1091,Z2388,Z3386,Z1091⟩,⟨(R u121 Z1279 121),Z2660,Z3940,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨Z155,(R Z1472 u157 157),Z2753,(R (R Z4000 u27 27) u91 91)⟩,⟨(R u78 Z626 78),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R Z2910 u116 116),(R u78 Z626 78)⟩,⟨Z868,Z2170,Z3253,Z868⟩,⟨(R u71 Z1158 71),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3501,(R u71 Z1158 71)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1555,Z2776,(R (R Z4046 u27 27) u91 91)⟩,⟨(R (R u78 Z704 78) u94 94),(R u101 Z1901 101),(R u121 Z3027 121),(R (R u78 Z704 78) u94 94)⟩,⟨Z982,(R u37 Z2285 37),Z3300,Z982⟩,⟨Z1196,Z2541,Z3613,Z1196⟩⟩,⟨⟨(R u65 Z424 65),(R Z1600 u91 91),Z2797,Z4141⟩,⟨(R u71 Z751 71),(R u101 Z1941 101),(R u57 Z3117 57),(R u71 Z751 71)⟩,⟨Z1056,(R u78 Z2365 78),Z3321,Z1056⟩,⟨Z1224,(R (R Z2641 u113 113) u116 116),Z3757,Z1224⟩⟩,⟨⟨Z500,(R Z1655 u94 94),Z2833,Z500⟩,⟨(R u78 Z797 78),(R u121 Z2096 121),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u78 Z797 78)⟩,⟨(R Z1100 u150 150),(R Z2404 u39 39),Z3425,(R Z1100 u150 150)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R u36 Z2664 36),Z3951,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z1495 u94 94),Z2760,Z4011⟩,⟨(R u78 Z635 78),(R u36 Z1825 36),(R u57 Z2925 57),(R u78 Z635 78)⟩,⟨Z883,Z2218,Z3259,Z883⟩,⟨(R u71 Z1171 71),Z2463,Z3521,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1563,Z2781,Z4050⟩,⟨(R u7 Z713 7),(R u37 Z1907 37),Z3052,(R u7 Z713 7)⟩,⟨(R (R Z996 u28 28) u148 148),(R u101 Z2320 101),Z3304,(R (R Z996 u28 28) u148 148)⟩,⟨Z1201,(R (R Z2563 u58 58) u178 178),Z3661,Z1201⟩⟩,⟨⟨Z444,Z1608,Z2806,Z4149⟩,⟨Z765,(R u36 Z2028 36),(R u121 Z3132 121),Z765⟩,⟨Z1067,(R u78 Z2370 78),Z3328,Z1067⟩,⟨Z1233,Z2649,Z3820,Z1233⟩⟩,⟨⟨(R (R Z543 u67 67) u91 91),(R u36 Z1723 36),Z2841,(R (R Z543 u67 67) u91 91)⟩,⟨Z804,Z2117,(R (R Z3206 u94 94) u122 122),Z804⟩,⟨(R (R Z1124 u82 82) u94 94),Z2412,Z3443,(R (R Z1124 u82 82) u94 94)⟩,⟨(R u90 Z1433 90),Z2700,Z3958,(R u90 Z1433 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
