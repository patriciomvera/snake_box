import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12482895930) (lf 155653) (lf 155653)) (lf 3984766962290204688396) (lf 136904298930391) (lf 2056439)) (node (node (lf 5436088337) (lf 15034081376) (lf 5436088337) (lf 5436088337)) (lf 409638) (lf 69825364418591) (lf 141304358985967)) (node (lf 1269787) (lf 1630279) (lf 135255904018630) (lf 3309885)) (node (lf 3422904355) (lf 53331750363153) (lf 132507057823949) (lf 15436144742))) (node (node (node (lf 1105927) (lf 14227767360) (lf 1105927) (lf 1105927)) (lf 16040452267) (lf 4501428942933745877018) (lf 136905775325369)) (node (node (lf 14161191059) (lf 126458065109076) (lf 14161191059) (lf 14161191059)) (lf 1126004372998078634) (lf 53332690051105) (lf 141304358969585)) (node (lf 6241624085) (lf 647245) (lf 66528037642341) (lf 3211601)) (node (lf 2751782947) (lf 5839151123) (lf 62129856929839) (lf 10201194520))) (node (node (node (lf 40134926082057) (lf 14362001475) (lf 40134926082057) (lf 40134926082057)) (lf 62125695672337) (lf 8389369947) (lf 8255135803)) (node (node (lf 116558434312338) (lf 138553498501216) (lf 116558434312338) (lf 116558434312338)) (lf 140200551866527) (lf 8302034753247350751392) (lf 3252619)) (node (lf 12819095707) (lf 5436448837) (lf 4501501009324950700074) (lf 3285391)) (node (lf 468400752277372964) (lf 119311307530437) (lf 140203773485287) (lf 11274879016))) (node (node (node (lf 1187975) (lf 647240) (lf 1187975) (lf 1187975)) (lf 417827) (lf 139103322218709) (lf 68727664771132)) (node (node (lf 18143619768329) (lf 139654889193596) (lf 18143619768329) (lf 18143619768329)) (lf 1630403) (lf 486445941139456036) (lf 3326223)) (node (lf 6509830161) (lf 15906480269) (lf 68727060930605) (lf 1105987)) (node (lf 102816082665643) (lf 52232641470487) (lf 132507192107217) (lf 11543314476)))) (node (node (node (node (lf 1204359) (lf 123157785346106) (lf 1204359) (lf 1204359)) (lf 129754184655018) (lf 123709622493337) (lf 2056371)) (node (node (lf 14026940557) (lf 15436734566) (lf 14026940557) (lf 14026940557)) (lf 3355754518) (lf 123710025195735) (lf 140204310388959)) (node (lf 10404369013426501148690) (lf 98531217821735768159698950) (lf 1108016365720617126) (lf 3227973)) (node (lf 12013887651) (lf 101553901283135817486237712) (lf 132507057627309) (lf 16644104312))) (node (node (node (lf 581639) (lf 15435874368) (lf 581639) (lf 581639)) (lf 1450033) (lf 14832853147) (lf 1153058410315055288)) (node (node (lf 1220629) (lf 139652204838996) (lf 1220629) (lf 1220629)) (lf 35738222026797) (lf 53332622835744) (lf 141304224751841)) (node (lf 1302559) (lf 12175328519692063703106) (lf 66527500738601) (lf 3211615)) (node (lf 6912532515) (lf 14698602707) (lf 61030076833839) (lf 123155503644696))) (node (node (node (lf 92919001391241) (lf 15301640259) (lf 92919001391241) (lf 92919001391241)) (lf 91880723694654925561987088) (lf 68725987057741) (lf 16980598971)) (node (node (lf 47830433718291) (lf 136354743648356) (lf 47830433718291) (lf 47830433718291)) (lf 35738154827808) (lf 9445746396616225063072) (lf 3350935)) (node (lf 14966841503) (lf 7315497029) (lf 16040943787) (lf 3187075)) (node (lf 101716705222823) (lf 117112149942421) (lf 9372022478413690945710) (lf 117659019165736))) (node (node (node (lf 1302663) (lf 15033172040) (lf 1302663) (lf 1302663)) (lf 1532083) (lf 1135030266232520908) (lf 141304224768221)) (node (lf 17593863929864) (lf 55530505183301) (lf 1933541) (lf 3326235)) (node (lf 53330676293657) (lf 778319) (lf 59930162339885) (lf 1695751)) (node (lf 129205167022243) (lf 47834259308566) (lf 1153054011731837104) (lf 117659287601196)))) (node (node (node (node (lf 1597603) (lf 136351925076026) (lf 1597603) (lf 1597603)) (lf 3288719399) (lf 1008925627905638552) (lf 16712130791)) (node (node (lf 11879587985) (lf 16644694136) (lf 11879587985) (lf 11879587985)) (lf 136901614182553) (lf 140202833862815) (lf 9445881521099734106302)) (node (lf 102265185853586) (lf 44535120453701) (lf 57731273498697) (lf 3342663)) (node (lf 24741763391493) (lf 132506252353681) (lf 139104127393965) (lf 17046757502))) (node (node (node (lf 1630343) (lf 17046683712) (lf 1630343) (lf 1630343)) (lf 35737416622121) (lf 16846119067) (lf 8523849851)) (node (node (lf 1677893637) (lf 131955757547606) (lf 1677893637) (lf 1677893637)) (lf 68723570860077) (lf 141302345490653) (lf 1157564759124410592)) (node (lf 2080595991) (lf 1925325) (lf 62129453998121) (lf 3318163)) (node (lf 783718705347707014) (lf 1744981) (lf 110621361578709332567638062) (lf 136349643374616))) (node (node (node (lf 9887797121270329483268) (lf 16107044931) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030849705) (lf 6241820749) (lf 16846250171)) (node (node (lf 5838659603) (lf 136354877866086) (lf 5838659603) (lf 5838659603)) (lf 4362469408) (lf 7181492323) (lf 3326217)) (node (lf 6509830175) (lf 14832771277) (lf 68727060930667) (lf 11274616839)) (node (lf 101166412513416) (lf 121510330671253) (lf 62129856716849) (lf 131952670539816))) (node (node (node (lf 1695919) (lf 16643981384) (lf 1695919) (lf 1695919)) (lf 12550824083) (lf 69825498701915) (lf 140754468946140)) (node (lf 119307280490633) (lf 55530236715013) (lf 1892455) (lf 3227943)) (node (lf 88521290481808) (lf 1827023) (lf 110016824868412175078228012) (lf 14228185172)) (node (lf 26941055131685) (lf 8191327264458147414166) (lf 1153054011597390000) (lf 131952938975276)))) (node (node (node (node (lf 4630585349) (lf 1597504) (lf 4630585349) (lf 4630585349)) (lf 12819243183) (lf 6376104027) (lf 16577781975)) (node (node (lf 1543675923) (lf 17047347326) (lf 1543675923) (lf 1543675923)) (lf 549472143847866394) (lf 9371954918371161129118) (lf 9408965512754617893054)) (node (lf 2214764557) (lf 468418346611163204) (lf 62129454243881) (lf 3260747)) (node (lf 10773096719422698307588) (lf 5839167571) (lf 9298226494919463764140) (lf 10201071640))) (node (node (node (lf 40134925950981) (lf 1597519) (lf 40134925950981) (lf 40134925950981)) (lf 26941055115281) (lf 68725987057755) (lf 8523833451)) (node (node (lf 10268876947) (lf 125359358771296) (lf 10268876947) (lf 10268876947)) (lf 8389140541) (lf 141302345474265) (lf 3162371)) (node (lf 10805829787) (lf 1925315) (lf 7315742819) (lf 3309933)) (node (lf 26940786663461) (lf 50583239802900) (lf 132507192090799) (lf 102265856147496))) (node (node (node (lf 647185) (lf 16912449603) (lf 647185) (lf 647185)) (lf 132503030800529) (lf 123709890978005) (lf 68727732019293)) (node (node (lf 118208171548823) (lf 138554572243056) (lf 118208171548823) (lf 118208171548823)) (lf 581699) (lf 59930162520133) (lf 3211535)) (node (lf 2214797329) (lf 15906480325) (lf 68727060930661) (lf 12482723847)) (node (lf 32438613270563) (lf 990909030104334484) (lf 508967238280806448) (lf 102266124582956))) (node (node (node (lf 2214731785) (lf 14228774996) (lf 2214731785) (lf 2214731785)) (lf 12349489300) (lf 69825498701855) (lf 69827176546398)) (node (lf 7969822190145161576596) (lf 97926681079912863791333380) (lf 495453140528414790) (lf 3309867)) (node (lf 2885984291) (lf 62127843418185) (lf 139104127639781) (lf 15033491552)) (node (lf 26941055082509) (lf 9076798001593970114710) (lf 811091) (lf 12482773050))))) (node (node (node (node (node (lf 286725) (lf 13893058618) (lf 286725) (lf 286725)) (lf 3984766962290204639244) (lf 123709622509721) (lf 2023635)) (node (node (lf 5436219409) (lf 15301640271) (lf 5436219409) (lf 5436219409)) (lf 409622) (lf 105784551419033653416149022) (lf 141304358953151)) (node (lf 2080595987) (lf 56630687899719) (lf 135255904018598) (lf 3350935)) (node (lf 3615787041520735256611) (lf 62127843385361) (lf 132507057823917) (lf 16107044871))) (node (node (node (lf 73735) (lf 14362001472) (lf 73735) (lf 73735)) (lf 12819226791) (lf 14967087323) (lf 141303956054201)) (node (node (lf 10403111059) (lf 131955623329876) (lf 10403111059) (lf 10403111059)) (lf 1126004372998078618) (lf 53332689952801) (lf 141304358969569)) (node (lf 270233571573268492) (lf 745551) (lf 62129454227529) (lf 3244369)) (node (lf 3154452519) (lf 14430150867) (lf 69826572574823) (lf 13892780056))) (node (node (node (lf 79790579942186610048679940) (lf 14362894422) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 35737416572945) (lf 53332555767885) (lf 17114833147)) (node (node (lf 1237015) (lf 139653010145376) (lf 1237015) (lf 1237015)) (lf 105015844126878) (lf 9445746397716005191840) (lf 3285391)) (node (lf 14966579355) (lf 6241787981) (lf 16040960235) (lf 3309935)) (node (lf 468396903785332744) (lf 119311307530389) (lf 131407411994799) (lf 11274936360))) (node (node (node (lf 1302673) (lf 1695816) (lf 1302673) (lf 1302673)) (lf 417811) (lf 139103322218701) (lf 563017030879117372)) (node (lf 17593863946260) (lf 1728707) (lf 468429893160960036) (lf 3211543)) (node (lf 6510092321) (lf 1695823) (lf 62129722466349) (lf 1597575)) (node (lf 102815948431523) (lf 52232641372183) (lf 132507192107185) (lf 11543371820)))) (node (node (node (node (lf 1335431) (lf 125356808634426) (lf 1335431) (lf 1335431)) (lf 129753983303820) (lf 136903762026649) (lf 1728691)) (node (node (lf 10805715081) (lf 16107044943) (lf 10805715081) (lf 10805715081)) (lf 12416524441) (lf 140202833862875) (lf 140204310388927)) (node (lf 102815008776339) (lf 963883583311200390) (lf 1108016365720617126) (lf 3293509)) (node (lf 97867944738979) (lf 101553901350691461298487312) (lf 139104127590605) (lf 16912449543))) (node (node (node (lf 1122439) (lf 16107044928) (lf 1122439) (lf 1122439)) (lf 26941189365801) (lf 16846151899) (lf 136905708208312)) (node (node (lf 1677893651) (lf 123159664394326) (lf 1677893651) (lf 1677893651)) (lf 4362575931) (lf 53332488618016) (lf 141304224686305)) (node (lf 2214846491) (lf 1695949) (lf 57731139051561) (lf 3244383)) (node (lf 6912598055) (lf 14430134419) (lf 69826438324271) (lf 125354526933016))) (node (node (node (lf 83572548509830) (lf 15302418532) (lf 83572548509830) (lf 83572548509830)) (lf 91882494582086001678942224) (lf 6510321741) (lf 17114816747)) (node (node (lf 2080579607) (lf 138553766936676) (lf 2080579607) (lf 2080579607)) (lf 4362567728) (lf 6913040483) (lf 3178761)) (node (lf 1318945) (lf 7315628109) (lf 1126030764565946538) (lf 3219847)) (node (lf 828759099802173576) (lf 121510599237829) (lf 1974385) (lf 123156577386536))) (node (node (node (lf 1433735) (lf 15301640264) (lf 1433735) (lf 1433735)) (lf 1466531) (lf 1135028616763703500) (lf 141304224653533)) (node (lf 88520954929301) (lf 42336097181701) (lf 15839568068) (lf 3178789)) (node (lf 53330676293649) (lf 909391) (lf 68726792233005) (lf 1105999)) (node (lf 1053937981860438178) (lf 51682885550102) (lf 1085498367919390896) (lf 123156845821996)))) (node (node (node (node (lf 106663500726406) (lf 138550948364346) (lf 106663500726406) (lf 106663500726406)) (lf 7449485359) (lf 1117015867454570648) (lf 16712130775)) (node (node (lf 14027071633) (lf 16912449615) (lf 14027071633) (lf 14027071633)) (lf 136351858360472) (lf 140202699612375) (lf 9445881521099733975230)) (node (lf 119857371898002) (lf 40136939708425) (lf 57731273498665) (lf 3162443)) (node (lf 55528357437477) (lf 1008921229322190992) (lf 9298240007368016167116) (lf 92369177608216))) (node (node (node (lf 1122313) (lf 589891) (lf 1122313) (lf 1122313)) (lf 62125695688745) (lf 9224371956933029675162) (lf 8389615723)) (node (node (lf 5704458261) (lf 136353804124246) (lf 5704458261) (lf 5704458261)) (lf 8389107771) (lf 123710025179345) (lf 1157564759124345056)) (node (lf 6375596059) (lf 1794255) (lf 66527500509225) (lf 3342687)) (node (lf 1035923583082487942) (lf 51132995625029) (lf 110621361574202983892762670) (lf 138548666662936))) (node (node (node (lf 112711552868493) (lf 16107724912) (lf 112711552868493) (lf 112711552868493)) (lf 97318390276241) (lf 8389369941) (lf 16846119099)) (node (node (lf 5838725143) (lf 138553901154406) (lf 5838725143) (lf 5838725143)) (lf 35738154827808) (lf 6913024035) (lf 3244301)) (node (lf 35736342749209) (lf 15906513101) (lf 68726792478821) (lf 11275395112)) (node (lf 101166882300040) (lf 990910679573217476) (lf 62129722499121) (lf 136350717116456))) (node (node (node (lf 927837191354318982) (lf 16912449608) (lf 927837191354318982) (lf 927837191354318982)) (lf 12416606357) (lf 53332690034719) (lf 139105000063196)) (node (lf 119309428007061) (lf 55531042086981) (lf 61029942616103) (lf 3309863)) (node (lf 123156108132496) (lf 1958095) (lf 132507057873125) (lf 14362001415)) (node (lf 59926672416811) (lf 9076798002144061571222) (lf 1007715) (lf 136350985551916)))) (node (node (node (node (lf 2483200005) (lf 589888) (lf 2483200005) (lf 2483200005)) (lf 16040468655) (lf 6241869851) (lf 1144050661371723990)) (node (node (lf 10134659219) (lf 117661971955796) (lf 10134659219) (lf 10134659219)) (lf 549472143847800858) (lf 9371950412022486253726) (lf 141304359002361)) (node (lf 4093911061) (lf 468414498119122952) (lf 66527500755017) (lf 3293515)) (node (lf 88255274378863047984037892) (lf 6107603027) (lf 1957999) (lf 10201096216))) (node (node (node (lf 22541666230281) (lf 1695939) (lf 22541666230281) (lf 22541666230281)) (lf 62125695672361) (lf 6510321755) (lf 8523833435)) (node (node (lf 117108257235091) (lf 126458870415456) (lf 117108257235091) (lf 117108257235091)) (lf 8389107757) (lf 123709890961569) (lf 3187075)) (node (lf 10805829783) (lf 1925339) (lf 7449960547) (lf 3162479)) (node (lf 22542605918217) (lf 46734747664404) (lf 140203907735783) (lf 11274813480))) (node (node (node (lf 647199) (lf 16913031292) (lf 647199) (lf 647199)) (lf 797232803100295312) (lf 139103322218715) (lf 68726792364093)) (node (node (lf 711652314142883974) (lf 139654083887216) (lf 711652314142883974) (lf 711652314142883974)) (lf 680003) (lf 55531981545509) (lf 3244303)) (node (lf 4362346521) (lf 13758931085) (lf 62129722662989) (lf 12483354682)) (node (lf 58827831877675) (lf 990910679573102740) (lf 508967238012370992) (lf 11543248940))) (node (node (node (lf 3288473609) (lf 14362001487) (lf 3288473609) (lf 3288473609)) (lf 1458324) (lf 69825364451415) (lf 8523825262)) (node (lf 7969822186296669536392) (lf 125908377247941) (lf 495453140528414758) (lf 3326251)) (node (lf 6644080675) (lf 62128917192781) (lf 130307900350637) (lf 15301640199)) (node (lf 59926672416805) (lf 123709622509781) (lf 811059) (lf 12482797626))))) (node (node (node (node (node (lf 286739) (lf 116560715481146) (lf 286739) (lf 286739)) (lf 130304007577771) (lf 136903762043033) (lf 2023603)) (node (node (lf 2951695242168969035784) (lf 15302516836) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 3355754518) (lf 105785658228184424664121374) (lf 141304358887615)) (node (lf 3959644179) (lf 98530627489893313900199942) (lf 130857387475110) (lf 3178821)) (node (lf 11476983971) (lf 62128917192721) (lf 139104396091597) (lf 16107233392))) (node (node (node (lf 188423) (lf 15033172032) (lf 188423) (lf 188423)) (lf 16040452263) (lf 14832853203) (lf 140754200477912)) (node (node (lf 12013756563) (lf 136353669906516) (lf 12013756563) (lf 12013756563)) (lf 1126004372998013082) (lf 53332622934096) (lf 141304358904033)) (node (lf 414348759649124364) (lf 876623) (lf 62129454227497) (lf 3342673)) (node (lf 56628003282983) (lf 14698586323) (lf 62129856897071) (lf 116558433779736))) (node (node (node (lf 79791760533807327459983364) (lf 15033172035) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62126769446953) (lf 68725987057749) (lf 16980599019)) (node (node (lf 17044108140563) (lf 126459138850916) (lf 17044108140563) (lf 17044108140563)) (lf 139650795946142) (lf 9445746397716005126304) (lf 3293443)) (node (lf 12819095703) (lf 7315529805) (lf 16846266603) (lf 3342703)) (node (lf 468400752277372936) (lf 121510330785989) (lf 8855513644349823500462) (lf 13892911144))) (node (node (node (lf 1433745) (lf 14227767368) (lf 1433745) (lf 1433745)) (lf 3959840803) (lf 139103053717709) (lf 68726725247036)) (node (lf 13745371906056) (lf 1613893) (lf 486445941139210276) (lf 3227927)) (node (lf 35736342700049) (lf 663631) (lf 68726792429645) (lf 589831)) (node (lf 129204227498147) (lf 51682885648454) (lf 141303419347121) (lf 13892943916)))) (node (node (node (node (lf 1335443) (lf 126456320278586) (lf 1335443) (lf 1335443)) (lf 129754184654988) (lf 136904298930329) (lf 137455463973042)) (node (node (lf 11879456905) (lf 16107823216) (lf 11879456905) (lf 11879456905)) (lf 16711622825) (lf 123710025195679) (lf 140203773386943)) (node (lf 120409073901723) (lf 1035941177349128326) (lf 62129454243941) (lf 3211591)) (node (lf 55528088969251) (lf 132506252353741) (lf 139104127590573) (lf 16912539772))) (node (node (node (lf 1237127) (lf 16643981376) (lf 1237127) (lf 1237127)) (lf 35737416622125) (lf 14967070875) (lf 140754200232120)) (node (node (lf 46730922074131) (lf 125358687682646) (lf 46730922074131) (lf 46730922074131)) (lf 68723839311931) (lf 123710025212121) (lf 141303956250849)) (node (lf 2214846487) (lf 1679555) (lf 66528037642313) (lf 3277151)) (node (lf 88859811084653856798556166) (lf 14698569875) (lf 69826438291503) (lf 126454038577176))) (node (node (node (lf 3020038157) (lf 15435874371) (lf 3020038157) (lf 3020038157)) (lf 97318524526761) (lf 8389402717) (lf 17114816731)) (node (node (lf 47830836387863) (lf 139653278580836) (lf 47830836387863) (lf 47830836387863)) (lf 4362567712) (lf 7181475939) (lf 3211529)) (node (lf 2214846489) (lf 3984911095072614285324) (lf 1941613) (lf 10200743943)) (node (lf 101166882300070) (lf 121510599237781) (lf 62129856946257) (lf 125355600674856))) (node (node (node (lf 1433759) (lf 15435874376) (lf 1433759) (lf 1433759)) (lf 1466515) (lf 1826911) (lf 1153060609606910172)) (node (lf 101715631349911) (lf 55531042054213) (lf 1876164) (lf 3309861)) (node (lf 123705863954585) (lf 1712335) (lf 110016382146554406048989228) (lf 1695879)) (node (lf 1053944579064430763) (lf 122610110881991) (lf 9445818464107209818288) (lf 125355869110316)))) (node (node (node (node (lf 1409359877) (lf 139650460008506) (lf 1409359877) (lf 1409359877)) (lf 7449468971) (lf 1117015867454554264) (lf 17114783975)) (node (node (lf 14027202705) (lf 16913129596) (lf 14027202705) (lf 14027202705)) (lf 1531963) (lf 140202699579551) (lf 9445881521099197104318)) (node (lf 6241394715) (lf 44535120453641) (lf 66528037642343) (lf 3195211)) (node (lf 55528088969221) (lf 1080978823360118928) (lf 8855504637150434525356) (lf 94568200896536))) (node (node (node (lf 22541666164741) (lf 1597512) (lf 22541666164741) (lf 22541666164741)) (lf 62126769446959) (lf 1810525) (lf 8389615707)) (node (node (lf 46730922074117) (lf 138552827412566) (lf 46730922074117) (lf 46730922074117)) (lf 4362575917) (lf 141302345490649) (lf 1157564758855909600)) (node (lf 6375596055) (lf 1925327) (lf 1925227) (lf 3228003)) (node (lf 1035923583015338118) (lf 46734814781461) (lf 132507192090855) (lf 139648178307096))) (node (node (node (lf 13691388045) (lf 16643981379) (lf 13691388045) (lf 13691388045)) (lf 132503030833321) (lf 8389369933) (lf 9372081034554964132026)) (node (node (lf 84023517438318590189256710) (lf 139653412798566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1597507) (lf 106993846205060452603936802) (lf 3326221)) (node (lf 53328528793625) (lf 14027432077) (lf 59930565189677) (lf 11543085063)) (node (lf 1400875) (lf 990910679573217428) (lf 508967238281003088) (lf 138549740404776))) (node (node (node (lf 1187857) (lf 17046683720) (lf 1187857) (lf 1187857)) (lf 1507506) (lf 69825498701911) (lf 140754468831452)) (node (lf 6789122479188201341064) (lf 55531042021381) (lf 61029808365607) (lf 3326247)) (node (lf 1335331) (lf 1712209) (lf 139104396091627) (lf 14362402902)) (node (lf 59926403964965) (lf 9076770979996205891734) (lf 1007699) (lf 138550008840236)))) (node (node (node (node (lf 4630683653) (lf 647232) (lf 4630683653) (lf 4630683653)) (lf 11745452199) (lf 6376087579) (lf 2039929)) (node (node (lf 10403094675) (lf 123159530176596) (lf 10403094675) (lf 10403094675)) (lf 549471593488007194) (lf 1843297) (lf 141304359002353)) (node (lf 6241394709) (lf 468418346611163144) (lf 66527500754985) (lf 3342667)) (node (lf 1368103) (lf 5704933395) (lf 62129856929895) (lf 13087473688))) (node (node (node (lf 40133852274697) (lf 14227767363) (lf 40133852274697) (lf 40133852274697)) (lf 35737416605713) (lf 68725718605909) (lf 8523833403)) (node (node (lf 14295408787) (lf 131956428636256) (lf 14295408787) (lf 14295408787)) (lf 11658900736126696767532) (lf 141302345474257) (lf 3195139)) (node (lf 12819112095) (lf 1053962173398220994) (lf 8255299691) (lf 3211631)) (node (lf 26940786663433) (lf 414377900465750036) (lf 132507192058031) (lf 11274838056))) (node (node (node (lf 647215) (lf 17046683715) (lf 647215) (lf 647215)) (lf 1466419) (lf 139103053766869) (lf 68727664902236)) (node (node (lf 963857191877664902) (lf 138555109113976) (lf 963857191877664902) (lf 963857191877664902)) (lf 811075) (lf 59930162274341) (lf 3260687)) (node (lf 6509830169) (lf 15906611405) (lf 62129722662957) (lf 524295)) (node (lf 10994520702001000833058) (lf 1761367) (lf 508966138500743216) (lf 11543273516))) (node (node (node (lf 5435957257) (lf 14362992726) (lf 5435957257) (lf 5435957257)) (lf 1507476) (lf 52232909938719) (lf 8523825246)) (node (lf 7969822190145161576584) (lf 116561924366530) (lf 468430992672604198) (lf 3178801)) (node (lf 2886000675) (lf 53331750395921) (lf 139104127639725) (lf 15301927012)) (node (lf 59927477755949) (lf 136903762043093) (lf 679987) (lf 13087752250))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117660227125306) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96768634470540) (lf 136904298930389) (lf 2056403)) (node (node (lf 11879456909) (lf 15435874383) (lf 11879456909) (lf 11879456909)) (lf 311318) (lf 105785658223678075989245982) (lf 141304358756543)) (node (lf 6107389979) (lf 98531217785703672605851654) (lf 135255433986214) (lf 3195205)) (node (lf 12013854883) (lf 101553310987325458780586000) (lf 139104396091565) (lf 16643981319))) (node (node (node (lf 319495) (lf 15301640256) (lf 319495) (lf 319495)) (lf 16040583343) (lf 16846135515) (lf 140754200477880)) (node (node (lf 7748434236364146507923) (lf 138552693194836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1126002723126591642) (lf 53332622934048) (lf 141304224751857)) (node (lf 414364153214615564) (lf 876635) (lf 66527500738633) (lf 3178845)) (node (lf 6912548903) (lf 14295916691) (lf 69826572574767) (lf 117657945423896))) (node (node (node (lf 79791760605864921497911300) (lf 15033983072) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 62126769446929) (lf 6510321749) (lf 16980599003)) (node (node (lf 1677910035) (lf 131956697071716) (lf 1677910035) (lf 1677910035)) (lf 35738221944865) (lf 9445746397715736690848) (lf 3326211)) (node (lf 14966579351) (lf 6241755205) (lf 15906726059) (lf 3252619)) (node (lf 468400752277356552) (lf 121510330785941) (lf 9372026984762365821102) (lf 116559507521576))) (node (node (node (lf 1695889) (lf 14362001480) (lf 1695889) (lf 1695889)) (lf 3959840787) (lf 1008927827197329612) (lf 141304224768237)) (node (lf 17593863946248) (lf 46734412161093) (lf 15839568068) (lf 3277079)) (node (lf 53328528744465) (lf 647239) (lf 68726792429613) (lf 1105992)) (node (lf 129205167038635) (lf 51682885648406) (lf 1153054011731837136) (lf 116559775957036)))) (node (node (node (node (lf 1597587) (lf 131953878499386) (lf 1597587) (lf 1597587)) (lf 3288719403) (lf 1117015867454570708) (lf 17114800375)) (node (node (lf 14026940553) (lf 16643981391) (lf 14026940553) (lf 14026940553)) (lf 16711622809) (lf 140202833862871) (lf 9445881521099734106334)) (node (lf 120409073868947) (lf 8486466157489704943750) (lf 66527500755045) (lf 3227975)) (node (lf 55528357404707) (lf 132505178579089) (lf 130307497500845) (lf 17046683655))) (node (node (node (lf 1368199) (lf 16912449600) (lf 1368199) (lf 1368199)) (lf 62125695688749) (lf 14698569883) (lf 2056315)) (node (node (lf 5704425491) (lf 126458199326806) (lf 5704425491) (lf 5704425491)) (lf 4094124077) (lf 123710025212113) (lf 1157564759124410608)) (node (lf 6375612447) (lf 1794253) (lf 66528037642281) (lf 3293535)) (node (lf 127004935774371) (lf 8043744303020015894674) (lf 110620845065368920025317422) (lf 131951596797976))) (node (node (node (lf 5167751181) (lf 15436636262) (lf 5167751181) (lf 5167751181)) (lf 132503030849709) (lf 68725718556749) (lf 17114816699)) (node (node (lf 5838675991) (lf 131956831289446) (lf 5838675991) (lf 5838675991)) (lf 35738154827808) (lf 6778806307) (lf 3227913)) (node (lf 4362346527) (lf 14027432133) (lf 62129722712165) (lf 10201653272)) (node (lf 96768366002312) (lf 119311307415701) (lf 62129856946225) (lf 126455112319016))) (node (node (node (lf 1695903) (lf 16107044936) (lf 1695903) (lf 1695903)) (lf 12550824099) (lf 53332690034775) (lf 140754468946156)) (node (lf 101715631349909) (lf 46734143692805) (lf 15839568068) (lf 3211559)) (node (lf 123705863905425) (lf 1695943) (lf 110016824881924623630434348) (lf 14227767303)) (node (lf 1417261) (lf 9076798002144061571270) (lf 1153054011731607728) (lf 126455380754476)))) (node (node (node (node (lf 2483101701) (lf 548928) (lf 2483101701) (lf 2483101701)) (lf 7449468967) (lf 1794139) (lf 17114783959)) (node (node (lf 7674638256168252833928) (lf 17046683727) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 549472143847866410) (lf 8265145767599913156766) (lf 9445881518900173848766)) (node (lf 6241624091) (lf 44535120437257) (lf 62129454243913) (lf 3244363)) (node (lf 55528357404677) (lf 1728595) (lf 9298240007368015970476) (lf 102264782405656))) (node (node (node (lf 40133852209157) (lf 1695811) (lf 40133852209157) (lf 40133852209157)) (lf 35737416605737) (lf 53332555817045) (lf 8389615675)) (node (node (lf 5704425477) (lf 139652339056726) (lf 5704425477) (lf 5704425477)) (lf 68723839311917) (lf 123709890961617) (lf 1157563659344281824)) (node (lf 423355959239458838) (lf 1794243) (lf 7449976939) (lf 3195245)) (node (lf 1384489) (lf 50583239802948) (lf 140203907735787) (lf 94569274638376))) (node (node (node (lf 13691617421) (lf 16644595832) (lf 13691617421) (lf 13691617421)) (lf 132503030833297) (lf 105181121531399715726983244) (lf 2072701)) (node (node (lf 118207768879251) (lf 136355548954736) (lf 118207768879251) (lf 118207768879251)) (lf 565315) (lf 1876069) (lf 3162383)) (node (lf 53330676293663) (lf 14832738501) (lf 68726792478765) (lf 11543830572)) (node (lf 58827026571307) (lf 972894631594852500) (lf 508967238281003056) (lf 139649252048936))) (node (node (node (lf 1140957193) (lf 14227767375) (lf 1140957193) (lf 1140957193)) (lf 12349489300) (lf 53332690001951) (lf 2089087)) (node (lf 7969714099905612644488) (lf 97926090784102505085681668) (lf 61029808136231) (lf 3195179)) (node (lf 2617548835) (lf 53331750395977) (lf 132507057873069) (lf 15033171975)) (node (lf 33538393350181) (lf 9076798002144061472918) (lf 1007667) (lf 139649520484396)))) (node (node (node (node (lf 4630814725) (lf 1695808) (lf 4630814725) (lf 4630814725)) (lf 12819226795) (lf 6107586587) (lf 141303956299961)) (node (node (lf 12013707411) (lf 125358553464916) (lf 12013707411) (lf 12013707411)) (lf 855786745484361882) (lf 53332690051153) (lf 141304359002337)) (node (lf 6241624097) (lf 468418346611146760) (lf 57731273269289) (lf 3178833)) (node (lf 25841275035683) (lf 6107619411) (lf 69826572574827) (lf 10201137176))) (node (node (node (lf 40134926016521) (lf 14228676692) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446957) (lf 6241869909) (lf 8255266875)) (node (node (lf 14295441557) (lf 136354475212896) (lf 14295441557) (lf 14295441557)) (lf 140200551866543) (lf 9445746397716005191888) (lf 3227907)) (node (lf 10671579287) (lf 1679437) (lf 7449960491) (lf 3244399)) (node (lf 26940786647049) (lf 50583239688212) (lf 140203907735727) (lf 13087604776))) (node (node (node (lf 9961593105864873607174) (lf 17047249022) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 483379) (lf 123709890928845) (lf 68727664902204)) (node (node (lf 1253401) (lf 139654620758136) (lf 1253401) (lf 1253401)) (lf 1614019) (lf 486445941139456068) (lf 3293455)) (node (lf 4362346513) (lf 14832738445) (lf 68727060930637) (lf 1105984)) (node (lf 10994736874783114616866) (lf 52232641470535) (lf 141303419363565) (lf 13087637548))) (node (node (node (lf 3288604689) (lf 15033172047) (lf 3288604689) (lf 3288604689)) (lf 3422871575) (lf 69825364451359) (lf 8523726942)) (node (lf 7969822190145161560200) (lf 125358017388738) (lf 495453140528185382) (lf 3309873)) (node (lf 6644097059) (lf 62128917192777) (lf 139104396091621) (lf 15435874311)) (node (lf 59926403915789) (lf 119311441764505) (lf 67076786634802) (lf 12482838586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb2a471c60504e9 0x239e15488e5847e 0x23a6290850f119d 0x23a44628515118d) (w 0xdec22584aa91d3 0xf9c2fe828291d7 0x23be069847711db 0x23c60d585a509f5)) (q (w 0x9d2479c0cf07d1 0x17ec14048f58516 0x23e60d384fb11ef 0x201447dc2ed076d) (w 0x18aa47ec7ff1016 0x95c2f448ff851a 0x1ffc16080731203 0x240e3b3886304be))) (q (q (w 0x1bf636b87490df9 0x1fc482c05f0496 0xb2c16681a70356 0x19bc43949078502) (w 0x241a485c2ad1213 0x206c48588610eca 0x1cc09482c10ffe 0x1d9c43189031202)) (q (w 0x21b40f786950b96 0xa0a480c68f0c2a 0x242c481c90701a6 0xafc3ff881b04be) (w 0x172c43087651202 0x21b430b88670d2a 0x240634781ef0c2a 0x18dc483c2ad0cbd)))) (q (q (q (w 0xafc3ff881b1217 0x197c2fb8902921b 0x206c43087650572 0x21cc43685cb03de) (w 0x185c433854d0b0e 0x240634789010c2a 0x1b1e00386c90d8d 0xa0c19480d10e3a)) (q (w 0x17dc3198635068e 0x197c3328197031e 0x132c28784e109be 0x21a2481c2b70ace) (w 0x5040398391089a 0x199419e84350866 0x15342c08573121a 0xb2c11485e90bde))) (q (q (w 0x180c3b38863106a 0x1f84481886b056e 0x219c30a886d1202 0x1a5430788710c2e) (w 0x1d9441988610d1e 0xe4412c85ee9203 0x243631b865e9207 0x206a487c54d09d1)) (q (w 0x118433649019202 0x242648089089223 0xca435f87470e2d 0x116c3384913800e) (w 0x15d42c2833d122b 0x21cc43188351212 0x2fc20949099202 0x245e22e83d307b2))))) (q (q (q (q (w 0xee448cc0a904f5 0x21941cc8671086a 0x132c26f82e5122e 0x15d42c2886b067a) (w 0x218c41a854d0afe 0x194161491790ce 0x245c337491b80c6 0x185c30286031212)) (q (w 0x1a3c30a886d0c1e 0x13a2484c90110e6 0x143c43589178afe 0x21b448088731212) (w 0x1a3c307861510e2 0x116c231833c9203 0x1174232833c9213 0x1c36086be923b))) (q (q (w 0x1af43a586d8923f 0xb22490c00700be 0x64c2704923846e 0x189a493c4cb124b) (w 0x58c1664929851a 0x2424434881b1257 0x24b641a88630b6e 0x161c3f082b51035)) (q (w 0x74a496c92d0cde 0x24b4338492f8092 0x2fc13c492d9202 0x21a41c884c49263) (w 0x24ce166814b02d2 0xb3249ac40b0c51 0x183c313493782d2 0x24ee2c184e89273)))) (q (q (q (w 0x6d249ec28f1271 0x1134253493f830a 0x17c36486e09283 0x9f2370c7110d93) (w 0x251605f89438516 0x73a4a3c4350cb9 0x197c2a685f1011e 0xb0403982590572)) (q (w 0x97c27d87ff033a 0x1d9c43185f70bf6 0x153421a86649293 0x1e7c2f889331297) (w 0x7340e7828b011e 0x23c145804a811f 0xb2c11481cd039e 0xae4140819d0ece))) (q (q (w 0x166c47c87c11292 0x206c2df85bb10da 0x13ec2fd8284811f 0x252606782829267) (w 0x1b2a4a6c15b01c5 0x17c02386d70e92 0x253648c894c929f 0x238a4a8c0cf1036)) (q (w 0x18144a8879f0516 0x2504434495190ce 0x25560a5816f12a7 0x2554039816d12a5) (w 0x254e3b388630296 0x21a443284090985 0x198421a844d08a6 0x1e7c40d89530572)))))) (q (q (q (q (q (w 0x24cc2f980cf07c6 0x1f040d384fb09fe 0x1a4c30b886712a2 0x21b42df859b011e) (w 0x24b443989010b76 0x24b61478626811f 0x21b428e893d10e1 0x24ce48085bb011e)) (q (w 0x24f6499828b0f81 0x19824a8c35905f9 0x2544274495388a6 0x254641a80bf09da) (w 0x13a40da85e30399 0x1d9c4a8827904d6 0x2ec1d383d492a3 0x143c4a8886a92ab))) (q (q (w 0x16fc2dd808f10da 0x24f449987c11202 0x24063078928811f 0x24cc3e0808f10e2) (w 0x24ce1d183ee811f 0x95c10680890be1 0xe94306493d8b06 0x255e135801292a3)) (q (w 0x56c169495984da 0x257623a84a692b7 0x28e09f80a301b5 0x18324afc0bf04f5) (w 0x58c25349618c92 0x184c3154963888e 0x9e24b3c40512cb 0x2f413b49698c16)))) (q (q (q (w 0x255c13a496b84da 0x25b62a1850092af 0x18aa4b7c3a307e9 0x25ce14789718816) (w 0xf524bac6110c4d 0x190c337497788c2 0x25ee203897692f3 0x13b24bec57b09d1)) (q (w 0xb941eb497f8782 0x260e30886249303 0x11a24c2c60504f1 0x181431349878676) (w 0x1d2c38a498984f2 0x17c19486d91317 0x263e1358274931b 0x255e3b3883512ad))) (q (q (w 0x18324c8c1430225 0x9ac13d49938c8a 0x265e1ab8674932b 0x1a3a4ccc28d0c59) (w 0xa2c3e9499b8c2e 0x1a8c452499d851e 0x1eea4cfc89d1152 0x182413a49a18516)) (q (w 0x269634f88249347 0x1ff63fe875b0025 0x1ca4d3c3a7014d 0x18b24d4c77110f2) (w 0x20fc00949ab8d52 0x26b61348274907f 0x182433949af8516 0x123624684329363))))) (q (q (q (q (w 0x19ba37bc74b0ded 0x95441549b38b1a 0x2e413b49b58fb6 0x111c1df49b784da) (w 0x26ee30b83f29373 0xe641dd49bd891e 0x19d4322891c937f 0xe941ea49c18cde)) (q (w 0x27162c3866e9387 0x20d43b3895911e9 0x86409e807292b3 0x8241b08054938f) (w 0x143c27149c9840e 0x180415149cb8996 0x1844309830e939b 0x273e31b8660861f))) (q (q (w 0x274631885670cbd 0x1a424e9c28b1261 0x190c33649d58b76 0x26ae20689aa93af) (w 0x27661ac83570cd9 0x19b24edc25503a5 0x277e2a689dd886a 0x8224f0c58d09d1)) (q (w 0x1a6c31249e383c6 0x191c19e49e58c1e 0x9d24f4c64513cf 0x11d433e49eb851a) (w 0x27be16282a293db 0x27c6324864f11c1 0x27ce24786170d25 0xb0403949f58d3e)))) (q (q (q (w 0xadc3f549f7857e 0xaa440949f99182 0x27f634d867093f7 0x17524ffc7150651) (w 0x17dc3304a018b46 0x28161cb83f29407 0x2272503c6ab1389 0x19f2504c8a30d56)) (q (w 0x18f414b4a0b8bee 0xc6c03e8318941b 0x28461cc83e6941f 0x284e29b853b09bd) (w 0x1e603d807905a1 0x19c42ba858513cd 0x88415049e78cea 0x28562a185c7044e))) (q (q (w 0x1a6250bc6310cbd 0x177250cc2a3085a 0x28761238a1b870a 0x138250fc74b0d79) (w 0x11d433f4a218996 0xecc26f4a238b46 0x1c4c19443b38bfe 0x190c4ea46bb8d76)) (q (w 0x27562b984e68e27 0xf4a128c25100e5 0xea41f74a25874a 0x16d42804a278912) (w 0x28ae2ba85e69453 0x28aa516c5b50bcd 0xe941ec4a2b8b6e 0x28c617d83d2945f))))))) (q (q (q (q (q (q (w 0x44a519c5590cbd 0x28de04e8a358852 0x27a2517c45d145d 0x28e64f3866f06ae) (w 0x28ee0d3851f0385 0x28f628981a70381 0x28fe27085f30cbd 0x290601280270509)) (q (w 0x2422521c1a70501 0x242633a866f0c8a 0x2916298837f0639 0x142a523c1e70415) (w 0x176c18c859b0602 0x198c2f984e09493 0x293602088749497 0x13f2527c4e91199))) (q (q (w 0x1b0c38c4a51834e 0xaa416546c38652 0x294e2c584e88e33 0x18a252ac2250b8d) (w 0x1040744a57881a 0x296e17283be94b3 0xefa52ec15d14b1 0xbb44df4a5f85da)) (q (w 0x138c2fc83ba94c3 0x29962238a5e94c7 0x38a533c4050c55 0x6740e04a6982d2) (w 0xbb429184e494d7 0x141c3538a5494db 0x190c30086270a02 0xd7c1064a558c8a)))) (q (q (q (w 0x29c626584de94df 0xb32539c041038d 0x1c5c1944a7582b6 0x29e61558a7494ef) (w 0x1ed43218649102a 0x268c1458a7b9062 0x26e446149a38c86 0xca42a788db0d56)) (q (w 0x1c35f86c10e2e 0x17e41cd839d0766 0xeec1df818d032a 0x182413d80a914c6) (w 0x21743c788970c5e 0x217c44c89e9067e 0xefa1d9c6430fae 0x9ec33a80a9086a))) (q (q (w 0x27a430485850d7f 0x97c1d9885f1132 0x268c3248643102a 0x164435f46c185da) (w 0x157427246bf8c12 0x236c35f87f70326 0x205412f83b30d82 0x217c44c89e90c92)) (q (w 0x190c4d187d705da 0x1afe1bf84aa8767 0xc7a360c2ed14c5 0x1aa4461471786fe) (w 0x29f635389289347 0x14ac46f88db0fae 0x18041d985270a46 0x97c52143b38c86))))) (q (q (q (q (w 0x226452989e894ff 0x190c1d988cd10be 0x2a060598a5c8767 0xee2541c35b09dd) (w 0xd4433a4a858732 0xecc43a4a8786a6 0x1aac48443b38c86 0x2a260b182d29213)) (q (w 0x1b5a053c0d7014d 0x2a2e02f871f0e92 0x2a36321815b1061 0x181c1e980f307b1) (w 0x2a3c1ac89c0951f 0x24744f48a8d0f6a 0x191442f83b31152 0xc6a547c6431132))) (q (q (w 0x24c43da4a9185ca 0x22a43048a8f151a 0x24d2546c6430766 0x132c27c4a8f8522) (w 0x2a2254ac3031527 0xabc4188a97847e 0x279c2c888db0fee 0x27a432488151382)) (q (w 0x217c1d988a9123a 0x247632188990c8a 0xb4a36cc6d900bd 0x1fdc41889e7847e) (w 0x22a44f489c10b22 0x2a3444c885f0766 0x16144844a8d8c86 0x217c4f48a8d11b6)))) (q (q (q (w 0x190c48e88c31132 0x164415787f69213 0x192440a89091382 0x217c1d988a913d2) (w 0x29ea484c6431132 0x24761d988a9017e 0x17a4e0c3cf09d9 0x13f2124c2490dfa)) (q (w 0x100431446fd8606 0xb942a684ee93d3 0x29c61768a7094f7 0x2a3606580c71241) (w 0xee254cc5f50771 0x134c4894a9b888a 0xbb41dd44d389a2 0x9e430583d6953b))) (q (q (w 0x2a86305827a953f 0xab43304aa387ae 0x15242f54aa58c6e 0x2aa61c0831c954f) (w 0x19ca555c45d0865 0x9a413d4aad8a9a 0x1c7638e8328955f 0x18dc558c44d0cc1)) (q (w 0x2ad6353862c9567 0x9f255bc6110c55 0x16143364ab9851a 0x18543064abb8c02) (w 0x18542dd8500957b 0x1b3e3a386ce957f 0x1c22560c0cf01c9 0x17e41f247098e8e)))))) (q (q (q (q (q (w 0x1d2435c80069587 0x2b16318867c8d73 0x2b1e1cf846f07c9 0x81a564c1e30315) (w 0x1d6c0394acb83c6 0x2b3e06183f2959b 0x140a568c6310cc1 0x1772569c6150b76)) (q (w 0xe641f44ad586fe 0x2b662fa83b695af 0xdb42f74adb8cc2 0x180434a4add86e6) (w 0x12404b46958d2e 0x1f0428e886c812f 0x14cc28d87ce8d2f 0x181c34746978d2e))) (q (q (w 0x2b862cd867a95bf 0x138a06bc0d707e5 0xeda1dac5f9076a 0x30c1424ae38732) (w 0x2b9e2c485ec95cb 0x202440a8475100d 0x109c21482a295d3 0x14262cd850895d7)) (q (w 0xa7e1528609053d 0x1b72152c3e309f9 0x67414046dd8e82 0xfc430183f68e83) (w 0xfde2cd85da87e3 0x1f02576c58309d5 0x18141fc4aef8a4e 0x2bce30c850a95e3)))) (q (q (q (w 0xeda57ac6170d31 0x11ec4c64af7876a 0xd742f64af98902 0x18c432e4afb86a2) (w 0x19440f382a095fb 0x2b364018acc95ff 0x2c0621384230d25 0x16bc38a874b0e79)) (q (w 0x7940c547158652 0x2c1632882a09607 0x1ca583c1e30541 0x19f2127c257049e) (w 0x2444e34b0988da 0x271e222865c8123 0x231a585c1e50411 0x2202586c5290a5e))) (q (q (w 0x1af40034b0f8982 0xca44c587288d7b 0x2c460ea8a0c9317 0x1b8a589c0cf0509) (w 0x287e06a8007143e 0xf9a36ec6dd00bd 0x123c2614b15819e 0x2c6654c8660962f)) (q (w 0x168c58dc4cb09f5 0xdc41b68b0e963b 0x28e01680a2961f 0xc3248ec6431239) (w 0xdcc2e4430d85c2 0xc2e170830a8b93 0x126a24bc371092d 0xdcc2e3449b86e2))))) (q (q (q (q (w 0xbfe16f82fe8b8f 0x12621d7c2e3075d 0xbc0da449986e2 0x6c601781b0836b) (w 0x6ca2e2c3730b89 0x87449f41b3805e 0x37601680dc927f 0xe4a06dc02d01b5)) (q (w 0xdb41ca439386da 0x12e015804a872b 0xc3a17ec2df05f9 0x9406a430f85c2) (w 0xe2e1b2838a81ab 0xc121c3c365070d 0xa418343058052 0xc260148308860f))) (q (q (w 0x112021c0230085 0x8c02340458046 0xbde16b82f6808f 0x120a242c3690909) (w 0xda4243448386d2 0x16ce1b585b2890f 0xbe22d7c36b0b5d 0xd941c442f985ae)) (q (w 0x16c61b585b08713 0x6b226ac2dd09a9 0x97c14141ad804e 0x28862878a20963f) (w 0x291a515c69d1455 0xe945554a478afa 0x253e011894e9557 0x2862493c513124d)))) (q (q (q (w 0xdcc50a4a198ca6 0x28e616f8a38942b 0x134a54bc2b5152d 0xdac38a44d385ba) (w 0x2a360128a8c8e2b 0x17a003c6c5000d 0x1b5c02f46c58db6 0x17e36f805e8daf)) (q (w 0x1352194c71b0651 0x1d2439d44d58e6a 0x1b5e3a486d68db7 0x1cda36fc74b0e0d) (w 0x1d2c35e47078e96 0x1c6e3a589fe8d7b 0x1b92387c7470e1d 0x1d1c37846e58e8e))) (q (q (w 0x13563a384d48de3 0x1c2a397c7310e5d 0x1cc4003470b8e62 0x17e398805e800f) (w 0x1b42194c7310651 0x1c0c36a46d18e06 0x1ba638186e88dab 0x1bea37ac7030de9)) (q (w 0xb7c00946fb8e06 0xcb6196801285bf 0x4a171c2e30025 0xb5400943398672) (w 0xb86170801285ab 0x4a19bc3370025 0x20ec00947039072 0x1cd641a80128e63)))))))) (q (q (q (q (q (q (q (w 0x4a39bc7df0025 0x217c009473b8f7e 0x1d2642580128e8f 0x4a3a5c84f0025) (w 0x206400947bf9086 0x206642b80128fbf 0x4a3cec79d0025 0x211c009483590b6)) (q (w 0x4e42980129073 0xcf2007c00f0679 0x1d8c19e40118022 0xc1616c8304867b) (w 0xc22183c2d9060d 0xd9c182430985b2 0xc1e1b38306860b 0x1cc2184c3670611))) (q (q (w 0xdbc18647318eda 0xc2e1b7830a861b 0xc3a3b1c02f127d 0x1d8416a430f86de) (w 0xb8601882e085ab 0xcf2381c76b0e05 0x191c555433d8eda 0x1cd63b387349077)) (q (w 0x1cea39bc7570e6d 0x1e443a3473b8ea6 0x1d263be87488e8f 0x1efa3a5c7810e95) (w 0x1dc441f47818eea 0x1efe3af87de8ee3 0x1e723efc7891031 0x1e3441a479d8e9e)))) (q (q (q (w 0x20d63bc88389033 0x1efa009c7850025 0x15940cd4839801e 0x1ae448f86eb14ee) (w 0x78c39880728337 0xb7c1ec483f83c2 0x211e305826f1087 0x1dc2425c4751589)) (q (w 0x78c0f3884f801e 0x43c19b485390f2 0x215c13882a690af 0xf6242dc653066e) (w 0x181c1eb485f8c16 0x27fe13782a6927f 0x216e214865310b6 0x2732555c4cf0bfd))) (q (q (w 0x13342ff49cd8c0a 0x43422c848c9643 0xa8a246c3a50ca6 0x29a591c65310ae) (w 0x186418640a78176 0x10ca05dc3f107e6 0x2c96329810f0912 0x3a593c6530865)) (q (w 0x1cca57fc27115fe 0x15444c64b298d92 0x181c1ea4b2b846a 0x22e429487ca965b) (w 0x2cc60d18280965f 0x64c0e34b3384be 0x2cde3538624966b 0x8dc1654b398c22))))) (q (q (q (q (w 0x1e4a59dca750f2a 0x2cec3dc8b3d94f2 0xaac15a87d89677 0xbf259dcb3b167f) (w 0x13b42748b4186b2 0x1c6611b87189687 0x2d163088613115d 0x256a5a3c23f0bb9)) (q (w 0x1b841844b49846e 0x180433846e186ce 0x206c52e88249697 0x2ea5a6c0b30d52) (w 0x2a32584c0c31612 0x1aa44124b4f8342 0x4400787de96a3 0x2cc52e881a96a7))) (q (q (w 0x2d5e1d9867096ab 0x1c525a7c1a3169d 0x4442741db83b6 0x19143238591109f) (w 0x29125acc6710cea 0x2d143124b5b8082 0x2d765a78280968b 0x5a45afc24505a1)) (q (w 0x4400787fc96c3 0x1914323859116c7 0x203a5b2c6710cea 0x2d943538b6796be) (w 0x29e44098b6982b6 0x44007879c96d7 0x1914323859116db 0xb2a5b7c6710cea)))) (q (q (q (w 0x1a9c3d78b71848a 0x1ecc3cb82ab16de 0x29e44084b6b96d6 0x9d25b5cb6b0f62) (w 0x263c3fe8b7384da 0x97c5ae8b1e96eb 0x191c2c88b5296ef 0x2de633886750c8a)) (q (w 0x18325bdc6010c49 0x5a41684b7d84d6 0x1e5438c879696ff 0x2e0e2cd85029703) (w 0x441704b858cf6 0x2e1e2c28507001e 0x2e2600780110e6d 0x20225c5c6a70c4d))) (q (q (w 0x1be40ef4b8d96fe 0x1b42e34b8f800e 0x10041fc850b0932 0x30c3c0874b033a) (w 0x2c7c4a48a430502 0x3c00882e104be 0x9145bf888080db 0xdc41b6888d098a)) (q (w 0x2e4403686249723 0x191432385910b0e 0x19d430386010c86 0xc041f8406d8ce2) (w 0x2d844514b9188da 0xdec4c64b93913a 0x1b84177831a972b 0x14c45cbc16516ee)))))) (q (q (q (q (q (w 0x91443482d10082 0x2524422887f117a 0x2c7c0658a411486 0x2e6612f82810346) (w 0x2d3c5cdc0b501d1 0x9140de888b10a2 0x2e640b482d10486 0x1aa458f82811726)) (q (w 0xc7a5c9c25f0d4e 0x2e4c0364b9986f2 0x1a6c5c287b480db 0xa043d6819d0c22) (w 0x1ed431e825f1486 0x1b43d18b6f0d36 0x200c5b4879680db 0x2dda036cb3b00da))) (q (q (w 0x1041218b3b9736 0x2e5a5b4c16905a2 0x14c416880410196 0x230435688d9048a) (w 0xa040d1887316d2 0x224c42c878b163e 0x1ecc12f8a431292 0x25245218b449727)) (q (w 0x2d165c9825f0f66 0x2e4e02f87430b5d 0x19ec14e82150a7e 0x2da44604b978c7a) (w 0x252445a840110e6 0x1ecc4498859168a 0x29b25a2c8a704be 0x2d144094b698aba)))) (q (q (q (w 0x200c5b2406d80da 0x1b44488b6a968b 0x2dae054827c96cb 0x20445b287190fe5) (w 0xd45cd406d80da 0x384522881a96cb 0x25245218b1f0612 0x5540b386c90e22)) (q (w 0x97c598881d0eba 0x29160208b3a81c3 0x207c41cc0111071 0x2cee2c8857d1663) (w 0x2e6e33886470cea 0x2d365cd8b4d1041 0x17725cec5311035 0x291404281c703fe))) (q (q (w 0x206c020853106fe 0x20ac11d80e1010b 0x208440b881d0fb6 0x20e20ffcb510d4e) (w 0x191c070882b0b0a 0x207c33a86710c8a 0x205c11d808481c3 0x182413d4085903a)) (q (w 0x291605486711073 0x19c42ba8647170d 0x2d2c414819d0cea 0x2144158a430502) (w 0x2084070881f04be 0x260a042c1ff0fb6 0x290c41188290802 0x20940ff825f1292))))) (q (q (q (q (w 0x20c2042cb4d010a 0x242433840e18d36 0x2d2e1ce83b883ff 0x2e225a6c00f0e91) (w 0x2e1e3f287f10b0a 0x80a5acc87916b1 0x1e62026c239009a 0x1832042c06d010a)) (q (w 0x14c40e34b9f8752 0x59c0744ba18082 0x11e44c64ba38076 0x22445bc4ba588e2) (w 0x2e9e2c3867496f3 0x2ea60a081490865 0x2d4c5d5c6470ce1 0x224433a85750b0a))) (q (q (w 0x1b4042882c975b 0x1b02042c06d0ff2 0x132c27e46c18a56 0x2eba5d8c1a7175f) (w 0x20ba5d9c1a70a26 0x19ea036c06d010a 0xc0418c40858b46 0x2ede2cf871a976b)) (q (w 0x2ee61c083771749 0x2eee11d855d15a9 0x140428382250b8d 0x2efe31e8084977b) (w 0x27b25e0c00d0181 0x10440d4bc38c7a 0x2f1e22383b8978b 0x150c2e24bc98166)))) (q (q (q (w 0xe2435d871e9797 0x2f3e2cd8500979b 0x2f46012802301c9 0x2f4e00780110025) (w 0x19ca5eac50b1111 0x137a5ebc6450af2 0xaac4ad4bd985da 0x167c2a785d697b7)) (q (w 0xe6c21b83b897bb 0x2f8606180e297bf 0x2f8e2a784cd09c1 0x2f9625485d10cfd) (w 0x138a5f3c16905a5 0x3c39d4be98372 0x156c53b4beb8022 0x2fbe53d85d497db))) (q (q (w 0x1f2420084470f95 0x2fc61dd83bf0732 0x1cea5f9c0cf14d1 0x2fd64c7827504da) (w 0xfd2284c19d0a11 0x148c1dd8397176a 0x30c3e0837f05da 0x1e4c5f98b1f0f92)) (q (w 0x2fce136827a976b 0x2ed25fbc9950e76 0x27843e68bf70152 0xaa430f86230f6e) (w 0x1f440b482cd17ea 0x1aa435387bb0f96 0x184c4f44bb58f26 0x2fae3e28bea93d3))))))) (q (q (q (q (q (q (w 0x1edc5fac2a90599 0x19143238beb0b22 0x18925fbc6750ce2 0x56c5fb4bf98c26) (w 0x1f4c3dd8bb50f26 0x1b43dc87c70faa 0x2ed6179871a80db 0xeea5fbcbe309ca)) (q (w 0x1af41ce85ff09b6 0x298a5fdc18d032a 0x2ed65fd8be3176a 0x99c1dd82f50d79) (w 0x2ed65da85fd04ca 0x18f45fec5a70cf5 0x175c1bd8bb697ff 0x11e433e4bb78bba))) (q (q (w 0xb6c16e85fe9803 0xdac1b486789807 0x301e097867c980b 0x302631e81350cf9) (w 0xee25dacbdf1769 0x38a605c39b0832 0xb42606c153026a 0x38a607c24302ca)) (q (w 0x302631e8c071812 0x20aa608c58d0ce5 0xb2a609c8310d3a 0x1aac4454c158462) (w 0x54c1664c1790fe 0x3a401a8b769833 0xb6c16b83ba9837 0x306e0ae8c1a983b)))) (q (q (q (w 0x307e60e863d180a 0x19f4610cc0b0905 0x1082611c63d1292 0xe6c083843f1816) (w 0x309608f83b88843 0x1cb412f8c091845 0x30145e88bff0dba 0x309e60f8c090c7a)) (q (w 0x30a641286ab1055 0x308a60fcc27183e 0xd2c2b84c238e52 0x1af400f8191077e) (w 0x31c611870717f6 0x6460bb8c1d0c7a 0x6422b8c6bd0ddd 0x176c0e3853704be))) (q (q (w 0x2f4429785dd038a 0x1fc0728ba31812 0x64601d80e90102 0x1c1e60f8ba31852) (w 0x2fee1dc83470775 0x1292383ca790e0d 0x60a60fc37b0886 0xbe44dc41838342)) (q (w 0x3a2613ca811847 0x307c613803502ba 0x2f7c5e48399090e 0x2f4460e852f176a) (w 0x1cb436c86d70e0a 0x1c6a5dacbd10dba 0x17d431f8c2797f6 0x2f7c60e86d9176a))))) (q (q (q (q (w 0x136c0e04bb597a2 0x8cc2d2821709aa 0xdfc26c82f889ab 0x1c1426a85db0bae) (w 0x135611986bb14ee 0x135429d85390bad 0x413385ff09ab 0x702002c233000a)) (q (w 0x71a0bdc19f02f6 0x1352133c035003e 0xbe20bdc23302f6 0x176c2eb837f0a9e) (w 0x1ae453b87050b42 0x5ec2ff8265123e 0xeec5fd800504ce 0x8cc5e88bdf183a))) (q (q (w 0x1040c68c22800b 0x1b1c0cf81c50382 0x68c0e2417b983a 0x1aec382817a833f) (w 0x5ee5ef8c1d0e3a 0x99e2d08aad0bad 0x67c60f803502f5 0x141cc839d090e)) (q (w 0x8cc2978bd117be 0x85c14040058e52 0x142fa8bc882f7 0x17741a483be800b) (w 0x1438d837b0886 0x14bc5da823304ce 0x30741d9881d1826 0x99448f400597be)))) (q (q (q (w 0x133424385ff0192 0x1c6c1c482f90952 0x2f7c60e83bb17f6 0x99e2fe8b5c833f) (w 0x2fec0cf863f0e35 0x1c1438f872d04ce 0x1b5c36c86dd0d8a 0x67e0b48bdf183a)) (q (w 0x99e1b283690951 0x29a45e88b61033d 0x99c074803514b2 0x8c4168419f82d2) (w 0x140b4819f09ab 0x99455582f8800b 0x1c7435d86c70e0a 0x4d422384a6833f))) (q (q (w 0x16002815501c6 0x231a26cc2e30c19 0x1d0c2d944db8b1a 0x18fe0ad8b5e8a73) (w 0x29a61a18341077d 0x2aae1b2836b0bb5 0x2d7634f869d1179 0x2d7446d86ab1185)) (q (w 0x26964d28830976b 0x160028bb50c7e 0x2694611c16501d1 0x1c1c002803b1746) (w 0xa4c13e400580da 0x2a4614c61d0e0f 0x30b623984a69857 0x30be4ca8bf30e8d)))))) (q (q (q (q (q (w 0x30c6012802301cd 0x300a619c437094d 0x1040e14c3584be 0x30e60548706986f) (w 0x160368c2b0009 0x247c36c85a114ed 0x5c0e245a18d7a 0xaac1654c3b8382)) (q (w 0x24aa61fc245187b 0x1aac3d48c418556 0x1b62621cc3f0f5e 0x2ede2ee8bb7070a) (w 0x13ba622c1610955 0x191c5b64c478b1a 0x1e625b6c7a30c8a 0x1e5a002c0051886))) (q (q (w 0xec6114c4396c2 0x312631d867c9847 0x20240b48a590ffd 0x30e431f880f0d56) (w 0x1382625c7970c3a 0x312c3fc4c4d831a 0x1f6a002c06d000a 0x1f6a625c23b048a)) (q (w 0x307460d4b9b9736 0x306e31e8c050322 0x120c2cf8399184d 0x301433e867b1816) (w 0x1ccc36c8c1b183a 0x2f445ff81910d92 0x291431e8c051812 0x15fc3f6419196ae)))) (q (q (q (w 0x161c26d4c1b8fe2 0x16140088b4c89b7 0x2f4a5a6c8c7110a 0x15fc2c58bd3911a) (w 0x161c2c88bd2984f 0x67c0828b96989f 0xbd42fd85f9099a 0x2884270804d05e6)) (q (w 0x64c15786c114c6 0x2d342108c4f170e 0x15343228647184e 0x18f460286750ce2) (w 0x13660e8bd11812 0x8ac33d82170381 0x564074419f8c7a 0x13a4413422b8076))) (q (q (w 0x2cc42c2882a8d83 0x8e611c81c6972f 0x2d32026ca450099 0x19143238a45984e) (w 0x2cc25a6c6750ce2 0x2d32604c6450c8e 0x6445ab804d0a52 0x6462bf866c809b)) (q (w 0x8ec0c98ba10ffd 0x162c3ec880f1016 0x2d8c33a8b450b0a 0x200c33886450c8e) (w 0x136002806d009a 0x11b45d284c50f51 0x71c543807d0cfa 0x172c11d85950bba))))) (q (q (q (q (w 0x18f43d0874d0f36 0x19c432286750a9a 0x1e8c5b78795033e 0x1eac11d819317ba) (w 0xcfc2c2858b0f5e 0x19c45b7879516da 0x1e5c5ab86750f46 0x67c299879e833f)) (q (w 0x160368005009a 0x2082026c879109d 0x132036c80514f2 0x14cc432419f8c8e) (w 0x1403687a4909f 0x1b61498274800b 0x3c40c4b4d84d6 0xe1a5abc8950022))) (q (q (w 0x177410b8a8b9516 0x9145ed4b6f8bae 0x314e39e85b298a3 0x315605680c501c5) (w 0x2f8c5fb855b0e35 0x315e0658b1e97ef 0x204c3d98a79105d 0xbf42774005800a)) (q (w 0x316e0ad80e898b3 0xa0a62ec1650d89 0x3a262fc281169e 0x2cf43dd4c61807a) (w 0x318e0ad89e6967b 0x1ee2632c23f0f6d 0x2632002c005167a 0x2cf644188490ef6)))) (q (q (q (w 0x1f8c3aa87dd1319 0x2f4460e898c98cf 0x31a61568b7097a3 0x206a5a6cb4d0f7d) (w 0x296c2774c6b94b2 0x31be2a6865b18db 0x1752626c4cf1899 0xbe2638c36506d6)) (q (w 0x296407483bf006a 0x31ce12e827a85f3 0x31d616d82d7076d 0x31de1b283690949) (w 0x31e631b82b312a5 0x263263dc59f0cf5 0x263263ec777108a 0x19ea63fc78f10ba))) (q (q (w 0xe6c1db45ab8b56 0x320e176881a9903 0x4a642cbf31069 0x321e13d826d04d6) (w 0x15b4644c3290e71 0x3a402088648adb 0x32360d381c49917 0x1e72647c26d0f39)) (q (w 0x324613d826d04d6 0x324e17a819514c5 0x3256136826b0ff9 0x263264bc23717cd) (w 0x11145684bfd97fa 0x18dc159865e9933 0x29dc267891e9937 0x327e2298004993b))))))))) (q (q (q (q (q (q (q (q (w 0x32862db864b0d1d 0x18dc64f82b30cc1 0x133426f4c9f800a 0x329610987149947) (w 0x702653c12b0531 0x322a654c2170426 0x208430e8c3902b6 0x32ae11b8bda9917)) (q (w 0x1eaa645cc9f1915 0x327e2a6855309d2 0xb2a653cca70599 0x1d344c68cad8486) (w 0x32be3d0879b182a 0x9940ef812b0535 0x32bc6538719059a 0x1e843cd871d0df6))) (q (q (w 0x10f432f8c9f182a 0xab431b8661089e 0x129a095c7a50f32 0x4aa14dc12d026a) (w 0x1fe2095c0051916 0x322e09580050572 0x254a64fc4cd1249 0x4ac00288051916)) (q (w 0x20142298664995f 0x322e09580051916 0x322c32c8c2b0771 0x20140028caf0bea) (w 0x111433040058256 0x31f2615c6370257 0x243c32f4c7d90fe 0x14a4299886a9917)))) (q (q (q (w 0x32c62298ad0995f 0x32ce1d6826d0c19 0x17fa65ac559138d 0x9ac3ef453b8a76) (w 0x9144ad4cb784da 0x32ee2b0865e9973 0x296265ec43d0cc1 0x33060598cbf82b6)) (q (w 0x330e26f85f9076d 0x1892662c2ed0a56 0x6c2663c6130802 0x18442838501044a) (w 0x332e2ac890a9993 0x13e2666c4750cf1 0x17cc26f4ccf8b36 0x156465a82ed19a3))) (q (q (w 0x334e2478932996b 0x2b9a66ac0bf155d 0x290a12bc257071e 0xe3e28f8a510bf6) (w 0x1b32528c1931479 0x1af2573c2f70dbe 0x28f266bc26104c6 0x1b1266cc1930476)) (q (w 0x244a66dca7708fa 0x327a66ec39f0742 0x17dc33d4c9f8aaa 0xd405880e899bf) (w 0x24fc1ab8b2c806b 0x117c1c684c8927f 0x338e17f83d299c3 0x1892672c13b01b5))))) (q (q (q (q (w 0x9641284ce78d5a 0x33a60c281ea84a3 0x33a2583c26f160d 0x8943484ce9843a) (w 0xa344d64ceb8446 0x184c1fe893299db 0x33c61568b7499df 0x2d8a679c1570599)) (q (w 0x24240c84cf588ca 0x33e630583d499ef 0x33ee061846d0175 0x6740d385071019) (w 0x9b413582de99fb 0x13a267fc279153e 0x162c5b1496d92da 0x1a3a680c8030af2))) (q (q (w 0xcbc17f4ccf999e 0x27664ec82fe9a07 0x34161ea835705fd 0x29ca683c69b0c51) (w 0x1aa43384a738a56 0x116c6804d0988c2 0x19d2685c6710cde 0x19146808b6308c6)) (q (w 0x34064018d0b0c8e 0x262252bc28f14ad 0x10343164989851a 0x15fc51c84e69a17) (w 0xe3e181838e9473 0x33d2686c15d01c5 0x183267ac80308ba 0x1aa46634d0f8746)))) (q (q (q (w 0x344e0b48a589a23 0x33d268acb3f18c5 0x345e33786750c8a 0x345c5a2857d19e9) (w 0xdfc0b184aa99eb 0x18a268cc4471a2f 0x118c5b14d1b880e 0x19bc33a86470c8a)) (q (w 0xec447e4d1d9006 0x1aa468e4d1f8732 0xf4c1ac8b629a3b 0x200c30386470c8a) (w 0x294611b8a509a43 0x1ee2691c51114e1 0x34044054d259252 0x34742a687ff1a46))) (q (q (w 0xec45a14d018d52 0xe6405983ba9a4f 0x18942068797100e 0xbb43548cc70c22) (w 0x20343ff8d271016 0x34843384d019a02 0x3404402840708c2 0x1e5a680c6a91a3a)) (q (w 0x34864028d1d8816 0x12aa694c6450cdd 0x58c1684d2b870a 0x91468088091a5b) (w 0x2d143ec4d2f8ff2 0x24d61478934968b 0x191c698c45d0ce1 0x34d605f83d49a67)))))) (q (q (q (q (q (w 0x176a69bc55d0bad 0x12a269cc37f0a62 0x13e269dc68f08da 0x34bc6924d3d8606) (w 0x34be2a6866e9a4b 0x20343078a231029 0x202430988070c22 0xf92692cd251a02)) (q (w 0x201c69fc3030732 0x3404307861315d2 0x2ad26a0c28f0c4e 0x3504402840b051e) (w 0x24b26a0cd25101e 0x1ffc6a0880d0c22 0x350e2fe8c5e9a83 0x1fe468089371011))) (q (q (w 0x2cfa6a0cd410f2e 0x203c3fc866f0b0e 0x2b842f34d459a4a 0x24245b18585150e) (w 0x351431786470c8a 0x349440788031a82 0x179c10d85c8950f 0x17f41f3421b8be2)) (q (w 0x203a692c0cf1292 0x203440388091446 0x288e40a86110c26 0xf525cac3851729) (w 0x30c1f84d4188ba 0x351e31d898c9a8b 0x21433f86391749 0xe8c1e94d498b46)))) (q (q (q (w 0x2fb62a78bec9a97 0x1a9c34d8a230c55 0xb42511cd01150e 0x353e0b48d4d848e) (w 0x2e946a8c4430955 0x354e1bf85a70b3e 0x74a6aac23505a1 0xc7c2ed80330452)) (q (w 0x354c1bf8b610f72 0x10143cb81691a9e 0x1ffc1fe88050ff2 0x1a6c40a8a2315d2) (w 0x202454386a7101e 0x20043fd87591a02 0xbb4276880a83a7 0x1ffc40281d305ca))) (q (q (w 0x340434d8ae907fa 0x351a0e9ca871446 0xdfc3ff4d478c72 0x33326abc4a91aa7) (w 0x1292666c6390b3e 0x169c33f4d59886e 0x33346ac871a9ab7 0xdfc60f8d5b0db2)) (q (w 0x102c3ff8807100a 0x5a40b58797080a 0x20040e98d5702ae 0x203c40487590ff6) (w 0x1fe4353869b102a 0x74e5438a231a02 0x356c36c816b0951 0x2e92666c7591002))))) (q (q (q (q (w 0x1e5c0b48d4f1aaa 0x1c6c6668ae9080a 0x20543ac87fb1002 0x1762666c80906fe) (w 0x243c4f087d9047e 0x148c4058ccd0b3e 0x2054407880906fe 0x34043fc86a70d36)) (q (w 0x1ffc0e98a871446 0x5a421b8d2083a7 0x11c46a984a9094a 0x1a6c40a880f1012) (w 0x288c68087f90d4e 0x5a468e45d9950e 0x1fe460f84a9100a 0x1a9c407837b1446))) (q (q (w 0x307e6808809150e 0x1e5c40281691aa1 0x307c574840507fa 0x1a6c407880906f6) (w 0x288c68087f90d4e 0x55c6ab4a23950e 0x176451181d308f2 0x203c3fc8d011012)) (q (w 0x2a1c34d88150d4e 0x17662bc84e883a7 0xd2c2524a23977a 0x18ec4c68bb7172a) (w 0x55c0b585a70b3e 0x2ede168867f13da 0x17445ca86390cf5 0x2142f984f8983f)))) (q (q (q (w 0x51c04d80da999b 0x1ee268ec3f507de 0x74c146828f1886 0x1fe454386a7101e) (w 0x12a20e9cd011012 0x162c17e4a8786fe 0xb2a621c4ed09d2 0xb9426f4d01856e)) (q (w 0x2a7e05f8a9e9a43 0x353e020816901cd 0x2a526a8c5f30cb9 0x2fc67f4a958b46) (w 0x2c762868b1c9aa7 0x355e28685a31525 0x356628b83030639 0x28026adc15d1281))) (q (q (w 0x2632500c37f0a2e 0x197a6aec5a70b3e 0x2cac4c68d5f8c66 0x15446af4d61846a) (w 0x358e21a83b89abf 0xfa26b2cd5109bd 0x11b46674d678606 0x11dc237898c999f)) (q (w 0x35ae1bf84a49ad3 0xb4a6b6c6ad0c59 0x2d0a6b7c24302d6 0x347a6b8cab70816) (w 0x102c4048805088a 0x2adc0e98813081a 0x347e1c7880d1ae2 0x201a572ccd715c9))))))) (q (q (q (q (q (q (w 0xa3c3cb8d1f12ce 0x18d433049678f2e 0x2dd26b8c4391a3f 0x1a8c52b4d738522) (w 0x1a844944d758c1e 0x35cc3dc4d778c1e 0x189a4b3c79712ce 0x1ffa6b9c60f0d42)) (q (w 0xd044c6496792ce 0x123c20083f09af3 0x35f63518cc69af7 0x10041858cfd0389) (w 0x1d6c30786a30c4a 0x141a67ec9670082 0x69c4068d7f8c22 0x360618581c5033a))) (q (q (w 0x259c020875b07ba 0x69c5c2880c9b07 0x74c4098631033a 0x7146c188070c26) (w 0x2d844048cfd102a 0x2e325c2c9670082 0x259c1fe86250d5a 0x1ab46634cfd8c26)) (q (w 0x203c4b38b8d1b07 0x1043ad8d81170a 0xc0c56b4b8592ce 0x33c6a74b8d819e) (w 0x3606318867a9a9f 0x2afc28088150b36 0x74c409875b0616 0x147c4068cfd0c22)))) (q (q (q (w 0x2d0c5c28531101e 0x2e165c2852b1016 0x33f62a9818d1225 0x2b41cd83b50aca) (w 0x297c47e8cc5016a 0x259c3ac87fb1002 0x2014222880b0a56 0x360c40481d31026)) (q (w 0x1f64122880f1276 0x126247ecb85046e 0x34740a383d50846 0xff43098cef12de) (w 0x30c07344998746 0x19f46c2c46d0176 0x19826c3c3a30082 0x361a6c4c44d0572))) (q (q (w 0x1a840b488150c62 0xff46c186251012 0x74c409875b11fa 0x2e14122880f12ce) (w 0x17f41f448fd8c26 0x362e0d382869b0f 0x20326c6c967019e 0x14026c7cd8d157e)) (q (w 0x18c46c6880d15c2 0x1d6c1858d8f102a 0x91440788fd100e 0x74e0e98813170a) (w 0x74c3088d8b1019 0x259c47e8807019e 0x51434941d38ffe 0xfc430383ab01b6))))) (q (q (q (q (w 0xa123adc48f07de 0xc0c47ec3e90bfa 0x74c3fc4967819e 0x2b860a380da83a7) (w 0x24860d181a11241 0x2caa5c2c7290909 0x2632595c2470abe 0xff44b24d8d8892)) (q (w 0x1ee41468b749b1f 0xa3467841d383a6 0x364618b84de96eb 0x364e31985570cbd) (w 0x25961fe828d12c9 0x198a6cac6111251 0x25226cbc3b70bea 0x5243484d998bee))) (q (q (w 0x366e2dd86150d1e 0x367624786a50d1d 0x1772668ccd10cbd 0x140a03dc07b00fa) (w 0x18543894d9f8b6a 0x84427d47138d3a 0x185c1f74da18426 0x6740e74da3891e)) (q (w 0x1ae438282f69b4b 0x33d667a87d88d73 0x369e08d81210955 0x327268fc4411a3d) (w 0x10d42554c9d899a 0x10ec23884a69b53 0x36b62fd84e09b57 0xeec6d7c5f909bd)))) (q (q (q (w 0x18cc2a9865e9b63 0x36d654c865c9b67 0x10ca585c5771615 0x36a1d6c3ad013a) (w 0x185c1fc83ef0806 0xb8c1708781091e 0x36de19e800f0022 0xa626dcc9490f59)) (q (w 0xd845414dbb855e 0x185c56f83f886c3 0x2a0e1b7837106e6 0x2b7e3268617173d) (w 0x88e10f82230315 0x2e7e324865316ad 0x36d42fa8c6f0255 0x2d4a6dec4451536))) (q (q (w 0x36fe44885850aea 0xe8c1fd846119c5 0x13e42f986789b83 0x13a26e1c30308ea) (w 0x25b45de4dc58a86 0x29526e3c61112db 0x295633a86730c46 0x2ac26e4c2690545)) (q (w 0x2340e84ab18c62 0x16d4285408d839a 0x25de1fd89769b97 0x37365ca85d10a81) (w 0x373e265850d09f5 0x1a3a144c25f0511 0x1efa6e8c37306e2 0x61e0c38dd384da)))))) (q (q (q (q (q (w 0x2bf2144c0cf0511 0x14342704dd58ab2 0x300436c4dd78996 0x37662df86909803) (w 0x7aa6edc69b0c4d 0x2f416f421f843e 0x20aa6eec3d507a6 0x1a844154ddf8d5a)) (q (w 0x1a9c4174de19062 0x8fc3f74de39056 0x8fc3f34de59052 0x1a6c3fb4de79042) (w 0x8fc3f44de98fea 0x1a6c46d4deb9046 0xadc4e84ded91b2 0x37c621a86709bdf))) (q (q (w 0x285a6f9c6491b91 0xcec2334df58ab2 0x37e64c787809bef 0x2126fdc9ad19e1) (w 0x16b433d4dfd8c62 0x57422684aa9bff 0x380e13587be9c03 0x34141eb4e0584da)) (q (w 0x381e1f6868e9a0b 0x37da704c37f1c01 0x18c433c4df78662 0x12e02581d09c17) (w 0x11d44f685f507c9 0xba417889129c1b 0x38464878a169c1f 0x1bf628884cb0df9)))) (q (q (q (w 0x12aa709c3810951 0x12a70ac38102d6 0xbfc1ec404b811a 0x2ebe2888bae811b) (w 0x2992281c1af0a05 0xf3c5a04e178166 0x26644c484ed09d2 0x145c2d18dc29313)) (q (w 0xc2e018830a8a2f 0x175a5a0c5790cdd 0xa9a6e1c55d045e 0x3419d8b23043e) (w 0x138210fc10f04e2 0x22ca591c4cb0a22 0x373270cc8a50746 0x3c3a34dcd8ba6))) (q (q (w 0x4270dc8990022 0x259a70ec45908be 0x1ed443a8e1f834e 0x238c146828f0fae) (w 0x184c45b861111aa 0x33c6864e218c1e 0x388e2be866e9a1b 0x2612712c57309d1)) (q (w 0x79c1534e27851a 0x38ae05c87469c53 0x1804337854d14e1 0x38b635389c494e3) (w 0xc32408c1d31021 0xc4187430d8062 0x32561348c94861f 0x2d4a5cfc651173d))))) (q (q (q (q (w 0x200c5b14b539122 0x2e263f28b8896c7 0x309a26dc4db1835 0x15f46274c1b8af2) (w 0x313e2bf84e6984f 0x2e1a717cddf1049 0xeac0534b87984e 0x2c961d58b24814f)) (q (w 0x3672370c0290dc1 0x194c10f4d9d8c2e 0x211e1388846843f 0x2a5265ec6351979) (w 0xacc559450d8a1a 0x2ace44b8c7e952b 0x1ae263fc2db19b9 0xda45d246b985ae))) (q (q (w 0x10863208420974b 0x336a320c36915f1 0xb6c6a14af986d2 0x2486013892099b7) (w 0x2e5266ec3691ad1 0xdac6ae4b9586ca 0x2ee61b48bb89a87 0x2eea6aec2d71c1d)) (q (w 0xdac2d04bbb8a62 0x2dbe5558b6e8b43 0x2ff26b4c3651b99 0x91c6b04bfd980a) (w 0x2ede23a8bb69ac3 0x37361b783730a09 0x193c325864d16c5 0x25de1d189769c1f)))) (q (q (q (w 0x339a10fc009043d 0x148c65a430f861e 0x2aa601e8aa8996b 0x2dba673c1ef1a29) (w 0xd9460f4b6f804e 0x242422e866c983f 0x38c671086249a2b 0x38ce20682911ad9)) (q (w 0x79c2bb85b50a95 0x16242bb8b569c6b 0x2e0e0ce8b829c6f 0x65412182311519) (w 0xa1c51d81c504c2 0x28ee0d380411486 0x38e61d18d1d1a09 0x2b2259ac52b1669))) (q (q (w 0x282c5214ac984de 0x38f60548aae9c77 0x2d5a71fcb431195 0x39a720c5810ae6) (w 0x11243324e438082 0xeac06b4e458aca 0x391e135827681af 0x2c12724c5750cdd)) (q (w 0x19444ff4b058a8e 0x392e02f874293ff 0x39a726cc9504f5 0x217c13d4e4f8076) (w 0x394e22283be9ca3 0x149c72ac2ed1b61 0x27fe0f489fe9caf 0x17a272cc30d07f1)))))))) (q (q (q (q (q (q (q (w 0x2d2a1a9c5ef06a6 0x2d46494b4b815a 0x261e19889869cb7 0x235a72ec26904ed) (w 0x397e46f88bf0d4a 0x398641886a31049 0x19c24d8c9b104f5 0x190c731c66f06ba)) (q (w 0x14ac4374e658d36 0x14c44354e67918e 0xb12733ce670a4a 0x163c0084e698446) (w 0x16442be80109cd7 0x20c428b88289cdb 0x39be412882b1036 0x390a734c1411cd1))) (q (q (w 0x15ec7354e71819e 0x1f2c12288bc9cd7 0x235c2ac88dc9ce7 0x6bc5644e759192) (w 0x39de11482ca9593 0xa0273cc12d1319 0x387c40d4e7b8bee 0x1f4458688d69cfb)) (q (w 0x3a06146898e9cff 0xc2a741c4450cc9 0x101c7184e858802 0x226434d868e9d0f) (w 0x3a26710837306e2 0x200c31b854d120d 0x3a3612f82809d17 0x207a747cdcd1111)))) (q (q (q (w 0x197a745c8951d16 0xdbc55f4e918572 0x285c15c881e9d27 0x22342a68e931132) (w 0x1402749c8951112 0x31c1424e958c22 0x2f43984e9784c6 0x348c431473184f6)) (q (w 0x160c43c88850a9a 0x1cc613487309d33 0x223474581e31d32 0x11343324e8b9d26) (w 0x22046798d8c9d27 0x364c44c86350d4a 0x17bc50b86650cbe 0x3404114822d047a))) (q (q (w 0x1da41b1836d06e6 0x1f9440f82b7106e 0x153444688951d16 0xcc0b480e89b1b) (w 0x179435581cf1102 0x207c0378a370ce2 0x17f46b34e8b8152 0x21f44a480cf10c6)) (q (w 0xa8c162869d1506 0xa2c3d180db1d16 0x1c4037827504f6 0x2a0e747800d0c92) (w 0x2244353825b15b9 0x222403880671442 0x2a0c3e281931b9a 0x7ac67481890a9a))))) (q (q (q (q (w 0x309c5c38a4503da 0xccc03883351b1a 0x19dc1624189911a 0x19c434e82c483db) (w 0x1c4037827b146e 0x192413482a70542 0xb2c0f88a209507 0x359e31e8ce9852e)) (q (w 0x97c16186951132 0x1c4037837106e6 0x3636401881f0552 0x3a2e321869d1ba1) (w 0x18f453e8ce91121 0xaa42a68e8b1132 0x29f640f880304be 0x1a9c44c8d671121))) (q (q (w 0x97c154854d0d3a 0x36344f5889099d3 0x207c53e860519d2 0xcd45228a831006) (w 0x22240c4854d0666 0x2d0a4f5c88d1b9a 0x8f436c4a7d817e 0x2a0e165871b045a)) (q (w 0x1a9444089370f45 0x7341458a171132 0x2b722f2c54d0bca 0x207c15b85e51cee) (w 0x22344f588950fca 0xdcc74a45e58fca 0x14040da49eb86de 0xdbc038837304d6)))) (q (q (q (w 0x2d8a0dac8e304ea 0x359e13a8ce984d2 0x17940da81c915b9 0x39ec32f41b5911a) (w 0x207c3f2854d056e 0x97c1508b6295bb 0xcac162828104ba 0xccc038806f066a)) (q (w 0x225434e8667033a 0x6d40ce818915ba 0x22220dac88d0bca 0x6d43e245e5957e) (w 0xa7c32782c4836b 0x1c4037829f854e 0x19c4e44add84d2 0x22340da818904aa))) (q (q (w 0xc0c5d941898f8a 0x21e4677887d036b 0x218c1b783711a46 0x3a544444bb38a9a) (w 0x6241b783731766 0x363611b8d009767 0x39043f28e8b903e 0x2ecc4428a450b06)) (q (w 0x6244468333066a 0x18dc158865e9767 0x1f9474588949d1f 0x223419985831836) (w 0x29ac6e64e8b8312 0x64c11b8a211112 0x2214294854d0fca 0x18c47484dcd903e)))))) (q (q (q (q (q (w 0x309c71b881f0a9a 0x2ecc4488e8b1b9a 0x3a5644683330312 0x3a4474cc5f71485) (w 0x3a5444c85e5103e 0xccc6e68c271c6e 0x3a2c2a6888d06de 0x6265d988910312)) (q (w 0x13922f2c6170eb5 0x674579475b85da 0xdcc52182811112 0x18042854bb386de) (w 0x2b6a6e6c36f06e6 0x2bcc4444e8b85da 0x30c143819d034e 0xdc41b9840307e2))) (q (q (w 0x28dc13d4e9186de 0x207c15a87e49d2b 0x8a469688809d37 0x17ac2f386ab103e) (w 0x624446836d06e6 0x3a7e04e827a9d3b 0x2222750cc3d1005 0xae41654ea38a02)) (q (w 0x225440f82291d4b 0xdb41b985eb1d3a 0x1b20c4c88d0312 0xaec568406d84d2) (w 0xb0a74ec44d111b 0xdcc34a8dd10c9e 0x3746038806f06e2 0x3a9e1f883ab01b5)))) (q (q (q (w 0x3aa644c8e211ba1 0xdbc03783711d4d 0x6160c281b09d4f 0x3aae28b89eb1111) (w 0x2f52756c9ad1021 0xdcc13581b11c3e 0x18140db836f00e2 0xa3c7534bd584ea)) (q (w 0xdbc1b8862907de 0x2d843d14ea78c26 0x62440f8ea7080a 0x62475588629d4f) (w 0x1e8a753cea710fa 0x207c0c48a570c7e 0x3aac75388809d57 0x3a543384ea79d52))) (q (q (w 0xae44088895139a 0x18444448b7114fe 0xb1475386050c02 0x1bc40f8ea90cee) (w 0x273630e818900e2 0x207c74ac2451d49 0x373c4424ea78312 0x22240d385a313c2)) (q (w 0x1a6c44c818913d6 0x27364e68ea7112a 0x2dc24f5c47512c5 0x6244e6881f1d36) (w 0x373e3678044939b 0x2a1274dc6490ce5 0x21e416882cb0236 0x21f4338843508c2))))) (q (q (q (q (w 0x91434f8dd10c2e 0x2d7a6e8c6430312 0x22040c48ea782c6 0x374644a8dd11d53) (w 0x2a143d18e9110f9 0x3aae21a811b02b6 0xa4c757c25d04e9 0x27340db8e911766)) (q (w 0xa4c4d680049767 0x52c4e68891036e 0x284431d8e78800b 0x169c2cf86410cfa) (w 0x17742eb808106f2 0x14bc41b876906c6 0x27344488189048a 0x39e607982748103))) (q (q (w 0x19cc4d88e918c12 0x1443180810a9a 0x3aac2608bb310fa 0xb2c1b683710762) (w 0x62412282d10296 0x218c5ea887c800b 0x10241fd87a30526 0x1443c84610982)) (q (w 0xdb41b882d10296 0x27340c48245036e 0x22546e888991d52 0x20608d8c24800b) (w 0x2bca1b6c1a71639 0x207a431c36f06e6 0x19c41f4005800a 0x32e23b6c76d00de)))) (q (q (q (w 0x114c6da483f8572 0x2aba4e6c0050166 0xb2a579c113013a 0x31a440f4b1d855a) (w 0x2bca5d9c189000a 0xcac5d98b6300de 0x1992579c3350666 0x2f562af8bb388aa)) (q (w 0x30960c48b71103d 0x2f43d189cd10f1 0x196c13d89cd8172 0x196e1368c25000a) (w 0x15342ac8c6d1109 0x2a405e89cd10f2 0x140c4865b17e6 0x27362cb84e88cb7))) (q (q (w 0x207c1228d010009 0x9a414f4c698312 0x30941568b630eda 0xccc03783350656) (w 0x207c32d8af3000a 0x1663487e500e2 0x263214fc30307c9 0x4b41238235068e)) (q (w 0xb2c1668cd10cca 0x1da41b185210506 0xd1e0c48559106e 0x329c330841b1ac1) (w 0x197c2af82990596 0x200c20dc63704be 0x20dc3b48363155e 0xd8c20d465b8312))))))) (q (q (q (q (q (q (w 0x106e0c488370ed2 0x832002c0050f89 0x19e033832b00aa 0x35841fd844f10f1) (w 0x52c0a9887d161e 0x1adc1668949093a 0x18d444c84350d1e 0x285c33285f70c5e)) (q (w 0xa2c2a687a30cbe 0x8fc3f289ad00ce 0xdc41b982cb0452 0x1441b876906c6) (w 0xae40c486570b96 0x106e156841a86c7 0xd8e20d83631005 0x1ade0028ced16e9))) (q (q (w 0xcac27683cf05f9 0x196c002828d0c56 0x1d021b1c3630d6e 0x106c40143cf84be) (w 0x252443e441b935a 0x285c2fb88990c2e 0x39dc033854d0cbe 0x1414587a306c6)) (q (w 0xcd419589cd0836 0xae40c486570b96 0x18cc31a834680cf 0x6242ac865f0bee) (w 0xcd615c8067110a 0x184471080851111 0x1bb40cc43478312 0x24344014363800e)))) (q (q (q (w 0x22140c4855919da 0x1419a889100ce 0x156469140678572 0x19e033881e866b) (w 0x1c4220dce3d1535 0x2f841f8465b8d8e 0x1bb60e680048d6f 0xb4a3a0c3851889)) (q (w 0xdcc57a4769848e 0x185c35a476d86e2 0xfc41d183fb07f2 0x6242e5836f06e2) (w 0x20de0b489e68f8b 0x1cc451b81e315b9 0xb3a398c06f155e 0x221611f82cf856a))) (q (q (w 0x58c0c487310fca 0x225440f84611102 0x3104401473180ce 0x207c23088810e62) (w 0xb2a398c067112a 0x1a7c4f747e5856a 0x1bc5578467146e 0x19bc134833300e2)) (q (w 0x19c44a832b173e 0x27be11f87e4921b 0xa8c43e899b0589 0x19ac0548a37150a) (w 0x2e7c134890d155e 0x1bc1b8832b06e6 0x10d4033889500e2 0x2222486c73110f2))))) (q (q (q (q (w 0x2264431899b977e 0x21f4140876d033a 0x2a41618a8504be 0x624038806f04f6) (w 0x200c3988879086a 0x142c4cd476d921a 0xa0434c819d1132 0x1db412e86050586)) (q (w 0x1c4037837106e6 0x2434401818906de 0x22241e78dcc8edb 0x6243b683b3177e) (w 0x1cc443c8067112a 0x10521e7c90d1006 0x33c43e83f10f8a 0x22040b480e30186))) (q (q (w 0x22541b783710d3e 0x1e8c40f861d00ce 0xa8c04e811286e3 0x2abc0548371058a) (w 0x9a433889ad0516 0x1c4037832b173e 0x19c44a80050666 0x207c1e78ea100df)) (q (w 0x1e8c14586ec80e3 0x674038822914f2 0x1bc401825f0502 0x1be002881f079e) (w 0x225444c86431d11 0xd1c751406780ce 0x6241b78373177e 0x1bc44880670c7a)))) (q (q (q (w 0x1c631e867a80cf 0x120c4c6a90c51 0x2244033880319da 0x36a4339400580de) (w 0x1be14889aa80cf 0xcae25383430951 0x136c3fa858311b1 0xd0e3568bf88667)) (q (w 0x237446084011169 0x2d4c3228e22868f 0xdbe5bc846308b6 0x38d21b0c36105f9) (w 0x2ab426f43718ca2 0xf3e3228bea86e7 0x2d4a376c9d907a5 0x1fca398c45d08ca))) (q (q (w 0x62c3ef436f86de 0x1e8e22288fa8edb 0x93a039c00500e5 0x144fb424f800a) (w 0x24600280908f8b 0x2bfa008c0050021 0x140074803800a 0x9460028250801f)) (q (w 0x295240fc0051471 0x146db4863800a 0x21f60028e1c90f3 0x39b2440c0051cd5) (w 0x2cb44544005800a 0x19a61d9891d0cd2 0x22262558419090d 0x121a448cae107dd)))))) (q (q (q (q (q (w 0xf2c27548958e66 0x14ac289886c9133 0x1f0428887ce91f7 0x119459848fb91f6) (w 0x1a6c35188c0921b 0x266c4d188e09337 0x268e05480e29337 0x276643989c50fc1)) (q (w 0x27de45c8d231175 0x28e6016803107e9 0x2e5a52ac69d0321 0xc6a54dc82b0aea) (w 0x4439a4add8dc2 0x2bce12282d295c3 0x2d4a57ac5bb1b39 0x2bfe3388e6308ba))) (q (q (w 0x2c3e17d858f09d5 0x2de600780110e95 0xcf4007801105bd 0x4441a4b9785f6) (w 0x443c04be1801e 0xb844994bf9801e 0x117c1fd887d001e 0x31161d5860c984b)) (q (w 0x31a6232845d1c35 0x1934636cb9709d9 0xdce17283729b53 0x36de296852110d5) (w 0x36dc463852710dd 0x37362328be09b6f 0x18326e8c69d0ce1 0x15e42774e1d8c96)))) (q (q (q (w 0x2e460618b909cd7 0x142a736c57d16a5 0x11646124e898b82 0x190c34f868e984b) (w 0x3a8e5cb84e69d43 0x34e2754c5371949 0x19345cb4d39848a 0x3ac61858abe9d57)) (q (w 0x17a2759c45f16a5 0x2f8275ac5e7012a 0x1d2275bc7eb0afa 0xb2a75cc00f0022) (w 0x1240394ebb846a 0x3e607c80ff01b2 0x2d4a07fc00f0f39 0xe4a75ec58f0af6))) (q (q (w 0x124c3474095812a 0x15cc5a94ebf8c9a 0x15dc5a94ec18b02 0xc72761c7f30b12) (w 0x15ec2774ec58dc2 0x3b261ba83189d8f 0x15342c68c4b0bb9 0x3b3621a84a69d97)) (q (w 0x10a07fc01101fd 0x1362767c31b141e 0x212c4534ed1817a 0x36263188d889da7) (w 0x1f7a76ac6490cdd 0xbf46274ed78172 0x3b6e0ab84a69db3 0x26ca76ec2ef076d))))) (q (q (q (q (w 0x297a76fcc4f0d6a 0x1ad257bc2ed15ee 0xbfa770c6730b0e 0x3b843384ee386b6) (w 0x3b9611b81c09dc3 0x3b7c76cc3571db1 0x135626a86c49dbf 0x2dc773c18d123d)) (q (w 0x111c5328af7015e 0x3b7e76f8c109dd3 0x1dca775c2b915a1 0x3bb6012802915ae) (w 0x3bbe16c8e0d1081 0x3bc6266853709c1 0x3bce0a7815f0d89 0x1362709c1611c25))) (q (q (w 0x57c3644ef58172 0x364c491871d029e 0x2eda77bc2b91a3e 0x2f325dbc2450a5e) (w 0xb4419584a90486 0x8c418187149df3 0xd9c168832b1df2 0x9401483ea9df7)) (q (w 0x3bfe11b8a889dfb 0x11dc1f54f01856a 0x19c42bf86b49e07 0x18cc2b64f058ce6) (w 0x3c2625082cc9e0f 0x19f2785cc431171 0x7cc2704f0d8c7a 0x3c4615c8c989e1f)))) (q (q (q (w 0xfa2421c2e31085 0x30ca789c3a10132 0xad44914c3388e2 0x3c5e5968ee09e2b) (w 0x21ca78ccb2d0ce5 0x3b7c35a4f1b8606 0x7540c54edf9366 0x243622e890c83ab)) (q (w 0x1d2a658c2b91961 0x32dc13d4f1d931e 0x3b960d38ee49e3f 0x3c8636e82431875) (w 0x35437186e719ae 0xdac2d682d908f2 0x13f41318a0b004a 0x290c6c588f911ee))) (q (q (w 0xbb44e54f23834e 0x3c9e55787f89e4b 0x1c52794c51d1e45 0xf742074f2b8346) (w 0x32a412186d89e5b 0x128433d871b05a2 0x2bdc2f984cd0886 0x11e423882ed09c6)) (q (w 0x1fb417687e09e5f 0x138c2f9867c9e63 0x1f743f08f311e5e 0x32bc3f687550fc6) (w 0xa0c04c83b89e5f 0x31d435e8cd7073a 0x128c0df82d09e67 0x3cc479783190636)))))))))) (q (q (q (q (q (w 0x2bda797ccaf0fc2 0x128c24f82d1037e 0x3cd617683190636 0x2e4a79bc2f509c5) (w 0x19fc31c8a4106d6 0xa025c9c67d1416 0x6742824f3999ae 0x248279ec59b1e77)) (q (w 0x3cfe140828301a2 0x9ea5dccbb90631 0x163476a4e059c0a 0x15f400787349e83) (w 0x3d162ba8bea9e87 0x1b8c3738f210d79 0x98c09a85ad01aa 0x38ec6c588f904c2))) (q (q (w 0x2582373c1a71486 0x182476f4f2184d2 0x31cc1404f4784f6 0x362c47b82a498e7) (w 0xa960d3851d1c76 0x3ccc372800101a9 0x385414d86d90d8a 0x234428f88708003)) (q (w 0x10d46624f338d2e 0x3d2671a8bf8998b 0x33c2183c65b060d 0x18445c5465b9cba) (w 0x2e4c0b58efa9e97 0x18ec1408bb70346 0x282c33f88930c72 0x23bc42589ed1c1a)))) (q (q (q (w 0x11d477782a51dfa 0x2edc42588dc976f 0x383641c8ee0976f 0x3cbc6278ed91e09) (w 0x14cc23c86e70dc2 0x1f743f089630c92 0x1f9c3ec87f10eaa 0x3bf60b18b5f04ce)) (q (w 0x258c774847909a9 0x2abc40287fb1016 0xb4412182671882 0x9c1434f2f82c6) (w 0x3d1c7974025804a 0x299449d87489e5f 0x2e44c787710026 0x14cc79780a901e6))) (q (q (w 0x8c411b8efd16be 0x31040b182d10486 0x3ce2797c02501be 0x29a405b80af1242) (w 0x1b2436c87250712 0x111c4b184ab08f2 0x94797883310ca 0x2d7c16882430462)) (q (w 0x3be2797c16304ce 0x2d7c33e86390c76 0x3cb67968f2e9df3 0x39e61348e79155d) (w 0x2abc079898f1dad 0x1fca797cc411022 0x3cb47974f4d9276 0x3ba449d88ca9e5b))))) (q (q (q (q (w 0x11e426a88730a66 0x21643c587f512c6 0xad446c8243114e 0x24ac5af82d10572) (w 0x2372797c16304ce 0x3cb479788a51e22 0x2e44f58df89e23 0x74c147826904ee)) (q (w 0x38b44514f2d9882 0x8dc12286490fce 0x58c62082d103a6 0x22d2796c4051e5a) (w 0x27ae2238eeb13d6 0x3cb44f58ed31135 0x1ee24f5cf11080a 0x27ae4f58c411cf2))) (q (q (w 0x3b4e2fe89210501 0xbbe05b82ef1371 0x29941db80af1da5 0x20ac48b882705da) (w 0x12ac35f84790702 0x111c40b881d094e 0x3b4e410881b05de 0x18ec14083771e55)) (q (w 0x19fc2528d6b0c72 0x35ae33e8e3b1416 0x19d4277835705f9 0x245c35a882b1d96) (w 0x38ee416881b0a66 0xc7c2fe81bb0501 0x209c1768af7076e 0x3b4c6b584a31c76)))) (q (q (q (w 0x111c40b881b0a66 0x1fe20ddc82d1042 0x3ba42b644a39cf2 0x12ac35f837714ee) (w 0x128a71dc533088e 0x20840dd882f18f2 0x3b2e5a188268947 0x3b4e134828f04e9)) (q (w 0x3c465e189ad0ff1 0x128c2028823051e 0x1f92251c9eb0f76 0x3a447a349eb846e) (w 0xe5c7904e919dbe 0x19247708435076e 0x90c0de8adc9e57 0x3a345998ca70596))) (q (w 0x202412f863d0556 0x3a4445c82ed1e56 0x22ec30c89eb0fd6 0xf7443485330dce) (w 0x22fc44e884510fe 0x103c06f88250eee 0x15bb 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1081711380330687280363904306792145563225874438),(2,1139541012483776675),(3,14942159955973048942596),(7,128657491853459),(8,128657491853475),(9,131952268165232),(18,7),(26,22542136057861),(33,9740061028098951421956),(34,9740205143287027277828),(35,9740205152083120300036),(37,101166412513432),(38,1053962173800874068),(47,14942214005766452543494),(51,9335178530952758034464),(54,136351992578200),(55,1139547610023272601),(56,8523726907),(57,95668115996806),(60,4362215433),(61,508966138500227081),(64,46734747607073),(66,69827176570983),(70,8412706206641659936916),(71,77380661420846271945711688),(72,105015240040582),(74,123159329734833),(75,62870636635070971071570060),(81,10403119255),(83,7933059316282608001171),(93,8191327264458147020934),(106,10256777031044749778962),(107,9076798002144061104275),(109,86871620378770),(110,117658348617879),(112,1157564209166270528),(124,4381532844222661455497714086346886),(127,1053962173263577112),(149,563017030140862524),(189,7449493551),(193,3615787041520936583203),(194,95668988608679),(195,12013854784),(196,9335174032859279851704),(200,9445872513900143747292),(205,11419197076555677939049360733958707010131013451780),(207,9335183033460592312404),(214,10847144907794660253730),(216,95668787273890),(217,126455515512999),(218,463926292795433001),(221,5152358511949068602386677995405353),(233,16711630906),(234,97867676278827),(237,18611443541021799205431631442608496683),(246,105015038689407),(255,140754468700286),(269,77380624486822979907141840),(271,120409074008211),(273,105015307264163),(277,22541666254865),(284,3837125451857222836232),(292,1582186420220897410657437207363590),(295,1085464828586475654),(296,1085464828318040198),(299,9445818464105129156753),(307,6510207008),(324,47832715542553),(333,53332488216599),(335,463922444504809545),(338,572023680042459177),(359,35737349496864),(362,10872832067),(367,108312768168070),(368,13355991186),(369,116009349562502),(375,53332018798597),(379,11953868503918762827780),(380,6571748327399428433339004699746324),(382,14228750533),(383,15302492357),(386,179226167279687),(387,252561531298705554139634515972),(388,179227241136199),(389,1753287),(390,1884359),(391,1121528813467664583),(404,14942340130748496445506),(405,53332622811168),(406,112710814679174),(409,8744788083430233243692),(410,4612194981816908292169),(411,120407396073606),(412,129203489095814),(414,128657491853447),(417,1121528813467664599),(419,9298136362446528184406),(425,1153054011731583152),(432,125908310073485),(433,163421384845592134983488684036),(438,572019281996062761),(439,9445872512799557484588),(440,1085496718316232877),(441,76473782453562376972968034),(451,12396644407632368042000),(452,12396716465226405969936),(453,12396716473473078755344),(455,56630687899689),(457,123159329734800),(458,131955422757008),(470,9224371956933029175443),(471,981902380739747986),(473,139105066270805),(474,3837377677628765667349),(487,9335183024663962124328),(504,999917878962077846),(507,1076422440328495152),(525,842241856305274962),(528,50033483800596),(577,12913153249393756520478),(578,12913288357932669026334),(579,12913288357382577635358),(582,1013430326977323167),(587,1008928926708973726),(588,76775977033002188277334168),(589,1144036915530088606),(593,628941247809713382362732028001),(617,255045572327589054522597621764),(618,980472087565765057750176497670),(620,9224480020230516654214),(621,1139541005369638956),(641,1108016365720379555),(644,1108012515214614567),(646,4685981958111746515017),(651,4685981958111478079561),(668,14905536726140376105006),(669,549500184615862322),(694,2271899778577775274351287710793772),(696,10883876259756947587076),(720,153826074712310752356334116195437035700228),(725,69827176521775),(727,13503521126143666995246),(728,13503584177088541573166),(729,13503584176538450182190),(738,1080995317913796782),(739,1144046262788374702),(740,1144045712696983726),(748,16980467941),(754,77380661308242536896708760),(799,62126769381401),(800,2576128491667288936085706539925510),(813,828743703685767229),(820,9482770507297128644734),(842,1153061708313116862),(843,126455112474729),(859,67103352950434535405985812),(860,207996898847158477818741964804),(861,14352044320389790793794),(862,14499438098204019703812),(863,508960090381426720),(864,15838511168),(865,14794766178158820032578),(866,14610172612439680614406),(867,15089733908562725355524),(868,15089787958356128956422),(871,3252489),(872,3350793),(874,3350797),(875,14351918195407746891782),(876,14462598659850004201478),(877,3187055),(878,14794640053176776130566),(879,3219781),(880,3763523139640452431888),(882,3252503),(883,21103604058725962131971427563536056326),(884,3350811),(886,633901773896604304574244364498),(888,3252519),(890,3350823),(891,3219755),(893,3350827),(894,463926292795432998),(897,10872832079),(899,136350717378708),(900,3252549),(901,3318085),(903,3252551),(905,1148557009375518910),(906,277332120402588647808542720046),(907,4169432588350818648072),(908,35738087694377),(909,14499618272979467206722),(910,15053020595190753755202),(919,3318111),(920,9335169522662314254456),(922,10872832072),(923,94568872820780),(925,92369849565224),(928,62128917282833),(931,139648849559678),(932,125355198398564),(933,126454710026342),(941,3984965149813551734820),(945,15436439719),(948,508942496047562769),(950,9150386794763239178360),(952,116559105376340),(960,117658617004118),(974,89070643593240),(977,4612140935321771196489),(991,10872832064),(994,1148522920890466438),(1007,136350314676344),(1010,4362469421),(1022,102265454215226),(1025,8043699254927503499411),(1032,12483231802),(1036,138549337931900),(1039,140754468872421),(1050,123156175143008),(1051,4169401045560368406553),(1052,2056340),(1053,1139532766214004890),(1055,563012080190693401),(1057,8117526748223207784582),(1059,8117526761969183522950),(1061,69827377766487),(1063,954829648503144489),(1065,65894279507321682803384404),(1067,986391133604241542),(1069,995415926722871430),(1071,990909029164671124),(1073,76473745632150523075043526),(1084,77077655090088882574966870),(1086,1053966022695624867),(1088,1067479020399337635),(1090,62126769414176),(1092,866596112242180292797012377630),(1094,69827377725485),(1096,609131789255712101704511185042),(1098,15053110669932885622814),(1100,1062975420973654229),(1137,2023608),(1138,62126769537069),(1139,62126769528877),(1140,1080990369707925609),(1141,62128917159968),(1142,6308945942),(1143,6510272543),(1144,508963939410526255),(1145,47834259308569),(1146,11946762393),(1147,811046),(1148,60480119693353),(1149,126455112343653),(1150,47833453740054),(1151,136905708208297),(1152,140754603155625),(1153,9445818464106471301265),(1154,2271823009066154195719340926566406),(1155,563017030878896187),(1156,140754468954238),(1157,68726725025851),(1158,1139539363417989184),(1159,1876077),(1160,9445872513899808170197),(1161,2150158270771006118228631549427716),(1162,1153060609606820059),(1163,16980517093),(1164,1458197),(1165,12819316881),(1166,139105066459262),(1167,14647012050793696116740),(1168,193138594917351635189179219972),(1169,292766964148150304),(1170,3984965149814423920681),(1171,486445391383207977),(1172,140754200477865),(1173,6510092348),(1174,140754200477849),(1175,828759099802067089),(1176,117110337847449),(1177,9076798002144061595846),(1178,1153058410315030681),(1179,53330676514841),(1180,140754603155640),(1181,16175112365),(1182,1153054011127341201),(1183,1130522268021661844),(1184,68725987065888),(1185,11342651540),(1186,14295572633),(1187,121504424476780),(1188,5838880793),(1189,130306959974460),(1190,97860897153046),(1191,193140408490553001469529890820),(1192,1126035161471426738),(1193,68727664713788),(1194,990910679572750483),(1195,12349227080),(1196,11342651464),(1197,35738154827801),(1198,572010485164728352),(1199,14295646361),(1200,1139545959749345458),(1201,53332622876737),(1202,136903627808937),(1203,463918595274227737),(1204,14161477780),(1205,14295695507),(1206,9372054006909684719814),(1207,9076770979996407218326),(1208,1121531561441165465),(1209,136905708183705),(1210,140754200355000),(1211,1139534415213011092),(1212,140754603188460),(1213,9335174021313602404500),(1214,15772459181),(1215,125908645748947),(1216,972894631594459205),(1217,140754200355032),(1218,16577396884),(1219,138554237518045),(1220,140754200338601),(1221,12950091770787864870978),(1222,2150158270771006118235229424582662),(1223,1507491),(1224,122610177499282),(1225,1139545961427255474),(1226,1335444),(1227,1153060608667132101),(1228,140754200232105),(1229,1157562001888608352),(1230,101715094208552),(1231,9482581286284998475860),(1232,101715093749800),(1233,81915763957782),(1234,1157564200911634496),(1235,7859114700806403817619),(1236,954858789118541908),(1237,1139547610023395481),(1238,1532088),(1239,12550742169),(1240,139104060407956),(1241,1153060609606852781),(1242,797230050293841964),(1243,12349284499),(1244,53332018757652),(1245,9408839395470833500310),(1246,9408852906269715611798),(1247,47834460618772),(1248,125908645748885),(1249,990912329042010260),(1250,1153060609606951085),(1251,563017030879158357),(1252,96768634470544),(1253,544992186539212836),(1254,9298240005718412984492),(1255,68725651243067),(1256,572025878931275821),(1257,117109935120537),(1258,132506923606212),(1259,1153061709319864540),(1260,9445858998145606287404),(1261,1085468676877262984),(1262,1153060609606910045),(1263,1153060609605869661),(1264,16980418733),(1265,1062952328209211555),(1266,140204713124056),(1267,508942496047669280),(1268,1153058408905760952),(1269,4362444841),(1270,69827176439895),(1271,7583834157),(1272,138001259675772),(1273,9445881521098324631742),(1274,9408979025751650787518),(1275,69521647352004485703180361),(1276,9298167914030587977789),(1277,9297996750854388424749),(1278,1148557009979646172),(1279,129205166956698),(1280,4685981960860659884105),(1281,68725651243059),(1282,9076798002144061079635),(1283,1139548160853287085),(1284,9482765981148183789652),(1285,8523595827),(1286,571990141984718890),(1287,468414498119122961),(1288,51682885672982),(1289,499958389490360388),(1290,76776013998561125484421298),(1291,69827377856572),(1292,77078097870493995576549554),(1293,4169450606599229276177),(1294,4169450606599229415441),(1295,1744450644276205706123557501714436),(1296,544994935452770340),(1297,76776124706047714859458758),(1298,990912329042010308),(1299,9076811514592278274246),(1300,1108018015256764614),(1301,1148557009375551696),(1302,9445818463007631270096),(1303,1139531116543770772),(1304,8449599696438547857613),(1305,563017031214735420),(1306,121506639339666),(1307,121506639339669),(1308,1108004270019068039),(1309,2109625644956121478571089748893721),(1310,463926290177925156),(1311,4612172464368527048740),(1312,409607),(1313,6912622633),(1314,9335119983066211024996),(1315,1139539910891774092),(1316,4990044740971051716564142931869744),(1317,37782916828106975730958372),(1318,1143983577336324105),(1319,139653815451748),(1320,463926291318808617),(1321,16980418765),(1322,9408979025752724644060),(1323,1153058410315128985),(1324,328785314934104084),(1325,108308070047764),(1326,436889298781020180),(1327,454914145604149268),(1328,454911396825079828),(1329,3837377677627759034388),(1330,454916894383218708),(1331,1121531561575383193),(1332,46734680629268),(1333,752158315597078564),(1334,4169450604949156732964),(1335,1062971021853065389),(1336,633901773785365329449044320329),(1337,3726571092053158297625),(1338,4362567705),(1339,14610298737421724516418),(1340,4362559513),(1341,15368822853),(1342,15369183381),(1343,6912696361),(1344,436895897998401561),(1345,17614096554156082120668584333721976838),(1346,50583374045204),(1347,508960090515644448),(1348,53330676514864),(1349,1947311891813782304172406491709446),(1350,193138595101796555179694358532),(1351,9445854497300731469977),(1352,887266306096152584),(1353,495453140528439366),(1354,8389402683),(1355,62128917061677),(1356,67626139820052),(1357,1139541012483276864),(1358,454910297112125460),(1359,972894630655230105),(1360,1728660),(1361,118761551593620),(1362,68725651284027),(1363,8892393622246639665323),(1364,3837359656632313913361),(1365,62129386938416),(1366,139104999932013),(1367,1532052),(1368,69827377766460),(1369,628911625031406149845175746576),(1370,1139547611097399480),(1371,136904701575352),(1372,16711491732),(1373,9445872512250876231885),(1374,1148555359436816562),(1375,140203907670214),(1376,47830433693704),(1377,54432134520902),(1378,8523849822),(1379,53332421566534),(1380,1040434329870999715),(1381,842269898952695948),(1382,837765198806908986),(1383,9076798002144061571095),(1384,69827377725500),(1385,140203907670182),(1386,4169450606599229481008),(1387,47834460635158),(1388,67626139820100),(1389,563000536661000252),(1390,42208120929886770175601943634336546857),(1391,140202431144114),(1392,1053962173263528008),(1393,50583374045252),(1394,14499820921765874417668),(1395,9777152703221035737092),(1396,9371954913421210411066),(1397,995415926924337330),(1398,132506520682669),(1399,756671264898981928),(1400,8191322758108935512214),(1401,508942496047636512),(1402,9408965510005369086167),(1403,3837377681477190885412),(1404,8032096675049588280127517135863814),(1405,9445818464106203160752),(1406,69827377856604),(1407,77380587633873826204000376),(1408,9445881518899032973502),(1409,1058443780578132131),(1410,1067482317055287474),(1411,1126004372998037667),(1412,65289927304971268092018711),(1413,1085496714625130659),(1414,1080989263015518249),(1415,125908377247917),(1416,770185359295733810),(1417,47832111562777),(1418,51682885648409),(1419,77380661308244735987212448),(1420,563000536660934676),(1421,495453140528439334),(1422,68723839295536),(1423,483350),(1424,549497985189953586),(1425,486445391383437348),(1426,8302025745498272915603),(1427,8191345281055680061594),(1428,12949965645805820968966),(1429,20771479616322655426023469252228661254),(1430,1130524467246309524),(1431,8412724196295184293984),(1432,128657491853376),(1433,3959808041),(1434,3726571092053426774024),(1435,1139547611433148632),(1436,1139547611097522392),(1437,1139541012483776576),(1438,564532698138107373520033136656),(1439,102266124640317),(1440,1153060609606901989),(1441,1876180),(1442,9445872497403776942124),(1443,4169450606598088564781),(1444,292766964148150297),(1445,50583239335955),(1446,1116985076766359616),(1447,193138594917351632440735694852),(1448,1157564209166024768),(1449,1117021365079736440),(1450,436895897394421785),(1451,1135035763589218428),(1452,9445872497405522714708),(1453,4169401049959085973529),(1454,1157565308946219104),(1455,62126769381408),(1456,508960088569225241),(1457,1053962173263855674),(1458,382828510462550021),(1459,8855274860649296240672),(1460,4169419070954866581540),(1461,1507349),(1462,1139548708125474840),(1463,18777536198219676280431294076728623120),(1464,62126769537065),(1465,1507475),(1466,9187316311155169304637),(1467,23576488718437918248665092),(1468,1053968771273293926),(1469,140754334720216),(1470,137455463973027),(1471,53330676416537),(1472,6862963498123107049496),(1473,135255433273383),(1474,14462814860124271362078),(1475,9335119983066211024940),(1476,1053962173263740972),(1477,1139547611433148600),(1478,463918596079820825),(1479,2150098839976533167854894152990724),(1480,972895723387936791),(1481,38387527302855829362032656),(1482,2292174757820739162940200003551238),(1483,1053968221517553861),(1484,4169432577355702370312),(1485,1153060607592235052),(1486,62129453924393),(1487,138002401026172),(1488,4169292949822187536409),(1489,436871705521192977),(1490,2576128492272046993798200480104454),(1491,1153060609002799277),(1492,9224362949183414984863),(1493,140754468700379),(1494,9445872512800632045688),(1495,463926291855884326),(1496,468430992873930793),(1497,68726725124156),(1498,1157564200911765600),(1499,623996741096426239590507487273),(1500,172881056776391677436787119654297764478982),(1501,4169419077551936348201),(1502,9372054006909886062790),(1503,69826572509243),(1504,116559172534421),(1505,69825498636347),(1506,35187123757065),(1507,53332018872340),(1508,53332018872345),(1509,1080995318115123374),(1510,2271892346101135253292025345753104),(1511,135255433986159),(1512,17614096571487847502423012084151386128),(1513,1080992568060772464),(1514,68727060668476),(1515,139103993372892),(1516,3984965149814424248393),(1517,35738087718937),(1518,4685981960310971211824),(1519,53332421550100),(1520,1053965472738410592),(1521,508965588745101348),(1522,4685981954812741558304),(1523,436884902009765913),(1524,31435797993673398038110247),(1525,1053962173263708200),(1526,119687825596956837415600194),(1527,8449117752996987011141),(1528,75263638914590127277015060),(1529,1212563),(1530,35738087694368),(1531,7971266780119782930207345771823140),(1532,1053962173935091798),(1533,46734747738132),(1534,21103969166863673719611631572235714566),(1535,69826572148783),(1536,970583378695953346030236467206),(1537,8187830322),(1538,8523825231),(1539,69827175915551),(1540,139105066909760),(1541,52232909922324),(1542,427877700808679444),(1543,35736879570961),(1544,1139548160047939757),(1545,1157564200911765568),(1546,35738154819625),(1547,1157564199972110415),(1548,35738154688537),(1549,1139541013222342768),(1550,5704802324),(1551,21103786585558323562080750065682726918),(1552,105784551419031454325391380),(1553,292756517445337105),(1554,74357571995958167096451285),(1555,1139541012483776624),(1556,92369178493049),(1557,563003285440004155),(1558,436899747496984607),(1559,17046863998),(1560,2147688455),(1561,572010485097603104),(1562,8187830331),(1563,3837251552646923583513),(1564,136350717378581),(1565,468400752277372933),(1566,4362559536),(1567,62126769528873),(1568,6510092347),(1569,16980418772),(1570,1126035161202704531),(1571,139103590449325),(1572,8523595867),(1573,94565583691817),(1574,486445941138989091),(1575,139104396026052),(1576,508942495980527641),(1577,14462814868371346866222),(1578,382823562593116179),(1579,3959676953),(1580,129757741744332),(1581,35735805788168),(1582,980472087565787576298069237766),(1583,23576488677905521602330628),(1584,328780366661976081),(1585,508942496047669273),(1586,6346436628220253446184),(1587,425883413369146834369548369936),(1588,9372085528807870210174),(1589,288252918287769620),(1590,128658230165717),(1591,8449171795641484419092),(1592,62129655578703),(1593,1212454),(1594,6174711875),(1595,6510313551),(1596,8389304379),(1597,69827176570987),(1598,554629177676250378731163729936),(1599,262469585527588075253608267780),(1600,50583642480708),(1601,55531042021440),(1602,123156175159392),(1603,16107339888),(1604,13466600604851732316226),(1605,125902470987836),(1606,468430989316923400),(1607,98417163567128),(1608,10201759768),(1609,3837377677625946963973),(1610,1466426),(1611,3578961117263801163801),(1612,572025878663045180),(1613,8389492795),(1614,2048768509300306193827614299308036),(1615,481942341511651369),(1616,9445881518900375281886),(1617,486447590608248900),(1618,277332120402588647808542720049),(1619,4501298320950218342431),(1620,499956736397221924),(1621,292766414392336409),(1622,35738154770449),(1623,125352446599209),(1624,69827377668161),(1625,137455464046739),(1626,4612194980717128228937),(1627,16644464760),(1628,508942496047636505),(1629,563017031214399533),(1630,68725584339004),(1631,328798509677617172),(1632,382846104863318041),(1633,3984965149814021595204),(1634,8153947324870419882025),(1635,140754200305879),(1636,1121523314097193122),(1637,563012082606809147),(1638,4685981961960238669894),(1639,5192928283521803164900276073914438),(1640,4612172464368527114300),(1641,77078097811945552831226054),(1642,14295720089),(1643,1769950940862922756),(1644,508963389520060457),(1645,3062510819548386689028),(1646,2150175607069896720337866078683142),(1647,8523726899),(1648,77380144799408472895103136),(1649,8412706208291128754380),(1650,88520887820434),(1651,837731657460326425),(1652,1053962173263798330),(1653,9445881521099733590183),(1654,16711639209),(1655,1121518367436087494),(1656,837770694149808189),(1657,53330676514847),(1658,9445872493555486244908),(1659,9445872508951536042110),(1660,990910679572963476),(1661,7969961829220125237271),(1662,1393944954803470532306562123364968728857985028),(1663,972894629849628806),(1664,68723839205421),(1665,15302615237),(1666,1026939476592181396),(1667,9408979025203304267960),(1668,1139548161390158037),(1669,1153058408905506969),(1670,53332152623124),(1671,1126035161202991282),(1672,139104932864215),(1673,3578997148809330630676),(1674,9445872506202085826686),(1675,508960090381426753),(1676,508960089911664705),(1677,9445854497301537136824),(1678,74356907868128918665101461),(1679,8389353532),(1680,887268507200036962),(1681,486445391383535689),(1682,6308945945),(1683,1876053),(1684,140754468831467),(1685,508960090381090833),(1686,6510092336),(1687,140754468946029),(1688,1153060609606770901),(1689,140754468692181),(1690,990910679573217433),(1691,4169459613798752452653),(1692,4169459609948582846505),(1693,633902378359595186569741991968),(1694,4058752127208774099017),(1695,463922444504834121),(1696,9335038908376978964628),(1697,2576145827663652890332513010057222),(1698,999917878962077719),(1699,2576170576490284032236265043787782),(1700,21103786600415719543054219865393070086),(1701,990910679707459780),(1702,62126769307665),(1703,3579060203603771072537),(1704,68726725304412),(1705,972894629849669766),(1706,62126769430560),(1707,572019281996062790),(1708,4169428079254102941704),(1709,68725987065881),(1710,2150185509078721673959301611405318),(1711,68727060914236),(1712,170159960631519699615196763131395841441798),(1713,121501739794452),(1714,4612172464368527310916),(1715,1053962173263839290),(1716,1360499281025226840769628169463433708523732998),(1717,38386973864503723357126697),(1718,1121528813467664568),(1719,436884902009708561),(1720,68725987041340),(1721,140204444623032),(1722,140204444491929),(1723,140204444623017),(1724,17614096561584326929975633642000613382),(1725,9408960997608574730390),(1726,140204444491991),(1727,136904701427878),(1728,8523849838),(1729,136905372737751),(1730,534855084482324610611591454728),(1731,47833453846550),(1732,69827377766465),(1733,6912548886),(1734,68723839180841),(1735,136903627808952),(1736,32644834507279763174400009),(1737,68726657876013),(1738,140754200354985),(1739,4612172457770383605820),(1740,8255103001),(1741,9445881521099398504607),(1742,9408965510005838848215),(1743,1108018015256764582),(1744,468430992672432175),(1745,9408852906269715611846),(1746,96768365756455),(1747,53331683155989),(1748,1148555909394112725),(1749,69825498669088),(1750,486445941139071012),(1751,486445941139333188),(1752,3984965149813551693844),(1753,68726658211900),(1754,563009333223923732),(1755,131956697145449),(1756,1035911484024741938),(1757,549471593488031770),(1758,1031393040654835732),(1759,9335169526511678734456),(1760,9335079445721561866444),(1761,4169459613798752444461),(1762,16040943845),(1763,9372067517708566831302),(1764,137451705688218),(1765,9076883580983415718054),(1766,76473192175779618567659616),(1767,14647039066893768007684),(1768,1148557009979580636),(1769,12013813824),(1770,572025879736918108),(1771,508966138433806372),(1772,77380661420849022000152751),(1773,1148557009912512696),(1774,8117540287063797284998),(1775,1157562008532287552),(1776,1157562001888510016),(1777,1157562001754292288),(1778,1035922479879340081),(1779,954857686586523697),(1780,9482747944760381505580),(1781,963864885841281073),(1782,9482747982143776850032),(1783,572025878931316781),(1784,140754468946013),(1785,139100973129882),(1786,572025879736918076),(1787,129207650459860),(1788,117660093399126),(1789,101163458895933),(1790,69827377897575),(1791,69827176489007),(1792,68725986951193),(1793,12013682752),(1794,1212480),(1795,633902378359595186577796161735),(1796,563012082338439193),(1797,69827377872990),(1798,76776124715046117282521236),(1799,140204578537530),(1800,125902605230140),(1801,53332622778385),(1802,436899746289295377),(1803,454916894383218713),(1804,1117008714118381652),(1805,1144042962843959422),(1806,1148553160681996466),(1807,463918595274252313),(1808,16712130686),(1809,1153060609606901933),(1810,16175161573),(1811,136905774932116),(1812,9224430485583491866778),(1813,1144003376062832766),(1814,1139548161390289069),(1815,1157562000948854848),(1816,140754200232062),(1817,1121528813467279513),(1818,9224457533573092040877),(1819,9298244510966569345148),(1820,74357350594493037107789976),(1821,11053821667224115527430718569568399067309068779526),(1822,1531925),(1823,138552693194852),(1824,9298244510967307911292),(1825,328785314934104086),(1826,563005485268705340),(1827,12349366420),(1828,1153060609606951147),(1829,13540261456164526620678),(1830,1212474),(1831,184665178586136593),(1832,120960574849172),(1833,563003285440069652),(1834,3984965149813551734804),(1835,4464598510128509558804),(1836,9076834034239615418518),(1837,3837377677625947004933),(1838,12550865044),(1839,9482743415871583944800),(1840,1157562001888378944),(1841,140754468946125),(1842,140204713124045),(1843,131956697014313),(1844,1144019320659271835),(1845,139103993372868),(1846,76473708743158827383627896),(1847,9372026979813891432512),(1848,391853302507372569),(1849,8855446054062535483441),(1850,9298276037813899034733),(1851,11878801468),(1852,14564155545),(1853,1007654),(1854,463918594670272537),(1855,9150666049826107293801),(1856,16711491747),(1857,563009333559468092),(1858,136904298930375),(1859,1153058408905744510),(1860,9408947492308324499622),(1861,4612140932572992053308),(1862,483366),(1863,68726724976685),(1865,68726725287996),(1866,68727060570153),(1867,2550341651),(1868,8255234089),(1869,139104060407995),(1870,69827377766445),(1871,11946647699),(1872,9408979023553500029150),(1873,1062978170289602773),(1874,8389140528),(1875,62128917061673),(1876,277332120513269112250800029745),(1877,9408970009756571443397),(1878,12349014074),(1879,1507379),(1880,140203907670230),(1881,74962034905764931726647416),(1882,1153054011731837073),(1883,76473302856242410617045036),(1884,1053967671761666148),(1885,62126769537071),(1886,9150652539580336939128),(1887,9445881518900173824215),(1888,9150670558377631498360),(1889,9150670558376892497964),(1890,2109623164542644871220977918410760),(1891,129207985799341),(1892,941309501624598596),(1893,14227898432),(1894,121502545199136),(1895,653663775507530689626870317060),(1896,75566940483363176556175494),(1897,16711639193),(1898,140754468831419),(1899,1116981778298609784),(1900,9335137994716143583429),(1901,436900847075991583),(1902,414377900465790981),(1903,628950013739552860415534465197),(1904,76776124724066510945616045),(1905,15302434957),(1906,3837386673830354034724),(1907,982954919004692093313122091012),(1908,8052374134706840513870029023158278),(1909,69827377725505),(1910,14361993223),(1911,117656267792451),(1912,499958389490360356),(1913,14610172622886114959366),(1914,75566940325728392901206150),(1915,2535494342074613157971242221117446),(1916,2576106208444018284929377055875104),(1917,1248992834102866363245398916246655906227757088),(1918,104502245764212218924265232420633761191090479239782622197012693008),(1919,436884902009741353),(1920,53330676391977),(1921,436896997308620822),(1922,76776124724066511281193180),(1923,20771682447852075387847992645631098924),(1924,436901396898914364),(1925,1139533865254944864),(1926,8523595835),(1927,31435797993662952409227300),(1928,828732156934807616),(1929,47833453600787),(1930,35737148137504),(1931,5152358511949068638464411067326612),(1932,9335115471769868869780),(1933,1134975282731212871),(1934,126456186421350),(1935,16644210808),(1936,139104731414715),(1937,314468205850262745814304890904),(1938,4464575992130372706340),(1939,9932636218),(1940,314473343784996107988297392152),(1944,1026915278745280556),(1945,1117019162700226601),(1946,2109620691987665760780911257329705),(1947,3837377684775725465605),(1948,1769950939990507524),(1949,130857387474983),(1950,127006881472551),(1951,215425143324334073354385489924),(1952,1153060608197222573),(1953,76473302829213114191593544),(1954,76473450488741795449864232),(1956,5071199157835362986322769397260374),(1957,1139547611097522360),(1958,1117025214107942956)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa042cd83011e75 0xe64505867f07ca 0x90c0af82d09d23 0x2bc4908c729e57) (w 0x31ce79580a9016e 0x3b8412f86491011 0x2a1464984351e7e 0x211465888c118e6)) (q (w 0x3cac4f587eb10fe 0x2b744604c73904a 0x20943e5889d1962 0x39e44044add8946) (w 0x64c5b44e7994fe 0x192477a82769e5b 0x30f44044ef584d2 0x3d2c739898f1dea))) (q (q (w 0x1de473c88bb0c22 0x230273cc28f0f96 0x227473c8ef59962 0x128e251882515ba) (w 0x2b761f28efb0cfd 0x3b8422e84651e91 0x27ac40387e90c92 0x22c479188af1882)) (q (w 0x58c4598b5f0a66 0x18ec7778adc9cf3 0x2d7c33e85f50c72 0x2b760b18e7908ea) (w 0x218443384751df1 0x58c06f8add1066 0x2b76251840b07fe 0x2b745db8d891169)))) (q (q (q (w 0x2b7625183ff0816 0x384c19582111a8d 0x17dc14088ef05a2 0x1f0423a81630cfa) (w 0x1f0c3de87510f92 0xcae25183ff15ba 0xa0410b844b1a8d 0x282c33f8d6b01a6)) (q (w 0x11d470988ed13da 0x2ede66a87f895bb 0x1eec4118add1035 0xcac40e88170eba) (w 0x2e62195c4a307fe 0x2e4c63e803905d6 0x18ec1408f3f042e 0x282c33f80d30c72))) (q (q (w 0x211443f88ed0cfa 0x2c4256ec533054a 0x20242a5825f0556 0x19bc35a8e350b6a) (w 0x2c4641286450afa 0x38345c9c45d1b99 0x27ac3f588bb1622 0x9146524b99904a)) (q (w 0x2b44165834b0a6e 0x18c415c8a170cf6 0x2b7423d8b991182 0x21a41528f2b017e) (w 0x1f2c41288bf1156 0x102c1ff832b108a 0x32242b7432b8946 0x142628482808947))))) (q (q (q (q (w 0xa0c66b85fd1db9 0x9470a80010db2 0x90c0de8ec48003 0x6f6250849f05a2) (w 0xda40d181a10002 0x60d181bd18ea 0xa0a022cc3b0089 0x6f612e860b159e)) (q (w 0x19ec27185371ab9 0x17ec13082631b5a 0x65479b449f8bee 0xfc418084fc959f) (w 0x18140de4add8186 0x2e6655787b8837b 0x330a63ecaaf1009 0x32261c482f3068a))) (q (q (w 0x3cac6208f151df9 0x11d40b182d10462 0x311a6e6c0df12c6 0x311e05489b905ca) (w 0x6f46e68e0d84f6 0x3736195896308da 0x2ba43f486491dbd 0x58c6208f151b9a)) (q (w 0x3222574c96308ea 0x3ce2644c5291e6a 0x21ac657800105de 0x1b8464486d918ea) (w 0xb4411886c90e4a 0x258c255802504ce 0x111c0b18b5f1e56 0x11e423a8f2915d2)))) (q (q (q (w 0x1dc2000c0df12c6 0x2abc2c380b913c6 0x201411482451146 0x3c5462082d10fce) (w 0x232a000c1630002 0x1c94370893b1912 0x11e423a86c91e52 0x258c25587f50462)) (q (w 0x236478a8f2b05a2 0x3bac3c5889316be 0x24aa177c163088e 0x32264538ae98572) (w 0x606f800105de 0x23744f589e10fe5 0x445284471dd6 0x21c42958ee885df))) (q (q (w 0x3cac4b1847909aa 0x58c3c38855111e 0x417788c9114a 0x307c37f824a8003) (w 0xa02125c08300be 0x84410982ef99be 0xad423c824b09ab 0xb344b18dab0956)) (q (w 0x1d443e3844705a2 0x58c00087c30f7a 0x1bfe0d38b1a8003 0x5441db81a31af1) (w 0x18e431d828102c2 0x282c25384a50bea 0x2b720b0c4470cfa 0x69c28e8d8b11ee)))))) (q (q (q (q (q (w 0x9ec0548dbc95bb 0x36f652f88269af3 0x14dc71d8d790236 0x32644e38e9d0cf6) (w 0x206c0dd882f0c62 0x11c423a8823037a 0x205c40e816108da 0x2084223882d0eba)) (q (w 0x6ee1808d4482c3 0xcac00081610f75 0x586147827c8003 0x18aa6bcc6a7103d) (w 0x384e3098dcd851e 0x19fa71ac575170d 0x38b44674e3b8b46 0x15d40264e798fde))) (q (q (w 0x3b7614786289d8b 0x3ba6000832b1c25 0x2126e6c6111b99 0x5040894e999d32) (w 0x3be662081d29ddf 0xb3277dc28f135a 0x3bec0004efd8572 0xe641ce80d49df7)) (q (w 0x19f431d8d429e47 0x351c33d4f298cfe 0xbb418c4f2f9a86 0x39ba79bc5231e6b) (w 0x384c4118ab70b96 0x378c3164e13851e 0x3bec1958e13051e 0x208a000c0010cae)))) (q (q (q (w 0x44178ee91096 0x184451140019df6 0x2b44784867c9447 0x310405f8e4c9c27) (w 0x2042774c0011cdf 0xab43ec4efb9882 0x2542f44f098fea 0x3ce61d18d04812b)) (q (w 0x2b1224fc1b9093d 0x1f5267dc28319f6 0xdf43644f3b95d2 0x2e542d787150e8a) (w 0x1c5666a881086fb 0x5825cac26f12c1 0xd642ca4f3f817e 0x2e245eb87ec9e8f))) (q (q (w 0xa8477782a69e93 0x21643188c029e97 0x3d3e1478d529807 0x20a27a8c9cb1051) (w 0x6f456e860d0c32 0x205c40d8d6b08da 0x2c2458f4add8746 0x2b744164b098c7a)) (q (w 0x11945988645086a 0xe8c05f83d508ba 0x477487bb0656 0x20a4180850895bb) (w 0xa941f28a0b0cfe 0x1292284c603072e 0xa0421a81a306fa 0xf5406986390c76))))) (q (q (q (q (w 0x23b44f68a0b0cfe 0x205c40e82a50a12 0x208c05f84750eba 0x20b4000832b15ba) (w 0x2eda1becee90f76 0xdf44178509952a 0x33fa1becee90002 0xcac05f828f0ebe)) (q (w 0x6000837d1dd2 0xdf628e82a50dcd 0x1b9e3e589eb1049 0x2b763738edf0fd5) (w 0x27ac3f58d631dc1 0xe5c3038aa10152 0x43e58825113a 0x2f8435a8996976f))) (q (q (w 0x191449d858d09de 0x1b9c56e87eb0c8e 0x2c247908808932f 0x3a4256ec7790c32) (w 0x2b744558c730902 0x2edc4cb88b9165e 0x22741be88bb0656 0x1ddc3e58825117e)) (q (w 0x406f887f108a 0x265c77a889c932f 0x22ea4cbc001104a 0x26b44044add956e) (w 0xa3c56e828f14fe 0x43e5832b132e 0x21fc06f837c932f 0x22fc3e58777108a)))) (q (q (q (w 0x1b9a56ec001104a 0x2c445c946e78002 0x22ec37387eb1e2e 0x405f832b15ba) (w 0x265c05f8161132e 0xab466a880882c3 0x3292373c2450596 0xb2c5688db30696)) (q (w 0x19ec15c8d1f0cbe 0x1b9c45e893b1172 0x1f2c1be86310fd6 0x37c43f88450eee) (w 0x22fa373c7cb1b1a 0x58446086e71e9e 0x44128779132e 0xad416640018656))) (q (q (w 0x141a195c16302c3 0xda433f46e7835e 0x2a45e3499786d6 0xa2c12e85fd04ee) (w 0x263c76b827c95bb 0x263c4db87be9623 0x263c4db8770965f 0x20c2554bb78516)) (q (w 0x92a639c16b05a2 0x11e476d424b8422 0xb4412584aa994b 0x329414081631b56) (w 0x265c0128c750656 0x40db8add088e 0x2b760bb81ac8497 0x2a4a6b1c52715ed))))))) (q (q (q (q (q (q (w 0xa2c5974a938a1e 0x92e000824b165f 0x92e1258bb70001 0x148c2ae837f168d) (w 0x3a461458b109ad7 0x78c5838e69054d 0x3b6e4db88189cd3 0xa4474089b70f01)) (q (w 0x3ba617f8d4a9dbf 0x92e00089450495 0x291c104825300a9 0x284a523c57d03ce) (w 0xe946a04f178a4e 0x263c4db88349a83 0x47a9c28b1e9f 0x5fc2ff424b8496))) (q (q (w 0x33362d18ccc82ff 0x3d56136826b1069 0x3d5413c49319262 0x3d5e11e82d29eab) (w 0x2aba01fc03f1241 0xad440a87f7188e 0x22a441888c30556 0x3d6671e8a64988f)) (q (w 0x2334155881510ea 0x20c446188a9188e 0x20c4461892b0496 0x2abc40a4c478496) (w 0x2fc41882ab1eb7 0x20c44618c471256 0x26dc3a34c478496 0x3d7e1458f5d931e)))) (q (q (q (w 0x22a27b0c28f1eb9 0x8c45594f6392e6 0x18cc31a83490596 0x2b6c6b78cf30cca) (w 0x3d7c3eb82b90256 0x311c47088a9088a 0x4ae12588311186 0xab47b2ccd51029)) (q (w 0x198431b8f5a9ecf 0x23840958f67017e 0x11341258831188e 0x92c4618c4711c2) (w 0x92e4d688148257 0x19f2541ccf31505 0x12aa623c63b08e2 0x3d6e6528c1f983e))) (q (q (w 0x2f927b3c5910ce5 0x35541688f2f08f2 0x15f40f3820897cb 0x64476c8c4e9ed3) (w 0x3b663248670989f 0xe2402386d10e49 0x3a403e8a69062e 0x3242392c3bf0956)) (q (w 0x297c3cf4c918256 0x2a40958c430f56 0x4ac3d484471922 0x2bde2958af69923) (w 0x1c92553c575154d 0x3dae4dc80e90032 0x2f96168824717c9 0x2cd27b6c0a91e3d))))) (q (q (q (q (w 0x18e42d54f6f846e 0x1c8438f871b0dae 0x29a407483170712 0x12ac63980b31372) (w 0x30cc4cb8c75194a 0xdec5f245ab82d2 0x265c63a84ab0b56 0x30c422381691866)) (q (w 0x2f9664885ab82d2 0x2d1633886491689 0x1cda619ccd718bd 0x17dc6004f7184da) (w 0x30ce4cb8c5f1866 0x2ca25fac16917e9 0x1e433d8483042e 0xe6c065867d0502))) (q (q (w 0xee454c8a850bfa 0x1ddc43f8ee1086a 0x56c05980e301d2 0x2ca653c88090c92) (w 0x56c59481610fd5 0x119a594cbe51922 0x161c323867514de 0x8a473986a71c5a)) (q (w 0x1faa7b9c15b05a2 0x1f2c0ad8f731e2a 0x3dd613680c09ee7 0x3dcc14682751572) (w 0x4ac6488be51652 0x2f9657487b29653 0x2f92648c2b7126d 0x16ae0958b290b56)))) (q (q (q (w 0x19725f2c5650cb9 0x8c46194f738aa6 0x3de65a187ec9eef 0x16ae33b83b10b55) (w 0xeda7bdcb6b077d 0x11a7bec2810bfa 0x2ca477a4f7f8d96 0x16ae33b83b10b56)) (q (w 0x3212594c15b05a1 0x2e0c33d4c85932a 0x84c4824b839d1a 0x3e060ad81609deb) (w 0x42620f839d0211 0x254a20fc52b10e1 0x143c43549538572 0xad40af8f569f07))) (q (q (w 0x114417983b69f0b 0x255e4db89569f0f 0x86a7c4c40d156d 0x8fc69b421b871a) (w 0x348c0fa84e29a6f 0x36be6d783bc83eb 0x116c5a98dbf1a51 0x126a5d6cbad08c6)) (q (w 0x126e33684c50c8e 0xa5a7c5c4630cd9 0x7d617684cb03ea 0x1f5446c8e9911a5) (w 0xec0208a8a9f1b 0x3e366588f8c9517 0x371a7c7c40d1b99 0xb7426f4dc79d0a)))))) (q (q (q (q (q (w 0x5f40d64f9185ae 0x3e3c7c6417d852e 0x3e3665887b30b56 0x3e327c7ccc110e5) (w 0x236412282d102b6 0x31727c6ccb10faa 0xa3c6b64c5d82a6 0x24641dd4f93881a)) (q (w 0x16ac7c98f8c9f2b 0xd1c1a188b49f2f 0x70a1a1c61d093a 0x3b9c62e4f999242) (w 0x24840e282311f32 0x2d4073815302ca 0x14ac17683bb015a 0x1040678b431196))) (q (q (w 0x1e2c3ea83b110e6 0x3e5c3d9889310b2 0x3e3465883430732 0x15f43ca41538b56) (w 0x398c22d80ff1e5a 0x1aa4324866f0ce2 0x3b9c61f87969dcf 0x16ac3d7879f0f56)) (q (w 0x3b9c14789aa9dcf 0x1eb24d5c5ab02a6 0x2e22773c7af1d32 0x398c2bc845b056a) (w 0x26aa7c6c66f0ce2 0x260a4d5c3b11686 0x118c5b64dc79b8e 0x161c50386751f2f)))) (q (q (q (w 0x3e6e22d80fe9f33 0x19bc3388e630aea 0x18c12d4f9d8c92 0xe342de849b0be2) (w 0x96e3368b6d0a02 0x116c25b8a2d01fd 0x139212dc25b08c6 0x52c12d849b8a9a)) (q (w 0x2ce474284010592 0x64c52887ad0c22 0x19dc3d5852b05da 0x1e5415a82370f3e) (w 0x54c35489ab1f32 0x26ac0a989170b56 0x27a437e87e884b7 0x3ae2516c6a9051e))) (q (q (w 0x19c4731857508b6 0x295c3008f9f8cde 0x180452b4fa18d52 0x3e845288a2d140e) (w 0x28b60d385ab0d52 0x295c3008a5113b1 0x1aa432b8a2d10d6 0x126c3374a2d8b56)) (q (w 0x39e4176852b0326 0x21b44628a570c02 0x2ce435485cb145a 0x245c0a985ab081a) (w 0x96e4d5815304b6 0x126e23185910ce9 0x1fb24d5c2ab03a5 0x116c15a8eb90afa))))) (q (q (q (q (w 0x1924338866f1cc6 0x39e6660825a945b 0x3d0a7d0cb7110dd 0xad47a1c7e1000a) (w 0x19c43378e6308b6 0x39e47d089ab0c92 0x26ae2d581530d52 0x15d400780c104f5)) (q (w 0x19c43378e6308b6 0x3dba73cc64904d2 0x3c5704fa38082 0x1914323849b15c3) (w 0x276632b89d90fc2 0x27627d2c6a91692 0x39e40e98fa50552 0x1aa41d889ab1982))) (q (q (w 0x96c06f85ab02a6 0x163424d8c5884b7 0x31663248f8c9357 0x2cfa7c6c58b1711) (w 0x3e9635489ab18b2 0x3e9448b8cc11f41 0x3a7c7a54fa78762 0x16542a38269054e)) (q (w 0x19c422d8bea9d3f 0x192476a849b0afa 0x18445df87ce9f53 0x54c354840d1dba) (w 0x3b4c0e9825b0b56 0x3eae12d87930fa2 0x1aa42068a711db9 0x2ce43e787c111f6)))) (q (q (q (w 0x1e4c20687cd1f56 0x3eae12d85ab02a6 0x19c4731845b1d3d 0x3ea63248fa90cde) (w 0x3ea40e98a791f55 0x16ac0a986a904b6 0xbb40598bf09f53 0x96c7d587c10f9a)) (q (w 0x97c31e81f497e3 0x281c24d83ce83eb 0xaac0fa87b6879f 0x1f243098a27079e) (w 0xc3c3e788fb137e 0xbb40598bf11672 0x3ea473c87c103a6 0x16ac0a986a90762))) (q (q (w 0x3eac06f825b0f9a 0x8fc4d587b6879f 0x1aa43e88fa50596 0x96c0a985ab0762) (w 0x54c1e78917079e 0x1ecc15c8a3282a7 0xae46fa425b8c7a 0x103455b88d3079f)) (q (w 0x54c14685ab04b6 0x3e24462425b977e 0x16ac5df825b0f56 0x236212dc153051a) (w 0x33b40e9825b18f2 0x33c432f425b82a6 0x2efc0e948fb8ab2 0x54c14688fa9357)))))))) (q (q (q (q (q (q (q (w 0x25224dfc1d30c7a 0x2adc1a38a2784be 0x12744d589bf11a6 0x54c146861d0b56) (w 0x32c4465434783a6 0x96c0a98ced068e 0x96c65888d884b7 0x1c6c37781ac84b7)) (q (w 0x137c65184cf11ee 0x33340dd8282868f 0xa3447189288377 0x96c0a985ab0d5a) (w 0x1bbe76f87a684b7 0x255a471ca570f5d 0x348a4abc79f0522 0x333447149ab8a9a))) (q (q (w 0x1aa4288830314e2 0x96c37789570b56 0x2cfc0fa46ef82a6 0x3e6428881d30f2a) (w 0x1bbc719879f1f3a 0x1aa40a9828d13d2 0x1e020fac5ab04b6 0xa3413a898f04da)) (q (w 0x2522377c153171a 0x219c471c28d1d5e 0x16ac68881530dde 0x1eb20fac25b03ea) (w 0x1aa41468d951a16 0x27a447188ae8ddf 0x1aa40a9828d1b2a 0x16ac0a986ef0b56)))) (q (q (q (w 0x3b520fac25b03ea 0x2e343d546ef8b0e 0x27a4456886b00de 0x96c3548153051a) (w 0x54a037c1f50b56 0x16ac12d86a91b2a 0x54c03788c482a7 0x12a037cd2703ea)) (q (w 0x1ab44c44153851a 0x96e51987aa83eb 0x11aa471c44f17c9 0x130c263841706a2) (w 0x22d439984030906 0x47c7958a850d92 0x1e2c24e83b10236 0x169c236814b1126))) (q (q (w 0x16ac33d867d180e 0x91416882cb0f66 0x255c2fa808092af 0x19dc35782cb05a2) (w 0x32c43ea88d9048a 0x23641228b2900de 0x35324abccb10faa 0x302c5e849bf82ca)) (q (w 0x2b2476d49e9981a 0x6b252bc7f50516 0x3a3412f8f2302fe 0x295c409863d163e) (w 0x5fe3d981b711a6 0x18ec14183e30905 0x21433f8ccd0bee 0x1cb40bf85a30a2a))))) (q (q (q (q (w 0x3bcc36e86e50de2 0x3aec11f8247029e 0x16ac24e82cb059a 0x1bc46e88930f16) (w 0x22d420181ba82ff 0x17dc236828307c6 0x1454666867b0cfe 0x295c40941bb8b46)) (q (w 0x6ec46982b50556 0x1bc46e85ab02fe 0x255c65888d90f66 0x56c05980e282ff) (w 0x255e5fd8d468377 0x19f479484511531 0x32c36e872d1842 0x2cc0dd8d55019e))) (q (q (w 0x26fc2d5849d02b6 0x29c666b828294af 0x224c42c878b14ad 0x5fe658817f11b2) (w 0xb4a4abc5f512ad 0x2f461238b8d82be 0x7125f2c4631f35 0x1d441228bf18a5e)) (q (w 0xef2605c023004e 0xbcc6d74cf18bf2 0x8740c24d0b88a2 0x876742830e830b) (w 0x38da187c57f1c81 0x135c1994df58b0e 0x376e3078dda8667 0x341a71bc6151d11)))) (q (q (q (w 0x19a44844d078c1e 0x390630b8ebe8cd3 0x3cca5c9c4611725 0x18443734e85836e) (w 0x37463218dd08dcf 0x2eb237fc5130dfd 0xb7464e4bad8d56 0x291e1988a46993b)) (q (w 0x3e72744c6ab1f31 0x1aac7cf4eaf8d56 0x276635589d89d7f 0x2a2a62ccf4118b1) (w 0x14ac51d4a8b8046 0x3b6e4cb8f2e9477 0x1d6a334c6430cd1 0x5ac6a64edf8a4e))) (q (q (w 0x2a2e1b28a8a9a9b 0x3cbe3e98e910f61 0x3fc20b8d0b1db5 0x1eac2a685910a42) (w 0x2a45f28c110ce6 0x1e54134827b1ed2 0x19242d5874d0f36 0x1bc2e5817f1e5e)) (q (w 0x2e4734873a9a17 0x39a63db8269155e 0x8fc12286490cee 0x3cce4d785cb02fe) (w 0x91411f814f1a16 0xb341148247046a 0xe641de4f418596 0x1ccc76d848305e6)))))) (q (q (q (q (q (w 0x78c76b4f998d92 0x186406b8f4b155e 0x105c23d88b30806 0x1e1c24e846d1f32) (w 0x35e134888f10aa 0x17cc179855b09bd 0x1e1c06b867d1e52 0x78c7a540d790aa)) (q (w 0x2e476b845b1e53 0x9a4324827b1822 0x234432480d69f33 0x2324292814f1d32) (w 0x172c0bf87b11f32 0xbba06bc06f0b56 0x35c0d1c1a30b4e 0xbcc2ad8dae81af))) (q (q (w 0x46c08f80d685df 0x3cbc1228f2b05a2 0x3d0415a806f0fe6 0x1bc0db806c81af) (w 0xa8408682c49b5f 0x164410280ff054e 0x9345238be50ce6 0x57c6d787931a16)) (q (w 0x16ac33b82d1029e 0x3d0415a87950c92 0x4362e5817f04d2 0x15342908e550f3d) (w 0x2f9460886730f56 0x8a45578f690152 0x35c32485ab021a 0x5fc7a082b50f2a)))) (q (q (q (w 0x14842eb410d8b96 0x304433987ab0a9a 0x36bc3c98a4717ca 0x1e5408682350b4e) (w 0x172c0bf86490b56 0x43606b8f41056a 0x12746108a990cf9 0x1b243998a850b56)) (q (w 0x6dc605814f132e 0x120c16b898a840b 0x18e431d8345077a 0x19ec2eb85db0bea) (w 0x8121dec9970cfe 0x14bc54283bd0b4e 0x8160a785ab093a 0x19dc32489af1cd1))) (q (q (w 0xb4408d811f040a 0x3d0415a85cb02fe 0xb440af810d01ae 0xa0a06bc10d1e66) (w 0x43609981311416 0x1ccc61089570cf9 0x53c3fd8a850d92 0xb44155811b023e)) (q (w 0x944cb82cb1e56 0x16ac24e82450346 0x5f4746413181ae 0x9d20bec25f0c7a) (w 0x1e5c3dc828b192a 0x1bc45df817c82ff 0x4c401289971de6 0x35c1668ebb02fe))))) (q (q (q (q (w 0xaac0bf42058262 0x35c098820502ff 0x301c2fb828281af 0x10340c4412d825a) (w 0x62600884d88263 0x6ea102ccdf1291 0x22cc06b83bd819e 0xea479044d980de)) (q (w 0x30744cb8a5692af 0x35c0ad80b31862 0x1fec31e8c3481af 0x32e463282d29317) (w 0x159426f4a5782b6 0x30865d688d697cb 0x1bc632c5ab01ae 0x16bc37a874499bf))) (q (q (w 0x19ec10b853f02fa 0x1bd612f8e8d141a 0x1bc6588cdf11b9 0x342e79185fe99bf) (w 0x9e014802709f9 0x3e0a6d7c33309d1 0x1ab468d4e698a36 0x3cbe05e879c9e47)) (q (w 0x3cce33b84090001 0xff43d3838f0f3d 0x212e42587a6871f 0x1e5a7a0c93b0f55) (w 0x101c3d489ad1882 0x2adc04287ac9f07 0x212c3d44f998c62 0x3e643d78d6d1b1e)))) (q (q (q (w 0x2efc3cb484b9f06 0x1ecc55a89ad0f5e 0x3e0c55b87ad1096 0x212e66f87a50f62) (w 0x4ac74c8f931145 0x3e244504ab58cee 0x2ad633b812b156a 0x2ad47c1cbb70f8d)) (q (w 0x354a55accdf1096 0x196c2058b710f0a 0x3e4e4258ab5017e 0x261605f89851e45) (w 0x9e4791c60b1a09 0x3e4a7cdc0bf1f33 0x44258ab5130a 0x3e4e0db884b0cee))) (q (q (w 0x4c6098860312f5 0x236474c8f8911a5 0x405f89850262 0x2ad433b81b71f26) (w 0x1d4c6a941319096 0x25ec713862a92f7 0x274a4bdc0bf0816 0x4c44bd49859e46)) (q (w 0x33fa098c84b156a 0x19dc09584090f12 0x337c09888a5017e 0x21f451241319096) (w 0x338458582ff01fe 0xb34165814b0452 0xae45b887af0d5a 0x36343ca84071e5e))))))) (q (q (q (q (q (q (w 0x212e147828d0f26 0x1eb45578a7f0f2d 0x3a543d786ad1306 0xa3c14687931096) (w 0x36343ca484b880e 0x212c74a87af1276 0x212e147828d0f26 0x199243ecae90f51)) (q (w 0x212c43e497b921e 0xd641e9484b851e 0x19c433a860716da 0x101c354846110fb) (w 0x2ad6147884b0f66 0x2db2585c0050ce5 0x218c3388ce18b0a 0xe3c1e6830b0f5a))) (q (q (w 0x3fa1c7c6a707fa 0x119422e8b6d1c92 0x1ebc353838f10fa 0x1ecc14687931d4e) (w 0xa3c55a87a91096 0x11d45e7867e871f 0x18441fe87a70616 0xa343c985cb1dce)) (q (w 0x323c4c94863851e 0x2a841ea846501fe 0x172c7738611132a 0x218c6a0828d0f26) (w 0x1ecc1c78ab50f52 0x38b21c7c28f1096 0x31043ca87970c92 0x1ecc1c787af0656)))) (q (q (q (w 0xa3c55a87a91096 0x212e33584e8871f 0x1e92431c9170f5d 0x1c521c7c28f071e) (w 0xf5238acb71055a 0x2374230887d9542 0x19dc09580bf0e2a 0x26342208ad08e2b)) (q (w 0x197c15c85650aa6 0x18c4447878710aa 0xb340a78c15195a 0xe3c3d8899d0572) (w 0x24423c3c13119be 0x11843558dbf165a 0x38945cb4ab59a82 0x2f3e1ea83db074a))) (q (q (w 0x2ad446e8d8d1e99 0x19dc095871511ae 0x232445280bf1e66 0x235c55a88dd0f0e) (w 0x2674799812b0e2a 0x22943d880bf0516 0x19dc66f8131071e 0xe3e35689828263)) (q (w 0xf4a01cc039007d 0x1944329803f972e 0xe946df47158c0e 0x2ad63248c108f0f) (w 0x228a647c4591d65 0x1bc45387c71d2a 0x81479e828699bf 0x387c4508d53819e))))) (q (q (q (q (w 0x1f1c10e84011136 0x260c51d88a09c4f 0x219444f87c71c4e 0x1ab40378877107a) (w 0x23ea66fc13119be 0x228c146863119da 0x337c03788a7113e 0x389e0ce815291f7)) (q (w 0x228444d8e9592ce 0x37c4328d951b06 0x337c47d806f0d5a 0x322444e48fb8262) (w 0x317247dc8fb00de 0x3241f44cdf846a 0x3b9e0ad80e69d67 0x144e28982d91761))) (q (q (w 0x2ec61fe86131c71 0x4c21c7c407071d 0x2f40094f2394ea 0x3b261728ec89e67) (w 0x2ada79ec9370f95 0xae47914f4d851a 0x361e6c389489e47 0x3b9a7c4c96b1031)) (q (w 0x22d4773c0cf0082 0x36644f64f9390e6 0x3c8c7c981309b33 0xa347408f889f27) (w 0x3c8c47d8f930faa 0xd0c31f88d89f13 0x129a7c9c13107ba 0x36160b480411b0a)))) (q (q (q (w 0x3b8c17f85890419 0x1fd46c284351a96 0x23645bf8229046e 0x1e347c988c116b6) (w 0xc041fe83a310e6 0x23ec7c48f231762 0x1f526c2c13101be 0x2ec41868d851e9a)) (q (w 0x37c7918f8907fa 0xc7247dc8fb0262 0x1f9a014c0290046 0x29d26c2c2b71276) (w 0x33c6c34f4d8572 0x3e26309896e9b0f 0x194438a84b11849 0x13e27c9c3a30c1a))) (q (q (w 0x3e7e29b8f9d89a2 0x1faa7d2c653172d 0x20d27d4c7cb0e32 0x16042734fab817a) (w 0x18441c7896c89cf 0x22d470f88d3071f 0x16063ea88730616 0x20424b6c2691f25)) (q (w 0x260c4b68f939612 0x360c46c8e9911a6 0x1f542c083a30c26 0x1e3447d81310cee) (w 0x3c8c03788a7080e 0x21cc06f8e948b03 0xc2c45a838f11a6 0x1bc45381310cee)))))) (q (q (q (q (q (w 0x259479188fb0b02 0x3c8c03788a70b02 0x160670f8872871f 0x33c073496d916a) (w 0x353c4394e9582d2 0x3c8c1c788c1116a 0xc3c7514fad8262 0x9a430686510ca6)) (q (w 0x12641808b5b11b2 0x19dc03788a70746 0x1f54460887301be 0xe8c5844faf8c26) (w 0x204403788a707fa 0x4c43ea8fad1f5e 0x3c8c1c7878d11f6 0x54c0ce8286871f))) (q (q (w 0x23ee06f88b5019e 0x23ec0378965114d 0xe3e0988f23071e 0x23ee36b871f0715) (w 0xe3e1c78f2311b9 0x1832690c4cb1a41 0x155c38e4f238ca2 0x24dc45f4fad8ad6)) (q (w 0xd2c20c8ea89f5f 0x10ca754ca1715a2 0x12627d8c3f90146 0x3b9c4324fb3861a) (w 0x3ed603787c71136 0x1f227dbce3d1a25 0x22aa6cccfb71b32 0x34246cc87cb1dce)))) (q (q (q (w 0x21a26ccc6491f6a 0x36643e0886f16c2 0x36663248fb51a12 0x445fc8e710e69) (w 0x15d422e800f17d6 0x398c337867102b6 0x3ed43248d990d4e 0x39c615582cc9b33)) (q (w 0x191c33a85850099 0x1bc4514fb58c8a 0x67e322819e9f6f 0x20427dcc06f10c9) (w 0x4c46cc8fbb94f2 0x191c01f4d99871e 0x3a7a01fc6070c8a 0x35c4374fbd8afa))) (q (q (w 0x34441c74fbf90ca 0x2dfc44e4d119b32 0x3ede7db80d7048a 0x3f0613d8b951da1) (w 0xe8c51c82690c92 0x3c827e1c3fd0c26 0x3f163098fb70746 0x204431f8c411179)) (q (w 0x36641c78d111f8a 0x3dbc3f3463f8262 0x38b40378041113e 0x310444e4fc58c92) (w 0x3ee47e2881100de 0x344431f838f0262 0xff459c8fb29f73 0x4c406f86771f72))))) (q (q (q (q (w 0x34441c7863f1b32 0x1f1c7e18fba8c7f 0x4c41c78d9900de 0x3a64451463f8c7e) (w 0x360c6e38fa71142 0x18fc7db86770d52 0x245c098838f1b32 0x19c2688c63f071e)) (q (w 0xff43548461007e 0x3ea459f8936807f 0xfc7e1881113c2 0x18fc1c78d110262) (w 0x3f0c7c9403f9b32 0x1f1c1fe83a30ea6 0x36641c7803f00de 0x1be2a382a6807f))) (q (q (w 0xfc0988ced1f75 0xe3c63288a4807f 0x6740e2463f807e 0x91428688d10a0a) (w 0x2eb43398a1511ae 0x10418588b304d2 0x21c43e9852b0262 0xfc31f84611192)) (q (w 0x7161c786490cee 0x7144088a790261 0x37c61c8d12838b 0x4c401f87d310e2) (w 0xfc0e28c39917e 0x2d4c05e8336838b 0x2b242be859104f6 0x2ca2632c2690f12)))) (q (q (q (w 0x344e3f98d11847e 0x19cc28688d118ca 0x235c26c88a508c2 0x4c44598649175a) (w 0x71401f88c910e2 0x289c09841c5871e 0x3196408803f1166 0x349409841c5838a)) (q (w 0x22cc0e288bf08ea 0x2ad468941c5807e 0x235c26c88a508c2 0xe3c0e28131175a) (w 0x3b3478244d9807e 0x136445f816908ea 0x22cc33b838f0c92 0x7160e2803f0262))) (q (q (w 0x319226cc0df0e0d 0x19247dd41c5838a 0xf4c6e083590ce6 0xf7470c83fb08c2) (w 0x235c06b88a5038a 0x4c401f838f175a 0x20ec05180ba98cb 0x31945eb8b970912)) (q (w 0x386423083fb07a6 0x2eb446b80d7114a 0xfc3c4813101be 0x7161c781c507ba) (w 0x22fa5d6c03f1872 0x30e601f81c50656 0x1fcc7708a470e61 0xfc33b86491872))))))))) (q (q (q (q (q (q (q (q (w 0x18fc5d681c5071e 0x1f4201fc1311f76 0x6a45464131847e 0x71614082830356) (w 0x19dc09585ab0f49 0x18fe004879c871f 0x2eb669181fb1e49 0xb4408d811f077d)) (q (w 0x474571411b8596 0x29a261cc2ed14c2 0xc6476788fb016e 0x8b477986e10d9e) (w 0x57c1768527175a 0x32c43d94c65829e 0x3abc7448b809a27 0x35c3d7838f1a26))) (q (q (w 0xb2c0f88f0e9703 0x1bd450684cb0a1e 0x2cfc3ca863d04be 0x344c7578e890f2e) (w 0xe3c01f80d70f5e 0x19c467086749a27 0x2e065c08d1299c3 0x11fc141849f050d)) (q (w 0x16bc3a286c9026a 0x265c33d867d1426 0x2fa4140447f8a52 0x8c423f85f70be6) (w 0x3cac06b82ed0236 0x21cc23fc03f0a52 0x32c442c878b06fa 0xdf224fc03f132e)))) (q (q (q (w 0x32021bec03f0a26 0x27647df4513887a 0xdf4012847f13d6 0xe3c24f8997004a) (w 0x127e5d6887288ff 0xe644ecccd70bfd 0x1334509848305ea 0x19f424f85af064e)) (q (w 0x137a193c859093a 0x17cc6a382f30ad2 0x127c193867a893f 0x17c36c872d0e86) (w 0xb34116814f0dba 0x35c15a8f850596 0x32c442c8997004a 0x13544824327807e))) (q (q (w 0xb2c166815f029e 0x204a24fc997004a 0xc9c24f82ab135e 0xc9e06b8cb10faa) (w 0xc9c2938cb110e5 0x149c4394327807e 0x2e04193838e8b5f 0x30e4632432788fe)) (q (w 0xbb408d8bad859a 0x263c4db801297d3 0x2fa2640c28b18cb 0x1d443e1803f01ae) (w 0x2eb25f4c49d0f82 0xbb408d8025132e 0x1bd2012c03f01ae 0x256208dc0d70c7a))))) (q (q (q (q (w 0xe3c24e8be9004a 0x35c24f847f1702 0x26bc3e8402588fe 0x26bc50387b6893f) (w 0xad40bf8649093e 0x2e0406b838f004a 0x3afa012c32708fe 0x13d468543278c92)) (q (w 0x1b9458f8e8d0cf6 0xb34116814f1de6 0x97c31e82b50596 0x1dec193880b0236) (w 0xad406b88c71106 0xe3c4f58cb11196 0x191475c411b804a 0x2e9c503849b08b6))) (q (q (w 0x1fb465888cb0d56 0x94463838f0236 0x53c4c6402581ae 0xb3460a8d1f0aca) (w 0x18c415c865f1b66 0x126c0cf411b9e56 0x12744518a09140e 0xde420b8d42833f)) (q (w 0x15f42eb85dd009a 0x20f43b7854d0b22 0x42c2e182c4864f 0x3d2c15082a70a96) (w 0x118c22d8853009a 0x219223fc6490ce6 0xdf4450847f064e 0xaac0a7880504d2)))) (q (q (q (w 0x67c12282cb05a2 0x3cac3f3811b114e 0xe3c33b852913d6 0x227c41e876f10ee) (w 0x2c8a08dc03f004a 0x3e0a0cfc1f103e6 0x46e01287a50236 0x218a0f8c7b31c22)) (q (w 0x7c60f8811b01ae 0x19ba193c2b90f65 0x15fc35586751f2e 0xe3c3d781f1064e) (w 0x46a0f8c0d70236 0x15fc76a437d9686 0x127e00780c088ff 0x13d678482b713f5))) (q (q (w 0x194471445c39276 0x138c67e84de8dcb 0x3bd237ac513193a 0x19440374853981a) (w 0x136630e84d880df 0x19ec33e8ef113d1 0x14a453182f31846 0x128c2704863807e)) (q (w 0x218c2f986390c76 0x6fc1188a6305e6 0x1f52251c0d705a2 0x19f2431c2b91f1e) (w 0x3dfa429c67b10a6 0x2fec35d82ed05ea 0x17d431c863b0776 0x6dc168807910a6)))))) (q (q (q (q (q (w 0x56c0748c3101ae 0x232c44980b3183a 0x218c15c82b51a4e 0x218e3558e788c77) (w 0x3a415a82b90945 0x39fc0598c1d02b6 0x218c463888b0fa2 0x187406b83b101be)) (q (w 0x18ec693803f0b56 0x19143238b628947 0x203c3558a070936 0x39ea431c2ab167e) (w 0x1e448288530422 0x281c44580cb05a2 0x214e0db80e91862 0x19c4337845b1c69))) (q (q (w 0x128c42987f10d56 0x6ec31d88630c92 0x35c0ad82b50166 0x2832251ca750b56) (w 0xfa0ecc26503b2 0x3274271426589b2 0x3014318889289b3 0x214e2b286648c77)) (q (w 0x32f46d9898d089e 0x27a62b5866490c7 0x3a24fdc9a3155d 0x113c4f44b819232) (w 0x21043b9898c93d3 0x26462168990975b 0x2fa643f816904cd 0x1fca5fdc91901c5)))) (q (q (q (w 0x10042f24c0d9d7a 0x30562778eb88bcb 0x30c25d6c87b1759 0x35a2611c77702d2) (w 0x641dd85f50bf2 0x121c2548a87129e 0x1cb45ef80e9183a 0xc0234c1d8dba)) (q (w 0x307424381dd150e 0x1b1436780e917be 0x17c37c86dd0e5a 0x62600781888007) (w 0x234a0eec39b0771 0x5943b445818b02 0x62619e81888ed3 0x8862a482210b89))) (q (q (w 0x398c33785430311 0x1a443388b010a93 0x30760cb84e097bf 0x2f7a658c03710e5) (w 0x33c5fd4bdf8d36 0x308661088be97f7 0x22fc15a869f06dd 0x33f6540887486df)) (q (w 0x1312685c28d0fad 0x2dc446b4d1386ba 0x366651388109ad3 0x128c6e0ce211251) (w 0x26ae4d588ac9b8f 0x260c2dd8e07157d 0x10d45014e078d42 0x87455f85809c53))))) (q (q (q (q (w 0x3e521a1c7d50686 0x21cc5a188cb05da 0x35f445a83990762 0xdc0e2458184d2) (w 0x277c1df4e35807a 0x277e29382ed1caa 0x2afa6f8cdf1076d 0xb0a73cc74b05c2)) (q (w 0x15d4463413d827a 0x22f2522cc1b148a 0x3ec273dcbe10aea 0x3a273fc3a90926) (w 0x2446894e359c6a 0x16ec1a986950bce 0x38d44394d13871a 0x216444980b302b6))) (q (q (w 0x13ec13f81ba9c6b 0x38d443985fb0a36 0x2bd44698d9d0b36 0x16147c54d9d8c9e) (w 0xb0448a88789c6b 0x123c65089f507ba 0x6221eece350c2e 0xc341fc860b0752)) (q (w 0x38d41ee82c3028a 0x3a841138ca115ea 0xf764fa848f0c2e 0x21c2212c4250c19) (w 0x33043e448799a32 0x16447a1491590ce 0x343445a49f58fc2 0x3a262ac86649983)))) (q (q (q (w 0x376603987c51bb1 0x3a866bb82b911b9 0x3a8415c834311b9 0x234c28f8c8c8687) (w 0x193c3fa8e07046e 0x388453a85c31276 0x10443ea80410946 0x3a841d880df10e6)) (q (w 0x1a842518e3114ea 0xd0c7a688cb11ba 0xd0c53a45c394ea 0x21cc51d88d28687) (w 0x1f5442c88931c0e 0x28ee32784a31c42 0x104470f898311a5 0x28ec45a80df10e6))) (q (q (w 0x28ee35087d50762 0x28ec757c2ab1021 0x237453a8ea10b86 0x253a1a1c3431e9a) (w 0x2d843ea45c3846a 0x23642c088c119da 0x23741a18a751d5e 0x124c1f943439e9a)) (q (w 0x1a744e245818752 0x385c4f088c8938b 0x29d41b782b50fe6 0x119a1b7c34310e2) (w 0x1a6c6e34a3b95be 0x1fc26e3c34306de 0x2e1e6138b870aea 0x19c47328d7d1475))))))) (q (q (q (q (q (q (w 0x245251dc2690d36 0x371c1b78a3b077a 0xec41a184a30766 0x98c1b143439f76) (w 0xac01781d086df 0xa0466b872083a3 0xef65b782f5070e 0x13ba48acc0f18bd)) (q (w 0x29a41de4a3b9102 0xef62ee8e571b62 0x2dbe66b8da50501 0xd0c0678d9d1169) (w 0x303e0dd8f4d11b2 0x32c43c5885916dd 0x8d406580330db2 0xb440dd80e90452))) (q (q (w 0x1e2c4498c0f137e 0x2dbe7a680b302b6 0x6418b85c30e49 0x26e463984ab0196) (w 0x111c16881bb01d2 0x224c0db8b6f1182 0x1b47a680b302b6 0x170e1a1861d01be)) (q (w 0xae45b7c2ab1025 0x204a2e1ca750b86 0x14841de4c0f94f2 0x317e15a8b86877b) (w 0xee4065839b18cd 0x2cc0dd853505de 0x15f424f4cb19712 0x91c658449f955e)))) (q (q (q (w 0x127c168823f046a 0x10d422d8c5f0a42 0x28b4338866f1cc6 0xec406f869f18b2) (w 0x128c1d9834314ea 0x336c39243438b86 0x2f241df8c730032 0x111c059849f81d2)) (q (w 0x29d415a87eb0fc6 0x22f4223849e945b 0x2abc4e280a91116 0x170c25183b3145a) (w 0x32c001449f8686 0x8d40dd80039a1a 0x1f8c0598d4d05a2 0x2d7c25187550fd6))) (q (q (w 0x29bc74d4a2d910a 0x2b7c5f04c598b22 0x6ec06788ab18b2 0x127c51682691ed2) (w 0x28b62e182950686 0x308c5f4800301c5 0x91c11a8b5f0946 0x22141148a2d0007)) (q (w 0xd0c24f8aaf0152 0x1c921a1c2d1052a 0x56c1a1449f922a 0x245644280028687) (w 0x30442a683bd1171 0xef63bb88450ce6 0xaac22d857d16c5 0x1a7c24d86710cde))))) (q (q (q (q (w 0x2454168449b967e 0xaac404880f0166 0x271424d815b14ea 0x2cfc25185c30766) (w 0x3021a1ca750686 0x22dc70d845b164a 0x6ec11480cf18b2 0x37c5578a4705a2)) (q (w 0x56c5af87d70762 0x23844f88a0711b6 0x29d415a87f70572 0x127a0ddc3430946) (w 0x26e45e480190bfa 0x217444b800301d2 0x111c53a82b50166 0xd0c461815b05a2))) (q (q (w 0xe14a81bb0946 0x29d400182ab1029 0x26f2001c4a30686 0x33c4598e1907f6) (w 0x3a1a0ddc8a50186 0x1a8c68d43438d46 0x334a24fc6771c42 0x190c52a44a387f6)) (q (w 0x245620986ec8b87 0x22cc4dec3031b0d 0x2294278830d0946 0xc2a516c8710006) (w 0x234252acabf15ea 0x23f2516ca55145a 0x131404581cf033a 0x9442df85e100e6)))) (q (q (q (w 0x240c3e286948117 0x22e245848d0116 0x204412f86370531 0x122c21981010116) (w 0x13b44598b970606 0x28b4301861709d2 0x6ec3c48a5511a2 0x22944388e25191e)) (q (w 0x19dc45f8e5f0006 0x229446b8e251b52 0x1fcc15a8e930006 0x1fcc15a815b13ce) (w 0x1212045c8dd121e 0x368a0ddc3e70c6a 0x22944598e1907f6 0xc45f830d137a))) (q (q (w 0x2d4a242c87109e2 0x123c7208ca11a26 0x3ac42dd86150f12 0x22fc72f848511a2) (w 0xad474988d70cee 0x22c46487f30ace 0x22e3f98d1111ba 0x1832242ce871181)) (q (w 0x23f6327848d84d2 0xa347408f3304f9 0x22c0018d771146 0x28b615c8c629207) (w 0x28b43f3849f0fd5 0x1212516c003051a 0xc51688a71336 0x13a43f644858cee)))))) (q (q (q (q (q (w 0x20dc70487e0945b 0xad441b4a558572 0x240c2428a550fea 0x1254128408b8116) (w 0x36fc2db8ca10bd2 0x185c338845d0e62 0x121634e87890c86 0x12562e18e250e61)) (q (w 0x1e1e33687871229 0x36fc51585b70129 0x1e1c232845d0e62 0x121424a869d0c86) (w 0x235c610849d01be 0x19c204ac003114a 0x2294321869f08c2 0x20dc45f44858006))) (q (q (w 0x1fcc04a82b5090a 0x1a6c48040958116 0x15fc44c85c2890b 0x22c2428094892b) (w 0x2561fe8e308117 0xc2c55f89bd0f9d 0x1a843e080950f92 0x1f4c00187c70fa2)) (q (w 0x1edc15a8a570cee 0xfdc69d408b8116 0x152434743f786fe 0x2f7c22e82c1092e) (w 0x38841348d090ce2 0x1e1e34d86430cee 0x139a41bc09302e1 0x3d3446e44e7972e)))) (q (q (q (w 0x240601b831a9133 0x9a45578ac91da1 0x388c57f49038c9e 0x22c44c8643122b) (w 0x2c5a515c003114a 0x5e448f4a5587f6 0x2bd62c88e6c82f3 0x2264515869f1f5d)) (q (w 0x185c321848c95ff 0x229444c8eaf0746 0x38a57fcaff0006 0x2bfc4598b17819e) (w 0x28ac34f88bf02d2 0x267a515cf6d1132 0xc7108627126e 0x28ac33b828d1bf6))) (q (q (w 0x267e00188a70f8e 0x189a57fcced1455 0x2dd453a4b259c42 0x330257fca2b15fe) (w 0xa3424f88c11b1e 0x127e515899f15fe 0x28ac24f80a91571 0x2bfe5958bb2893f)) (q (w 0x2f476889511e51 0x38840458269155e 0x1d4c515899f0cee 0x38c2595c49f0c9e) (w 0xc325bac6770d42 0x1a8c2f28bc99306 0x1f5415680df1e7a 0x127c4cf8a2b07fa))))) (q (q (q (q (w 0x36622f2cb2b1022 0x127c2f287c91656 0x12165158485093f 0x3b54338845d184d) (w 0x15f422e8bea8bcb 0x190c732866f0ce2 0x127c24287c70d36 0x22e001808b1456)) (q (w 0x1f9c242c2b714e9 0x20124cfc003114e 0xadc4724a2b94f2 0x2f7e30b88fc9657) (w 0x295425f813b106d 0xfec24783a31376 0x5141138072906f 0x192c4f9868f1236))) (q (q (w 0x28e45ef8837184a 0x123c1d189bb0c2e 0x8b4680483787f6 0x6ee2fa81ba9377) (w 0xf9e1cf841907cd 0x6ec330865f1f5a 0x27ce36e86c90e5a 0x27cc1b3836907d5)) (q (w 0x1bc478d81ac93e7 0xa1c116826118ba 0xb341658d871292 0x22d4067878b1126) (w 0x267c06f8837056a 0x13d252acf4d0fea 0x1fac49b88fd91fa 0x267c1d18617090a)))) (q (q (q (w 0x5947ab4bdf94aa 0x22ac06789f282cb 0x59464888450eee 0x1faa0b2cc191376) (w 0x5960b288ab926e 0x295433b8bdf0572 0x230415a893693e7 0x27ce52a89f30fea)) (q (w 0x29561b58e4b0b61 0x347c1698aff18cd 0x1f8c3ee875502b6 0x306475d8d5f0ed2) (w 0x121445586a50fe2 0x185c1d188fd13e6 0xf9c63348ab933e 0x6ec32f86610abe))) (q (q (w 0x3aec6af86dd0e5a 0x127435287f10ed2 0x1d5433b81651832 0xae43f480cf0fc6) (w 0x5964f988ab090a 0x6ee1bc83831db5 0xbae01b82eb063d 0xf9e181851b09f9)) (q (w 0xb2c10781f31209 0x18dc32f8297194e 0x83e7a8882683e7 0x20bc3ed82b10ff1) (w 0x8dc09844f589ea 0x64c2b38a3e8263 0x18323b4c5290dbb 0x22ae1ec8e1d1d56)))))))) (q (q (q (q (q (q (q (w 0x209c3ed81930f75 0x28fe01f87da91fb 0x2bfe13486191f81 0x19ba5efc0bd155d) (w 0x3441834be196a2 0xc1e1cc8a1107ca 0x19d433886471535 0x2fa61fd8d4a9423)) (q (w 0x1652611c6511e95 0x1b92612c32f0676 0xc2a62cc09d013e 0x101c5bd4c5d87fa) (w 0x125a8cb511a12 0x1633a86710c8e 0x85614b82150cf5 0x1ed25bdc40b1a0d))) (q (q (w 0x317e01f88a90006 0xe8c1fe8f211f25 0x20c43af86110c3a 0x319e1478dda98c7) (w 0x3582167c163059d 0x347c16582cd029e 0x323e2ce8f9c98e7 0xa0414b819d03a9)) (q (w 0x3e7c2b641d584be 0x324632f86610696 0x3b820f8c1f10f49 0x9ac6ee4ca78c92) (w 0x32c630c83a30c1a 0xb2c50b85cf1d51 0x173e3188ac50cf6 0xfda660c93b113d)))) (q (q (q (w 0x1c2439143f782d2 0x114c0598b1899a7 0x34263198f7299b7 0x1584689c2bb0cc9) (w 0x1eec0da881a9a37 0x208c30888291c66 0x143440d4d4d8c26 0x20c44138d4d1056)) (q (w 0x208c30888291aea 0xa3c206862b0c26 0x208c1cc8df09a9b 0x190c34d8d07080a) (w 0x4ac40d82ed051e 0x35f61768ae29a0f 0xcd46f04d8f888a 0x363c41184050c52))) (q (q (w 0x2b8c4114335851e 0xcd44148dcd080a 0x183c683882f088a 0xbb4412812b0cee) (w 0x349c4138d4d1036 0xcd479f8820866b 0x206c70f8828866b 0x1eec3cc86ad1306)) (q (w 0x35363288fa49a0f 0x1d7c1fe83a319f5 0x1fe45e1882304be 0x3676226897a99f7) (w 0x209a6d1ce2f1bc6 0x37846f18da313a2 0x378c3ed82bb0fb6 0x7840a282c49b47))))) (q (q (q (q (w 0x43c42d8aeb134e 0xf5c4c383571662 0xe9c4b586231bba 0x9a43af87bf017a) (w 0xe94329848c930f 0xd6c1af83d2891b 0x181c59885890416 0x188c2468f4b1846)) (q (w 0x340f182750c3e 0x1a84353898704d2 0x37847178de319f6 0x261e6ef882b1b46) (w 0x368c40d893b1b79 0x20ac4c38821088a 0x269e0548de31c5e 0x1e6466d82b31e4d))) (q (q (w 0x261c4d383351042 0x7d468349879bc6 0x349c4108407066a 0x7d64158d831046) (w 0x2ec4411828d1a0d 0x20ac2038d6d043a 0x2a4530421d83ea 0x87441081f5104e)) (q (w 0x7d4663882283eb 0x20ba0fac335130e 0x297c21a84451422 0x261c0fa88250152) (w 0x2ec41fe8bc8843b 0x269c10e8820934f 0x87619a84d7130e 0x1e6410e8d0d1045)))) (q (q (q (w 0x7d441280a9066a 0x1eea10ececb03eb 0x270441349a7851a 0x208c70f89a69383) (w 0x269e31288290c26 0x1e644e089830c5a 0x261c0fa821d066a 0x260c4d341f59036)) (q (w 0x261c31687991036 0x261e0a182a2843b 0x269e3e28dd90d26 0x20e210ec3350439) (w 0x1884306483983ea 0x8745508dd304ee 0x7d641c81f5132a 0xc2a10ec9951ba5))) (q (q (w 0x125471843ed87da 0x18dc2ff44958cee 0x20e61fe86248bff 0x15ee2c7857b1661) (w 0x172c4c18c630d65 0x208a2c7c3fd03ea 0x20a418685170932 0xcd4418882503ea)) (q (w 0x163c18544999036 0x12640fa85cb1446 0x126424e8b508933 0x69427f449993ca) (w 0x180c0c4458f8b4a 0x27966a083d51383 0x3c16f82e307a5 0x1f6a508c33d0022)))))) (q (q (q (q (q (w 0x26c6724a239676 0x35845c6409b81d6 0x357c68f8bd5131a 0x2bae5ea8c7281d7) (w 0x2f924fec64313f9 0xe841cf8c7f1aba 0x2e362268d1a96a3 0x13825e4c1f51059)) (q (w 0x185470e4c639aa2 0x339647b83e6998f 0xbb437a4cfb834e 0x20c0e34d0791c6) (w 0x59e0b3803b0956 0xa4a6b0cdcf0e7d 0x26543df4d6d836e 0x7c1b781c49b07))) (q (q (w 0x143c2658a2109be 0x156429184de86df 0xb3466f82ca8a47 0xe9c51d82e299bf) (w 0x187404587ac9b47 0x234401f8e209b4b 0x78c35585949b53 0x3a6c153867113fe)) (q (w 0x20a24ffc26b173e 0x2fc3d68b9f94f2 0x9ac3a54dbd92ee 0x19826dfc27b04da) (w 0x97c14c82cd022a 0x3c7208ac637055a 0x233a6e3c28b136e 0x23142228d731d12)))) (q (q (q (w 0x373e17284e49b9b 0xf246d14dd38a9a 0xc1be4da3874a 0x33426efc8a11bb3) (w 0x23126f0c2b70ace 0x5442534de389d2 0x37ee15d8a169be3 0x21b26eac4531ba9)) (q (w 0x149c4364e1985da 0x191c3228b789c3b 0x38ce2be8b789c5f 0x2de2720c66f08b6) (w 0x392e337845b0aea 0x39b6065814d01c5 0x23b2727c1591c9d 0x4be06580e3025e))) (q (q (w 0x3a0621a854d15f9 0x116c7178b4116f1 0x3ef45bc4e8788c6 0xac61588cba9d43) (w 0x32ee31a84390cb9 0x3aa64148c411019 0x36e4230840910f9 0x234c12f8977115e)) (q (w 0x22ba4bbc829022a 0x2fc3d689491b7a 0x454469825f12ee 0x377c41449779052) (w 0x233c47387ee9b73 0x1a7c4eb85c30b1a 0x234c4bb8db911aa 0x22ec414880d022a))))) (q (q (q (q (w 0x235434f8e871d52 0x20a408a88d31b72 0x203475488bb12ee 0x9146e387ce9b73) (w 0x37426dec8290596 0x377e34f8e351c96 0x386621a8e19076d 0xedc65184511225)) (q (w 0x3b7c17680b702ee 0xa04068886d13be 0x2de420b8e1d0506 0xe6470c89d70aea) (w 0x233c1ee8e35115e 0xecc34f849b1b7a 0x36e4462802511aa 0x25dc45080030f5a))) (q (q (w 0x21343bf8ea91176 0x454469825f110e 0x22ba24dc829101a 0x275c1ee8e190732) (w 0xec401288d50766 0x9626b86ab1052 0x102405f893f1c5d 0x9445043dd9222)) (q (w 0x378c35587ad07ba 0x454469849b0a9a 0x38ba012c829101a 0x24444eb86450436) (w 0x9400188a108c2 0x203408a88d30d56 0x9624d854d1052 0x118420480bf1e31)))) (q (q (q (w 0x1eb4414811511a6 0x1a7c337421b973e 0x228406b88d50766 0x234c01288cf0436) (w 0x1534414880d022a 0x310445d40258936 0x1afc436421b9052 0x1a744eb43dd82c6)) (q (w 0x2034012821a8937 0xab45a18dcc804b 0x35d445d828f101a 0xfc46a80030f5a) (w 0x228401288d11052 0x86c6ed88d28437 0x228400187ad051e 0x9401f88d511a2))) (q (q (w 0x1174719421b9052 0x86c338866f1cca 0x235432188d10d36 0x1dfe4148025007e) (w 0x24d43d68cab1b49 0x203434d877f0fde 0xfc46a88d11b52 0x1dfe10d8829004a)) (q (w 0x1dfc46982ad126d 0x1dfe41487ad101a 0x22ba41bc6a3106d 0x1dfc45d88371292) (w 0x2354468825f0f5a 0x20a410d8025007e 0x36a410d8973101a 0x96414802511a2))))))) (q (q (w 0x193c6d482691a1d 0x20a430e803f11aa 0x3b9c436421b804a 0x23546ba87ad1b4a) (w 0x22bc414861d007e 0x33c721886c8eff 0x22ec0b188af093e 0x187401f88d50efe)) (w 0x25cc3d688290436 0x1e1c414861d1b52 0xfc46a80250436 0x10dc8290c3a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144037461929959551),(1,5704785945),(2,1153060607593128099),(3,14942159955973048942596),(7,128657491853459),(8,128657491853475),(9,131952268165232),(18,15436562534),(19,57181517660167),(20,57179973951495),(26,22542136057861),(28,193140711459882176623574925321),(31,8523808833),(33,9740061028098951421956),(34,5354813648654648176182131672875017),(35,9740205152083120300036),(37,101166412513432),(38,1053962173800874068),(47,14942214005766452543494),(51,9335178530952758034464),(54,136351992578200),(55,1067482316853887130),(56,8523726907),(57,95668115996806),(60,4362215433),(61,508966138500227081),(64,46734747607073),(66,69827176570983),(69,1148483880039546905),(70,8412706206641659936916),(71,77380661420846271945711688),(72,105015240040582),(74,1153058408234655870),(75,62870636635070971071570060),(77,10805764245),(81,10403119255),(83,7933059316282608001171),(93,8191327264458147020934),(106,10256777031044749778962),(107,69826572361793),(109,86871620378770),(110,117658348617879),(112,1157564209166270528),(117,2535580998481826044405496395579398),(124,4381532844222661455497714086346886),(127,1053962173263577112),(132,10404346509174138716187),(134,8523079707),(138,8389140539),(141,1026937271796375576),(149,17047486617),(150,8523096095),(151,47830836387860),(152,1080956273908129837),(158,105015844126881),(169,136900540416152),(176,4362444832),(178,77078318934133619248398361),(179,31435650392684366317953041),(188,119988322760644801400455172),(189,7449493551),(190,88860733674070117867438120),(191,837705268912783384),(193,3615787041520936583203),(194,11476992167),(195,12013854784),(196,9224480051020600803506),(200,9445872513900143747292),(205,11419197076555677939049360733958707010131013451780),(207,3800484182881995169835),(209,69826572050473),(214,10847144907794660253730),(216,95668787273890),(217,126455515512999),(218,463926292795433001),(221,2576145821316460282451585262665734),(222,122060287959219),(226,31132717844417264813735940),(232,12349415559),(233,16711630906),(234,801730352057385019),(236,571990141984677923),(237,18611443541021799205431631442608496683),(238,50583642480660),(246,105015038689407),(248,954846692409614360),(249,20771459257153212888172556731013005318),(250,16711024704),(255,140754468700286),(258,69826371051545),(263,8486529161146451623972),(266,4686022466866073976879),(269,136904634441830),(270,12013699136),(271,120409074008211),(272,131957436235947),(273,105015307264163),(277,22541666254865),(284,3837125451857222836232),(292,1582186420220897410657437207363590),(293,139650325790778),(295,1085464828586475654),(296,1085464828318040198),(299,9445818464105129156753),(301,68914380091249301876342808),(306,756686109782056985),(307,6510207008),(324,47832715542553),(333,53332488216599),(335,463922444504809545),(338,572023680042459177),(344,563017031214391341),(359,53330676416557),(362,10872832067),(367,108312768168070),(368,13355991186),(369,116009349562502),(373,3837283097637873197061),(375,34155991781794751376367636),(379,11953868503918762827780),(380,6571748327399428433339004699746324),(382,14228750533),(383,15302492357),(386,179226167279687),(387,2069038538597128882140475176304644),(388,179227241136199),(389,1753287),(390,1884359),(391,1085497817693896828),(403,1134990673343651864),(404,14942340130748496445506),(405,6510092333),(406,112710814679174),(409,1067479014090604588),(410,16711360576),(411,120407396073606),(412,129203489095814),(414,128657491853447),(417,1148554809278374014),(419,147019264542846490786640585676071392100392),(425,1153054011731583152),(432,125908310073485),(433,163421384845592134983488684036),(438,572019281996062761),(439,1349342103609471707718482843711576399025405958),(440,1085496718316232877),(441,76473782453562376972968034),(446,116556755902488),(451,12396644407632368042000),(452,12396716465226405969936),(453,12396716473473078755344),(455,1008922873286893592),(457,123159329734800),(458,131955422757008),(470,9224371956933029175443),(471,981902380739747986),(473,139105066270805),(474,3837377677628765667349),(478,23112782538374276762189883908741416423704806719504),(487,572025879736918081),(494,8486011236745889939521),(499,4464575990481239482406),(502,14967054535),(504,999917878962077846),(507,348491517940618132348182183712146439143449),(525,842241856305274962),(527,1116958685332807721),(528,50033483800596),(530,1126035161605693618),(575,1153060609002873019),(577,12913153249393756520478),(578,68723839180825),(579,12913288357382577635358),(582,135254628802747),(586,77380661434361470150025429),(587,1008928926708973726),(588,9335174023512827011136),(589,1148557009375559900),(591,9408974450673028759577),(593,9408947486809692741830),(617,255045572327589054522597621764),(618,8523227183),(620,17282012691426659095524608977703845892),(621,1139541005369638956),(627,8892384611749521432781),(634,138550948757565),(641,1108016365720379555),(644,959350841658843200),(646,4685981958111746515017),(649,68725584339012),(651,4685981958111478079561),(657,4612194980717195239492),(668,14905536726140376105006),(669,549500184615862322),(676,77380587633872727027957938),(694,2271899778577775274351287710793772),(696,10883876259756947587076),(701,1067479020399337536),(704,9408947483511224983702),(711,4169432591649152032809),(720,153826074712310752356334116195437035700228),(725,123153825833025),(727,1134975283939319909),(728,13503584177088541573166),(729,13503584176538450182190),(737,1148557009375502556),(738,1080995317913796782),(739,1144046262788374702),(740,1144045712696983726),(743,4686036000755170156604),(748,16980467941),(754,77380587633854581596070000),(767,563003834994483250),(797,16912474191),(799,89070643503128),(800,2576128491667288936085706539925510),(813,828743703685767229),(820,139105067008126),(842,1153061708313116862),(843,126455112474729),(859,67103352950434535405985812),(860,207996898847158477818741964804),(861,14352044320389790793794),(862,14499438098204019703812),(863,508960090381426720),(864,15838511168),(865,14794766178158820032578),(866,14610172612439680614406),(867,15089733908562725355524),(868,15089787958356128956422),(871,3252489),(872,3350793),(874,3350797),(875,14351918195407746891782),(876,14462598659850004201478),(877,3187055),(878,4612154448317998538793),(879,3219781),(880,3763523139640452431888),(882,1058448728716058778),(883,1121523314097201315),(884,3350811),(886,633901773896604304574244364498),(887,1153060609002528941),(888,3252519),(890,1393938149156030701489274671420268841783050244),(891,3219755),(893,3350827),(894,463926292795432998),(895,60480052568105),(897,10872832079),(899,136350717378708),(900,3252549),(901,3318085),(903,3252551),(905,1148557009375518910),(906,9261296970277639069883),(907,4169432588350818648072),(908,35738087694377),(909,14499618272979467206722),(910,15053020595190753755202),(914,2271870063785038429046003174899716),(919,3318111),(920,9335169522662314254456),(922,10872832072),(923,94568872820780),(925,92369849565224),(928,62128917282833),(931,139648849559678),(932,125355198398564),(933,126454710026342),(941,3984965149813551734820),(945,15436439719),(948,4612231009511663837225),(950,9150386794763239178360),(952,116559105376340),(960,117658617004118),(974,89070643593240),(977,4612140935321771196489),(991,10872832064),(994,1148522920890466438),(1007,136350314676344),(1010,4362469421),(1022,102265454215226),(1025,8043699254927503499411),(1032,12483231802),(1036,138549337931900),(1039,140754468872421),(1050,123156175143008),(1052,1153058410315047125),(1053,1139532766214004890),(1055,563012080190693401),(1057,8117526748223207784582),(1059,8117526761969183522950),(1061,141304224587997),(1063,954829648503144489),(1065,563005484933161020),(1067,986391133604241542),(1069,995415926722871430),(1071,990909029164671124),(1073,20771236167982662500072394989102039046),(1084,9150125554644139286593),(1086,120960776315028),(1088,1067479020399337635),(1090,62126769414176),(1092,866596112242180292797012377630),(1094,69827377725485),(1096,609131789255712101704511185042),(1098,15053110669932885622814),(1100,1135043453592805401),(1109,631423777423049934681876611220),(1137,563017030409297997),(1138,62126769537069),(1139,62126769528877),(1140,1080990369707925609),(1141,62128917159968),(1142,6308945942),(1143,6510272543),(1144,508963939410526255),(1145,47834259308569),(1146,11946762393),(1147,811046),(1148,60480119693353),(1149,2271867584580155762065474714730502),(1150,1026915284315275301),(1151,136905708208297),(1152,3837251568591855362053),(1153,631423777496805371483188961414),(1154,2271823009066154195719340926566406),(1155,563017030878896187),(1156,140754468954238),(1157,68726725025851),(1158,1139539363417989184),(1159,1876077),(1161,2150158270771006118228631549427716),(1162,77380587633873824794386552),(1163,16980517093),(1164,1458197),(1165,12819316881),(1166,139105066459262),(1167,14647012050793696116740),(1168,193138594917351635189179219972),(1169,292766964148150304),(1170,3984965149814423920681),(1171,486445391383207977),(1172,140754200477865),(1173,6510092348),(1174,140754200477849),(1175,828759099802067089),(1176,1008923426868633696),(1177,9076798002144061595846),(1178,1153058410315030681),(1179,53330676514841),(1180,140754603155640),(1181,16175112365),(1182,1153054011127341201),(1184,68725987065888),(1185,11342651540),(1186,14295572633),(1187,121504424476780),(1188,5838880793),(1189,130306959974460),(1190,97860897153046),(1191,193140408490553001469529890820),(1192,1126035161471426738),(1193,68727664713793),(1194,990910679572750483),(1195,1139545960353554619),(1196,11342651464),(1197,35738154827801),(1198,572010485164728352),(1199,14295646361),(1200,1139545959749345458),(1201,53332622876737),(1202,136903627808937),(1203,463918595274227737),(1204,14161477780),(1205,14295695507),(1206,9298122851646504771609),(1207,9076770979996407218326),(1208,1121531561441165465),(1209,136905708183705),(1210,140754200355000),(1212,140754603188460),(1213,125902470742076),(1214,15772459181),(1215,125908645748947),(1216,972894631594459205),(1217,140754200355032),(1218,8412688192240398573716),(1219,9224376444037834883231),(1220,140754200338601),(1221,12483289155),(1222,2150158270771006118235229424582662),(1223,1507491),(1224,14966546578),(1225,1139545961427255474),(1226,1335444),(1227,1040463),(1228,140754200232105),(1229,1157562001888608352),(1230,101715094208552),(1231,1135023665873166361),(1232,101715093749800),(1233,81915763957782),(1234,1157564200911634496),(1235,5192928283521803781939609881149574),(1236,954858789118541908),(1237,71637267491291341035053129),(1238,1532088),(1239,12550742169),(1240,139104060407956),(1241,1153060609606852781),(1242,797230050293841964),(1243,12349284499),(1244,53332018757652),(1245,68723839197229),(1246,56630687899673),(1247,62126769250321),(1248,9224425999028509573298),(1249,990912329042010260),(1250,1148557009979580589),(1251,563017030879158357),(1252,96768634470544),(1253,544992186539212836),(1254,9298240005718412984492),(1255,68725651243067),(1256,572025878931275821),(1257,117109935120537),(1258,132506923606212),(1259,1153061709319864540),(1260,118781463224089149433757700),(1261,1085468676877262984),(1262,1153060609606910045),(1264,16980418733),(1265,1062952328209211555),(1266,5132068670473793295138974252548244),(1267,508942496047669280),(1268,562996687833366573),(1269,4362444841),(1270,69827176439895),(1271,7583834157),(1272,138001259675772),(1273,77380661429815527512277017),(1274,1139541012482949164),(1275,69521647352004485703180361),(1276,9298167914030587977789),(1277,102806484885526),(1278,140204713124060),(1279,5132014198391981590216471116726396),(1280,4685981960860659884105),(1281,68725651243059),(1282,9076798002144061079635),(1283,1139548160853287085),(1284,9482765981148183789652),(1285,8523595827),(1286,571990141984718890),(1287,468414498119122961),(1288,8634067138275356352716),(1289,499958389490360388),(1290,76776013998561125484421298),(1291,69827377856572),(1292,77078097870493995576549554),(1293,4169450606599229276177),(1294,4169450606599229415441),(1295,1744450644276205706123557501714436),(1296,544994935452770340),(1297,1139541012482883628),(1298,990912329042010308),(1299,5838954521),(1300,1108018015256764614),(1301,954865381221605401),(1302,129753915621420),(1303,1139531116543770772),(1304,8449599696438547857613),(1305,563017031214735420),(1306,121506639339666),(1307,121506639339669),(1308,1108004270019068039),(1309,1031444174590025891),(1310,463926290177925156),(1311,94566523797548),(1312,409607),(1313,6912622633),(1314,1139541012483276900),(1315,1139539910891774121),(1316,4990044740971051716564142931869744),(1317,37782916828106975730958372),(1318,1143983577336324105),(1319,139653815451748),(1320,463926291318808617),(1321,16980418765),(1322,311994743918519630106273644550),(1323,6346436628220253536281),(1324,328785314934104084),(1325,108308070047764),(1326,436889298781020180),(1327,454914145604149268),(1328,454911396825079828),(1329,3837377677627759034388),(1330,454916894383218708),(1331,1121531561575383193),(1332,46734680629268),(1333,752158315597078564),(1334,4169450604949156732964),(1335,1062971021853065389),(1336,1769950938916765700),(1337,3726571092053158297625),(1338,4362567705),(1339,14610298737421724516418),(1340,4362559513),(1341,15368822853),(1342,15369183381),(1343,6912696361),(1344,436895897998401561),(1345,17614238560734473457059873700251541510),(1346,50583374045204),(1347,508960090515644448),(1348,53330676514864),(1349,237708971094752496350132379657),(1350,193138595101796555179694358532),(1351,9445854497300731469977),(1352,887266306096152584),(1353,544996034964398150),(1354,8389402683),(1355,62128917061677),(1356,67626139820052),(1357,1139541012483276864),(1358,454910297112125460),(1359,972894630655230105),(1360,1728660),(1361,118761551593620),(1362,68725651284027),(1363,9335137998013805756587),(1364,3837359656632313913361),(1365,62129386938416),(1366,139104999932013),(1367,1532052),(1368,69827377766460),(1369,628911625031406149845175746576),(1370,1139536614571597997),(1371,136904701575352),(1372,16711491732),(1373,9445872512250876231885),(1374,1148555359436816562),(1375,140203907670214),(1376,47830433693704),(1377,54432134520902),(1378,8523849822),(1379,53332421566534),(1380,1040434329870999715),(1381,842269898952695948),(1382,837765198806908986),(1383,3837377684775725506565),(1384,69827377725500),(1385,140203907670182),(1386,4169450606599229481008),(1387,47834460635158),(1388,67626139820100),(1389,563000536661000252),(1390,10847144907794660253733),(1391,140202431144114),(1392,128657491853384),(1393,50583374045252),(1394,14499820921765874417668),(1395,9777152703221035737092),(1396,8389402689),(1397,37783101178434879249416198),(1398,132506520682669),(1399,756671264898981928),(1400,8191322758108935512214),(1401,508942496047636512),(1402,9335169524311380041848),(1403,3726656680789190975524),(1404,8032096675049588280127517135863814),(1405,9445818464106203160752),(1406,69827377856604),(1407,626473226265492486508156248198),(1408,9445881518899032973502),(1409,1058443780578132131),(1410,1067482317055287474),(1411,1126004372998037667),(1412,7969961829220125499451),(1413,9335178522164785946787),(1414,1080989263015518249),(1415,125908377247917),(1416,136351791128696),(1417,47832111562777),(1418,51682885648409),(1419,47830903496724),(1420,563000536660934676),(1421,495453140528439334),(1422,68723839295536),(1423,483350),(1424,549497985189953586),(1425,486445391383437348),(1426,140754199969918),(1427,8191345281055680061594),(1428,4362469401),(1429,68727060570157),(1430,1130524467246309524),(1431,11342651456),(1432,128657491853376),(1433,3959808041),(1434,3726571092053426774024),(1435,1139547611433148632),(1436,1139547611097522392),(1437,1139541012483776576),(1438,564532698138107373520033136656),(1439,102266124640317),(1440,1153060609606901989),(1441,1876180),(1442,1153060607592185900),(1443,4169450606598088564781),(1444,292766964148150297),(1445,50583239335955),(1446,1116985076766359616),(1447,193138594917351632440735694852),(1448,1393940871913751135490910928358373325824638980),(1449,1117021365079736440),(1450,436895897394421785),(1451,1135035763589218428),(1452,9445872497405522714708),(1453,4169401049959085973529),(1454,1157565308946219104),(1455,62126769381408),(1456,508960088569225241),(1457,1053962173263855674),(1458,382828510462550021),(1459,8855274860649296240672),(1460,4169419070954866581540),(1461,1507349),(1462,1139548708125474840),(1463,1135009369000779837),(1464,62126769537065),(1465,1507475),(1466,140204444623064),(1467,23576488718437918248665092),(1468,1053968771273293926),(1469,9408979025201089413273),(1470,137455463973027),(1471,53330676416537),(1472,97858682560520),(1473,1108012510449975355),(1474,14462814860124271362078),(1475,1139541012483276844),(1476,1053962173263740972),(1477,1139547611433148600),(1478,68727060832301),(1479,2150098839976533167854894152990724),(1480,972895723387936791),(1481,1139539363417989216),(1482,1139545959749345443),(1483,1053968221517553861),(1484,92368909320232),(1485,1153060607592235052),(1486,62129453924393),(1488,4169292949822187536409),(1489,436871705521192977),(1490,2576128492272046993798200480104454),(1491,1153060609002799277),(1492,9224362949183414984863),(1493,140754468700379),(1494,529870376669163829950157144080),(1495,463926291855884326),(1496,9187505487634192973976),(1497,68726725124156),(1498,1157564200911765600),(1499,116559575195732),(1500,172881056776391677436787119654297764478982),(1501,4169419077551936348201),(1502,9372054006909886062790),(1503,69826572509243),(1504,116559172534421),(1505,69825498636347),(1506,35187123757065),(1507,53332018872340),(1508,8053981248),(1509,1080995318115123374),(1510,2271892346101135253292025345753104),(1511,8892362088803448037524),(1512,62126769537041),(1513,1080992568060772464),(1514,68727060668476),(1515,139103993372892),(1516,3984965149814424248393),(1517,35738087718937),(1518,4685981960310971211824),(1519,14295720083),(1520,9335178538108911878208),(1521,508965588745101348),(1522,4612154448320548937796),(1523,436884902009765913),(1524,1013430876867567812),(1525,1053962173263708200),(1526,119687825596956837415600194),(1527,8449117752996987011141),(1528,4464620998986635198472),(1529,1212563),(1530,436884901942632473),(1531,7971266780119782930207345771823140),(1532,1053962173935091798),(1533,97862373605401),(1534,21103969166863673719611631572235714566),(1535,69826572148783),(1536,970583378695953346030236467206),(1537,138546988474418),(1538,8523825231),(1539,69827175915551),(1540,139105066909760),(1541,756671265435557895),(1542,9150652539580336504876),(1543,1135009369000779801),(1544,1139548160047939757),(1545,1157564200911765568),(1546,8707917164964172300388),(1547,1157564199972110415),(1548,35738154688537),(1549,1139541013222342768),(1550,3984965149814423920645),(1551,172882219708898741100805740192088272912390),(1552,1139547053220560992),(1553,8670951602178539995282),(1554,1080994217999425708),(1555,1139541012483776624),(1556,92369178493049),(1557,563003285440004155),(1558,436899747496984607),(1559,17046863998),(1560,2147688455),(1561,2576106199980356816372123696152580),(1562,8187830331),(1563,3837251552646923583513),(1564,454911396825079841),(1565,468400752277372933),(1566,4362559536),(1567,62126769528873),(1568,6510092347),(1569,16980418772),(1570,1126035161202704531),(1571,8523620443),(1572,8523595867),(1573,94565583691817),(1574,486445941138989091),(1575,9445872513900143747284),(1576,508942495980527641),(1577,14462814868371346866222),(1578,382823562593116179),(1579,3959676953),(1580,1058448728380317843),(1581,35735805788168),(1582,136903762026695),(1583,1144030863786180673),(1584,328780366661976081),(1585,4612172464368527310884),(1586,131953744617584),(1587,140204713123993),(1588,9372085528807870210174),(1589,288252918287769620),(1590,128658230165717),(1591,8449171795641484419092),(1592,62129655578703),(1593,309519164853783567357582999558),(1594,6174711875),(1595,6510313551),(1596,8389304379),(1597,69827176570987),(1598,116558165344314),(1599,262469585527588075253608267780),(1600,131952737984624),(1601,55531042021440),(1602,15033598048),(1603,16107339888),(1604,1135023660840157249),(1605,125902470987836),(1606,468430989316923400),(1607,508965588745117766),(1608,1393962651314522930949629072270293539647619116),(1609,3837377677625946963973),(1610,1466426),(1611,3578961117263801163801),(1612,572025878663045180),(1613,8389492795),(1614,250093812170447533423001124868),(1615,481942341511651369),(1616,9445881518900375281886),(1617,486447590608248900),(1618,572010485164548127),(1619,76776124715046117282635949),(1620,499956736397221924),(1622,35738154770449),(1623,125352446599209),(1624,75566387112587056939442310),(1625,137455464046739),(1626,4612194980717128228937),(1627,16644464760),(1628,508942496047636505),(1629,68726725288027),(1630,68725584339004),(1631,328798509677617172),(1632,1085484070039486548),(1633,3984965149814021595204),(1634,8153947324870419882025),(1635,1148547113099608242),(1636,1121523314097193122),(1637,563012082606809147),(1638,572019282063188038),(1639,5192928283521803164900276073914438),(1640,4612172464368527114300),(1641,2761029),(1642,14295720089),(1643,1769950940862922756),(1644,508963389520060457),(1645,68725181480985),(1646,2150175607069896720337866078683142),(1647,119687825457325455744114694),(1648,9445872508950931505176),(1649,8412706208291128754380),(1650,544992185599729702),(1651,837731657460326425),(1652,1053962173263798330),(1653,9445881521099733590183),(1654,16711639209),(1655,1121518367436087494),(1656,445906946349367316),(1657,53330676514847),(1658,9445872493555486244908),(1659,9445872508951536042110),(1660,990910679572963476),(1661,544992185599729705),(1662,9371513496329519439897),(1663,972894629849628806),(1664,68723839205421),(1665,15302615237),(1666,1026939476592181396),(1667,1393962649985234043363411110830286632990588932),(1668,68726658211932),(1669,1144051206965936168),(1670,53332152623124),(1672,62126769414169),(1673,68726725247021),(1674,9445872506202085826686),(1675,508960090381426753),(1676,508960089911664705),(1677,68727060791341),(1678,74356907868128918665101461),(1679,8389353532),(1680,887268507200053349),(1681,486445391383535689),(1682,6308945945),(1683,1876053),(1684,140754468831467),(1685,508960090381090833),(1686,6510092336),(1687,140754468946029),(1688,1153060609606770901),(1689,140754468692181),(1690,990910679573217433),(1691,4169459613798752591917),(1692,4169459609948582846505),(1693,633902378359595186569741991968),(1694,4058752127208774099017),(1695,463922444504834121),(1696,1139531116745236628),(1697,2576145827663652890332513010057222),(1698,999917878962077719),(1699,2576170576490284032236265043787782),(1700,21103786600415719543054219865393070086),(1701,990910679707459780),(1702,1130529414847176891),(1703,3579060203603771072537),(1704,68726725304412),(1705,1040440374097272857),(1706,62126769430560),(1707,572019281996062790),(1708,4169428079254102941704),(1709,68725987065881),(1710,2150185509078721673959301611405318),(1711,68727060914236),(1712,13540234422471194910724),(1713,4464566979983315640356),(1714,4612172464368527310916),(1715,1053962173263839290),(1716,9150665990445566754857),(1717,4169419077551936512045),(1718,136351858229289),(1719,436884902009708561),(1720,68725987041340),(1721,140204444623032),(1722,140204444491929),(1723,140204444623017),(1724,139104932995301),(1725,9408960997608574730390),(1726,454914145738465353),(1727,136904701427878),(1728,8523849838),(1729,9933307968),(1730,72846230195399012867645501),(1731,5839044633),(1732,69827377766465),(1733,6912548886),(1734,68723839180841),(1735,4612140935321905438793),(1736,32644834507279763174400009),(1737,68726657876013),(1738,140754200354985),(1739,4612172457770383605820),(1740,102262635159577),(1741,9445881521099398504607),(1742,125902470783036),(1743,1108018015256764582),(1744,468430992672432175),(1745,8449568168489692340358),(1747,53331683155989),(1749,69825498669088),(1750,486445941139071012),(1751,125902403797036),(1752,3984965149813551693844),(1753,68726658211900),(1754,563009333223923732),(1755,131956697145449),(1757,549471593488031770),(1759,15436251238),(1760,140754199847038),(1761,4169459613798752444461),(1762,16040943845),(1763,126455179845734),(1764,137451705688218),(1765,9076883580983415718054),(1767,887268507200036900),(1768,140204713058524),(1769,1067461420562292772),(1770,572025879736918101),(1771,508966138433806372),(1772,116556756066369),(1773,140204713124024),(1774,8117540287063797284998),(1775,77078356178966320351289446),(1776,4612154448318535573549),(1778,1035922479879340081),(1779,954857686586523697),(1780,9482747944760381505580),(1781,963864885841281073),(1782,9482747982143776850032),(1783,572025878931316781),(1784,53332622934047),(1785,139100973129882),(1786,1085497816955330684),(1787,129207650459860),(1788,117660093399126),(1789,69827377856557),(1790,69827377897575),(1791,69827176489007),(1792,68725986951193),(1793,12013682752),(1794,1212480),(1795,77078245494001027983925463),(1796,563012082338439193),(1797,69827377872990),(1798,9335083923479846461525),(1799,140204578537530),(1800,125902605230140),(1801,4686036011752366809148),(1802,436899746289295377),(1803,454916894383218713),(1805,1144042962843959422),(1807,463918595274252313),(1808,16712130686),(1809,1153060609606901933),(1810,16175161573),(1811,136900540301351),(1812,121504423968819),(1813,1144003376062832766),(1814,1139548161390289069),(1816,140754200232062),(1819,1148547113099509926),(1820,74357350594493037107789976),(1821,69826572509278),(1822,1531925),(1823,138552693194852),(1824,5192923331761056272569250983813222),(1826,563005485268705340),(1827,12349366420),(1828,1153060609606951147),(1830,1212474),(1831,22541666271249),(1832,120960574849172),(1833,563003285440069652),(1834,3984965149813551734804),(1835,4464598510128509558804),(1836,9076834034239615418518),(1837,3837377677625947004933),(1838,12550865044),(1839,9482743415871583944800),(1840,1157562001888378944),(1841,140754468946125),(1842,140204713124045),(1843,131956697014313),(1844,125352446599271),(1845,139103993372868),(1846,2080579604),(1847,117108256809025),(1848,4362559520),(1849,8855446054062535483441),(1850,9298276037813899034733),(1851,11878801468),(1852,1148550407003455590),(1853,76473302856242410617176160),(1854,463918594670272537),(1855,631424986976058851116046663832),(1856,130306959990909),(1857,563009333559468092),(1858,136354877743145),(1859,77380587543791387692212326),(1860,563012082607030332),(1861,4612140932572992053308),(1862,483366),(1863,68726724976685),(1864,136350784495736),(1865,68726725287996),(1866,436896996973027336),(1867,2550341651),(1868,69826572509225),(1869,139104060407995),(1870,69827377766445),(1871,619042563936650646713871589548),(1872,42041906563381733596512798306261753958),(1873,1062978170289602773),(1874,8389140528),(1875,62128917061673),(1878,12349014074),(1880,140203907670230),(1881,391858252255797267),(1882,1153054011731837073),(1883,76473302856242410617045036),(1884,1053967671761666148),(1888,9150670558377631498360),(1889,9150670558376892497964),(1890,76473450488741795987030100),(1891,129207985799341),(1892,941360630995689542),(1896,75566940483363176556175494),(1897,16711639193),(1898,140754468831419),(1899,1116981778298609784),(1900,140754468700347),(1901,2576145821316275783474654585421830),(1902,1153058410315055257),(1903,4464598510128509558820),(1904,76776124724066510945616045),(1905,15302434957),(1906,3837386673830354034724),(1908,8412706208291262996684),(1909,69827377725505),(1910,14361993223),(1911,119859586490514),(1915,2535494342074613157971242221117446),(1916,136901680701505),(1917,102262635241537),(1918,8389140512),(1919,436884902009741353),(1920,53330676391977),(1921,436896997308620822),(1923,20771682447852075387847992645631098924),(1925,1139533865254944864),(1926,8523595835),(1928,828732156934807616),(1929,47833453600787),(1930,35737148137504),(1931,4464612024227000295492),(1935,16644210808),(1936,139104731414715),(1937,1108014715043799218),(1938,4464575992130372706340),(1939,9932636218),(1940,75565907348601459247964306),(1941,4362412049),(1942,4169419070954866581545),(1943,959355791273533464),(1944,1026915278745280556),(1945,1080981019430133872),(1946,3837377677628564643910),(1947,4169419070955336572998),(1948,1026939476726423700),(1949,1134999471584190504),(1951,16711852185),(1952,1085462628153458712),(1954,76473450488741795449864232),(1955,8855504637150434468012),(1956,76472675639914607999221804),(1957,9224353924389826543762),(1958,8389140505),(1959,123157651595360),(1961,123156644962400),(1962,123157651554400),(1964,842228662165741641),(1965,172882219708898741100805812251332517822470),(1966,139650326012030),(1967,139649319379070),(1968,139654688088190),(1969,9372067521001866379348),(1970,1144031413609152570),(1971,1139548159443837101),(1972,1139539910891798701),(1973,277327888645634573858154684436),(1975,3726571101399275610120),(1976,98417834737708),(1978,116560246276245),(1979,21103461990244825732583574529325973508),(1980,116559776088108),(1981,101161244467268),(1982,50583239688230),(1984,4362444825),(1985,116558500888616),(1986,4362444817),(1987,55531042127949),(1988,9187451444438664528022),(1990,76473302901284455144849452),(1992,59380608049219),(1996,1026939476591968404),(1997,1026939476591968409),(2000,1080903497350086697),(2001,3726571101399275610137),(2005,1008923425392205920),(2006,123315045777652445849600045),(2010,77380587638373576601141332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3d68ed30049 0x86e414821b1142 0x2baa3bfccd50049 0x29d43d647878572) (w 0xae4012826913a6 0x3974012480d9052 0x1eb41458b190152 0x2034450800308a6)) (q (w 0x3bda406c8290572 0x114c58c48379376 0x2a405f88a1109b 0x1b441482b91b7e) (w 0x203610d8025101a 0xb1403282191391 0x27fc58381e30282 0x2ad43a5869f0b22))) (q (q (w 0x118405e8ed91d36 0x1eb413d80031142 0x234c32482691052 0x1dfe3bf8025101a) (w 0x1a7c76c8e631c81 0x1dfc45080d711aa 0xad43f78a07119e 0x203446986491052)) (q (w 0xf7445d486d804a 0x23544e288cf086a 0x20a443688a10b56 0x203446980250c92) (w 0x1b46368874487bb 0x20a41ee82b50fdd 0x371c75387ce87bb 0x1eb41ee8dd1119e)))) (q (q (q (w 0x22842d5800311aa 0x21b445d880d11a6 0x1a0c72c43dd9052 0x2c1c06188af0d0e) (w 0x1eb43a580e31a1a 0x9ec05480bf017a 0x16442be8b79074a 0x58c15a87ef1dc2)) (q (w 0x1924414821b04d2 0x3b641ee886d1176 0x203446980251d36 0x79c5ef8f4a8437) (w 0x11945bc82b50fde 0x9a41ee821b08ba 0x203446986491052 0x7a43a5421b804a))) (q (q (w 0x2de46df80bd1e96 0x1924134845d08ca 0xf76012880d11a6 0x58c10d82cd1051) (w 0x379416545ab9052 0x22ec3bf86ab119e 0x20a41ee8ed90b56 0x86c012880d11a6)) (q (w 0x3a1c22d8ea087bb 0x377c76c8e630cde 0x203446986490d3e 0xc1be88d5004a) (w 0x16ae41483dd1142 0x9457989af0f9d 0x20a400187ad0436 0x22ec0b183dd1142))))) (q (q (q (q (w 0x1fba10dc8290b56 0x86c46789c50656 0xdf446a85ab1176 0x19241ee88a10006) (w 0x20a4012880d11a6 0xe8c1ff83d4804b 0xdf634d812a8437 0x314a1eec4471be1)) (q (w 0x285c33284490e36 0xac22d5ccbb1abe 0x38ec3c842b18c6e 0x1a1e30c8617004a) (w 0x243a2cdd90ee1 0x73c3a9474b8016 0x2fc0b980f68eff 0x1a4030802b005a))) (q (q (w 0x1a403081728f5b 0x2a141f887748f9f 0x2a44b1844708da 0xb43df87cf01ee) (w 0x1dc441a80310056 0x1eb600580090f5a 0x1f3e065815501c5 0x15342bf84df0ef9)) (q (w 0xa042f98e9b09e6 0x19f433f878d0f0a 0x2b3456286871416 0xb9401287911e1a) (w 0x25bc6a586190c2e 0x11b4035806900c2 0x13ce018802d07e2 0x1a1e3b880030ebd)))) (q (q (q (w 0x10d4005800909e6 0x1fbe2ac85d489e7 0x128409082cd0ebd 0x2441a87751a4a) (w 0x13cc3ba8d0d0016 0x1eb431f8009106a 0x84436c44a18016 0x1f41438a7105a2)) (q (w 0x38c07384ab002a 0x33c3af816911de 0x20d43b0876b0042 0x2c3d6863f0012) (w 0x57425340158942 0xc401683f108da 0x20d43d6863f0942 0x543ba80090016))) (q (q (w 0x12860548d0c802b 0x13ce510801f09bd 0x1d7a3d6c5210bb5 0x18fc004883502d2) (w 0x2bc413d480d8016 0x8a40e787069053 0xac07480a905a2 0x1efc31f861d005e)) (q (w 0x1dfa0e7c00b0012 0x73c017802b0082 0x203416882290ece 0x2c00487bf0c7e) (w 0x18fe30b83f8839f 0x2c0048c410f7d 0x20d40e780bf1c9a 0x1dd23bfc00b0012)))))) (q (q (q (q (q (w 0xb41cb83990c7e 0x2a841fc463f8062 0x103c018802d0c2e 0x11b431f83b90152) (w 0x18743df812b12c6 0x20d422381cf002a 0x2c004877f0ee2 0x23d441b8752802b)) (q (w 0x18cc17682e70ada 0x325456d8cbd0cca 0x1e1c15c895308a6 0x1d843b5802118f2) (w 0x1efc3b380030e9e 0x3932010c00b0012 0x15d43ab878511ce 0x2a1419e80a90afa))) (q (q (w 0x19c4731843508b6 0x1d1c1d9869f0cde 0x2c00487bf002a 0x1efc6ec80210f1a) (w 0x861d8800b0012 0xfc4247874b0f21 0x1d7c001874f0806 0xb41d880210eea)) (q (w 0x2b32010c0150062 0x18c431e878d1be6 0x2644236867d058a 0x24018802d07e2) (w 0xe8c51c86170f22 0x1a401089a907f6 0x73e00a806100d6 0x33c5138c951299)))) (q (q (q (w 0x73e3af81cf0eea 0x26a40e78cd50e9d 0x18403580690042 0x103c73887fc881f) (w 0x102405f80f70296 0x26a43af81cf0e9e 0x2c01680090042 0x1ac03480610056)) (q (w 0x10f40ee4015802a 0xc40168d7a8043 0x35fa0e7c0150f12 0x543c48031005e) (w 0xecc3d1878c881f 0x290c012443d8732 0x10f4306840f04ba 0x1dd43b8803f1c42))) (q (q (w 0xcbc202840b075e 0x543c4840d106a 0xebe00580090f7e 0x102c1d78b430ef9) (w 0xebe3b380150f12 0x35d4147817301f9 0xac016874f075e 0x1d1c3c4806900c2)) (q (w 0x2400a87bf007e 0xd0c3bc40fd8016 0xb44b787751d2a 0xfc71087470062) (w 0xc4d487670082 0x2c00487bf01fa 0x1e24030806b00d2 0x3a543ba4173802a))))) (q (q (q (q (w 0x2420383fd106a 0x26a400a87890016 0x18403580690006 0x1d9c07e804102e6) (w 0x3f600580090f7e 0xc3a38d750e9d 0x1dc400a8789007e 0x1d1a0b9c00b0012)) (q (w 0x2400a803f0116 0xa440e843438016 0xd0c3a780150f12 0x3f43a981d18f7e) (w 0xf6a07ec00b0012 0x353c1a143af817e 0x10f600580090f7e 0x18fe00580090d0d))) (q (q (w 0x9230dc4f10c35 0x13c4186468792ea 0x172627885c8861b 0x23a22ddc5bb0049) (w 0x1404012474b89e2 0x141e28380248a03 0x92282c5050049 0x13c42e2450b8a16)) (q (w 0x6ce27881b28b8b 0x923a7c4f10ec5 0x186401246118c22 0x185630a80248c33) (w 0x922dac5b50049 0x16f401245c18b82 0x6be0d780248b7b 0x923a9c9830049)))) (q (q (q (w 0x2afc01247579492 0x1d8655e80248ebf 0x9234bc4f10d2d 0x332401247639672) (w 0x1dae55b80248ecf 0x923bacd9b0049 0x367c01247138e26 0x1df65de80248ef3)) (q (w 0x923bfcdcb0049 0x2b2401247859b2a 0xdc61b880248f1b 0x923c8ceb10049) (w 0x13c44fb47a39c6e 0x20de2788e84901b 0x92373c6e70049 0x354c01245038a06))) (q (q (w 0x221e514802490db 0x92450cb830049 0x240c01248af9c0e 0x23162788bca9177) (w 0x92467cad30049 0x13c410748d195fe 0x234e6638024841f 0x88246accb10049)) (q (w 0x103c012422189e2 0x103e00a8788804b 0x387c314828f0f39 0x103c3518e21004a) (w 0xfc3a381cf0f02 0x2c00480150f7e 0x2c004873b0e6a 0x38843518a8e804b))))))) (q (q (q (q (q (q (w 0xfc0b9879d0e8e 0x940db87bf0686 0x103c00a800b0012 0x103431f879c804b) (w 0x2c0048025080e 0xfc5924025881e 0x5400580090f7e 0x1e74207828f081e)) (q (w 0x5ce004800b0c7e 0x1e8c53f841b1021 0x16041fa833d072e 0xc4017802d080a) (w 0xfc710874701fa 0xc3ce840f002a 0x1efc01288351032 0x3ea017c00b0012))) (q (q (w 0x103c015802d051e 0x111405483b881f7 0x2440c8025106a 0x52c35f40fd8016) (w 0x3f407d862301ea 0x111401787810732 0x1a6c35088190026 0xfc00187470f3a)) (q (w 0x26a40b987350f7e 0x1a4030802b005a 0x20d4207801500d6 0x2c004873b004a) (w 0x940b188348057 0xb4c017c00b0012 0x2439d82450572 0xff47c440618016)))) (q (q (q (w 0xb62078031005a 0x24030c0610f7d 0xfc3a340698016 0x2400987bf0d42) (w 0x1ae20780150016 0x20641be843d0f39 0x20d4207806b00d2 0xac0168781004a)) (q (w 0x34e2034c00b0012 0x38844848d3b0b36 0x5401f802f0e8e 0xdfc034873b081e) (w 0x2c0048025106a 0x9600580090f7e 0x2401280611031 0x24d43ce40258016))) (q (q (w 0x1d1c710875f1c3e 0x1e0439d840f0062 0x4c034802b005a 0x96004800b004a) (w 0x54012803f0f7d 0x2439a80090016 0x240e840158016 0x2600a81b70016)) (q (w 0xfd2005ca990cc5 0x8ec2eb40159122 0x1ff453c87be804b 0x10245c98a108057) (w 0x56c58b402d893a 0x128c3c0802f8152 0x18143ce80030ee2 0xc63a387bf05c2))))) (q (q (q (q (w 0x3b4430b8b170f01 0x1d1c1968e0f02b6 0xc3b880310152 0x2062018c0090f3a) (w 0xf3435b40619e9a 0x1e0464a827b0152 0x129c4ae8a7908da 0xce41708b9302d2)) (q (w 0x1a600480030ee2 0x329c5f480cf0f01 0xad40718b630e6e 0x210c054815b14f2) (w 0xcb416f83370672 0x2400187710cee 0x1ac21a806880d7 0x18630e806114ea))) (q (q (w 0x185c13d84a10f01 0xaac5b18c951e42 0xcb419b83391726 0x24001877105c6) (w 0x20d4686878080d3 0x3c8405480310c2e 0xb8c0158843052a 0xc3b8874701be)) (q (w 0x1a416640318012 0xc45c981690e8e 0xce4001877100c2 0x3c8401540318012) (w 0xb8c7a688191c42 0xae004861d007e 0x2064015803116a5 0xcb419b83391e9a)))) (q (q (q (w 0xb43a2402b8012 0x4ac19683370672 0x24015879d0cee 0xb4737883480c3) (w 0xcb419c802b0f3a 0x3b92016c009066e 0x6bc28240698a3a 0x3d60c98ede80d7)) (q (w 0x93a039c00900e5 0x243e240fb8012 0x246004809081fb 0xcb205dc0090175) (w 0x2442d41738012 0x74600482e2839f 0xcda127c0090671 0x2416f42e38012))) (q (q (w 0xcb6004884685bf 0x33fa19bc00910ad 0x2412843398012 0xcf60048ddc84a3) (w 0x3e21a1c0091da1 0x2442140f98012 0xfd600488ba86fb 0x2c22207c00911a1)) (q (w 0x2446a441b8012 0x128600489a6887b 0x1832004c0091b45 0x3ca2251c3a30c32) (w 0x2fc10d400d801a 0xfc04588da8437 0x1874148882b0f5e 0x67428544f1836e)))))) (q (q (q (q (q (w 0x3f410c82c28b03 0x1a3c2f48eb50292 0x15c210cc5bb0d22 0x3a3458f81ad018e) (w 0x3940ac8a8c8587 0x16d42a5457181d2 0x29e4412463f8c8a 0x8a42c389e28d6f)) (q (w 0x20247c082d10fd6 0x20943d4815b0d6e 0x39ea35bc8c1117a 0x37443378e6308ba) (w 0x202239ac8c3176a 0x2094134874594f2 0x22f439a88c08f13 0x1adc7d5827a8e6b))) (q (q (w 0x1e244128003113a 0x13dc28246b78f52 0x1e8e33988c08f13 0x1ad22ecc5d91181) (w 0x163433a8c110c86 0x1f1468887ea8f8b 0x187446085d91726 0x20943d48003113a)) (q (w 0x1ea22ecc6b70b96 0x1f1635b88251a22 0x1e8c4df854d06dd 0x291c0ba878d1726) (w 0x21fc3248aaf1f56 0x22740db8777108a 0x1f143f587a90006 0x1adc2ec88b91182)))) (q (q (q (w 0x20943d48745104a 0x3e8c43445d99ea6 0x176438c87ca8d6f 0x15745ae866e8e8b) (w 0x646b047a38a9a 0x1f418b82170b66 0x71c0e08c9f09ca 0x8dc5da85dd1a6e)) (q (w 0x1a3a03ec1930a52 0x165421187c58b76 0x1ff630a8df708ce 0x1cd422e85cb1d3d) (w 0x3b643378e630ffa 0x1ff633b88c10c92 0x1ff45da8a5700f9 0x7bc33b87a3147a))) (q (q (w 0x1f2c0c984d7046e 0x1d1440486490bb2 0x1ea203ec2b51182 0xad403e812b14ea) (w 0x1d160ad8f1480fb 0x1f6460807d1e15 0x17643e58b710e69 0x1f446086430cee)) (q (w 0x1cd23d1c8090552 0x19dc46086431a22 0x257c3d447fd80fa 0x1f43d182690ffa) (w 0x1ea43a287ca80fb 0x1f446185d90002 0x3cac0a783bc8003 0x78c00681cf05a2))))) (q (q (q (q (w 0x20d41358c3d1012 0x22f43e580a90172 0xecc46189c51ce6 0x1ea42ec88c1071e) (w 0x43f5889d0006 0xb4404082ca80fb 0x27147398c3c8103 0x43f5812b0c86)) (q (w 0x2aba000c5d91182 0x3354000880900fa 0x30a2000c0011012 0x316a03ec0010bb2) (w 0x1ea4020807d0152 0x17643e588690002 0xa3c7a74001904a 0x117444e80030f52))) (q (q (w 0x27f4732866f1d6e 0x230448488c303de 0x22fc412803f1336 0x3cb43f5407d8002) (w 0x4ae43488bd00fa 0x4ac3e5880d0f09 0xfc4cd889d10d2 0x157400088bf104a)) (q (w 0x22e445e807d0fd6 0xe3e0db808a8257 0x1f43f586b71171 0x1ea4461838f0f96) (w 0x266c710812b126a 0x445f8825007e 0xc39a889c8257 0x2304484812b0b96)))) (q (q (q (w 0x22fc412803f1336 0x319c3d4412b8002 0xfc46088c30256 0x4ae00088bf104a) (w 0xa3c4618b7b1885 0x209401f88c10256 0x256a1dec001117e 0x1fac15a838f1ce6)) (q (w 0x230c095849500fa 0xef43d48003113a 0x401f88bf1336 0x2e5a000c8251182) (w 0x2cd203ecadf11a6 0xa343b5412b8082 0x1766691876a877b 0x1ade30a85bb0d21))) (q (q (w 0x432b89f91049 0x20943f582370596 0x17fa3a2c7cb0e6b 0xa2c7aa45ff84be) (w 0x297c43447458e8a 0x2fc44e84530152 0x22e23b5c0010e8a 0x1d163a2876b14fa)) (q (w 0xe1a3b5c59b0a15 0x1e8e1a082f719a6 0x2e15d84530015 0x432b873502c9) (w 0x1cd63a287a9104a 0x230c4e88e111171 0x1fac00082b70e6a 0x3d340004735904a)))))))) (q (q (q (q (q (q (q (w 0x1d1449887a88e8b 0x20240008c79113a 0x1fae3a287a90516 0x1fac3a289af0f51) (w 0x9340394745904a 0x3c1c330424d84a6 0xbb41738665197a 0x21fc422886915b6)) (q (w 0x172c000873503de 0x94e44e800108a6 0x412982b91049 0x29640568d0684a7) (w 0x1ddc3c3473596ca 0x2094000887f108a 0x3ce2000c253117a 0x2964434425387fe))) (q (q (w 0x2fc3d4882502b6 0x2a400087450f96 0x275470d4001990a 0x33dc232845d0796) (w 0x12aa3a2ce21166e 0x18923bbc3770892 0x379c45147a998ba 0xd9c1b584f88f97)) (q (w 0x1ff600188768fd7 0xf94404c5f90fd5 0xd942888f34901b 0xfc40e482586ce) (w 0x1a8c421c897106b 0x111463b4845911e 0x31c2422c8450002 0x1ff43d048478a5a)))) (q (q (q (w 0x4400787028ffb 0x216e6ec887690af 0x18bc3218679112d 0x1eb233cc36906d6) (w 0x1a8c00047ad848a 0x1aa635480008d47 0x2203c4070001 0x1a7c00044018802)) (q (w 0x1aae35580008d3f 0x2206c40d0001 0x1024000446188c2 0x1ab635680008813) (w 0x225cc4b90001 0x12b400044b5896a 0x1a963528000895b 0x2231c4630001))) (q (q (w 0xe34000445f88be 0x12c62588000871b 0x2247c48f0001 0x1244000448b8916) (w 0x12be25780008923 0x21c8c3910001 0x12cc00044b7896e 0x12f625e80008967)) (q (w 0x2201c4030001 0x12ec00043fb87f6 0x116622c80008977 0x222dc45b0001) (w 0x5b400044898912 0x5be0b7800082db 0x2264c4c90001 0x130c00044bf897e))))) (q (q (q (q (w 0x131626280008987 0x2260c4c10001 0x127424b4001898e 0xe4e24e8392892f) (w 0x1042263c49d0d69 0x12742094411893a 0x119e24e84668827 0x1052234c49d08d1)) (q (w 0x12743584415893a 0x127624e86b28d63 0x325a24ac6a70929 0x14642c746b3856e) (w 0x125624a87448b1f 0x592273c32f09cd 0x18f410a4165836e 0x1ad615c8c72842b))) (q (q (w 0x31da0f9c2ad03e5 0x11843384745886a 0x21fe247868e90d3 0x1f8a448c45b10ad) (w 0x20d23f1c23f13c2 0x13a4445854d108e 0x16c59e8861122e 0x16402e83210646)) (q (w 0x2e541a1489d864a 0x2eb443b86190746 0xd9418c83e505da 0x16c02c836906ce) (w 0xc94191832100ba 0x227443088350a4e 0x30142fa863d1002 0x1c4400489d84f6)))) (q (q (q (w 0x227245cc36b04d2 0x222a33cc8b90cf2 0x211c445489d8aea 0x22ee2a68c4f1173) (w 0xd9c1b285271e69 0x190c45d866e917b 0x22f459e8679112e 0xc8c02d886110ee)) (q (w 0xc9402c805d0642 0x1f8c2968aaa9177 0x22ec34e881d1116 0x16443b88bd167a) (w 0xc8c190805d00b6 0x19e444b8861064a 0x15343a286728fc7 0x1a7434f888b108e))) (q (q (w 0x19e444b864310c2 0x215c2ba88b88e8b 0x19bc338854d08ba 0x21843f187451cc6) (w 0x1d1633c88970c86 0x1e8442b8b5b1139 0xd9c79f846108ba 0x190c45787908fc7)) (q (w 0xd9479b48478c2a 0x310c59e489d86ce 0x21dc423888b113a 0x1e1433787c30fc6) (w 0x16473289fd0d36 0xc8c190805d00b6 0x225c3218861064a 0xc3d046798cf2)))))) (q (q (q (q (q (w 0x1d1444747e3903a 0x202414f46798cf2 0x21ec3a2c51b06d2 0x2032423c6791013) (w 0x2182406c36906ce 0x10343164847908e 0x220c2888860913b 0x200431e8c04915f)) (q (w 0xa346ed89ad112e 0x223c33c85190f86 0x35e44474801908e 0x22bc400888b108e) (w 0x132c3f548018cf2 0x21ec400880c8fd7 0x58c13348018cf2 0x23143374267903a))) (q (q (w 0x123c349868f044e 0x225c32186170d3e 0x99c40085cb132e 0x118c44848478cf2) (w 0xfec3fe489184ce 0x207413388010806 0x2cf442d8cf68ffb 0x16c02c8877104a)) (q (w 0xc94191832100ba 0x305c4308679103a 0x16613388471116 0xe8c1ea80bf02e1) (w 0xc341f8813b00b2 0x19e426184bf0126 0x211c60b87fd1002 0xd9418c405984ce)))) (q (q (q (w 0xb94430851b06ce 0x20043fe86791a96 0x164247889710b6 0x166133881d1002) (w 0x16e30b848f1941 0x1184448885b112e 0x211c4458c1700b2 0x16640e82671002)) (q (w 0x223c01f86a91c61 0x99c40e87fd00b2 0x130c04984be80b3 0x215c13588d280bb) (w 0x2f422f84590e06 0x1fba049c3d707a6 0x164449836b06ca 0x1f0c3c2888e84cf))) (q (q (w 0xc8643085310a5a 0x223c3e184071331 0xc8619085150a32 0x222c19082671105) (w 0x24e172809284cf 0xdac1b2890f0ba9 0x222c13383218642 0x1d7c31d889684cf)) (q (w 0xc2c191c74500b2 0xfec447887b10c2 0x225a192c267080e 0x18ec18c83970126) (w 0xda41b3836507ca 0x117c25f409380b2 0x143c3f54679871a 0x223c41a8e308e8b))))) (q (q (q (q (w 0x2fc09c81708fd7 0x130c1ea805d0866 0x1ff632683a508b2 0x328430a86171011) (w 0x265c44b87fd10ae 0x99c19287eb0cf2 0x146c27f426790c2 0x12c381819d035e)) (q (w 0xd9c19c80bf017a 0x2e5c576404b86d6 0x18ec44b848b13e6 0x99c145881d0f42) (w 0x6be71281b700b2 0xfec1f6832310f5 0xc8c0d7804a8647 0x20343af404b84ce))) (q (q (w 0x225c247887b0616 0x12c3e18533132e 0x101c3f5404b84ce 0x218402581af911e) (w 0xd945f783188097 0x222a191c36b06ce 0x24a025c04b0642 0x12c44188610e8a)) (q (w 0x33c1f5409390f6 0x21ec04984090f42 0x225a049c36906ce 0x99c049848f132e) (w 0x24c29388608127 0x12e0d7804b1106 0x24e44786a31085 0x14b419187ef1105)))) (q (q (q (w 0x24c1b5836510c2 0x1a9444580591126 0x12e0258997112e 0x129203ec3a300f9) (w 0x12c1b48365089a 0x1f8a025c0591126 0x24e0258877051e 0xdac3138e0b1c41)) (q (w 0x24c02c889306d2 0x16442288928127 0x24c30e804b10ee 0x24e0258b4280b3) (w 0x223c02588bd10ed 0x2184049888300b2 0x169411785da8097 0x2c53d83be80b3))) (q (q (w 0xc3ed409388a6 0x10c430641af8f2a 0xe64040422f885e 0x17ec13f83e68103) (w 0x17ec13f84fc84cf 0x3c00880608643 0xb7c27643239662 0x191c322800f0022)) (q (w 0x8ec5d0432594a6 0xd9e1c684c886cb 0x2c7c5e181a1143d 0x12c4a743699d1a) (w 0xfb60258a8c86d7 0x66a217c04b09a5 0x12c5bb419b8096 0x134e02586c48863))))))) (q (q (q (q (q (q (w 0x2d3a2d2c04b14ed 0x12c36b463b8096 0x17e025805e8d8b 0x1b2236bc04b0db1) (w 0x12c38e46c98096 0x1c0e025871a8db3 0x1aea361c04b0d85 0x12c19446bb8096)) (q (w 0x1c6e0258bf68653 0x26322b6c04b0ad9 0x12c63f471d8096 0x1e8602589208e8b) (w 0x30023e1c04b1a91 0x12c6ae47e38096 0x92602582488fd7 0x351a3f7c04b1939))) (q (q (w 0x12c77b47fd8096 0x20260258a829003 0xe2406c04b1209 0x12c1a340398096) (w 0x71602581c4868f 0x23ea26cc04b09b1 0x12c431481d8096 0x20d60258912904b)) (q (w 0x1bd2421c04b1f59 0x12c35a46f58096 0x3ae02580ea8d6b 0x2f320f9c04b03e5) (w 0x12c64848458096 0x215e0258bec908f 0xdba42dc04b16a1 0x12c2d5436f8096)))) (q (q (q (w 0x1e1e02587868b57 0x15c2430c04b19bd 0x12c39a45718096 0x1cd62cd85008097) (w 0x11dc431c91f09a5 0xfa41f580370742 0x21de181837f1ab2 0x3b7243dc4071c61)) (q (w 0x1afc4324883881a 0x7942be82089117 0x224605f8994911f 0x1692023cae7008d) (w 0x225e17b88938e12 0xa4c3dd861d007d 0x1f1630a87c4915f 0x22e671089731685))) (q (q (w 0x238445dc5670cc9 0x22f635686a7088e 0x157468c840d0bb1 0x3d8c15a88bd11b6) (w 0x103431545d99c42 0x21d42ec88cc917b 0x33f422d45d99172 0x19bc73185751c36)) (q (w 0xc60983b30ce2 0x304c40f48b991b6 0x3894636481f91b6 0x132460c459117f) (w 0x1aac62748c388b6 0x36142e748d1864a 0x234641e88d1114e 0x234e22d84630645))))) (q (q (q (q (w 0x1f9c2c38ed51455 0x1aac43280411ede 0x235641088d1113e 0x229c473c2b90b9d) (w 0x7c4410883d11aa 0x234408d48d59042 0x234641088d501be 0x15b246ac52d10c9)) (q (w 0xc2a29bc34b0a6e 0x261c34c48e98802 0x17ba47dc24d0582 0x1244346890384a2) (w 0x185c2478692920b 0x24464858804921f 0x2c74166807f03e5 0x16242bb804c83e7))) (q (q (w 0x244e31b86628b13 0xe442f649218566 0x24d61c880009263 0x1342dc85750bd1) (w 0x16e61c6839100e6 0x19c473185751185 0x230e4518a090cde 0x64249fc5851d89)) (q (w 0x3ed4453494f864a 0x26ca4adc8a70ce2 0x2744c8496f9212 0x1624498409d955e) (w 0x1e1c4518ae91cee 0x16263b7883d0572 0x19bc731857d0099 0x149c4324931914e)))) (q (q (q (w 0x9a404e82a292eb 0x24c2346c68d0c9e 0x2d62498c8a70c92 0x25de45389310846) (w 0x20822f6c0fb0bd9 0x2b124c1c97715d2 0x261e454897708da 0x1a344bb85891041)) (q (w 0x260c2458dc901fa 0x27604e89870c9e 0x1dbc41e87871041 0x116c0b1888a8b13) (w 0x229c4988671086a 0x228c410864f0b12 0x1a364e288a68b13 0xe445218e290989))) (q (q (w 0xae477e814b02c6 0x28dc3a782a692ef 0x124262827d0396 0x58c3d283910516) (w 0xb34134814b02b6 0x208415c89770f8e 0x1f1416080fd01f6 0x193c2c4868d013a)) (q (w 0x2abc01787a48093 0x1bfc660402f976e 0x226c410802f0f8e 0x1a4c34a86170b36) (w 0x193c2c487c50092 0x116c338402f813a 0xb4411a8c1e8093 0x116c05481630f9e)))))) (q (q (q (q (q (w 0x105c55787a5086a 0x229c4988bb70ce2 0x20f474c8dfd0f8e 0xbc45486010ede) (w 0x2edc53a87a48397 0x3bc07984c28b13 0x2b4421a85890526 0x2abc13a82b915d2)) (q (w 0x229c30e809d04d2 0xfc0e588a30dde 0x1dc2077c02f1152 0x181c1d483ab001a) (w 0xc84061830107f2 0xa945218d8b1136 0xfc3e3884f04d2 0x3cc15c858881e7))) (q (q (w 0xbc45480ef013a 0x27437788a6813b 0x191c2128670813b 0x37f413488a71262) (w 0x22a4077809d1146 0x20f4473409d805e 0x3ce4ba889e81df 0x27401780ef1151)) (q (w 0xb4411a8f5a813b 0x10d422d88a302c6 0x191c33886ef082e 0x20f404e88a71262) (w 0x208401788a90ede 0x2764838820805f 0x3be197833b0b25 0x28ca0e5c02f1221)))) (q (q (q (w 0x72c41043ab8c6e 0x201462088208397 0x19c422d8425805e 0x16442be804d0c8e) (w 0x118a0e5c1cb114e 0x1914323804d084a 0x72c212c66f0cea 0x229c31b809c8397)) (q (w 0x27601788050396 0x20820e5c36109dd 0xbe0178805022a 0x10921b0c30b0a01) (w 0xbc453809d0a9a 0x27614a8ce6805f 0x1ec00c83170f45 0x8ec0e384e50bba))) (q (q (w 0xc5e290855d0326 0x41608281071069 0x1bcc20e872f0905 0x97c31e817d0532) (w 0xbdc36f87e2883b 0xdec1c280190be6 0x71c49284e506fe 0x157418b81a30bba)) (q (w 0x109611d81930a42 0x16cc17b870b0e85 0x13941bf837b0032 0x175c0e38ca9193e) (w 0x14842ae83170bba 0x109466c823b0326 0x1f92212c76f038f 0xbc3f388210f96))))) (q (q (q (q (w 0x164e5db87a48b13 0xa7a346cd6b10c9 0x1b7e265885b19ba 0x1e9444f8fa310c9) (w 0x1f9c4548d770f8e 0x1624410803f005e 0xa3c6b9470b8c3a 0xfc454870b0e5f)) (q (w 0x1c2e2c4861d1042 0x138a3a7c0d107d1 0x164a3f2c19705e2 0x227c0da87c7137a) (w 0x239e15d89d0909f 0x195c6f781651151 0x2fd446949078fce 0x19244848645100a))) (q (q (w 0x108c6a280e69223 0x230c49f841502d2 0x24c63d285cb0cde 0x3e0c034c19300d1) (w 0x1c2c452802f0fce 0x36442554975913e 0x230c33781690a9a 0x256c48884351262)) (q (w 0x25d43d28907114e 0xbc3f380690f8e 0x143c26585890b96 0xc3438588a5113e) (w 0x2194410884f1136 0x234448488c2909f 0x1f9c11b82b517ce 0x213c2c485cb005e)))) (q (q (q (w 0x24fa468c821114e 0x37443e2866f0846 0x5843f349078c86 0x24464108169005e) (w 0x122c48282510b71 0x190c38987c50eea 0x1914469895a8b73 0x24442dc88a91186)) (q (w 0x16242e588d10f8e 0x1dfa2dcc8a7109e 0x241c2c4471394d6 0x20823bfc8a7109e) (w 0x16e43bf88a90236 0xadc4e8889e8b73 0x1da615b87688eff 0xafc128892f00e5))) (q (q (w 0x18dc35b8775100a 0x1f1c145865f0c5e 0x22a415b85670ed2 0xbc3f385890efe) (w 0x1c2c45288210b72 0x1e92128c84f113e 0x195c4108251133e 0x2d0c017c02f0b72)) (q (w 0x162624587c484a3 0x18322dcc917114d 0x235445146b7864a 0x1da617e8e6a8e17) (w 0x19b2427c51b1a79 0xa2c4db48c388c2 0x15646a8852291a3 0x24162048d0491ab))))))))) (q (q (q (q (q (q (q (q (w 0xed4483c18f1069 0xefc1cd839d016e 0x114436c4911876e 0x2bc1db86c7087e) (w 0x328c2fc84cf0036 0xbb426f8e5509ca 0x155448344518a4e 0x173452a46c78ad2)) (q (w 0xc6409a82171426 0x1bf427c8d23141e 0x132c1768d3f15ae 0x15646d845cd8606) (w 0xc41849078a42 0x24c67af87b5125f 0x347c4218bb31565 0x1e3c364885d1b26))) (q (q (w 0xb4c60c89bb047a 0x3d7c3da82b502b6 0x25d653c87b492b7 0x20c44d688151ebe) (w 0x11740f48c2292ef 0x194470d41e998d2 0x1fdc22f8459001a 0x7a4470895b15d2)) (q (w 0x2f40158975102a 0x1ed449888a904e6 0x25d440a41e99ebe 0x20c47af81e9155e) (w 0x3d34418465192ee 0x23844adcf5f0f6a 0x19444ba88151db2 0x20c2328cf5f1062)))) (q (q (q (w 0x7a455749759882 0x7a641889771d36 0x1fdc0fb8a21081d 0xb440f4854d0b0e) (w 0x5a426383a3059a 0x1ed44bb828d11be 0x24c445488311ebe 0x25d440a89f10ca2)) (q (w 0xdca0f4c8e1119a 0x19a421e8d4b0996 0x11845da83fb0a42 0x237c32888cd03d2) (w 0x22a44708977051a 0x22143fb41e99262 0x11845da8c1102b6 0x131a1b9c3250f6a))) (q (q (w 0x7a41b98669922e 0x24c445488310ca2 0x23844bb828d1ebe 0x205406789fa83d3) (w 0x1ed40f488b7144e 0x1ed4418815b1ebe 0x2320f4c95b1ebe 0x9b400a4373817a)) (q (w 0xf4461740158c16 0x16343398c691d8e 0xa3c45e4651864a 0x1ed2442c1631c42) (w 0x19c2442c88502b6 0x22f64848e2318d2 0xbcc41a493181c2 0x19742f984df159e))))) (q (q (q (q (w 0x60a4adcd09189a 0x247c3f7818d04c2 0xbd46788ace8307 0x68414042f5816e) (w 0x20d40c1818112eb 0x34244ad85650b4a 0x39c0a687a08303 0x6842b8863b0156)) (q (w 0x7fe23081fe8307 0x1ed24adc26d1889 0x317a4bbcf3f16c2 0x18744bb89839ec2) (w 0x25de35388db01c2 0x266c4bb81e90fad 0xc043c4497791c2 0xa041f28789833a))) (q (q (w 0x19fc50585f50b36 0x19ca1f2c47513da 0x26dc3a444758afe 0x263672387be930f) (w 0x1e624c8c0bf0f31 0x1fe44d689979342 0x26464c8827a9333 0x136c2748529104d)) (q (w 0xb8a4cdc52f0a52 0x2bf4417499f80d6 0x8143c48286934f 0x23123c4c0cf1b0e) (w 0x374c33648c5844e 0x118c22d8bd28cdb 0x3f4113813c9353 0x46a4e4c68f0d26)))) (q (q (q (w 0xc1d883b3064a 0x27561d381d093a3 0x277e0b7816d00e5 0xd261a483450631) (w 0x18b24f6c3910991 0xa62316c40d0d46 0x2e124f8c5fb0be6 0x159438e49f38e06)) (q (w 0x122c22d84c493ef 0x27ee34f867093f3 0x10ca21ec3fb0879 0x28fc3fb413f827e) (w 0x1fda503c6a113ff 0x27fa509c03f071e 0x27fa50fc7f31bb6 0x153433249ff8d46))) (q (q (w 0x1f9c65a87e09453 0x281e50387f29457 0x28de3f98a3f1bd1 0x1fcc51f8e2112e5) (w 0x28fc7184a398f2a 0x289622e8a24947b 0x117432383a50dd9 0x28f651e87f28ddb)) (q (w 0x11145a18f31076d 0x28e43f387e90732 0x28f420287f5081a 0x28aa202c7f30f2a) (w 0x287c2024a2b9472 0x10163ca87f3051e 0x28dc5038a2b0fe1 0x28e45a14a1f880a)))))) (q (q (q (q (q (w 0x10144ff8a1f0fda 0x1a8c71844058fe6 0x1f9c3fb840713ff 0x1fcc3ed81af007e) (w 0x189250fc40501be 0x101c5a14a2b880e 0x3e3251cce1f0ea6 0x2cfc5f34a3d8af2)) (q (w 0x2e1c2ba8c4b1d3e 0x19bc22e8a3d1712 0x1fdc50f89fd1cca 0x284c3db89090fe6) (w 0x101406f81af0fce 0x195c51b87db007e 0x1ea63d4875e946f 0x28dc3fa855915a9))) (q (q (w 0x1edc2988245143e 0x3a8a51fc4051426 0xfdc2a6864b0c9a 0x1fb4298824515aa) (w 0x1f9c3db87e1147e 0xc50987f71c42 0x287c20287f3007e 0x184c41c43f78fb6)) (q (w 0x387c3d445318fe6 0xfc3fb8e210fc2 0x1fcc1fb87f10fb6 0x1f9c20285310fd2) (w 0x1edc50987da87ef 0x1cda1fbc40507ee 0x6bc1fb453184d6 0x1fd21fbc40501be)))) (q (q (q (w 0x281c3f88a37107e 0xfdc3ed8a130f6e 0x1a9448743f7880a 0x1fce0ad8034880b) (w 0x230a41cc6ab10d1 0x84c165490f970e 0x284e1fd8d4a940f 0x355c26f83110ba9)) (q (w 0x16c2188c4cb0b46 0xc0c1a44a07940e 0xd861fd83608693 0x19c250fc533186d) (w 0x4543ed4a37864a 0x29262878b1a947f 0x2a62529c9530fb5 0x1f6232cca530cb2))) (q (q (w 0x395c7bc4a53935e 0x1f8432c83b107ee 0xe745f286f48cb3 0x18d42d24a578bf2) (w 0x9ac7b84a6b8c66 0x1964054827b14ef 0x1fa44de87948cb3 0x2f3a53dc3fb0812)) (q (w 0x29f605f83e50812 0xfdc1458cfb0f6d 0x1fdc3af827d1507 0xc2c3f480bf14fa) (w 0x27b40394a7d8436 0x1dd44678ceb13be 0x180c4e987b7036a 0x1a9459683d50c16))))) (q (q (q (q (w 0x2fc10d87e90812 0x159400b86de8eeb 0x137c18d8a0f1e2e 0x25a41ec82e509c6) (w 0x2a0c0d581a909f2 0x1e4426586fd0606 0x1fa43ee87550eea 0x1fb429387f50436)) (q (w 0x1b7e05f83f714fa 0xf943bac40910f9 0x1fa405f86df0fee 0x1bb448746df8436) (w 0x172c20486ab165a 0xf946e887f68f23 0x86c3f484d70f22 0x1fda3c8c0bf0dbe))) (q (q (w 0x253c2e186ab07ca 0x170c3c887ec8b87 0x170e10d87e90dbe 0x181c3228f4707a5) (w 0x160236fc8690cea 0x137c5c488f70a86 0xb941ac86030a9a 0xf6c6a083d50ce6)) (q (w 0x102428680bf165a 0x86c18587e907ca 0xfdc2e187f10a5a 0x328c26585b28f23) (w 0x14f459048cf89be 0x10c1cb8d590b66 0xb9417883d919ae 0x1b3c3a180bf119e)))) (q (q (q (w 0x8d426986d700be 0x287456a85d51896 0x15341bf87db11de 0x1d5433886730d3e) (w 0x86c3f480df0fba 0xfdc2e187f10a5a 0x1e463c887f70c86 0x1cd62a687350ba9)) (q (w 0x23be20480bf1a81 0xc6418186150e69 0x23bc1f2837f0fee 0xb9417d8f490ce6) (w 0x14b410d830b0fd2 0xc941fb85c30fe2 0x13ba39ac7910fda 0x1cd405f8a2f147a))) (q (q (w 0x1faa39ac7910fda 0x10241f48ac701a2 0xb9417883db10b6 0xc0c29181a9191e) (w 0x3c0a3c8c4cb0dfa 0x10c36586c501a6 0x84c18e807b037e 0x129203dc37f0baa)) (q (w 0x47e1bf8a87023e 0x337436b863313b1 0x91c3ed447788ee 0x1f743aa83df08ee) (w 0x1d54270807b023e 0xdfc2ea8ad50426 0xbc42ac83f70a5a 0xca43a1407b85d2))))))) (q (q (q (q (q (q (w 0x1ec26685b3023f 0x16ac65d83e505d2 0x17543ee8ad50426 0x15641fb852d06fe) (w 0x328c224811e80f7 0x156429688d5119e 0x32ec2ea821300f6 0x1f741f2837f15aa)) (q (w 0x2fc3c8855901be 0x1fc429687350fea 0xfdc10d87e90b86 0x2fc3f687750eaa) (w 0x47e05f887c80f7 0x1f621efc0bf1ca1 0x1854455832d147e 0xb941e083190606))) (q (q (w 0xf941bf87f707be 0x2fc03d811f0812 0x1fc429687350fea 0xfdc10d87e90b86) (w 0x1f4052853080f7 0x185c2198e7f061a 0x1ec30e84130926 0x1f632683a507ee)) (q (w 0x22aa196c26b1155 0x10cc1968737014a 0x29632683a50916 0x1f40528a7b0c29) (w 0xdc431407d9386 0xfa40728a0f0742 0x259c0d481ab025e 0x146c3f480cf0606)))) (q (q (q (w 0x1f743aa86150c2e 0x27c29840a587ee 0x1f405480a50c1a 0xb9403d87950c9a) (w 0xc34450407d874a 0x30c23687e907f2 0x97c58f8f0d1292 0x27e03d87950c62)) (q (w 0x27c3ec8d4d0c19 0xe9403e87f714ee 0x27c35b87f4813f 0x1fc204fc3a514ee) (w 0x1fa430c808508ea 0x180412f863d1292 0x2ea052c07b0f2a 0x122441d812f8146))) (q (q (w 0xe9430d8a0107f6 0xc2c4cf806c865b 0x153450a832d0c32 0x11d4339821f0fe2) (w 0xfdc30e80a50fb2 0x181403e87f700f6 0x2732052c09f0c02 0x28c593421f8b96)) (q (w 0xe941fd84890176 0xf0651f87f4865b 0x13a42a6844d15f9 0x186c1e087d9065a) (w 0x1ec3fb87f50c3a 0xc2c43643c187ee 0x2941e086190fd2 0x2e5c03e87f7013e))))) (q (q (q (q (w 0x183203ec07b0f2a 0x1f4276409f84de 0x1e5453c87da80fb 0x31c1b140a580f6) (w 0x132c59180e309e6 0x103c0ae8a5d02ea 0x1d5405480bd0e6e 0x19cc2a685270fba)) (q (w 0xfdc03d87950c92 0xd645c443c18746 0x9ec1e0832d1426 0x1f43f686490ce6) (w 0x2943ec826900f6 0x120410b8eda865b 0x23b4102828708f6 0x1fc42ca89bf067e))) (q (q (w 0x1d541f286ab0fb6 0x8163ca80cf0fba 0x5a41ac89a307b5 0x1a7c3ed85950826) (w 0x33c10287f71ba2 0x19cc30e832d0fd2 0x1f43ec8b450c92 0x2941fb807b0f2a)) (q (w 0xdc01e83ec840b 0xa140588182865b 0x60e072825f1666 0x2402142c1551859) (w 0xc24130891f0fd6 0x16b43878e970502 0x11c433d85a5042e 0xc2629383e5174a)))) (q (q (q (w 0x19946d98d1f13ed 0x2943f043c1995a 0xa5459f82ca814b 0x81610287e087b7) (w 0x1f9a1efc64313f5 0xf7c3fb80d7014a 0x11de001811a881f 0x1aac4a780a50fce)) (q (w 0xf7c3fb840f0fe2 0xa5c0bb8b8e814b 0x17d41ce80b7076a 0xa041db83bf0422) (w 0x1d543f68f310a4e 0xfdc3f0825f0fba 0xa5459f85350ed2 0x118c2308b890fce))) (q (q (w 0xf6c052843508b6 0x84619882fe814b 0x2f5c1edc07d0fc1 0x29662080a487bf) (w 0x1fd2207c6590fcd 0x2052c0a5022a 0x3b543ec447b8122 0x34c45c344a5814a)) (q (w 0x2943ec8649094a 0x21a421a8d16894b 0x2943ec86491db2 0x1f82252c7e1094a) (w 0x10d423081630d7e 0x2943ec8e9b0a63 0x16b61d381128b57 0x5042d683730225)))))) (q (q (q (q (q (w 0x19ac1348b0500de 0x2943ec833b0662 0x3a2037c5ab094a 0x44e17b801d0032) (w 0x8120a0c17507d9 0x12942d5866b00de 0x14c41ef406f8fce 0x3dda037c7e700de)) (q (w 0x11e409b42058fe6 0x3a2065c0cb021a 0xb3403c80831b4e 0x203203cc16305a2) (w 0x13540658079040a 0x1f743aa879505a2 0x1aac34e87f702c6 0x1f9c252806f0fe2))) (q (q (w 0x1f643f3826912be 0x195c6d7406f814a 0xa1c1f187e8840b 0x69c2538adf09fa) (w 0x108c3e281630996 0x1edc5c3852908b6 0x3b644d7866f086a 0x2943ec864904d2)) (q (w 0x1a743f681af07ee 0xc102811b0fee 0x8163f8806f0762 0x1bc0d780a514a5) (w 0x6340ab85a0835f 0x34e41ce839b032a 0xedc6b18e150d7e 0x3a6c33784350d3e)))) (q (q (q (w 0x1d542ad81af0f6e 0x35c3fb86490fba 0xfdc05287d9040a 0x26c20d7c06f05da) (w 0x2a42fc83b7086a 0xbb40d78e5709be 0xfdc03782050a5a 0x2fc20d7c7e1145a)) (q (w 0x5ac6954045808a 0xbde14d828282d7 0xf7e47881ab11ed 0x129651e845b146d) (w 0x1fdc34f86491cc5 0x1f64037820501ae 0x192474f4531814a 0x14c434f84a5184a))) (q (q (w 0x81406b87f70b96 0x2943ec806f035e 0x55e0ab82d0894b 0x17542d986d10085) (w 0x91411a8ca3063e 0x2b54176837f0036 0x1f8476f8e571a46 0xc3f68521143a)) (q (w 0x6bc2a6820501ae 0x14c603783f7094a 0x1fa229dc53d0a75 0x2a456f8447150a) (w 0x14c451e826904f6 0x35c3fb81af094a 0x2943ec806f040a 0xcec197821f00df))))) (q (q (q (q (w 0x1bc32c87f481af 0x1f9c22c83da835f 0x1fd20d7c33b035e 0x15b2102c06f0572) (w 0x199431981630eee 0x1f8403e84350cc2 0x135c03787f50fba 0x81406b84170676)) (q (w 0x1fd432c87e7035e 0x146c1a4407d80de 0x1bc57487f481af 0xc2c06b875e835f) (w 0x15b4352805b0fd2 0x1fdc3c386650fe2 0x2b445c486330c6a 0x10d422f82050cc2))) (q (q (w 0x1f743aa87e100f6 0x135c1fb806f0fea 0x1fd420781af00fa 0xfec1ea405b80de) (w 0x3d343ca407d8746 0x16e03787f500b6 0x10d43db82310781 0x1e540a7807b13a6)) (q (w 0x9a41658f4d059a 0x1d543ee80a50fb2 0x1fd415c805b0fda 0x1fd420787e100de) (w 0x1484668405b80de 0x50c24b406f8ab2 0x2fc204833880f7 0x35e0ae86be814b)))) (q (q (q (w 0x19fa065c1550195 0x17dc66682831722 0x50e28a85a3010a 0x1f6a0aacaa90491) (w 0x18f4450405b80b6 0x81605183f8835f 0x177210fc6451681 0x175211dc23b0aba)) (q (w 0x90450d42498ac6 0x75631e81d48673 0xd261cd843f076d 0x18f46dd81d90209) (w 0xfec20d41d9855e 0xf6e27886268783 0x185410c43f78fa2 0xbb463a89108433))) (q (q (w 0x103e2b485550a4e 0x295439e84730e05 0x13e410b8ba50b62 0x11ce2658027175e) (w 0xedc1ce839b1069 0x10de21b83b6892f 0x12961f48135053d 0x14c60fe81f71441)) (q (w 0x12a229ec6c91129 0x1f9220cc4ab0832 0x15a4381456d8a4e 0x2fc48245a18aaa) (w 0xfec3d345ab8746 0xfec49945ad8f4a 0x170e2b38e8e8b67 0x173232cc64910d1)))))))) (q (q (q (q (q (q (q (w 0x132c01383b11bb2 0x16c423e8c488cd7 0x288440e85550b42 0x132c293802709f2) (w 0x1c8416b822d0606 0xba41c5871f0db6 0x138a33fc32b047e 0xa7a35bc4cb0a4e)) (q (w 0x1b3c2d08af9073e 0x155417482d70d9a 0xe7c066871c8d97 0x336181829f07d6) (w 0x295439e847d0b41 0x10c0668641140e 0x14c418e85550d96 0x149c01384f91442))) (q (q (w 0x8fc11b83030996 0xbc417482d7045a 0x10a066c6b70cfe 0x8c367891f1d66) (w 0xe7c57c829e873f 0xba416b83030e8a 0x34c269439f8046 0xa7c1f583a1123e)) (q (w 0xf8414140d38606 0x99c1f443e18bfa 0xe7c06983e10a76 0xb5c18184f90046) (w 0x1c82011c5270996 0x34c1c5813514e2 0xba4011831d103a 0x149c013830305ae)))) (q (q (q (w 0x63c0fd84df0996 0x8fc11680cd032e 0xcac2658527046e 0x1d14252881c8047) (w 0x137c18c8f170ad2 0x132c293802709f2 0x157426f40278606 0x85c0c7832b004e)) (q (w 0xc0c29384cb09f2 0xc0c2938a0f0dfa 0x15b4265852709c6 0xe8c1e040278996) (w 0x34e2038628819b 0x920b3c1671089 0x962d185190ac2 0x175a0fdc54d1da9))) (q (q (w 0x2bb402d431d919e 0x6a40d58876873f 0xc0c5548967019e 0x2b422787ee8783) (w 0xedc2898523016a 0x2d6176839914c2 0xf861818ccf1a7d 0xeda1f5c8f709f9)) (q (w 0x14ac1768e5b14ae 0x12960c9805a88fb 0x148e30984010c49 0x1b62295c25f1419) (w 0x1b2468f88431766 0x340411e82b71b26 0x19fe2968ad48b43 0x25ac3ce802b0f7d))))) (q (q (q (q (w 0xb8c23446b79e7e 0xcd43cc417382e6 0x1b464e787b28d97 0x1e6436dce091035) (w 0x1c3e41781f5066a 0xd0c0f181cf0019 0x1c861348aaf0c9e 0xaac3d9863704b5)) (q (w 0x18ac1e584ec84b7 0x96c3d743cb851a 0x1a841c789730796 0xfc710872103a6) (w 0x127a12dc61d0e1e 0x25cc3c943cb8c3a 0xfc710825b0796 0x1e4a12dc61d0e1e))) (q (q (w 0xb7c551408b8116 0x2a7c1e28d048797 0x332c3d5828f017e 0x9e41358172878b) (w 0x1ecc14780bf136e 0x1eca0b9c1d3078a 0xf3431186d10cb6 0x37b21e2c4350816)) (q (w 0xf140b9849f952a 0x74c350861d007e 0xc9c4bd87b282e7 0x1c8421a817312e6) (w 0x1874387803f1c42 0x5cc628849e82e7 0x1a8439081d304b6 0x1874387803f1c42)))) (q (q (q (w 0x1e9c18183ea82e7 0x25412dc51f034e 0xfc3da8e210f52 0xc944d943c58c3a) (w 0xd960c9836487d7 0x208a24fc00304a1 0x18743098e21007e 0x1e9c001889a8a3f)) (q (w 0x18ae49d805a8c27 0xcf232dc0030f55 0x5cc02d46d193aa 0x4400782e082e7) (w 0x186418585048e43 0x20b239ac7790b6a 0x107c4644737807e 0x233401f8826883f))) (q (q (w 0x236c01f81f48e7b 0x1d5648b88728e8b 0x4da3b4c4230001 0x11e414d810d025a) (w 0x16a40eb8540821b 0x177410985d4826f 0x84e230867283af 0x3a22046c4610119)) (q (w 0x58c579429b8572 0x15063cc82b908f3 0x3c0402d893d0941 0x2a54408864f04d2) (w 0xfc3da86a11c42 0x1e642a087af0c3a 0xfc6bb87b48943 0x345c3d745418c3a)))))) (q (q (q (q (q (w 0x1e7c25087930a82 0x16a250c799089a 0x160e2f885418b06 0xc8c26f82e51449) (w 0x84c7b3854d0afa 0x2e9c02d45a988c2 0x1dd641c81f08be3 0x16a42d6850d0f3d)) (q (w 0x1ebc2d18d3700b6 0xec4265850f0eea 0x3cba3bac03f03e2 0x7c412287930f1a) (w 0x14422b81248f23 0x1b5c36a8727029e 0x1c0c36c86bb0706 0x175c5ee85dd0b4e))) (q (q (w 0xba451780a90f22 0x138426f801f05ca 0x195c1d8874d0f36 0x105c02d803f0a42) (w 0x115e0f8883b0202 0xde41c186410cf9 0x135c3c8808c86f3 0xde2046c1f1074a)) (q (w 0x2342eb85dd0b4e 0x16b422b85f3099a 0xec43a6879b096a 0x16c01f852103e2) (w 0x23417f8a24811b 0x1dd43cf81f109ae 0x3d9c191854d10d2 0x16c109857d08c2)))) (q (q (q (w 0xaac4f8408d83e2 0x11b441d81010b52 0x3d9c191863d0cfa 0x7c4109857d08c2) (w 0xc641f18b1e8203 0x17741238edb05d2 0x16b43cf848106f2 0x19f433d859f0202)) (q (w 0x2343cb863d17fe 0x15342be8323082e 0x1d343cd82131ece 0x14840f884610762) (w 0x2364f7805b007e 0x7c404688390f5d 0x4063558190811b 0x16a17fc21303e1))) (q (q (w 0x1ebc17f858d13de 0x118404687ab0202 0x190420e408d83e2 0xb345b88247180e) (w 0x19f45b6833f0596 0x2ffc042879b0e9a 0x1e5c317867b0b3e 0x1eba123c08d0c92)) (q (w 0x19d415582470d56 0x19243cb81f108c2 0x2141b04247811a 0x164433387af0dbe) (w 0x19ec2cd82470b0a 0x1804317832516da 0x2360f88461011a 0x26ec166814f0b41))))) (q (q (q (q (w 0x1d343cd8247856e 0xcfe04687b305ff 0x1c743d785531e81 0x1e6c0a7815f01d6) (w 0xd2c19f805b0e9a 0x18c43308441142e 0xcfe166808d0f66 0xcfc3188dff0b9d)) (q (w 0xcfe04687b30f36 0x23619f808d064d 0xcfe15c86311c26 0xd2e3ce8bdf03e1) (w 0x1474d8587098d 0x9a41a5800d08ba 0x18740f886770c92 0xcfc3d9808d007e))) (q (q (w 0xaac3cb400580b6 0x16141914005800a 0xad400241f18aea 0x14495808c800b) (w 0xbcc56c88e2800b 0x95e12b805a867f 0x3fa1a5c46301fd 0x190c2ba85850092)) (q (w 0x116c1a5436192f2 0xde632789c48697 0x7ce12f82ad03e5 0xd821c1c4510f3d) (w 0x2db472443618d56 0x338435584630696 0x87c1a5441d8d56 0x3cb43c94441946e)))) (q (q (q (w 0x1eac2ae8d230f0a 0x2d0c20e87af0d52 0x1e9222bc79f0762 0x1e64002845710f6) (w 0x15f41a544578d52 0x1ed4354897913fa 0x115c02d8799000a 0x1ed4046879888af)) (q (w 0x388c1a545a18d3e 0x18240c9867100b6 0x1eac13e827b132e 0x265a2d6c5a10882) (w 0x2db413a8591094a 0x1eac33886750c12 0x36ea252c5a10882 0x2664082863d04be))) (q (q (w 0x16c0c98197031e 0xbbc5b685351c46 0x129421a84630696 0x1d343cd85ad0152) (w 0x1eac20e87af0a42 0x1ec42d0808d0882 0x34bc1c1410588ae 0x1d343cd846316da)) (q (w 0x1ec42d084410f56 0x29b43cf438388ae 0x4141c186750a9a 0x1ebc2d084410f56) (w 0x18244c84105883a 0x23408287a510d2 0xd2c338408d8b42 0x24243da89790afa))))))) (w 0x82c5a1011a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9445732883617782431840),(1,5704785945),(2,83571407069208),(3,14942159955973048942596),(4,1031441426817589397),(5,563009332753834004),(6,9224353924389826568355),(7,128657491853459),(8,128657491853475),(9,131952268165232),(10,9076770979995400429720),(16,68725584338964),(17,2454426608218531917170968963162128),(18,4686036006804966973481),(19,299612623073551259420485754925),(20,57179973951495),(21,89070240276505),(22,1139527814585925697),(23,140752790913108),(24,9334782164709136670745),(26,22542136057861),(28,22065331362853739311546377),(31,8523808833),(33,9740061028098951421956),(34,43866978312270149264300195031229333520),(35,207996898847158481117142654980),(36,1153060609606770784),(37,170161456297025640058825646385346237374470),(38,1053962173800874068),(44,4169432591649823121453),(45,1409068),(46,9445732885817342435424),(47,1823983139865886726),(48,1139499775965519937),(51,9335178530952758034464),(52,4464575992129030299689),(53,1071965574308061286),(54,136351992578200),(55,4612231016111485255740),(56,8523726907),(57,11678236816),(60,53330676228113),(61,1004422578033614945),(62,990910129816895584),(64,47834460594224),(66,69827176570983),(69,9408596165900206874664),(70,1139494277132058648),(71,77380661420846271945711688),(72,12819243169),(73,1031393039849201684),(74,1153058408234655870),(75,62870636635070971071570060),(77,10805764245),(78,508942495980560409),(79,1126035160867233955),(81,10403119255),(82,117110337642592),(83,7933059316282608001171),(90,309519165702383344790020497414),(93,999917878962176150),(101,69825498177561),(102,968391026396627003),(105,9445854497300731592800),(106,10256777031044749778962),(107,508960090381426713),(109,86871620378770),(110,117658348617879),(112,1157564209166270528),(117,309519164411012166692842487814),(119,1135039063399366875),(121,1026937271394050132),(122,36573990994972750305927209),(124,534855083523274103454310801556),(125,132503030833310),(126,140200551866512),(127,1053962173263577112),(128,9335178533710396620896),(130,1139505823681871896),(132,10404346509174138716187),(134,69825498677279),(137,97926090784102505085403161),(138,8389140539),(141,1026937271796375576),(143,120960776315033),(149,3726571092053426774041),(150,8523096095),(151,8191327264458147061912),(152,1080956273908129837),(155,36876222476907902646214701),(158,105015844126881),(159,75566055071195379098968215),(160,49266162326693196828114948),(161,7969961783589520416871),(169,136900540416152),(170,1159770792012583116164430163819903608632320006),(171,53330676416543),(176,4362444832),(178,77078318934157812530946073),(179,10231693542385425945216125354382350896506226376729),(181,508960090381361169),(182,88521357598816),(183,88520954880096),(185,636378258511966424875196489772),(188,119988322760644801400455172),(189,7449493551),(190,88860733674070117867438120),(191,837705268912783384),(192,170158465473165613778049461078725226446852),(193,19949452924103409203806216),(194,11476992167),(195,12013854784),(196,9224480051020600803506),(200,9445872513900143747292),(205,1393944955634237999951901235275096629882961924),(207,3800484182881995169835),(209,69826572050473),(214,10847144907794660253730),(215,135248453877819),(216,95668787273890),(217,95668787273831),(218,463926292795433001),(221,2576145821316460282451585262665734),(222,122060287959219),(226,3800326544249042632708),(227,36574175462412935766548486),(229,129757741744269),(231,121510733242538),(232,14161297554),(233,16711630906),(234,801730352392929339),(235,508966138500743215),(236,2576128485924116453095132333391876),(237,18611443541021799205431631442608496683),(238,50583642480660),(244,17047036030),(246,105015038689407),(248,1139543212782469247),(249,4612190457323741052934),(250,16711024704),(253,140754468429933),(255,1153060607122980960),(258,74357129229057803179745432),(263,8412260289795880124452),(264,15772451013),(265,1139548160517644384),(266,571990141984718895),(268,9445881521099398545510),(269,120960709206169),(270,12013699136),(271,140754468823269),(272,131957435752551),(273,105015307264163),(277,22541666254865),(279,135254628515995),(284,3837125451857222836232),(285,4169432590550311477289),(291,562986241667473414),(292,4169459613797343404077),(293,139650325790778),(294,97318390276254),(295,15771910290),(296,17181605972),(297,1026938926835900564),(299,9445818464105128927276),(301,7895891067320796520472),(306,756686109782056985),(307,4464575984432985825303),(322,436899747496976409),(324,47832715542553),(333,563012082607030337),(335,463922444504809545),(338,572023680042459177),(344,68727060521005),(353,2068969205491009173372146391498756),(359,53330676416557),(362,10872832067),(367,13221773458),(368,13355991186),(369,14698168466),(373,3837283097637873197061),(375,34155991781794751376367636),(378,3837377681477190623237),(379,53332488372255),(380,6571748327399428433339004699746324),(382,14228750533),(383,684615867199496216),(386,179226167279687),(387,2069038538597128882140475176304644),(388,11602029756485432190695307541321939796803278995462),(389,1753287),(390,1630311),(391,1085497817693896828),(392,38387564223371075929284681),(395,36574175462419535453593641),(398,7423673909982550660257055146115118),(400,468430990793400343),(401,1139539363216588927),(402,16980599013),(403,1134990673343651864),(404,1824016129241743426),(405,6510092333),(406,22065331385368988333826057),(409,1067479014090604588),(410,16711360576),(411,120409073926299),(412,4169450606599229251601),(414,990910679573217442),(415,563005484933226573),(417,9224480039473044013205),(419,17946687566265440769844575521225424936),(420,6107603012),(421,9335106465116074016792),(425,1153054011731583152),(432,9408979020798948540440),(433,163421384845592134983488684036),(434,4169419064355917733913),(435,77380144776890474221011040),(436,21103461990243012048656707260688416772),(437,21762362033678585266511876),(438,572019281996062761),(439,164714612257015585693514729156932398088198),(440,1085496715363328102),(441,8412706206641659936915),(444,1148557009375158445),(446,990909026882715794),(451,12396644407632368042000),(452,12396716465226405969936),(453,12396716473473078755344),(454,132505178579040),(455,1148510821765619737),(456,132505178087520),(457,114912656490593),(458,131955422757008),(463,132506520682540),(469,563012082606768187),(470,9224371956933029175443),(471,990910679573102745),(473,139105066270805),(474,3837377677628765667349),(478,136903694557286),(480,2292169807874229032283523499892742),(482,5192913425520031377251484035260440),(485,972894628373233810),(487,572025879736918081),(493,9445854497302543409264),(494,53332622876703),(495,62129387135023),(496,42540468498610611526863061596970328137),(498,8523620439),(499,4464575990481239482406),(501,140754468774061),(502,19948973277232295430979588),(504,999917878962077846),(506,77078097757886411565244518),(507,9445854497302542942248),(509,119311441764448),(512,136903762042976),(513,119311441272928),(514,9408965510004295057504),(515,136903762026592),(516,119311307055200),(518,136903761535072),(519,299614436462303205959789813766),(520,977398781111894113),(521,1117012018962038881),(522,1117012018827821153),(524,53332421509152),(525,972895731105914939),(526,1139543207077216280),(527,1117018059967373353),(528,50033483800596),(530,64077533060603472838500393),(535,31133492715769044853112836),(536,2435235952649341894660),(539,436899197338927172),(542,9224362946984592326752),(552,36573990994972750306099206),(555,1139547605123727384),(556,121510733455456),(557,139103053766752),(559,121510330736736),(560,139103053717600),(561,139103053652064),(563,995415378645057633),(564,1135028616763637857),(569,1248986028123342657320799055901175665060757520),(570,1139548160853319900),(571,1026937271796539457),(572,508960088569380905),(573,77379443782596875762671712),(574,2535551292152824576236997109293062),(575,1153060609002873019),(577,12913153249393756520478),(578,68723839180825),(579,12913288357382577635358),(580,122610245099616),(581,140202699612256),(582,135254628802747),(583,140202699579488),(584,140202699120736),(586,77380587629366377950388350),(587,2150163224646783453100124716187652),(588,9335174023512827011136),(589,1148557009375559900),(590,1157564759124344929),(591,140751715967001),(592,9187509956593297661976),(593,1126018118638256230),(598,122610379333728),(599,122610379268192),(600,141302211256416),(601,122610110832736),(602,141302211223648),(603,121510599204960),(604,141302077005920),(605,121510598811744),(606,141302076940384),(607,9445732885817342951520),(608,8191345279406278180960),(609,9445732885817342558304),(610,9445732885816805687392),(611,1157564758855909473),(612,9445723876418527690848),(617,1783450743219552262),(618,8523227183),(620,2109620689871344523598971118075908),(621,1139541005369638956),(627,1085496168426414285),(632,1121528261027111024),(633,36573991008493446672171013),(634,138550948757565),(640,135255903748198),(641,1108016361559580774),(642,130855172620390),(643,135253219131494),(644,959350841658843200),(645,1108016363505762406),(646,4685981958111746515017),(649,68725584339012),(651,4685981958111478079561),(655,16712130646),(657,140754200223840),(661,69823015378986),(664,4464575992128761897005),(667,277332120513260106701752254508),(668,14905536726140376105006),(669,61030076661810),(670,311989605208932944843932565510),(672,132507057823788),(676,77380587633872727027957938),(694,4464566983281044987909),(696,19948973277232295229587460),(701,1067479020399337536),(704,1108016363505238055),(705,9445818459157528182828),(708,77380661420846271743967328),(711,508963387439702057),(713,116559574630424),(720,1157564202656464920),(722,1783483732595408962),(724,42041906503953356052513106691726524512),(725,1026938926835900512),(727,1134975283939319909),(728,13503584177088541573166),(729,9076798001594171441248),(730,132507192090726),(732,1085493418505764948),(733,140203907735654),(734,132507191599206),(736,140203773485158),(737,68726255214637),(738,1080995317913337959),(739,1144046262788374702),(740,1144045712696524903),(742,311992325771710000214114377734),(743,4686036000755170156604),(748,636377956169538285410632343597),(754,77380587633854581596070000),(758,77380144857966262831390878),(760,1153060609002799148),(767,68726054076475),(776,16712130662),(777,963886878691082305),(778,17114783846),(780,16577650790),(781,1144050661371592807),(789,16175112236),(790,1148554806526419040),(797,19948788832309556472315908),(799,9335137998565373460582),(808,9372085526058553942142),(812,1153060607123480672),(813,1026904284635766849),(820,9482770507296927424609),(821,31435871794170939535073345),(822,633901773896568263125324570660),(828,77380144785897674012991584),(831,4464621031975742414896),(835,140754199969894),(838,64077237858652898934136877),(842,1153061708313116862),(843,92367097765991),(847,141304359002208),(849,141304358969440),(850,141304358903904),(852,141304224751712),(853,141304224686176),(854,141303956250720),(856,1157564759124410465),(857,4612122903328390979609),(858,4612194966971152343046),(859,136903493353634),(860,207996898847158477818741964804),(861,1751958535203815490),(862,14499438098204019703812),(863,508960090381426720),(864,15838511168),(865,1806001730732261442),(866,1751925545827958790),(867,2211032737889233837254991509766148),(868,1841997538375368710),(869,16710631448),(871,3252489),(872,120960776315042),(875,1765436344710070278),(876,1837526928123854914),(877,563012082338365465),(878,4612154448317998538793),(880,3763523139640452431888),(882,1058448728716058778),(883,1121505170209136742),(884,3350811),(886,9445872501804039340245),(887,1153060609002528941),(888,3252519),(890,170158465473148278385631907805168402481156),(891,3219755),(893,3350827),(894,463926292795432998),(895,60480052568105),(897,1769972933713297474),(899,136350717378708),(900,3252549),(901,1080980466922496084),(903,138555176001600),(905,4990069520628943759026617751773220),(906,9261296970277639069883),(907,4169432588350818648072),(908,35738087694377),(909,973055026870090689722576289828),(910,262470491963644309505084358662),(912,128657491853511),(914,2271870063785038429046003174899716),(919,140204444623001),(920,9335169522662314254456),(922,132506923090022),(923,16644038776),(925,92369849565224),(926,139653278531684),(928,62128917282833),(930,1144051210656874608),(931,139648849559678),(932,125355198398564),(933,1080989263015518311),(935,47834259308563),(937,140754200232038),(938,132506520092744),(939,4989883792747345456834043454193712),(941,3984965149813551734820),(943,140203907399782),(944,1148555358027268198),(945,1139547611097399398),(947,1121505170142019686),(948,77379406902623926412902496),(949,1107994371125272678),(950,9150386794763239178360),(952,116559105376340),(955,563003284903239712),(956,1108018015256232038),(958,9372054006909885792358),(959,68916593709546993598603309),(960,117658617004118),(962,140754199847014),(963,563012080257998854),(964,130850407243801),(966,842268249416818790),(974,89070643593240),(976,19948788832312304915841028),(977,29017319088586640263872516),(980,77380661416345422372970598),(982,36574175502954680610725929),(991,10872832064),(993,2576145825246059505520287668109318),(994,9445881521099398430822),(997,1080980470344876081),(999,53328394526740),(1007,136350314676344),(1009,118479416344720865287602182),(1013,262473817026188621641226010630),(1015,30529029805961730265759748),(1022,314473947251642101741538902022),(1024,309507981847180723676328042502),(1025,8043699254927503499411),(1028,2150175605558333572413412910407686),(1030,277313379838514095941922979846),(1032,12483231802),(1036,138549337931900),(1039,9372085526052714971200),(1042,2535551290036503357078804080230406),(1044,8191322758108935274644),(1050,262470491963644302907209203716),(1051,136346489118761),(1053,1139532766214004890),(1055,563012080190693401),(1058,277330608654923735874344075280),(1059,170161456459292349969437142606721501855788),(1061,141304224587997),(1062,68725181480980),(1063,4464607518428148457545),(1065,563005484933161020),(1067,14610330273066020192322),(1071,990909029164671124),(1072,14610330248874012385286),(1073,163421989087109479419942584324),(1076,1153060609606721632),(1078,891782552053538841),(1084,9150125554644139286593),(1085,1153058408099725408),(1086,120960776315028),(1087,77380661420849021799030880),(1088,1067479020399337635),(1089,1153058410314539104),(1090,1144051203006013473),(1091,1108018015256494182),(1092,866596112242180292797012377630),(1093,7821928447343231402016),(1094,69827377725485),(1095,1139539910153576611),(1096,14295523481),(1097,1463728159052103746),(1099,262470492258837264976979705860),(1100,1135043453592805401),(1102,1153058406153789536),(1104,1107955335509622843),(1111,833258300241862696),(1116,76776124165545381031387161),(1117,563005484933021741),(1118,9445877019147159052414),(1119,132506520862933),(1120,1085493419110473824),(1121,9445872513899808071776),(1122,1080995318114803815),(1128,11342651539),(1129,1139539363417284704),(1138,62126769537069),(1139,69827377799213),(1140,136903761911904),(1141,62128917159968),(1144,508963939410526255),(1145,47834259308569),(1146,11946762393),(1147,811046),(1148,60480119693353),(1149,5172633493308538046993777363886249),(1150,1026915284315275301),(1151,136905708208297),(1153,9445818464105330450590),(1154,8412674679791175237728),(1155,37783396483985288355938324),(1156,140754468954238),(1157,68726725025851),(1158,1139539363417989184),(1161,563009333223718971),(1162,77380587633873824794386552),(1163,16980517093),(1164,1458197),(1165,12819316881),(1166,139105066459262),(1167,14647012050793696116740),(1168,68726725247035),(1169,292766964148150304),(1170,3984965149814423920681),(1171,486445391383207977),(1172,140754200477865),(1173,6510092348),(1174,140754200477849),(1175,139646433140761),(1176,76776124719543666441437248),(1178,77380144785897670455730272),(1179,53330676514841),(1180,140754603155640),(1183,9335137999113988767828),(1184,68725987065888),(1185,11342651540),(1186,14295572633),(1187,121504424476780),(1188,5838880793),(1189,130306959974460),(1190,97860897153046),(1192,1126035161471426738),(1193,68727664713793),(1194,990910679572750483),(1195,1139545960353554619),(1196,11342651464),(1197,137455464013971),(1198,572010485164728352),(1199,14295646361),(1200,1139545959749345458),(1201,53332622876737),(1202,136903627808937),(1203,463918595274227737),(1205,14295695507),(1206,9298122851646504771609),(1207,1153060608197107838),(1208,1121531561441165465),(1209,136905708183705),(1210,3355779107),(1211,1157564758922084476),(1212,140754603188460),(1214,15772459181),(1215,125908645748947),(1216,972894631594459205),(1217,9372067502308356718657),(1218,8412688192240398573716),(1219,1026921880983117924),(1220,140754200338601),(1221,12483289155),(1222,101165003063360),(1223,1507491),(1225,1139545961427255474),(1226,1335444),(1227,101709120864280),(1229,9334597494580600733737),(1230,101715094208552),(1232,101715093749800),(1234,1157564200911634496),(1235,1134976932334239808),(1236,9335133493865294463072),(1237,71637267491291341035053129),(1238,1532088),(1239,12550742169),(1242,797230050293841964),(1243,12349284499),(1244,53332018757652),(1245,68723839197229),(1246,56630687899673),(1247,62126769250321),(1248,9224425999028509573298),(1249,990912329042010260),(1250,1148557009979580589),(1251,563017030879158357),(1252,77380661420849020724846736),(1253,544992186539212836),(1255,68725651243067),(1256,139105065934913),(1257,117109935120537),(1258,14295916706),(1259,1153061709319864540),(1261,1085468676877262984),(1262,1153060609606910045),(1263,95668317397088),(1264,16980418733),(1265,1062952328209211555),(1266,5132068670473793295138974252548244),(1267,508942496047669280),(1268,562996687833366573),(1269,4362444841),(1271,7583834157),(1273,311992929976338370547667189790),(1274,1139541012482949164),(1276,77380661434344975260450912),(1278,140204713124060),(1279,1148554808673681504),(1280,4685981960860659884105),(1281,68725651243059),(1282,9076798002144061079635),(1284,9482765981148183789652),(1285,8523595827),(1288,8634067138275356352716),(1289,990910129817288800),(1290,76776013998561125484421298),(1291,69827377856572),(1292,77078097870493995576549554),(1294,4169450606599229415441),(1295,4464440851153048338457),(1296,544994935452770340),(1297,1139541012482883628),(1299,5838954521),(1300,130300517253180),(1301,1153058410315030624),(1303,1139531116543770772),(1304,8449599696438547857613),(1305,563017031214735420),(1306,121506639339666),(1308,633900564195426890571334361113),(1309,1031444174590025891),(1312,409607),(1313,6912622633),(1314,1139541012483276900),(1315,1139539910891774121),(1316,544996034964398118),(1317,37782916828106975730958372),(1318,1143983577336324105),(1319,139653815451748),(1320,463926291318808617),(1322,311994743918519630106273644550),(1324,328785314934104084),(1325,108308070047764),(1327,454914145604149268),(1328,454911396825079828),(1329,3837377677627759034388),(1330,454916894383218708),(1331,1121531561575383193),(1332,46734680629268),(1333,1783494180170465346),(1334,4169450604949156732964),(1335,1062971021853065389),(1337,3726571092053158297625),(1338,4362567705),(1340,4362559513),(1343,6912696361),(1344,436895897998401561),(1346,50583374045204),(1347,508960090515644448),(1348,53330676514864),(1349,237708971094752496350132379657),(1352,887266306096152584),(1353,544996034964398150),(1354,8389402683),(1355,62128917061677),(1356,67626139820052),(1357,1139541012483276864),(1358,454910297112125460),(1360,1728660),(1362,68725651284027),(1363,9335137998013805756587),(1364,3837359656632313913361),(1366,139104999932013),(1367,1532052),(1368,69827377766460),(1370,1139536614571597997),(1372,16711491732),(1373,9445872512250876231885),(1376,47830433693704),(1377,54432134520902),(1381,842269898952695948),(1383,3837377684775725506565),(1384,69827377725500),(1386,4169450606599229481008),(1387,47834460635158),(1388,67626139820100),(1390,10847144907794660253733),(1392,128657491853384),(1393,50583374045252),(1394,14499820921765874417668),(1396,8389402689),(1399,756671264898981928),(1401,508942496047636512),(1402,9335169524311380041848),(1403,3726656680789190975524),(1405,9445818464106203160752),(1406,69827377856604),(1408,9445881518899032973502),(1409,1058443780578132131),(1411,1126004372998037667),(1413,9335178522164785946787),(1414,1080989263015518249),(1415,125908377247917),(1416,136351791128696),(1417,47832111562777),(1418,51682885648409),(1419,47830903496724),(1423,483350),(1428,4362469401),(1429,68727060570157),(1430,1130524467246309524),(1431,11342651456),(1432,128657491853376),(1433,3959808041),(1434,3726571092053426774024),(1437,1139541012483776576),(1441,1876180),(1442,1153060607592185900),(1443,4169450606598088564781),(1444,292766964148150297),(1445,50583239335955),(1446,1116985076766359616),(1449,1117021365079736440),(1450,436895897394421785),(1451,1135035763589218428),(1455,62126769381408),(1456,508960088569225241),(1458,382828510462550021),(1459,8855274860649296240672),(1460,4169419070954866581540),(1461,1507349),(1463,1135009369000779837),(1464,62126769537065),(1465,1507475),(1466,140204444623064),(1470,137455463973027),(1471,53330676416537),(1472,97858682560520),(1475,1139541012483276844),(1477,1139547611433148600),(1478,68727060832301),(1482,1139545959749345443),(1483,1053968221517553861),(1484,92368909320232),(1485,1153060607592235052),(1486,62129453924393),(1488,4169292949822187536409),(1489,436871705521192977),(1490,2576128492272046993798200480104454),(1492,9224362949183414984863),(1493,140754468700379),(1496,9187505487634192973976),(1498,1157564200911765600),(1499,116559575195732),(1500,172881056776391677436787119654297764478982),(1501,4169419077551936348201),(1503,69826572509243),(1504,116559172534421),(1505,69825498636347),(1506,35187123757065),(1507,53332018872340),(1508,8053981248),(1512,62126769537041),(1514,68727060668476),(1515,139103993372892),(1516,3984965149814424248393),(1517,35738087718937),(1519,14295720083),(1520,9335178538108911878208),(1521,508965588745101348),(1525,1053962173263708200),(1528,4464620998986635198472),(1529,1212563),(1532,1053962173935091798),(1533,97862373605401),(1534,21103969166863673719611631572235714566),(1535,69826572148783),(1537,138546988474418),(1540,139105066909760),(1541,756671265435557895),(1542,9150652539580336504876),(1543,1135009369000779801),(1545,1157564200911765568),(1546,8707917164964172300388),(1549,1139541013222342768),(1550,3984965149814423920645),(1552,1139547053220560992),(1553,8670951602178539995282),(1555,1139541012483776624),(1556,92369178493049),(1557,563003285440004155),(1560,2147688455),(1561,2576106199980356816372123696152580),(1562,8187830331),(1564,454911396825079841),(1565,468400752277372933),(1566,4362559536),(1567,62126769528873),(1568,6510092347),(1571,8523620443),(1573,94565583691817),(1574,486445941138989091),(1578,382823562593116179),(1579,3959676953),(1580,1058448728380317843),(1583,1144030863786180673),(1584,328780366661976081),(1585,4612172464368527310884),(1586,131953744617584),(1588,9372085528807870210174),(1589,288252918287769620),(1591,8449171795641484419092),(1594,6174711875),(1596,8389304379),(1597,69827176570987),(1598,116558165344314),(1600,131952737984624),(1601,55531042021440),(1603,16107339888),(1604,1135023660840157249),(1605,125902470987836),(1606,468430989316923400),(1609,3837377677625946963973),(1612,572025878663045180),(1613,8389492795),(1617,486447590608248900),(1618,572010485164548127),(1622,35738154770449),(1623,125352446599209),(1625,137455464046739),(1627,16644464760),(1628,508942496047636505),(1629,68726725288027),(1630,68725584339004),(1631,328798509677617172),(1633,3984965149814021595204),(1634,8153947324870419882025),(1642,14295720089),(1643,1769950940862922756),(1645,68725181480985),(1649,8412706208291128754380),(1650,544992185599729702),(1652,1053962173263798330),(1654,16711639209),(1655,1121518367436087494),(1657,53330676514847),(1658,9445872493555486244908),(1660,990910679572963476),(1665,15302615237),(1666,1026939476592181396),(1668,68726658211932),(1669,1144051206965936168),(1670,53332152623124),(1672,62126769414169),(1673,68726725247021),(1674,9445872506202085826686),(1676,508960089911664705),(1677,68727060791341),(1678,74356907868128918665101461),(1679,8389353532),(1680,887268507200053349),(1681,486445391383535689),(1683,1876053),(1684,140754468831467),(1686,6510092336),(1689,140754468692181),(1690,990910679573217433),(1691,4169459613798752591917),(1697,2576145827663652890332513010057222),(1702,1130529414847176891),(1706,62126769430560),(1707,572019281996062790),(1709,68725987065881),(1711,68727060914236),(1714,4612172464368527310916),(1715,1053962173263839290),(1716,9150665990445566754857),(1718,136351858229289),(1719,436884902009708561),(1720,68725987041340),(1723,140204444623017),(1726,454914145738465353),(1728,8523849838),(1729,9933307968),(1731,5839044633),(1732,69827377766465),(1733,6912548886),(1734,68723839180841),(1735,4612140935321905438793),(1739,4612172457770383605820),(1740,102262635159577),(1742,125902470783036),(1744,468430992672432175),(1749,69825498669088),(1750,486445941139071012),(1752,3984965149813551693844),(1753,68726658211900),(1754,563009333223923732),(1755,131956697145449),(1760,140754199847038),(1761,4169459613798752444461),(1762,16040943845),(1764,137451705688218),(1767,887268507200036900),(1768,140204713058524),(1770,572025879736918101),(1771,508966138433806372),(1772,116556756066369),(1776,4612154448318535573549),(1781,963864885841281073),(1782,9482747982143776850032),(1785,139100973129882),(1786,1085497816955330684),(1788,117660093399126),(1789,69827377856557),(1790,69827377897575),(1792,68725986951193),(1793,12013682752),(1794,1212480),(1798,9335083923479846461525),(1803,454916894383218713),(1807,463918595274252313),(1808,16712130686),(1810,16175161573),(1811,136900540301351),(1813,1144003376062832766),(1814,1139548161390289069),(1816,140754200232062),(1820,74357350594493037107789976),(1822,1531925),(1823,138552693194852),(1826,563005485268705340),(1827,12349366420),(1828,1153060609606951147),(1831,22541666271249),(1832,120960574849172),(1833,563003285440069652),(1834,3984965149813551734804),(1835,4464598510128509558804),(1837,3837377677625947004933),(1838,12550865044),(1839,9482743415871583944800),(1840,1157562001888378944),(1841,140754468946125),(1842,140204713124045),(1843,131956697014313),(1844,125352446599271),(1845,139103993372868),(1846,2080579604),(1850,9298276037813899034733),(1851,11878801468),(1852,1148550407003455590),(1854,463918594670272537),(1856,130306959990909),(1857,563009333559468092),(1861,4612140932572992053308),(1862,483366),(1863,68726724976685),(1864,136350784495736),(1865,68726725287996),(1867,2550341651),(1869,139104060407995),(1870,69827377766445),(1874,8389140528),(1875,62128917061673),(1878,12349014074),(1884,1053967671761666148),(1888,9150670558377631498360),(1889,9150670558376892497964),(1892,941360630995689542),(1898,140754468831419),(1899,1116981778298609784),(1900,140754468700347),(1903,4464598510128509558820),(1905,15302434957),(1908,8412706208291262996684),(1909,69827377725505),(1910,14361993223),(1911,119859586490514),(1916,136901680701505),(1917,102262635241537),(1918,8389140512),(1919,436884902009741353),(1920,53330676391977),(1926,8523595835),(1928,828732156934807616),(1929,47833453600787),(1930,35737148137504),(1935,16644210808),(1936,139104731414715),(1937,1108014715043799218),(1938,4464575992130372706340),(1939,9932636218),(1942,4169419070954866581545),(1943,959355791273533464),(1945,1080981019430133872),(1949,1134999471584190504),(1951,16711852185),(1954,76473450488741795449864232),(1957,9224353924389826543762),(1958,8389140505),(1964,842228662165741641),(1966,139650326012030),(1968,139654688088190),(1970,1144031413609152570),(1971,1139548159443837101),(1972,1139539910891798701),(1973,277327888645634573858154684436),(1978,116560246276245),(1981,101161244467268),(1982,50583239688230),(1984,4362444825),(1985,116558500888616),(1986,4362444817),(1987,55531042127949),(1992,59380608049219),(1996,1026939476591968404),(1997,1026939476591968409),(2000,1080903497350086697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478501 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e9a183c1a1060d 0xe0e30b80818102 0xe0c347848f0101 0x1e942a18799047e) (w 0x19bc33888690696 0x24243da841d0f5e 0x41402d85a1011a 0x23600287988103)) (q (w 0x1daa082ca7f1141 0xd2e746867b033a 0x3a6a1c1c19d0a09 0x1ec34c441d886a) (w 0xa8c15082211432 0x8864f0805a80f7 0x19ca220c8890951 0x23e2252c325148a))) (q (q (w 0x28ec02d44a98a3a 0x13fe18184fe8b23 0x21ca2d6c21f1351 0x2cea2ebc1a70dfa) (w 0x19064bc867108b6 0x31ea333c69f04a1 0x81c02d467d8c72 0x7860f0805a840f)) (q (w 0xfda1f5c3eb00b5 0x183c01f81b71bda 0xfde415861d0e8a 0x18743a2860f07b5) (w 0x363c69388c687b7 0x1d1435188b110de 0x299c1fb83db0c3a 0x183c415838f0f5e)))) (q (q (q (w 0xf6e30e874509e2 0x13c41ed89711145 0x1d141c787af0c1e 0x16a1edc82b0c3a) (w 0xe5400042098412 0xfde4ee840e872b 0xc278cc810f5d 0x190c34f88691146)) (q (w 0x320453c87ae8d33 0x171236ac82b101e 0x19144d446df844e 0x16a393c66f0cea) (w 0x1b5432485e502c2 0x1dae53a882a82c3 0x1e2445883fb0b51 0xccc26d874b0996))) (q (q (w 0x28543b582b500b6 0x9a40b084c70426 0x20ac001815b1146 0x192432b83db11ae) (w 0x2582199c6770daa 0x1ee324807b0746 0x22c406782691299 0x1b5441588db0c2e)) (q (w 0xc451807b0666 0x20ac46d869904d2 0x1b5203dc3330daa 0x15344f145a9955e) (w 0xad402d836f11f6 0x21443c188c7059a 0x1a0c1348649036e 0x3f403a81610d0a))))) (q (q (q (q (w 0x1ec2d48f3302ea 0xc451815b11b6 0x235c19986d51056 0xf1c252436f87b6) (w 0xdbc26b809f074a 0x1ec34185a91e66 0xc0ad88a302c2 0x192419988db1056)) (q (w 0x278c02d407b8daa 0xcce77e88d882c3 0x20aa03dc82b00f6 0x1ee278807b02b6) (w 0x21a42f2832b00b5 0x1ebc00188a30c92 0x34321b7c6d51902 0x1ebc1d188b11232))) (q (q (w 0x1d8436a82691902 0x228c324807b098e 0x1ebc36a82690006 0xdbe1b783db1902) (w 0x118421e8bfb1161 0x56c451826906de 0x32043d7807b0006 0xdbe41586d50c92)) (q (w 0x59630a83f502c9 0x21440b285cf11b5 0x236415c807b0daa 0x1ebc00188a306de) (w 0x1bd203dc82b1902 0xc415416585da 0xec11c436f9146 0x8e62d68ed88077)))) (q (q (q (w 0x203a1edc61710fd 0x1ec3e8823914fe 0xfd609882ce8473 0x29fc4078ed509b6) (w 0x1ec3e888c70472 0x3c54706805a8473 0x20ac03d87d102c6 0x1f4453f880f04d2)) (q (w 0x100c1f844a580f6 0xc84458846d0602 0x362c1528a0b0186 0x8e42528bb51486) (w 0x1ebc45188c71056 0x1ec3e8851d06de 0x2ed423b882a8473 0x4d41ee42a59146))) (q (q (w 0x98c66b86e301aa 0x21443c18a431b16 0x21ba06ac07b0fa2 0x2b3c1b780d5036a) (w 0x1f4428e88a30996 0x8e426b82a500f6 0x10d471e8a84854b 0x29fc5a280d5101e)) (q (w 0x228c4158acf00d2 0x1ec3e8851d06de 0x1a615282390996 0x153422d8927170d) (w 0x1ec3e887270ce2 0xa9411c88a313a2 0xc1a034c82b00d2 0x2a1476f81c1016e)))))) (q (q (q (q (q (w 0x4c40c988b108da 0x2e1c58683db0d1e 0x116c2bc8543148a 0x19c42a684351352) (w 0x274442887830e4e 0x1a7c03d87d11056 0x376446d40d58c2a 0x1a4451882b01aa)) (q (w 0x16c03d83f481ab 0x2f1a11cc82b01aa 0x9ac3b080a9072e 0x32cc009c013190e) (w 0x20ac23b88db0c2a 0x8e42c68c270c8e 0x8e645180d500d2 0x131c00980b9190d))) (q (q (w 0x187441589d10cde 0x1a41b787af0472 0x254a009c8a301aa 0x602034c0a91532) (w 0xbd442680af197a 0x2abc40741818572 0x20ac2298c7900d2 0x4e451801311b2)) (q (w 0xc3d7828f18c9 0x20ac00988d71146 0x8e612a805a80d3 0x16a12ac58d00b5) (w 0x15dc02d42a58b0e 0x836106805a860f 0x16a029c05300b5 0x7bc0f5420b8416)))) (q (q (q (w 0x78e0f1805a83d7 0x1662190c1ef0b29 0x15f402d436f83de 0x12960f7859687e3) (w 0x16a0f2c1e500b5 0x7bc02b41e783ce 0x136e4ed805a80af 0x16a07dc0fb00b5)) (q (w 0x200c02d44f19596 0x15f60f78c4a8aef 0x16a2c3c1ef1bd5 0x2c1c02d458d961e) (w 0x165e440805a8b2b 0x16a2cccdf500b5 0x291c02d45a99c5a 0x17967b4805a8b5b))) (q (q (w 0x16a342cab500b5 0x25f402d46998dca 0x1b8e4e2805a8dab 0x16a372caf500b5) (w 0x7bc47e46f5922a 0x13d60f784f48e4f 0x16a3a5cb0300b5 0x15ec02d47619616)) (q (w 0x1dae62c805a8af7 0x16a1b8c37100b5 0x2402d47758f1a 0x936126805a8013) (w 0x16a0f7c1ef0f95 0x194402d400d801a 0x1bbe377805a8ca3 0x16a3c1c8bd00b5))))) (q (q (q (q (w 0x25bc02d4789911e 0x1e467b3805a8f1b 0x16a2f6c5ed00b5 0x29bc02d47959262) (w 0xde61bc805a8f6f 0x1a3a02dc64100b5 0x108c5808687118a 0x27f4732866f08ce)) (q (w 0x13a437f873c8c83 0xf4a3e5c5a30c3a 0x208a3ecc35906ba 0xc3440d8cef1c3e) (w 0x15143ec8b310856 0x181c47f87bb0f96 0x101c30e803f0d96 0x353445088108857))) (q (q (w 0x1f2e30e862f09da 0xd641ad81e30415 0xf4c19e8a110caa 0xf4c68182110c0e) (w 0x1cf42ac89470c0e 0x2084203842b0f96 0x846317861d007e 0x39843da883f0fad)) (q (w 0x20821acc21103d2 0x165c274435b98be 0x165e0f18f4a8857 0x165c40882b30755) (w 0xd0c1e485910e7a 0xe9c1d2860b0c3a 0xab457943ab9542 0x221447081e90fae)))) (q (q (q (w 0x18743a286a9007e 0x18c445042ad8d5a 0xab441786111062 0xab43dd8a7f0d52) (w 0x9ac0ea42ad9572 0xd6c05e82b30f7e 0xcd4156861d18f2 0x756354882f1062)) (q (w 0xd641e4c3ab0c19 0x23842298aa48b2f 0x18740ea86a9007e 0x1d1c1d58b7c8c17) (w 0x22a405f80bd06b2 0xfc4708e210c16 0x1d1435482ad03aa 0x165a0eac6ad0c3a))) (q (q (w 0x238413488a91e7e 0x204401f8e210d52 0x1ab430e874503aa 0xab41d88982855b) (w 0x3ab2156c61d007e 0x7421acc61d03aa 0x194c2bd40a18142 0x1cf4050860d09d2)) (q (w 0x9a430e8bc11baa 0x2abc1d88831066a 0x1ab43a283590c3e 0x20bc30e81d51022) (w 0xf22050c6a9055a 0x208413a861f0422 0xab4418882f0142 0x1d140ea881104d2))))))) (q (q (q (q (q (q (w 0x28630e86a90d5a 0xfc45f041d59456 0x8465cd88d30c8a 0x1cf2156c0a10c49) (w 0x208c40d8a39016a 0x75441082ad0802 0x1d7436581f50c3a 0x844417828d0f76)) (q (w 0x147a0eac0a11062 0x1eec0ea86111cfa 0x317a0eac28d0d96 0x754156c03f10f6) (w 0x756050861d051e 0x34c314840d18bd 0xd6630e803f1c42 0x204453f89890f75))) (q (q (w 0x187439e8687135a 0xeae05081d506b2 0x208a1b6c36d03e9 0x18a41288401016a) (w 0x1b2c1b6861101a6 0x20bc40d81f50eba 0xd641d588310422 0x2042108c0a103aa)) (q (w 0x1a1c67685a300e2 0x20c430e82110f76 0x2840ea835903ea 0x75632d88268143) (w 0x84605086a31271 0xd66050867713fd 0x2d0c0ea84531af9 0xd6420087a70f3e)))) (q (q (q (w 0xec4108828f0f66 0x2d4291882286b3 0x1a8c5a1881b03aa 0x1d741d8828f0142) (w 0x20bc00181f50422 0x94205ac3590006 0x1a8c05a835990f6 0x2aba05ac0a10cee)) (q (w 0x127c02d43438686 0x2d4484886908ae 0x1a8c33b8211051e 0x132c1f0405b8142) (w 0x15342ac86c08143 0x84635f8872816b 0x3cba1b6c0bd17e5 0xac3ce43ab817e))) (q (q (w 0xf864ea860c8793 0x2542206c96d0f65 0x3c1e444578c9a 0x148e620805a893f) (w 0x183430e864f1022 0x165e30e803f1c42 0x182e303800d13a9 0x165c3058ef900b5)) (q (w 0x187401f8e2108ae 0x9b479f83c888af 0x1d8222bc45704d6 0x1e0a2cbc3a5078e) (w 0x187401f865712ee 0x2ba4470462988ae 0x187401f805b0c52 0x1afc40d445788ae))))) (q (q (q (q (w 0xe8c1fe841a8c53 0x20444188bc31046 0x195622b805b0c3a 0x206c28b8f230ef9) (w 0xff41e188230616 0x7d42e588310c42 0x18860ae895c8787 0xf0c310851f0c49)) (q (w 0x20bc2e5844d093a 0x9d441881f50d96 0x16c32a8269155e 0x263c35b43c388ae) (w 0x1efc1368992893b 0x127430f890d13aa 0x288c2328c090cde 0x18861e1845708ba))) (q (q (w 0x265413583c70c19 0x3024337861f0c42 0x115c22e84651446 0x20421e3c49d0786) (w 0x1d843178649020a 0x191c4a841058c3a 0x3cfc14688af020a 0x2e6c24e861f0f2a)) (q (w 0x41622b83c3078e 0x41419e860707c1 0xf1c5cd861f0c46 0x41624e83c308ae) (w 0x188c082827319f1 0xf0c24e83c71736 0x1b6c417410588ae 0x115c387805a84e7)))) (q (q (q (w 0x24321e1c10513fa 0x115c34d897907e2 0x115c10e43c7820a 0x5cc718421d84f6) (w 0xf0c10e83cd078e 0x416082867700b6 0x5ce30e803f1306 0x381210ec4a10f65)) (q (w 0x187455788110a46 0x7560ea889e8787 0x3021e3c995130d 0x2dcc06f83c3020a) (w 0x111c0b18210879b 0xacc615421180b6 0x1a84034805b0422 0x1b2c0b9869b020a))) (q (q (w 0x222c0344457879a 0x115c453844d02c6 0x1a6c08286a100b6 0x3ab41e686cb02e6) (w 0x2d5436541738c3a 0x187462f835b0f76 0x5cc147828d00b6 0x2d543dd435b820a)) (q (w 0x5cc146805b0006 0x20845b087c6879b 0x5cc146805b079a 0xd6c08286a100d2) (w 0x87414d87aa879b 0x1e9436587b3088a 0x1a6c3508069079a 0x16c0b9828f06b6)))))) (q (q (q (q (q (w 0xae44264173820a 0x9441e180a9043b 0x1e4a1adc10502e6 0x89c2e2878516be) (w 0x3fc2118b010d1e 0x399432189fd07e2 0x317c3d9897902c6 0x4140b982510006)) (q (w 0x172c30e803f1c42 0x119a07fc35b00b6 0x263c73289fd05c6 0x2e4147810500b6) (w 0x8441478f5d0786 0x5cc128835b01fe 0x3fe30e803f020a 0xfc71081731259))) (q (q (w 0x8743d942118c3a 0xc1e182110152 0x876082817304a2 0x1ebc10e89090b51) (w 0xfc00180ff0422 0x4140b982510c3a 0x84670b881a81ff 0x7d40ae84470c51)) (q (w 0x1b2c082817304a2 0xee202dc0ff00b6 0xbda07fc39d015e 0x14a40b2410584be) (w 0x5ce22d8b3082cb 0x8763388e63043e 0x87e2c5846313ad 0x127a0f2c1e50a95)))) (q (q (q (w 0x1ec3e8435b8022 0x1e7c00183588787 0x220c2e581f50cee 0x9421acc6a10c1e) (w 0x19dc43d43cd90d2 0x96c3af44578d42 0xc5ba88e90802 0x1874045845704a2)) (q (w 0x220c6bb85cb03ea 0x96e1ac86a10c1e 0xd663cf800310c9 0x10063d98003114d) (w 0x15d42c2849306b5 0x1d8c10c87c50822 0x96c2e581f50d42 0x3bfc04544118c86))) (q (q (w 0x18746bb805b0552 0xaa612d85cb03ea 0x1a84154847f03a5 0x35dc528808a88af) (w 0xaa40e986ef0c3a 0x7542e581f50d42 0xd6a0e9c41108ae 0x19bc732845d0aea)) (q (w 0x74c32186a113fa 0x1e4a0e9c5cb03ea 0x1a843cf8d77078a 0x16a154c5cb03ea) (w 0x22c20683c58d66 0x1874154838f0f52 0x96c2e581f50c1e 0x19dc350809503a6))))) (q (q (q (q (w 0x1004741825a8553 0x172c0fa81d30552 0xadc02d438f8a9a 0x159c27481d48823) (w 0x111402d838f0cca 0x74c15484010822 0x9442e581f504b6 0x74e39786a10552)) (q (w 0x16a12dce211259 0xfc12d828f0bb2 0x74c30e85cb03ea 0x7a435987d684b7) (w 0x2e2c470861d007e 0x1ed471086270d5a 0x74c12d861d007e 0xaa62e581f500b6))) (q (q (w 0x96c0e9861d0559 0x10343ea42ad8d5a 0x172c15681f4871f 0x1cf40958874855b) (w 0xf1447086a7092a 0x1ed462f805b046e 0x7d401f82ad04b6 0x342c0e9861d0b96)) (q (w 0x74c15481f5007e 0x22a2095c5cb0c3a 0x293407341d3925e 0xaa631588cc84b7) (w 0x20c408a82930495 0x92e0f4812b01be 0x92c47086ab03fd 0x18ec07341d383a6)))) (q (q (q (w 0xec42e8041143e 0x7a43eb81930a52 0x4ac46f803510ea 0x38a01dc1e90fae) (w 0x207a064c0c90156 0x7a43eb85cb1e02 0x7fe01d88cd03a6 0x19942a6803b149d)) (q (w 0x7fc470844d0576 0x4cc093403b83a6 0x4ce01d862a824f 0x137400e87a1143d) (w 0xc6c180882883ff 0x22a406183a303fe 0xe0407380a90132 0x21d40208a590096))) (q (q (w 0x22dc09988cd0a52 0xa14253846d08de 0x18d421c8cbb0832 0x7a43eb885d0f1e) (w 0x12e09588df03a6 0xa4c4c7896b0061 0x22e445487831826 0x37c2e5804b11c2)) (q (w 0x4ac46f81e90fae 0x31422040318076 0x2e8c52c80e3108a 0x313441a80ab0192) (w 0x194446680350a52 0x1f5c3c788e10ade 0x1ce4361872d03d2 0x74c01d80310652)))))))) (q (q (q (q (q (q (q (w 0x21742e5812b11be 0x250409a8486806b 0x1cb443a804101ce 0x21740e980310d86) (w 0x7a43eb88a9006a 0x7a412d87d6806b 0x12c06780348097 0x11f40c68166806b)) (q (w 0xbe2025c4450a52 0x2d2c41a804b0166 0x2d9447084450956 0x169438480351172) (w 0x1f5c42e878f0062 0x4ac46f81d303d2 0x342415440318b96 0x1f5c45c88e1088a))) (q (q (w 0x172c0e9803b03d2 0x23342268d08806b 0x9ea025c1d30266 0x19cc062c609123a) (w 0x39e29a82a518d2 0x22a4073804b11c1 0x21d201ac03b006a 0xc422584ab06ee)) (q (w 0x292a018c1d3006a 0xd60c985670576 0x74c01881691061 0x17c423283228063) (w 0x19bc32286471212 0x8e43db403b854a 0x24242f887bb0646 0xbc4e886450c8e)))) (q (q (q (w 0xa9433783eb0076 0x17c45aa88d28097 0xbc4e886451212 0xa9433783eb0076) (w 0x3fc1b440e78096 0x1edc07d812905ea 0x1d743fc88271336 0x20b44698323102e)) (q (w 0xbc4e8804b01ce 0x242432386450076 0x17c4337843507d6 0x199201dc12b054a) (w 0x111402d82b70ac2 0x39e35188828097 0x277a099c2b70db9 0x4d44f94167844e))) (q (q (w 0x7fe2a6841c83a7 0x17b2125c05f0a71 0x2dac72a425b871a 0x391440442858a42) (w 0x2f40158f2e8553 0x2abc3ba802b817e 0xbe6015827a855b 0x1a7c461431b84d2)) (q (w 0x74e0e983e8878b 0x15dc12680530419 0x784087810b00e6 0x14e13882a10546) (w 0x165a085c00d05f1 0x7243a5410f8c0e 0xe9430541c98f12 0xa8e15b88ba84e3))))) (q (q (q (q (w 0x204a17cc2b3139d 0x1ecc45a840d944e 0x236c15a8cb88823 0x16c0f487d70256) (w 0x346a20ec8df1062 0x3d843da443988a6 0x3d9220ec8df083a 0x1bbc01d4457822a)) (q (w 0x11be231879088cf 0x116c0068e2b155d 0x604418447f84d2 0x233420e852911c2) (w 0x1e3c42e81e90fae 0xaa243c8e108a6 0x9ec1498495931e 0x121c4548457093b))) (q (q (w 0x187408a881504d2 0x10740f488e11062 0x121e5da886888af 0x279224fccd51151) (w 0x230c67c85850aea 0x11845da84091212 0x236a250c5cb1882 0x20542508523987e)) (q (w 0x115c45480bf093e 0x1f5a250c1e90fae 0xea291c1e90a46 0x11445da854d07ee) (w 0x205429185cb1882 0x115c1d9885d0f1e 0x107446688750942 0x19bc7ac86aa87ef)))) (q (q (q (w 0x21743c784510a9a 0xecc43a841d119a 0x131c0fd452388ae 0x331476c453995aa) (w 0x38f472a41fb83f6 0x153423f86728adf 0x91479685390ade 0xecc1fb852311b6)) (q (w 0x2334294861d0942 0x1f5c20e845710ea 0x2a465f43f783d2 0xfdc3da870708af) (w 0x10740f487d70c3a 0x19421fbc83110ea 0x20c400188a91a22 0x1ed401888db07ee))) (q (q (w 0x1e3438c8814883b 0x1f5c2bf86ab1daa 0x12860f4883107ee 0xfdc192847f0d09) (w 0x30f440a89eb083a 0x1f5c25088db048a 0x88220ec1e91062 0x1f5c1fb81631e2a)) (q (w 0x107620e81e91062 0x2fc204846110f9 0x26ec4f4880088ff 0x1ed424f82b90c56) (w 0x45446d88150062 0xfdc42e878f0f0e 0x238441881e90fae 0x2f5435a4031883a)))))) (q (q (q (q (q (w 0xfde1bb871c83d3 0xfc40d85170a3d 0xfc19a441d8c3a 0x19ba24fc0310c3a) (w 0x118c22d8c091446 0xca437c44a19736 0x147e2c480308653 0xf0a291c40f08a1)) (q (w 0x12e3e9812b0096 0xc471080e70f25 0x39e3e9803f0006 0xb7a24fc62d093d) (w 0x15be1eb853996fa 0x1eea2bbc08b0061 0x162630e8031007e 0x18742c4808b0f75))) (q (q (w 0x15dc3dd408b9e7e 0x19022bbc61d115e 0x39c09589d10d36 0x187401f8e210062) (w 0x162604587c70f76 0x39c2c4804b0fa9 0x22c3e3861d0f76 0x12c14785768097)) (q (w 0x22e1b6873a8097 0x20aa2c4c3810611 0x13022bec2370afa 0x103c69144c18806) (w 0x275c2748435115a 0x1dcc09588b30aea 0x1aac23387c507b6 0x118c5fc440f8c86)))) (q (q (q (w 0x26ac24d459788b6 0x165a2d4c6430322 0xf6c3e285a9081e 0x179a207c6ab0c86) (w 0x126c2ba86ab095e 0xe342f345a98aea 0xf6c2d48bf90b0a 0x16a624586ab0c86)) (q (w 0x103a2e2c6131045 0x190c1ed88670b52 0x1aac72443db8d56 0xbb4013440f8c86) (w 0x17661ac881a8b53 0x1aac080821f02e5 0x2cc2080c40f0c86 0x37440b9c45b08c6))) (q (q (w 0x17ba2f6c40f043f 0x13144e480910d16 0x13a2048c6430d56 0x146c3358eb9148a) (w 0x116c231859716a6 0x204201808f0122 0x4ac2e585ed0006 0x190c35587c5081e)) (q (w 0x24632186ab079a 0x17b632186ab0799 0x9a41bc81eb1e95 0x246c00780110c86) (w 0x5bc26289f908c6 0x103c2f680030102 0x7ae04880650d56 0x206c13f80370389))))) (q (q (q (q (w 0x33c1ed859b09f6 0x1d405980e301d2 0x209c28784cb102e 0x190c35587c50202) (w 0x9fe1b0812b105a 0x5bc13f88691041 0x7ac0b984c50296 0x190c355840f0122)) (q (w 0x132c427881a8123 0x20b408088271046 0x190c35587c50256 0x12ec6e841018b36) (w 0x15c6f9803a83d7 0x28d45f58259012e 0x2d4c007835b0952 0x7ac26289f908c6))) (q (q (w 0x1f14207812b00c6 0x1aac34a81010b36 0xee3218091080a 0x213c48b84cb1d71) (w 0x165c5a9835b011e 0x103c26289f908c6 0x190c35587c50256 0x2aec219835a80af)) (q (w 0x15c25d89df0272 0x16fc080803b00e6 0x1a4c34a86030b36 0x190c3558091080a) (w 0x16a475c403b881e 0x12dc6e8405796a6 0x12b424d403b8076 0x15c3af40918076)))) (q (q (q (w 0xb842048ae1127e 0x440078bf906b6 0x2442c282a51536 0x123c24584ad0322) (w 0x1aac09585cb0076 0x39e201dc40f0c86 0x1f142458011001e 0x161420786430d56)) (q (w 0x25e22d8dd08123 0x16142bf840f1d72 0x348c04780808203 0x122c37682510006) (w 0x1dc2047c6430d56 0x3c570802d1a46 0xec207808f0022 0x4042c2857f0a9a))) (q (q (w 0xb6207821f0122 0x28460a408f8936 0xfbc2cb8ae10a36 0xb8416f81d10076) (w 0xf140268011001e 0x4ac04b8b53005a 0x190c35587c5081e 0x13a402b403b811e)) (q (w 0x1aac026812b08ce 0xec30b859715c2 0x2cc435587c5011e 0x25c321802d078a) (w 0x1a242f3403b881e 0xec257802d0d56 0x2842748eb880af 0x2fe40958b530a36))))))) (q (q (q (q (q (q (w 0x2b841e2804d091e 0x1aac321802d00ae 0x86420780970076 0x126c321802d0d56) (w 0xc3e3403b805a 0x118c24d40578f76 0x2842016c02d0076 0x3c9201dc4610812)) (q (w 0x14a4577408f8326 0x209c23b889e8123 0x277c20180f8812f 0x3e60cb86c68143) (w 0x132c287820f09be 0xc2a080c75d102e 0x140c03581398c32 0x6463558d2880d7))) (q (q (w 0x64446986ab0ce9 0x3720c8c02d0062 0x1f609d809b00fa 0xb401881f10321) (w 0xb422d8baa805b 0xe7454e402d8d56 0x172c39b8e5e81bb 0x41c194413b8256)) (q (w 0x41e14b829903be 0x28c20c8c401105d 0x4bc21941d188be 0x18f41a5412f8912) (w 0x15e401d41eb8c06 0x18aa01dc8c30b16 0x1d5441985cf056e 0xfc28e85330062)))) (q (q (q (w 0x14bc299886f0062 0x14cc4358031007e 0x7c6018803f0a52 0x21ca10cc4351dd5) (w 0xc3c46c421f805a 0x14cc40d4259948a 0x4ac20f427f83e2 0x172c5e442979cce)) (q (w 0x152a13fc27f03e2 0x7c45ce4299830a 0x7c613f81f11056 0x1db213fcb9d1055) (w 0x8c438e430f996e 0x297c43843298596 0x21c21a5c8dd08a6 0x32dc13a43619afa))) (q (q (w 0xc3c11181b286f3 0x3b5c05c81e30b2a 0xa2c1348aaf0c9e 0x88e1bc87370062) (w 0x26741118a7f1021 0x35a4416422386f2 0x18ac416899d0556 0x78c76b430f86f2)) (q (w 0x20421bccaaf0416 0xec40e58379061e 0x3b5c0f182a68397 0x20441348aaf045e) (w 0x303446e864d1216 0x18540e5854d04aa 0x1cdc018882d0446 0x237473a890a8397))))) (q (q (q (q (w 0xc3e43c869e8447 0xc446b822312f2 0x20b440881cb0e6e 0xd2c1d986e28447) (w 0x232439b80310152 0x72e1118f1f0396 0x584105808701f9 0x21e32781e30b2a)) (q (w 0x72c0438ed7155d 0x28a2043c7370062 0x20b415c88dd08a6 0x3b6207ec8dd010e) (w 0x3b5c0f181cf061e 0x20b404386e5155e 0xc41d986e311ae 0x20b477d80fd0e6e))) (q (q (w 0x72c34f80488397 0x21c07e83b30dca 0xf52024c7370062 0x21e1d2840908b2) (w 0x3f6448836d0fbd 0xc2024c049114a 0x1a9401841cb891e 0xb47a688a68447)) (q (w 0x18ac08d430f8026 0x9443528031061e 0x914504430f8026 0x20121a5c2cb126e) (w 0x229c128834b0556 0x2184378817c8697 0x1dbc1a5808517fe 0xa541288a090c7a)))) (q (q (q (w 0x3e0c2d0434b914e 0x28241a58b7104a2 0x19a41a5c251114e 0x18741288677114e) (w 0xd2c49b811b007e 0xde663e834b8556 0xde405c8b490101 0x19dc2dc84c7056a)) (q (w 0x229c128803f0c3a 0x2abc3b588d286f3 0xd2c40283790d0a 0x19dc2dc84c7114e) (w 0xde6128803f0c3a 0x234c22d81e71845 0x2dc21d9c2690d0a 0x131c1bc83b3056a))) (q (q (w 0x2014128861d0cee 0xfc2dc80130696 0xd142724379914e 0x6fc5c043b38682) (w 0x138c1788c32878b 0xecc5d28389099a 0x12ac362871f078a 0x19cc21a84a7194a)) (q (w 0x4c50482a502d2 0x91411b82310486 0x227c324883d0ede 0x7c401f83790236) (w 0x9a445382510cee 0x46a0f8c34b100a 0x7c4594438996fe 0x234a0f8c3790236)))))) (q (q (q (q (q (w 0x157433983798b5a 0xece32485dd0a9a 0x9421bcc3790d09 0x2ab45a343c59096) (w 0xecc44f8379078a 0x1f1c1a588050c92 0x229c016801303e2 0x135c1c443b3807e)) (q (w 0x131c12843898766 0xfc30e86770afe 0x140b484aa87b7 0xf6c74d8bb7086a) (w 0x229c1d98389113e 0x7c43e3834b100a 0x20141e28e9a8713 0x1c2a1d9c8a70696))) (q (q (w 0x229c01f83b30afe 0xfc1c480f30712 0xe264d7800481e7 0xde21d9c9170025) (w 0xecc2e5823f098e 0xfc30e867704a2 0x7c43e3834b100a 0x3cc01783b3914e)) (q (w 0x226c30c8956805f 0x15342ea85a3162e 0x234c290804d1d36 0xfc01680d508de) (w 0x8a42f2889f0c92 0x2abc0ad88a70152 0xecc08d834b100a 0xa9403343c581e6)))) (q (q (q (w 0x19dc0ad83c5098e 0x229c1a588050c92 0xecc08d803f0c3a 0xb2017c02f01e6) (w 0x3cc01781ef0656 0xb14029402f914e 0x1540f0806100c6 0x19cc106820906be)) (q (w 0x8e455782a51782 0x37c12884c70656 0x192401f861d0cee 0x1f1c453834b100a) (w 0xd2c402838903e2 0x11ba029c1f10f8e 0x201445380530c92 0x1fac3d140638696))) (q (q (w 0x137c0638177003e 0x17cc140828309c2 0x174c33d867d0bee 0x148420b80830ba2) (w 0x56c44f804d05a2 0x2edc00283790b5a 0xd2c402876f00c6 0x4c01781f10f8e)) (q (w 0xfc4538053005a 0x23dc60e8cd6805f 0x7bc594404d8502 0x2edc002802d005e) (w 0x229c0f887c700a6 0x172c358830e805f 0x187433b82510d5e 0x14e0178657007e))))) (q (q (q (q (w 0x14c0178b430efd 0xc457486a4805f 0x1e1a029c251005e 0x14c009883d0ede) (w 0x2a4c26781ac80a7 0xdfc089830509be 0x1bcc22085d106f6 0x17c38287110e66)) (q (w 0xb4414086c50d92 0x289c12f8d5518ae 0x20143b78a1d16c2 0xc4128869f02d2) (w 0xb42031c521005e 0x19cc21a84ab0ba6 0x94434f81690c86 0x18c2a6802f0062))) (q (q (w 0x7fc50e4063914e 0x5c272406782d6 0xdfc2e9836b0226 0x23ac38287330882) (w 0x38c36286c9019e 0x2abc05487cf01d2 0x1dbc5af82d1046a 0xbc290806702d2)) (q (w 0x199c453801300c6 0x18e453802f0062 0x18c033c69d04a1 0xbc0188053114e) (w 0x16c4524053913e 0x14e2c9805300c7 0x94434e8c890d49 0x229a041c02f0062)))) (q (q (q (w 0x4c41e876f0f0e 0x1a7a079c0630106 0xc412282511a5a 0x20c00980f3005e) (w 0x14e02987c700c6 0x18e0298425113d 0x1c143a181130639 0x55c6aa86c500be)) (q (w 0x2d1c1bf838506f6 0x1dbc128869f02d2 0x8fc290802f0062 0x164c029889f0aba) (w 0x229a02fc0630f8e 0x17e029805f1656 0x4c01780670061 0x18cc154406380be))) (q (q (w 0x1a94033c65f1ae2 0x229c15b856704a2 0xc441e876f00c6 0x4c44f8053005e) (w 0x1a34351405f80be 0x229409588a304a2 0xc444f805300be 0x112017cb43005e)) (q (w 0x11629082f50f42 0x132c6eb84f306c5 0x6dc29081750eea 0x17e19884e680a7) (w 0x18e7228d710651 0xc2041c4a30615 0x11943c840f38d3e 0x1ec409587ae8237))))))))) (q (q (q (q (q (q (q (q (w 0x7be245803082d7 0x18e6d98cf300c5 0x7c6438812b10dd 0x3520ffc6031a69) (w 0x10241d740d5805a 0x1f5408a87b8846b 0x12bc2598ce28553 0xae433242c58c06)) (q (w 0xbc410430f886a 0xca66ec802e863b 0xa5a198c477005d 0x16c024434b995e) (w 0xd7e2ba863e8093 0x15da1b5c12b1d81 0x9a41384379851a 0x96626b825884e3))) (q (q (w 0x160a1bdc12b1d85 0x9bc00643858472 0x9be1d38372801b 0x11a00ac6050029) (w 0xe6c21b40478032 0x8ee292823a86e7 0x225a09bc4d1026d 0x107471042d785ae)) (q (w 0xe9e29687168713 0x8a01dc3250075 0x113c19f4023847a 0x876192821c867f) (w 0x125a1d7c05b0939 0xae407543b398ea 0xf16288847281d7 0xc21edc64f0061)))) (q (q (q (w 0x192c01844058c2e 0x10763268030881f 0xc220fc6150061 0x1a7401844258d36) (w 0x11063408030886f 0xc2239c5bb0061 0x16fc01844778b6e 0x122e34180308913)) (q (w 0xc2247c4930061 0xafc01842c18582 0x124e2e08030857f 0xc224bc6a30061) (w 0x1a5401844918922 0x127634880308937 0xc2253c6930061 0x19dc2e340318d1e))) (q (q (w 0x12ce33b85c8895b 0x1ac225bc6770c35 0x19dc26344bb8cee 0xd1e7c88346898f) (w 0x166c23984cb109d 0x138e244849c89a3 0x14041128dc50959 0x12b6308812b0a0e)) (q (w 0x139e01886df094d 0x206a279c2bb19b5 0x14b62ae851d94da 0x7d469388270e4e) (w 0x3dd413a452f80b6 0xcd41d8852f051a 0x10d45cd428d9c0a 0x142c0e5830a8a5f))))) (q (q (q (q (w 0x3702299c4930062 0x2df43b340e181c2 0x208c1858e1f12fe 0xc7424c83fd1036) (w 0x1eec0628e21051a 0x1b2a2a5c6cb01c2 0x7d4095857d1742 0x16c07087270f76)) (q (w 0x7d2070c81b0a96 0x152e365805b06ca 0x1eea2bac7850f76 0xff471c436586ca) (w 0x2ec428688228aef 0xc740fa8575061a 0x209c19a80e1051a 0xef41b245759036))) (q (q (w 0x16c146831d07fa 0x1b2c40d81f5104e 0x206c2a5882686cb 0x152c1bc8f108a97) (w 0xcd407083651046 0x208a1b2c5750d52 0xc3428b83890aee 0x15d4354881b06ca)) (q (w 0x384146831d03ea 0xa243fc4365866a 0x25fc2838f21033a 0x208c18585170c22) (w 0x12641fe84071036 0xc740fa86cb06ca 0x3ba2070c0e1051a 0x1eea144c3a30fb2)))) (q (q (q (w 0x1e6470f89671c4e 0xff4411881b0816 0x7d21b2c28d063a 0x2d6070882f016a) (w 0xde40c3c18704f1 0x1b9c28387bf017a 0xc2c095827f0f76 0xa3418e840b07fa)) (q (w 0x17521c4c3650c22 0x101c40d837f016a 0x14042cd838903ea 0xff418583650c22) (w 0x1c5205ac28d063a 0x3c8c2518b31084e 0xc741d180b504d2 0x6bc3fc4365851a))) (q (q (w 0xc2c1d181d106ca 0x209c3a98e61095a 0x2d4146831d166a 0x206c02d812b0afa) (w 0x206a0d7c6cb178a 0x20bc0fa856115aa 0x16c095857d01c2 0x2a456041af835e)) (q (w 0x9fc0d741d19046 0x15f464641af8256 0x7d428c805b0256 0x1b2c0d7881b0082) (w 0x38840128610835f 0x38441781f5035e 0x6744b3402580b6 0x2d41de81531036)))))) (q (q (q (q (q (w 0xcd44b288230d96 0x943dd828d063a 0x11e02380e8804b 0xa8205ac4591385) (w 0x79c19d86991dde 0x54e0e78ed881c3 0x131404484f1066d 0x2ea0d7c2a7085a)) (q (w 0x2ee1d183fb0396 0x137c00f82bb06c5 0x9841318dad1466 0x14844a485f70bf6) (w 0x11cc282401f8ab2 0x361c1438303033a 0x208c067881b0616 0x1fbc04c8282839f))) (q (q (w 0x139426f801b0bf6 0x1d74483833f0a26 0x9441685590a4e 0x20ba04cc82705da) (w 0xe4a0fac82b005a 0x19b451740898112 0xba41a6427f88ba 0x13e2b4844b009e)) (q (w 0x140209fc147027d 0x107c20e840f0e42 0x10742078eb8828f 0xcd61ad8b30851b) (w 0x127425781491205 0xbf20a4c41f0062 0xd361b784ed014a 0x11aa052c0a51685)))) (q (q (q (w 0x9f405f80f10ed2 0x177c1ae802d09b6 0x269a078c9df0bc2 0x11cc22c83658662) (w 0x3c40d881b30022 0xd742a68435005a 0x1f52078c5410a86 0x17343e041b18952)) (q (w 0x3bb425487cd0f92 0x9441b284730d2e 0xb42cd84090806 0x2cc408a8d668367) (w 0x6cc000842316ae 0xd742a68435005a 0x15042f085430bbe 0x3c40e6812b1622))) (q (q (w 0x6c2078c5e313be 0x16f424481cd15fa 0x4ac58880f1044a 0x166c2a68435005a) (w 0xc41640f18bc6 0x89609585cb02d6 0xcc43c986ff08e5 0x11ca1b2c59b0006)) (q (w 0x1eec41784a915fa 0x9440ea822506ca 0x10d4016833508b2 0x177c2cd835d0a9a) (w 0xd9607885410a86 0x20bc57e8a4908e5 0xd621c4c2250b36 0x100415c83bd9d16))))) (q (q (q (q (w 0x116412881d50712 0xd940e6819d066a 0x153421a802d01e2 0x178c2a185df06ba) (w 0x24843fc40f18a82 0xb41a680f086cb 0xdba1a6c35d0a86 0xb41ae80f11182)) (q (w 0x391c17140f18a86 0x3c419a8b730182 0x3c62a1835d069a 0x36d21a6c54d061d) (w 0x6441a687990166 0xb419a845904a2 0x177c1ae854d086a 0x59c000434d8a86))) (q (q (w 0x15043fc81b31b92 0x153415d82b30572 0x10a433285e10bbe 0xb42358423084e) (w 0xa2c1ae854d086a 0x22ca0d9c34d01e2 0x21c441b840309fe 0x11cc4ef81a70002)) (q (w 0x2d4c39b84230912 0xd7409581b3133a 0x17842a185df0b36 0xf2a0d9c0f1069a) (w 0x102405f8011001e 0xca4239438988b2 0x6cc41788dd0362 0x4ac1a6828b0712)))) (q (q (q (w 0x150c2cd835d005a 0x3d443940f181e2 0x2d0a07ac7d51196 0xb41ae836f08b2) (w 0x12411241b38676 0x4ac22c88a50366 0xd3609587368367 0xdec41682b71225)) (q (w 0xb409588dd0366 0xf2e408854d086a 0xc0c4e98d8702d5 0xff45ec88a487fb) (w 0x132c4598a510fa6 0x172c20f84050a22 0x20b41b588c90a9a 0xd341e5826906f6))) (q (q (w 0xff609588710366 0x10d445282ed1b2d 0x4ac46e882d056e 0xd2e1a580348803) (w 0x1f4c4e98b1502d5 0x100430683970696 0xc423681cb1166 0xf2c134887107fa)) (q (w 0x15142a188c9069a 0x6cc1bd8b5306d6 0x4ac2e588dd0276 0xd742a68435005a) (w 0x72c20285b28277 0x247c1d0874e8367 0x85c2d881970e7e 0xc0c4278a2102ee))))))) (q (q (q (q (q (q (w 0x132c0d988b50dfa 0x21cc3ea8149061a 0xb42e5878b10b2 0xd2e111813b0a9a) (w 0xc0c17481d3053d 0xd3615d894a83a7 0x14d42a285430696 0xd2e016835d06de)) (q (w 0x10d41a58d131195 0x2cc21a5c02d0a9a 0x11cc0a4436b8572 0x18cc31a84df03a6) (w 0x198c31785f30bea 0xb543c0852706d6 0x3c5708beb0366 0x166475c87210022))) (q (q (w 0x153421a834b060e 0x116409d822306ba 0xc1c1b5894a8023 0x74e1a6845906ba) (w 0xb560e584050061 0x249427283131585 0xc40ce846d0386 0x22d4493841f0a66)) (q (w 0x15142a1819305aa 0x21cc5ab85991196 0x11640088caf03a6 0xb4111835d0a9a) (w 0xbb466140118276 0x21cc46588a70a4e 0x10d466182508387 0xbb412841d38a9a)))) (q (q (q (w 0x74e008822303a6 0x94620e840f15c1 0x132c2ff8aaf0ffd 0x15340e18ae10a3e) (w 0x10d454280a90732 0x3c416a886710ca 0x74c111835d04a2 0x74e09d802d0022)) (q (w 0xd740e9833b08d5 0x1f020e9c02d0022 0x32bc23981470292 0xd740e98e690a4e) (w 0x209a0e9c2230276 0x1f3475c83071b1a 0x88c1ae81490a3e 0x247c535865c8293))) (q (q (w 0x3c4c13382810352 0xb9c0a4830307d2 0x2a141cc8ae3003a 0x153421a82d5115a) (w 0x4ec424877b0446 0x10d42a6813b0386 0x4444f886b005a 0x3c41ae81d3051a)) (q (w 0x441a685408023 0x96422c88a68293 0x4401685cb0292 0x99c29d89f28293) (w 0x10bc56b884f026a 0x74057829f05ce 0x2a141cc8ae30606 0x1e2c42c8873116a))))) (q (q (q (q (w 0x109c28f82d51a26 0x153421a802d082e 0x3c400885410446 0x2cc200ec13b0292) (w 0x2d5c2a0894b056e 0x15cc1ae801d005a 0x51406d40118022 0xfbc1fc84030936)) (q (w 0x3c39081cb080a 0x764f58826801f 0x181c20e840f001d 0xc01740db85aa) (w 0x20ba09ac00501e3 0x1164008802d0652 0x442a6843515fa 0x5267408010828b))) (q (q (w 0x4e628281390ef1 0x2fc01580150315 0x62e1fd83a307ae 0x22d20e9c0230595) (w 0x137c17281d30316 0x149c09c830d0996 0x1b5a09cc02d10e6 0xb347c2822d025a)) (q (w 0x67415a804d0596 0x1e2c41782b50272 0xb4439852710b2 0x442a684350386) (w 0x964465813b0b32 0x2d5c2a385430b96 0xb41ae81450292 0x17a425e85ea8023)))) (q (q (q (w 0x2d5c2da8e770022 0x20bc016845f08b2 0xad4417404d805a 0xed2026c02d009a) (w 0xefc1cd839d01f2 0x70c29382ed076e 0x21643c5843510e6 0x229c09588dd09ae)) (q (w 0xbf2026c02d009a 0x16bc465413987a2 0x125413e413b807e 0xbc401b83a6828b) (w 0x17dc0a181c507f6 0xfc2868085116a 0xba45dc414390b2 0x315c06686e10612))) (q (q (w 0x104431e8f0d144e 0x19f40a182ad1026 0x21643c5823f137e 0xa2c3d984d510e6) (w 0xfb41414143807e 0x13846d682f1099e 0x7dc11e81fd09ca 0x62e1568b6e8293)) (q (w 0x3a407181750659 0x2aa20e1c0a90056 0x1c4066880d09ee 0x204c2088c571d1a) (w 0x5240c581c3155e 0xa2c3d984d50286 0x21643c582cd028a 0x1eca0a1c873036e)))))) (q (q (q (q (q (w 0x4ec0a1814982b6 0x77a0c5c3311196 0x5f40d4853f033e 0x5f6746852b00e2) (w 0x1bdc0be8e5d1025 0x4b426986d70de2 0x62c14580bf09aa 0xcc40a182c700fe)) (q (w 0x4ec0db88cb0f16 0xa2c0a4407f90e6 0xcc403f82d1028a 0xf9412988b480ff) (w 0xcc2096c331017e 0x2a420a1c12d0b56 0x3441f183d70072 0x2c7c74681eb0902))) (q (q (w 0x6d455788131e1a 0x10240a188b50616 0x216419880bf025a 0x4ec03f87d51196) (w 0x1ecc22b8c288073 0xfc03f87d50072 0x1fe55788128073 0x21ca068c5950055)) (q (w 0xa9426340398072 0xad403c880c825b 0x2aba09dc16905a2 0x115c00240d181a2) (w 0xcdc1914143817e 0x37cc150859503ce 0xcc20a2c2690c92 0x50c43741498636)))) (q (q (q (w 0x56c3398b5f054a 0x2244006800508ba 0x19241988149132a 0xf0a0a4c9eb0072) (w 0xcac165802d047e 0x1174085417d856a 0x5f413482a51d36 0xe432483310292)) (q (w 0x34cc1f883228217 0x62e324811b1daa 0x81c02a806503d9 0x78c5d482d10452) (w 0x14030832302b6 0x84c4af826f07e2 0x42c0c584c708c2 0x5f4138811b028a))) (q (q (w 0x187432482690292 0x15601c8331007e 0x6ec1758cd71291 0x1ffc3fd88070e06) (w 0x35544df8c310dae 0x56c094867d14f2 0xfec21980050222 0x9bc67184b50812)) (q (w 0x105c32383a51a66 0xf0c01f8db7065e 0x84a030c33108c2 0x9ea085c64507e2) (w 0x35543ff87fb0386 0x257c002815b14f2 0x42c191811b0c12 0x1861e1833100c2))))) (q (q (q (q (w 0x1842638c4119e9 0x18601f861d0662 0x1e406584d51019 0xb34168875902fe) (w 0x172c01681631882 0x3e82030c17d00c2 0x1ffc62082ab005a 0x56c53c8b6680f3)) (q (w 0x11841ea8409000a 0x6dc1324005805a 0x201c1ff8d048217 0x3104085808d07ca) (w 0x1e40a18aa1000a 0xe4198805500c2 0x3a6c096818a800b 0x1561a082d68073))) (q (q (w 0xa82030c3fb0511 0xa64285407983c2 0x42e20f8493081e 0x203a094c09d0785) (w 0x9ac1e4412d822a 0x13a0a2c0df04da 0xf6c068404f86ee 0xe7407c8e5681a3)) (q (w 0x149c21f8a630776 0x21cc465852305da 0x2a442c878b014a 0x29614580bf114e) (w 0x111c43985231c7d 0x229c42c878b014a 0x95c03940a5817e 0x52621b846681f3)))) (q (q (q (w 0x9ea0bfcaaf1015 0x67e3d5818b828a 0x1f341228c3d02fd 0x52446383c70516) (w 0x5fe0cf88cb000a 0x1654153848b045d 0x72475c8d3303c6 0x9ac4c78d6d0f9a)) (q (w 0x14062811b0056 0x16c0bf80bf1196 0x67c53c880a833f 0x67e0bf80bf0f56) (w 0x78c0a98d2d01e5 0x91461e880b001a 0x1d244c7828b0f9a 0x5fc0cf81d50172))) (q (q (w 0x140628149118e 0xafc03c40b99196 0x1dec3c3407987b6 0x3e20a9c0b91092) (w 0x147c24e8eb90582 0xf6c239841f06e2 0x17dc4a940f98446 0xb340b180f91486)) (q (w 0x202c1348079118e 0x2e40178153022a 0x2a44264097812e 0x1f3407cc28b04fa) (w 0x2e401781d5012e 0xcf2017c0b90572 0x197c21a854d02c2 0x241204bc2710cc2)))))))) (q (q (q (q (q (q (w 0x9c41d780bf15d2 0x2e408a880b04d2 0x29d43d54153805e 0x2e415c802f19aa) (w 0xae40f481f2805f 0x6dc05c88490ef6 0xbe017880b02a6 0xbc424877b048d)) (q (w 0x2fc4c240b99196 0xbc00e817c82a7 0x1dc092401d8172 0x56437480e90212) (w 0x841dc8bfd0db2 0x2bf42a8855f1cda 0x31e431884530166 0x1de1348078805f))) (q (q (w 0x2e62cd84a908e5 0x42605f84091f31 0x124a00ec01d104d 0x138a092c59b0952) (w 0x1ca0bfc3db057e 0x127a0cfc2270582 0x26440d41bb851e 0x6620e2c82b0133)) (q (w 0x6c26786bb0dd6 0x395c27284df1946 0x378200dc2ed0a4e 0x74e3e0819985da) (w 0x13020eac0251059 0x10d418583750396 0x6741db85070eae 0x298c0e0841f076a)))) (q (q (q (w 0x67617685291e4a 0xb541ba859b0f59 0x3d2000c1cb0002 0x2d5a07ac01d0aba) (w 0x72c0f7830b0e26 0x88c01684c306ce 0x16040e041e1883e 0x11cc0f084030616)) (q (w 0x21cc047804d083e 0x23e01681930a52 0x706001805b0f61 0x1244162817f00e5) (w 0xd9c26484c30722 0x320c57141e18446 0x2043d941e79046 0x7b624b887a83d7))) (q (q (w 0x7de06280f310d1 0x129a0fec04b0fa5 0x72c16a84c302ce 0x2bea0b3c0f3018a) (w 0x1074235835108f6 0x71405c82d50936 0x72c18e865703aa 0x114c00e81e70806)) (q (w 0x122406d4207863a 0x130c4ef81c5071a 0x79c0e58403097e 0xc74229801d040e) (w 0x36c11181c481b7 0x49416a40db863a 0x6cc22f8721081e 0x2fc04381d50436))))) (q (q (q (q (w 0x71615987f8824b 0x742ac8aaf06c9 0xc2c0da810a83cf 0x44103c8231036) (w 0x117c1c481e71056 0x36c09280bf086a 0x102408f4011803a 0x21f2008c0db0022)) (q (w 0x88c41581e7086a 0x36c20480bf0022 0xee40618a048023 0x11f440d40db81c6) (w 0x114c40b875d024b 0x1b603687f883cf 0x20ac2ac80251936 0x8fe00e8011045f))) (q (q (w 0x60c0548e5d0ff1 0x33c40b80411582 0xa4c0678e4f1036 0x444118799004a) (w 0x103c23b82d48307 0x130c02e817084a3 0xcd420e8459027e 0xe8c1fd867904a2)) (q (w 0x60c02ec1cb0176 0x1e640f3831d047e 0x8ba09fc01d0022 0x74008813f0446) (w 0x15740c9851c8023 0xb441580f30942 0x20bc06280f3079a 0xa6a008c01d0022)))) (q (q (q (w 0xd4024413f88a6 0xd600e829708a6 0x3a2c3b288330301 0xd415c84530a52) (w 0xd600e831d0022 0xb446b8f2d10e1 0x7418e804911ba 0x2b8a0b8c0350376)) (q (w 0x60e1768a610242 0x60c45a81fb100d 0x8be22d89f483cf 0x21cc3ff8ed91daa) (w 0x201a0f3c2ab03ce 0x30e445a81fb187a 0x8bc33841fb848a 0x21cc117c0c50cde))) (q (q (w 0x79c0fd8af2847f 0x79e4f5801d047e 0xf6c03b89df0001 0x1522000c4031026) (w 0xc422d83f119d2 0x31423781670cde 0x101415a82ab0002 0x79c5b884030396)) (q (w 0x60c4394001803a 0x6fc1c5831e8063 0x247c39182c90486 0x2dc08e84d9031a) (w 0x29845718349015e 0x3e1c42c878b05da 0x21cc29480310732 0x96a08ec01d116a)))))) (q (q (q (q (w 0xfcc2cc800f01b2 0x101416a8607083a 0x36612884030396 0x6fe2cd81b108e5) (w 0xfcc04d80ed04ed 0x18243038237011e 0x100c0df82d501b2 0x4c08e84050396)) (q (w 0xd40b8800101aa 0x618e8011003a 0xd60dd813f11b9 0xecc48f812101b9) (w 0x277c0ce8195031a 0xaac409826900f2 0xbb41a48857048a 0xd4228855b0a9e))) (q (q (w 0x2dc43c5887310b2 0x3d4034801d027e 0x88c0348035027e 0xc74008800101e6) (w 0x114c1de4001803a 0x7401ac1eb0572 0x4418e80030002 0x1a622f83888003)) (q (w 0x3bf203cc45510a5 0x1d6438e408f829e 0x1e404781150ff6 0x36cc66a8ea50462) (w 0x7415c8cad1a3e 0x8d203cc0010022 0x64c2ae84611b9e 0x14940dd804911ba)))) (q (q (q (w 0x23e0008079003a 0x23c0dd8c2111b9 0x118403f408f80f2 0x2fc2048c3d10fa) (w 0x88c2f4407f848a 0x6d420f88868137 0x19e411f830b16ae 0x22d404d80fb0922)) (q (w 0x102400e859901b2 0x2e411180bf010e 0x3562eb88b48137 0x1340bf89df03c1) (w 0x102400e80d5083e 0x13443e40d58446 0x354409825f1486 0x1fc46c80bf0812))) (q (w 0x19e4007404d803a 0x1340e583a304a2 0x236411180b90136 0x1fc05f80870812) (w 0x440008079011e 0x1f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8412670153099991318569),(1,5704785945),(2,125352849408065),(3,14942159955973048942596),(4,1031441426817392684),(5,563009332753834004),(6,1126019766160744492),(7,76170739107708108056297513),(8,8412471971624629305385),(9,131955623403632),(10,972895730301034648),(13,20106764186575138860952819014840975400),(14,1867876),(15,2535600816101846903285549663199238),(16,68725584338964),(17,299612623073551259420284297261),(18,2039872),(19,299612623073551259420485754925),(20,57179973951495),(21,117108861214785),(22,16980516960),(23,38388006967736395251261446),(24,9297717515034584326205),(26,64078676704690098590457880),(28,626472621396745288073482084396),(29,77380587539281739945025632),(31,8523808833),(33,9740061028098951421956),(34,197559307181005393682136988097306880407536928968294416),(35,1703910595355922277320429796491280),(36,10268639276),(37,16711483432),(39,454916893846347821),(41,254559293704605308059287996146083241803782),(42,32039855012067844601454596),(43,116559507161113),(44,4169432591649823121453),(45,2039852),(46,77380144754370823259668576),(47,132506520821965),(48,8744783632614077145184),(49,2535551293663280838448387060793350),(51,2535568626033900356025784497184774),(52,1053963823135006816),(53,130853226438758),(54,1116985076765687866),(55,4612231016111485255740),(56,8523726907),(57,11678236816),(59,102816082280492),(60,68914970513162649977225257),(61,16107511920),(62,8117526747673720447072),(63,64380945156674041319792681),(64,139098422247448),(65,1126017018187104358),(66,69827176570983),(67,986405426651365472),(68,114912656466017),(69,117109263974440),(70,10201587736),(72,92367097765989),(73,1031393039849201684),(74,1153058408234655870),(75,534854479171053743589428789292),(76,1026889442101207104),(78,508942495980560409),(79,1126035160867233955),(80,64986551989824697419333728),(81,10403119255),(82,76168562324351216761380909),(83,7933059316282608001171),(90,986407079945338976),(93,968391027940376672),(98,16980598910),(100,47830903496723),(101,69825498177561),(102,968391026396627003),(104,7859168762142262829100),(105,9445854497300731592800),(107,508960090381426713),(109,4990022473165680406652646678798356),(112,9224430485583491645484),(115,6198646493503956721704),(117,37783101124391132689842182),(119,1135039063399366875),(120,14227611673),(121,141304223744096),(124,761192458054443068),(126,136353737285752),(127,6174711827),(128,4624689002255654421427443613409298),(130,53332488445983),(131,20272877059324789600124467958000222242),(132,1026937825378115680),(133,8707921657566266900582),(134,69825498677279),(135,9335011884027079729196),(137,97926090784102505085403161),(138,8389140539),(141,1139548158974074924),(143,120960776315033),(146,2535551292152824544710700206071814),(147,3505295738158029463564),(148,8854729921794977103897),(149,2040049),(150,1080966173539827777),(151,619036518643415742070060679264),(152,1080956273908129837),(153,4612154448318334083113),(154,116558434132033),(155,4501492001575671291949),(156,121509726691477),(157,2271870055623903729957714333474822),(158,105015844126881),(159,563012082606972993),(160,49266162326693196828114948),(161,7858984081568635035689),(162,12013019161),(163,1130534362044940390),(164,139104395182124),(169,1026939476591845529),(170,1159770792012583116164430163819903608632320006),(171,53330676416543),(176,1062952328209129516),(178,170161290082639321332046295835908593729540),(179,626472016933849006952684699744),(181,83570937692184),(182,88521357598816),(183,88520954880096),(185,1139539363417030720),(188,119988322760644801400455172),(189,7449493551),(190,139092583358504),(192,2535558722513401691111791220039686),(193,454911396825079869),(194,11476992167),(195,101166278148160),(196,9224480051020600803506),(197,9932644377),(200,138552693424252),(204,37782769240634789804384301),(205,1393944955634237999951901235275096629882961924),(207,1076465326852538494),(209,69826572050473),(214,10847144907794660253730),(215,2854835704337052895411799919908648310341894188),(216,9297915686064854253671),(217,968391031161602144),(221,16711360608),(222,122060287959219),(224,684613119762767916),(225,527407491915874550118000885785),(226,102262970515517),(227,36574175462412935766548486),(228,76473228893603737730572332),(229,122609975935072),(231,1085485166396702745),(232,963852238168727560),(233,415985635969128407155373088808),(234,983104),(235,508966138500743215),(236,2576128485924116453095132333391876),(237,18611443541021799205431631442608496683),(238,50583642480660),(241,102815814148140),(242,9224444023324233981996),(244,4612194961473527054342),(245,83571205996568),(246,136903492878432),(247,122610244370528),(248,8053981256),(249,4612190457323741052934),(250,68177237901376),(251,139102516133984),(254,11275272232),(255,1112510068736827545),(258,74357129229057803179745432),(259,584378730830564986777498026025),(260,129754184630316),(261,129753781731372),(262,129754184384556),(263,8412260289795880124452),(264,454916894383144985),(265,1139548160517644384),(266,571990141984718895),(268,121504558719041),(269,120960709206169),(270,1153060608196476992),(271,132499473432648),(272,16980418604),(273,141303418437728),(274,132501352677461),(277,22541666254865),(279,9445872445720690753580),(282,990909029164458080),(284,132503030800428),(285,508962288599146537),(287,9445300487468503072812),(291,562986241667473414),(292,4169459613797343404077),(293,311994441502579271313374969862),(294,97318121750572),(295,15771910290),(298,139104127590444),(312,117112149860396),(313,1134969235014418457),(319,5192923331760650390116294959341604),(322,55615052323304918047432777),(337,563005484933062701),(338,139104396091436),(340,1135009371953569832),(342,7859155241446165454892),(344,68727060521005),(352,105015911112830),(353,2068969205491009173372146391498756),(359,53330676416557),(362,9445858996502446194784),(367,13221773458),(368,13355991186),(369,14698168466),(375,34155991781794751376367636),(378,3837377681477190623237),(379,53332488372255),(380,8389361723),(383,684615867199496216),(386,179226167279687),(389,1753287),(390,1630311),(391,121504424362049),(392,38387564223371075929284681),(395,36574175462419535453593641),(398,1736788),(400,8855504637150434525229),(401,1139539363216588927),(402,16980599013),(403,1134990673343651864),(405,6510092333),(408,125358553686081),(409,1135039055009423392),(410,128657491853464),(412,4169450606599229251601),(415,68726255427661),(417,9224480039473648124066),(419,2190757759553886812725167910141992),(420,6107603012),(425,1153054011731583152),(428,116558433681473),(429,1053962173263577153),(431,1139543212647858278),(432,9150125548046733992021),(433,163421384845592134983488684036),(436,21103461990243012048656707260688416772),(438,1745043),(441,53332421550148),(444,136901614043176),(446,990909026882715794),(449,130855172096039),(450,9445818459157528125484),(451,12396644407632368042000),(455,9298122875839049597031),(457,114912656490593),(458,633897843854618836906311549024),(463,132506520682540),(469,117108861214744),(470,9224371956933029175443),(471,7859114708503118749740),(473,262471096758640558237613604868),(474,3837377677628765667349),(480,2292169807874229032283523499892742),(481,16107044904),(482,152464114740862864150921849397548233015312),(484,89070643593281),(487,572025879736918081),(493,16845856894),(494,53332622876703),(495,62129387135023),(496,1126035161068486818),(498,8523620439),(499,4464575990481239482406),(501,140754468773932),(504,139104127639596),(506,1080956276055744557),(507,17614238560735380040744109782501294086),(509,119311441764448),(513,119311441272928),(514,16577650814),(516,119311307055200),(518,1135009369000960025),(519,16846250110),(520,1135024766325031036),(521,1117012018962038881),(522,1117012018827821153),(524,53332421509152),(525,972895731105914939),(526,16846119038),(527,16576921702),(528,50033483800596),(530,141304224751742),(533,125908712448044),(536,2435235952649341894660),(539,141304224686206),(540,68727060733997),(542,9224362946984592326752),(544,141304090452094),(552,36573990994972750306099206),(556,121510733455456),(557,139103053766752),(560,139103053717600),(561,139103053652064),(564,1135028616763637857),(567,1139548158436311084),(569,132507191197798),(570,1139548160853319900),(572,508960088569380905),(575,139102516355168),(577,12913153249393756520478),(578,68723839180825),(579,9335178518310320734304),(580,132507191599230),(582,135254628802747),(583,122610245099646),(585,131407411134566),(587,141303955308640),(592,1153060599270735916),(593,1126018118638256230),(594,9298240007368015970349),(595,9445859000900962992254),(600,141302211256416),(601,1076488965479981159),(602,141302211223648),(603,1117028511636250727),(604,141302077005920),(605,1157563659343356001),(609,9445732885817342558304),(611,1157561459783229537),(616,72846598742968721222590537),(617,1783450743219552262),(627,633900867054719691905198702695),(633,68725181358105),(634,138550947848237),(640,135255903748198),(641,1108016361559580774),(644,959350841658843200),(649,68725584339012),(655,77380476912861037133086816),(657,299612018278591051579737350150),(661,69823015378986),(662,4169419070954262601764),(663,1153060599069409324),(664,4464575992128761897005),(667,277332120513260106701752254508),(668,1126035160867315858),(670,311989605208932944843932565510),(672,132507057823788),(694,4464566983281044987909),(695,75566940496893220112990354),(696,19948973277232295229587460),(701,1067479020398444588),(702,131944684036137),(707,963832448436019245),(708,11602029756485432190695307541506420752190298857478),(710,125908377247788),(711,508963387439702057),(712,1031444174589943852),(722,1783483732595408962),(737,68726255214637),(738,117661972496470),(743,4686036000755170156604),(748,14228324424),(767,68726054076475),(776,16712130662),(780,16577650790),(789,16175112236),(812,1153060607123480672),(830,8523751531),(831,4464621031975742414896),(860,207996898847158477818741964804),(862,14499438098204019703812),(863,508960090381426720),(871,3252489),(872,120960776315042),(874,15772459052),(875,1765436344710070278),(876,1837526928123854914),(877,563012082338365465),(878,4612154448317998538793),(880,3763523139640452431888),(888,3252519),(890,77380587633873824793952300),(893,3350827),(897,1769972933713297474),(899,136350717378708),(909,973055026870090689722576289828),(910,262470491963644309505084358662),(914,2271870063785038429046003174899716),(915,1026913078312542245),(920,9335169522662314254456),(922,132506923090022),(928,62128917282833),(941,3984965149813551734820),(954,842266049990410284),(955,563003284903239712),(962,140754199847014),(963,563012080257998854),(991,10872832064),(993,2576145825246059505520287668109318),(999,53328394526740),(1004,1067471873238515917),(1009,118479416344720865287602182),(1013,262473817026188621641226010630),(1022,314473947251642101741538902022),(1032,12483231802),(1036,138549337931900),(1042,2535551290036503357078804080230406),(1050,262470491963644302907209203716),(1053,1139532766214004890),(1055,563012080190693401),(1059,170161456459292349969437142606721501855788),(1062,68725181480980),(1063,4464607518428148457545),(1067,14610330273066020192322),(1071,990909029164671124),(1073,163421989087109479419942584324),(1076,1153060609606721632),(1078,891782552053538841),(1086,120960776315028),(1091,1108018015256494182),(1094,69827377725485),(1096,14295523481),(1097,1463728159052103746),(1100,1135043453592805401),(1102,1153058406153789536),(1119,132506520862933),(1128,11342651539),(1129,1139539363417284704),(1138,62126769537069),(1139,69827377799213),(1141,62128917159968),(1144,508963939410526255),(1145,47834259308569),(1146,11946762393),(1158,1139539363417989184),(1163,16980517093),(1165,12819316881),(1167,14647012050793696116740),(1169,292766964148150304),(1172,140754200477865),(1173,6510092348),(1178,77380144785897670455730272),(1185,11342651540),(1186,14295572633),(1188,5838880793),(1194,990910679572750483),(1196,11342651464),(1197,137455464013971),(1201,53332622876737),(1205,14295695507),(1209,136905708183705),(1210,3355779107),(1216,972894631594459205),(1221,12483289155),(1222,101165003063360),(1223,1507491),(1226,1335444),(1227,101709120864280),(1232,101715093749800),(1234,1157564200911634496),(1238,1532088),(1239,12550742169),(1242,797230050293841964),(1243,12349284499),(1244,53332018757652),(1246,56630687899673),(1248,9224425999028509573298),(1251,563017030879158357),(1253,544992186539212836),(1255,68725651243067),(1267,508942496047669280),(1269,4362444841),(1271,7583834157),(1280,4685981960860659884105),(1281,68725651243059),(1289,990910129817288800),(1291,69827377856572),(1294,4169450606599229415441),(1296,544994935452770340),(1297,1139541012482883628),(1299,5838954521),(1303,1139531116543770772),(1305,563017031214735420),(1312,409607),(1313,6912622633),(1322,311994743918519630106273644550),(1325,108308070047764),(1328,454911396825079828),(1330,454916894383218708),(1332,46734680629268),(1337,3726571092053158297625),(1338,4362567705),(1340,4362559513),(1343,6912696361),(1344,436895897998401561),(1346,50583374045204),(1347,508960090515644448),(1348,53330676514864),(1349,237708971094752496350132379657),(1354,8389402683),(1355,62128917061677),(1356,67626139820052),(1357,1139541012483276864),(1358,454910297112125460),(1360,1728660),(1363,9335137998013805756587),(1367,1532052),(1368,69827377766460),(1376,47830433693704),(1384,69827377725500),(1388,67626139820100),(1390,10847144907794660253733),(1393,50583374045252),(1394,14499820921765874417668),(1396,8389402689),(1403,3726656680789190975524),(1406,69827377856604),(1417,47832111562777),(1429,68727060570157),(1430,1130524467246309524),(1431,11342651456),(1432,128657491853376),(1433,3959808041),(1441,1876180),(1443,4169450606598088564781),(1444,292766964148150297),(1446,1116985076766359616),(1450,436895897394421785),(1460,4169419070954866581540),(1461,1507349),(1470,137455463973027),(1478,68727060832301),(1482,1139545959749345443),(1483,1053968221517553861),(1484,92368909320232),(1490,2576128492272046993798200480104454),(1501,4169419077551936348201),(1503,69826572509243),(1508,8053981248),(1512,62126769537041),(1514,68727060668476),(1515,139103993372892),(1517,35738087718937),(1519,14295720083),(1521,508965588745101348),(1525,1053962173263708200),(1528,4464620998986635198472),(1534,21103969166863673719611631572235714566),(1535,69826572148783),(1537,138546988474418),(1541,756671265435557895),(1543,1135009369000779801),(1545,1157564200911765568),(1549,1139541013222342768),(1562,8187830331),(1564,454911396825079841),(1565,468400752277372933),(1568,6510092347),(1571,8523620443),(1574,486445941138989091),(1578,382823562593116179),(1579,3959676953),(1584,328780366661976081),(1585,4612172464368527310884),(1589,288252918287769620),(1591,8449171795641484419092),(1594,6174711875),(1601,55531042021440),(1605,125902470987836),(1609,3837377677625946963973),(1612,572025878663045180),(1613,8389492795),(1622,35738154770449),(1625,137455464046739),(1629,68726725288027),(1633,3984965149814021595204),(1642,14295720089),(1649,8412706208291128754380),(1650,544992185599729702),(1657,53330676514847),(1660,990910679572963476),(1668,68726658211932),(1670,53332152623124),(1672,62126769414169),(1674,9445872506202085826686),(1676,508960089911664705),(1678,74356907868128918665101461),(1679,8389353532),(1680,887268507200053349),(1681,486445391383535689),(1689,140754468692181),(1691,4169459613798752591917),(1697,2576145827663652890332513010057222),(1702,1130529414847176891),(1706,62126769430560),(1707,572019281996062790),(1709,68725987065881),(1711,68727060914236),(1714,4612172464368527310916),(1719,436884902009708561),(1728,8523849838),(1729,9933307968),(1731,5839044633),(1732,69827377766465),(1734,68723839180841),(1740,102262635159577),(1742,125902470783036),(1744,468430992672432175),(1749,69825498669088),(1750,486445941139071012),(1752,3984965149813551693844),(1754,563009333223923732),(1755,131956697145449),(1761,4169459613798752444461),(1770,572025879736918101),(1788,117660093399126),(1789,69827377856557),(1790,69827377897575),(1792,68725986951193),(1793,12013682752),(1794,1212480),(1803,454916894383218713),(1807,463918595274252313),(1808,16712130686),(1810,16175161573),(1820,74357350594493037107789976),(1822,1531925),(1832,120960574849172),(1833,563003285440069652),(1835,4464598510128509558804),(1837,3837377677625947004933),(1839,9482743415871583944800),(1841,140754468946125),(1845,139103993372868),(1846,2080579604),(1861,4612140932572992053308),(1862,483366),(1863,68726724976685),(1864,136350784495736),(1865,68726725287996),(1867,2550341651),(1869,139104060407995),(1870,69827377766445),(1875,62128917061673),(1892,941360630995689542),(1898,140754468831419),(1900,140754468700347),(1905,15302434957),(1920,53330676391977),(1926,8523595835),(1930,35737148137504),(1936,139104731414715),(1939,9932636218),(1949,1134999471584190504),(1951,16711852185),(1954,76473450488741795449864232),(1958,8389140505),(1964,842228662165741641),(1973,277327888645634573858154684436),(1981,101161244467268),(1982,50583239688230),(1984,4362444825),(1992,59380608049219),(1997,1026939476591968409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478501 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc00780c5090d 0x3e008800100f2 0x4cc026c269075d 0x1fe41f87b080f3) (w 0x149403f813300b5 0x97c4a488b280ff 0x13446b881100ba 0x403f816b00b6)) (q (w 0x248c008800f003a 0x1fc0b5815b0572 0x23e008800f003a 0x1fc04784971cbd) (w 0x1fe008801d001e 0x23e20e840f06b5 0x3d3404dc1150f2d 0x2e436e804c8173))) (q (q (w 0x7403f85290572 0x1fe0088001001e 0x5140008f15075d 0x3c03f81eb02b6) (w 0x7dc46e40018022 0xfc45f5400f80b6 0x3a2c3e0401188b6 0x1fe22982b9003a)) (q (w 0x7cc05cccd50f71 0x3563a887bd0f0e 0x43dd807f063a 0x11bc008867080ff) (w 0x1f5406280f30cde 0x15a008c00100fe 0x443c98145075e 0x74a008c0010f76)))) (q (q (q (w 0xc7402587d30122 0x7400880010f76 0x1fe55782a88097 0xad406a8a750f25) (w 0x12c00880010f76 0xc7407387ba8097 0x1c8c0bc820281b3 0xbcc0af83870402)) (q (w 0x2d1c05780b70232 0x2a1457189e70a46 0x10d42a182d50f92 0x19bc73186710642) (w 0x1ef418e80d90122 0x3cc06282b50ea2 0xf0c2ae87bb0262 0x402587d5005a))) (q (q (w 0x3cc4348011003a 0x402587d5018a 0x144c227801a8003 0x4617685271986) (w 0xed40cd81770501 0x3fc2a985fd016e 0x441db83bf0692 0x114c17688170eba)) (q (w 0x206c0db81d50a4e 0xc740008011803a 0x12e1768f7a8037 0x9e4244860905a9) (w 0x3e6a048c2230142 0x40db84091342 0x98c06382828143 0x1fe45ef87bf00a6))))) (q (q (q (q (w 0x156440b875d1936 0x1740e740af83aa 0x1e64057882b0446 0x400d801d0142) (w 0x20bc07984a08037 0x206a00dc01b0143 0x7422980d98a46 0x6c0ea88170eba)) (q (w 0x39e228881a81bb 0x20bc016807b0aba 0x75440b875d01ba 0xc74000801b003a) (w 0xb540cf84a681bb 0x3b60e5840507b6 0x89c09e891b0729 0x59c16a84a708c6))) (q (q (w 0x31420281cb0806 0x207ac02d01e6 0x42406e40fb8516 0xc0c1c140fb81f6) (w 0xc2c2688d87050e 0x208c06781d51036 0x284c00f8822819f 0x1bc33282e5086a)) (q (w 0x159c0ea88170eba 0x174067401f8576 0x74417801f1056 0x1e6400d8001036e) (w 0x372037c0dd01f6 0x1be03780c510d2 0x88c417801f00f5 0x7406e806f01e6)))) (q (q (q (w 0x1e6400d8001036e 0xa4444e401b81f6 0x1be15c80f8803f 0xb32067c183047d) (w 0x33c11f80dd9872 0x1be18e806f116a 0x1bc18e80030069 0xc406e8872806b)) (q (w 0x7aa018c13f116a 0xc3a6879b0f0e 0x88c018807a80df 0x7a018c31d006a) (w 0x5bc49a401f892e 0x100c0de88f4806b 0x400d80310396 0x70418e40cf803a))) (q (q (w 0xb340a7882481f3 0x132c27d81ab0572 0x1d42cd84730a1e 0x1e5c1ed80ed05aa) (w 0x1bc03d81f30446 0x3e43a6879b036e 0x33c18e800303d6 0x6c000801d0062)) (q (w 0x22cc22983608063 0x2372037c01d0376 0x662037c06f0376 0x20cc12340758a4e) (w 0x6c00e80750eca 0x157414240cf80de 0x1ec268850081f3 0xc2c013841f01f2)))))) (q (q (q (q (q (w 0xa2c43988b505da 0x6c000806f019e 0x7c7484027803a 0x20cc3c3401f8002) (w 0x7400d80750eca 0x3b42e187fe80df 0x1bc03d8223006a 0x72c00d801d00ea)) (q (w 0xd600080270806 0xad4472809100f5 0x7c01a828b014a 0xc7400d8001004e) (w 0x348c1ac401f8062 0x159c3d884970f0a 0xd62013c00303d6 0x7c0f5802700ea))) (q (q (w 0xc000801d0062 0x37e200fc01b063a 0x372013c28b136e 0x3cc11740318306) (w 0xc04080270062 0x400d831d003e 0x26bc07a4027803a 0xc740018081004e)) (q (w 0x27bc000801f0036 0x400f802d00f6 0x10240a9401f8036 0xc600f8001004f) (w 0x366401ac9bd0559 0x1ec4459887100df 0x7c00d800100b6 0x125c04a40758062)))) (q (q (q (w 0x24444c87b08123 0xc400f801b00ea 0x38841bc80d280eb 0xd4c0c44091892e) (w 0x147c20f8473110e 0x1ec424288dc812b 0x6c00081b70122 0x1d603a8031003e)) (q (w 0x2042007c657001d 0xc404081290cb2 0xb40798001036e 0x6c00f8075001e) (w 0x3422c81ae801f 0xac039814b03c6 0x2abc03b82c1059a 0x1e5c06883db04d2))) (q (q (w 0x1ec0f982390446 0x40db82b90f0e 0x1ecc3a6879b003e 0x6c17f801b0062) (w 0x3d34018c0310f66 0x2abc60740738036 0x1ec03acd550386 0x104203bc15b10b2)) (q (w 0x88c02e88b5006a 0x1de06f887300ee 0xb04077824d0411 0x3441ed81e3001a) (w 0xaac13d88130056 0x1dc0004091859a 0x6c0188073003e 0x2964f3807a80ef))))) (q (q (q (q (w 0x88c11480230129 0xc2c20883db0592 0x2940a280df10e6 0x294111805d116a) (w 0x1cc03b82b502b6 0x37c00e801f0002 0x7dc00d800f0062 0x1243d84001803e)) (q (w 0x1f4261400f80b6 0x6e1fd81cb0176 0xc3470f81b31165 0x103c0348b2c803f) (w 0x10ca011c0bf0812 0xe9405a83ad0222 0x338a018c41d08b2 0x35bc031405d8fb2))) (q (q (w 0x1ce0b2881a80c7 0x14a419f80ff05ea 0x7543dd882f08a6 0x7418e875d102e) (w 0x6045018a4080ef 0x3c2948c750572 0x1f622282a3088a 0x2bdc17681b91ef9)) (q (w 0x111c0b182d110e6 0x403e801d0002 0x479d801d063a 0x107c306407780ee) (w 0x204ac4cb00fb 0x1dc41787990a12 0xadc2b38066814b 0x1d643fd806280cf)))) (q (q (q (w 0x335422682b9139e 0x29403b8001003a 0x1e6c033800e80c7 0x1e404d40678e9a) (w 0x1dc03180670a52 0x18e0528001003a 0x19e6208cd51025 0x1dc03187b30002)) (q (w 0x3543c94063814a 0x1dc05280630faa 0x9454a806c80c7 0x1b603180df0002) (w 0x112426688930225 0x32ec63184e509c2 0x342402a8d6480ef 0x202accbb0956))) (q (q (w 0x1b6036807995d2 0x37c41783af0321 0x1b4031882f028a 0x4036882f1e02) (w 0x18c79d87ba80c7 0x14b40e340638002 0x111c57b881a80db 0xf7415e81268137)) (q (w 0x2962238151020a 0x29426982330089 0x114466182f300a2 0x14a43a082f501fe) (w 0x215a022c6d3088e 0x1b3402284dd06e6 0x1c35e891f0e02 0x3fc17a809b031a))))))) (q (q (q (q (q (q (w 0x205c3ae8657088e 0x7540a4882b0a52 0x2cc41ff8206800f 0x11651783d71446) (w 0x11413d826d05bd 0x224405f8aa10236 0x116031801d018a 0x7402280070639)) (q (w 0x1e3cc80630002 0x75440b875d01b1 0x740008007088e 0x9fc54d866e808b) (w 0x1d7406281c71826 0x1c9c00e81d50a52 0x11418e80bf00c6 0x235a003c799000e))) (q (q (w 0x4a022c425086e 0xec400781491d4e 0x4e00380630002 0x1460038ea70001) (w 0x1ebc6208cd5101d 0x4c18e814900a2 0x4e00380630002 0x55c0bd8be30495)) (q (w 0x34dc11b8dad1482 0x157450e81931442 0x3c0400040518a52 0xeba003c0070026) (w 0xc74009c14501be 0xb3c00381d50006 0x26e0ea8001048a 0x7c2052c05b0de9)))) (q (q (q (w 0x64c11b801d14e6 0x740628045014a 0x754001831d0136 0x31aa022c00700c6) (w 0x26e0ae87070152 0x1c00080df0c3a 0xebc18e40a5808a 0x37c0528003028a)) (q (w 0x1d7403640a5800e 0x2a6a028c19300a2 0x1b618e866f1a66 0x3c040628c1316aa) (w 0x1c02280a500a2 0x1e0318001003a 0x418e8d190f81 0x2e2022c0070f76))) (q (q (w 0x43c980451882 0xf0a022c0070f76 0x1c03180450292 0x1460be87ba808b) (w 0x34cc3378e631e89 0x112052c3c3086e 0x116003806300a2 0x1eec022801300ad)) (q (w 0x2a5c3dd4013800e 0x11402b8013014a 0x403180c5000e 0x2684025881a800f) (w 0x4e0db882f088a 0x2fc13c89b71c05 0x1e64009831d1342 0x647294013836e))))) (q (q (q (q (w 0x2cc22280e90e4a 0x6dc18e809902ba 0x2bc022c001000e 0x7400080070026) (w 0xc541e2404b905e 0x152028c7770702 0x15340288077002e 0x2a43ba816101d2)) (q (w 0x1fe45ef8aaf0f7e 0x2a546ad8e011a12 0xec440b844d02ba 0x9a41a14017936a) (w 0x2a543fc83db00a3 0x143c20f84730a06 0x114025807b002e 0x740ea882f0026))) (q (q (w 0x1e4009c0070002 0x21cc5b58a64802f 0x400e831d0516 0x11600380170f66) (w 0x5c02280670f65 0x1a022c0130002 0x40b481450122 0x4c00b8003063a)) (q (w 0x4ea025c5cb008a 0x143c0548da10f9e 0xab41388aaf012a 0x204c16682d107b6) (w 0x5a40a281b714f2 0x12c02d88dd0f16 0x114001831d002e 0x1c000801d0026)))) (q (q (q (w 0x5e1798cc28027 0x1160038b2f0f31 0x12e00e80010422 0x315c2ee81d702a9) (w 0x37c05183f90602 0x1dd4028405586fe 0x288c02a883a80a3 0x10d423686730a9a)) (q (w 0xe8c3ae86bf150e 0x1443fc80559036 0x57420f80c5036e 0x4c00381d50a42) (w 0x114025831d003a 0x104c67140638002 0x14451387f880cf 0x18c411841f018a))) (q (q (w 0x12c18e8013000e 0x15340294051808a 0x24340718673018e 0x9a43df80e10152) (w 0x205c3ae8bdf155e 0x101402a405383aa 0x83a02ac0c5036e 0x6a405883630d72)) (q (w 0xf045898d0d0192 0x1fe412f80551046 0x31400381b700a6 0x148440b875d0026) (w 0x574475804b063a 0x754000804500a2 0x52403d4045803a 0x4c00380450097)))))) (q (q (q (q (q (w 0x9b413582de808b 0xc74001800e80a3 0x123c102883a80a7 0x41868067080a) (w 0x724398807d00ab 0x9ec015810f04ea 0x46c02d800f028a 0xac0e48335018a)) (q (w 0x3c0a2827504f6 0x1c02480530236 0x1260228013018a 0x251418e8d1912b1) (w 0x17f417b853c80a7 0x2a454281dd0772 0x1d043a68797155e 0xc74001844712c6))) (q (q (w 0x2f7c006824e8007 0x72401540638676 0x1e5c0a2827504f6 0x154156406380c6) (w 0x1561d2845d0c3a 0x2a40e1804709bd 0x51413d809511d6 0x3e4450e80550f2e)) (q (w 0x11741d286730a9a 0xec408d8063066a 0x355462080530006 0x6dc00e80490a42) (w 0x58c00980c5000e 0xf62001c0450002 0x116517885f1382 0x1c00980030095)))) (q (q (q (w 0x4e7478f268007 0x11e000832b0005 0x1262b382bb1d25 0x12e0038047165d) (w 0x3143cc8e1700d9 0x20bc003807b086e 0x206c02580010092 0x12e023801d0006)) (q (w 0xa2c05f81870399 0x2ac081812280a7 0x57420c87eb0e3a 0x14c40fc80530f32) (w 0x75c18e859d0452 0x348c19c85d50bba 0x28840c7804f09be 0x149c40b875d0996))) (q (q (w 0xdfc0ea801d0aba 0x5043df40539036 0x394405480bd01c6 0x75c1a382e505e2) (w 0x10d421d844b0672 0x149c40b81b701ae 0xc740ae837f0aba 0x75459787991c2e)) (q (w 0x11c40d804b00a6 0x400e80070006 0xe22385228003 0x5a003c42309cd) (w 0x76200bc4430ad2 0xfc5e440478a7e 0x111c7b5404b8002 0x206a029c0b302ba))))) (q (q (q (q (w 0x7440b875d0006 0x41d883310096 0x14ac02380708007 0x8540ed404784be) (w 0x97c295807108e2 0x2cbc04640559e1a 0x2602031c001000a 0x208c4e583a307fe)) (q (w 0x2fc000801d07ca 0x106c3fc40678096 0xffc30c8f2100db 0x41f288230746) (w 0x234393806700ef 0x4002831d105e 0x204a031c0630006 0x4dc3f1406794fe))) (q (q (w 0x1fac01e85550c72 0x40400c86bd1036 0x3a43df80c702ea 0xc7405480bd01c6) (w 0x746d5875d102e 0x11a00cc00102ba 0x15b40278f27055e 0x205c26580191036)) (q (w 0x66000801d0eba 0xf82023c2af00a9 0x1fe41348649172a 0x186440d804f008e) (w 0xf9441183a30032 0xc74031804b003a 0x1441788170006 0x12400e40038002)))) (q (q (q (w 0x140fa40038006 0xe00180198002 0xec41988d231035 0x2023c01d0002) (w 0xe00e800311ce 0x401fc03f03a9 0x12e5d28f0c8093 0xc7c36780ad0085)) (q (w 0x63c0cb85a5106a 0x311c00b82ed1cae 0x167c11d83390eb6 0xdfc00e855d0baa) (w 0x42e580491b6e 0x1440d40178006 0x169c6e140438002 0x284c690843c809f))) (q (q (w 0xba402587f880ab 0xe8c30c83191e42 0xf9406585870dc2 0x1d7440b8017063a) (w 0x167c0eb85dd0672 0x28046db837f0baa 0x172c00e855d0086 0x1441780490006)) (q (w 0x145978001011a 0x2ffc16140178002 0x2a413d82690ff2 0x11c72b818f032e) (w 0x7ac3ae88170eb6 0x1eec00b855d165e 0x172c6db8043000a 0x4024801d0006)))))))) (q (q (q (q (q (q (q (w 0x742ae8310808f 0x402485cb1b6e 0x334411404b8006 0x6b474b4063944e) (w 0x1b5c26986bd0de2 0x36dc027801c80f3 0xc00080490b96 0xf401b8078809f)) (q (w 0x1efc41181751582 0x2a405e80551cda 0x18c3fc8f270c92 0xc74230875d102e) (w 0x7ac027804b008e 0x5c2ae882f165e 0x36dc02180050f76 0x12400e80030b96))) (q (q (w 0x2eec18b40178002 0x10c00b819316d2 0x5e0018049003a 0xc00e82bb1465) (w 0xe00080170c62 0x23200bc33103a9 0x1eec597800100a6 0xde18e80010662)) (q (w 0x1efa01ec54d02c1 0x18c3fc40438056 0x208a024cf4d008f 0x1efa025c81b137a) (w 0x4023877517be 0x1164097404f8006 0x25c15c87bf001a 0x38e4024860117be)))) (q (q (q (w 0x2343188003061a 0x361d183fb0002 0x14e02782ad0091 0x2340018239001a) (w 0xf41e4400d8002 0x12415c8bdf142e 0x404680030096 0xf0c11c800d00a6)) (q (w 0x404680190006 0x5141d7400d804e 0x3400187930f76 0x3600687ba807b) (w 0x10240068219023d 0x360008019007a 0x2340278dfd0001 0x12a00cc001001a))) (q (q (w 0x11c0278e9b00c2 0x7ac000882f08c2 0xf3c00240198032 0x400e8019007b) (w 0x71200cc027001a 0xf43dd40278572 0x400e800d0032 0x6610f886e801b)) (q (w 0xf4c02e8ee30415 0x1b4413881e30006 0x2f45a6403d8006 0x340db887d017e) (w 0x1441784610c3a 0x26b4023404b8002 0x13e046861d0526 0x340db804b0812))))) (q (q (q (q (w 0x122025c001000a 0x12c000808d007a 0xf410c804e807b 0x340258001036e) (w 0x2b445578026807b 0x10d405f804b0002 0x13a01ec03d023e 0x401e8409036e)) (q (w 0x10240468f4d001a 0xfc000804b007a 0x49400e400d8002 0x4198875d102e) (w 0xf6006831d08a6 0xf43dd80110639 0x40068331011a 0x10c43fc40118006))) (q (q (w 0x148472d8331102e 0xc7400e80b30456 0x20d201ec001011a 0x12e0a68c550cfa) (w 0x17540d18a8b0ae1 0x105c179804b1a86 0x15345118c4d1b62 0x205c001803d1d36)) (q (w 0x148472d882f0eba 0x440fa80b30456 0x3418e801d0662 0xefa01ec001011a) (w 0x2cc01e84351906 0x3418e801d0662 0x1b201ec001011a 0x153441183971d36)))) (q (q (q (w 0x206c2288a61153a 0x74198875d102e 0x3418e80b30002 0xc146ab86188097) (w 0x1c0c0ac870d01b6 0x14d44118bfd05da 0x77454c83bf05de 0x10d40b984b1150a)) (q (w 0x14843ae88170096 0xc1988e6d0942 0xc740598001003a 0x2b7438d404b801a) (w 0x120c39587290de2 0x289c7468f0d010a 0x205c31e8bff0842 0x7473685210662))) (q (q (w 0x3418e80b30002 0x288c1d680c0809f 0x1fe43248e9b155e 0x12c25c84b5009e) (w 0x7d441784a1007a 0x23419880030022 0x1ca008c00d0002 0x15943ae881701fe)) (q (w 0x74198852905ea 0x3418e84530002 0xc740fa845315fa 0xf6000800d0662) (w 0x12e0008dd50039 0x41c0ef81170539 0x1bec12f8e8d0342 0x19cc36c87f90c5e)))))) (q (q (q (q (q (w 0x205c21a843f1d36 0x320c1d9404f8006 0x25d2029c75d003a 0xbd4029405584c2) (w 0x15342ad854f009e 0x12c41780550346 0x12e000801d0a52 0x39a027c0b71925)) (q (w 0x743ae88170096 0xc740008331007a 0x2cbc3dd403d801a 0x34198803d0097) (w 0x5a008c0110002 0x360088001001a 0x5a008c1a1020d 0x218a00bc0010762))) (q (q (w 0x1d7402a810d0346 0x31d407f83b10662 0x148402784470e82 0x740008017001a) (w 0xec4198804a807b 0x4046803d0002 0xec41988210807b 0xf4000801d001a)) (q (w 0x747ac800c807b 0x205c1b487f91036 0x14a402780ff0eba 0xf401b8447021a) (w 0xcc400b800d003a 0xdc5aa80010762 0x41d88331007a 0x1343dc4017801a)))) (q (q (q (w 0x1441740378f76 0x162440d403d8002 0x2bf41a285531ab6 0x1d74046815d0956) (w 0x400e8631089a 0x1fe200ec82f001a 0x166c48680710072 0x430e85eb154e)) (q (w 0xe600182a5001a 0x82401c83550111 0x20ac4da82a5041a 0x14ba01cc00d0006) (w 0xe42e580d7098e 0x23430e80031036 0x743dd8001001a 0x263c4b587be8007))) (q (q (w 0x187400181b70526 0x360a001c017063a 0x10a43fc8269014e 0x3401e8469152a) (w 0xe8c1ff83d706ae 0x3c9a00ec21b017e 0x7403b803994fe 0x2fc1f288230096)) (q (w 0xe001800d0002 0xe00180170639 0x340008d890009 0x1440b8002800b) (w 0x135c000c001007e 0x1631580008007 0x128a006c5611bf5 0x200bc26907b6))))) (q (q (q (q (w 0x285c2a6801d89d2 0x2ba436d403d8576 0xab43ba87be8097 0x12414a8bdf006e) (w 0x18ac06f83c30096 0x9c55840378002 0x6dc14989ad0092 0x381201bc0df006e)) (q (w 0xf401b40498316 0x12e04784a2806f 0xbec23984930949 0x107c27484ed0a02) (w 0x32cc29c404d8002 0xcd420e804f874a 0x107c276858d0daa 0x18dc64540538002))) (q (q (w 0x15600080270ff2 0x202ec0df00a5 0x110403540619b3a 0x4e416f843d0036) (w 0xc2c17d8049017a 0x406f804d09da 0x1eec3a882468037 0x6e15d80610036)) (q (w 0x12600082bb1b39 0x9a400b81d104f1 0x2d2440d804100aa 0xaec00d81b70526) (w 0x6e06f803700ba 0x17c0a380830a01 0x265440c403788e6 0x3894000404186da)))) (q (q (q (w 0x56c03a887280ab 0x4417862b11b2 0x1747c0882e80bb 0xc2c17d804a80bb) (w 0x12e000804d09da 0xde000841f006d 0x164200dc01b00b9 0x18341d58d4d0ca6)) (q (w 0x41348aaf04e2 0x14e0468052809b 0x4025805109d9 0x12e046879900a6) (w 0x42028c2a90f75 0x3a346af8bd504be 0x173c41587f91666 0x2abc4a2802700a2))) (q (q (w 0x6c02580bf0c56 0x22fa008c0010c62 0x14e00080bf010e 0xaec00685cf1055) (w 0x12c0088e9d00a6 0x11e440740118036 0x1440138a950ff2 0x79421a86d080a7)) (q (w 0x13bc5cb849305f2 0x176000857b0ff2 0x1740968c0b0f0d 0x15ba02ec0010c56) (w 0x21c02e406192b6 0x2abc02980230812 0x251405f862b001e 0x4008801b0096))))))) (q (q (q (q (q (q (w 0x9b413582e08047 0x107c23980370a02 0x1465578050806f 0x363441585610025) (w 0xdc4a280bf00a2 0x2e5c24985008027 0x5c185830f046a 0x2fc0438561083e)) (q (w 0x4c01140518002 0x4600d804b0022 0x4e3d980bf0081 0x4277810b172d) (w 0x6c00880128047 0x4e2bf80008023 0x200dc5410001 0xbec000404189d6))) (q (q (w 0x14e2c580008097 0x202ec4ed0001 0xe7c00040638af2 0x1b660d800080d7) (w 0x2038cc6f0001 0x245c000407397ae 0x1de5cb800080eb 0x203cc2210001)) (q (w 0x2d0c000407d9cd6 0x22636a80008107 0x211a048c3850001 0x353400040958006) (w 0x260048000812f 0x14da049c0930001 0x11d400040038006 0x28e19280008133)))) (q (q (q (w 0x2052c42b0001 0x95400040a787d6 0x2b610e80008157 0x201dc03b0001) (w 0x2f4021400180be 0x17e0a187068087 0xc2c1d1895b0a71 0x12942a1808f0a02)) (q (w 0x4ac02e801d0096 0x16c012861d007e 0x44047c61112e6 0x2be329809e8023) (w 0x172058c6570021 0x300c12e860d012e 0xb742ff87fb0cae 0x23cc42083a30c32))) (q (q (w 0x210400b82db05b2 0xb642ff88f30ff6 0x2c43cd82dd05b6 0xb7c1e88994802f) (w 0x2ac051836d0ce6 0x19c204bc0ab0082 0x117403a80a3098e 0x17400e806300ee)) (q (w 0xfec09740b18022 0x1cc03b40b5874a 0x11840518a13016a 0x34444368822816f) (w 0x2e6185802d00f6 0x20ac407857d17b5 0x344402340bb8786 0x2e414989ad0176))))) (q (q (q (q (w 0x25c05b8081005a 0x1da058c0110162 0x7402e8063009e 0x2de20f804f8146) (w 0x205a058c0b10022 0xf9442084a3028a 0x1e6c00b88590146 0x344440b40b98162)) (q (w 0x25c05c802d10a2 0x2c43cd801710b2 0x5c0588859016e 0x14c0318188802f) (w 0x13c04780168163 0x262a00bc0170c22 0x4400b80bf155e 0x23e42a8010809f))) (q (q (w 0x1343fd86371869 0x5c06f801110b2 0x130a026c04f083e 0x19fa05bc1ef08b2) (w 0x4c441988510ac2 0x216440b8945006e 0x13402780170022 0x14440b408f811e)) (q (w 0x21442b08e8f0ff6 0x5c0088859006e 0x46047804d009e 0x61439a404d812e) (w 0x28c339404f86be 0x1174027832280a3 0x44009800100a2 0xc8a000c017128a)))) (q (q (q (w 0x19bc027c05300c6 0x28c00084c71a66 0x4400b847f0022 0xe8c05f80608003) (w 0x44051801707fe 0x622028c001083e 0x28c339807300a6 0x18e031810a80c3)) (q (w 0xe946598b7d05c5 0x14c01140738146 0x1dc05f80a3008a 0x2514031841f00e6) (w 0xfd44864023802e 0xdc18580630046 0x4400b8051128a 0xc2011c001009a))) (q (q (w 0x2dc0f7848d02da 0x8c20480f30076 0x4400b8001083e 0x4605180b08003) (w 0x18444b94023803a 0x604180170002 0x15342228ad9138d 0x5e02e801d05ca)) (q (w 0x2132018c0570f25 0x114c01bcdb500e2 0x116172807c8077 0x2026cbbf0001) (w 0x10d403040519bfa 0x15e534824880a7 0x1e000833b000d 0x1642b182410f85)))))) (q (q (q (q (q (w 0xdfc50080290bb6 0x102014c0010b46 0x564630405980ee 0x186042800080bb) (w 0x22c2031cce50001 0xda038c8b5005a 0x12ca01bc27b0152 0x17a4032c39300ca)) (q (w 0x1ac11c804b00aa 0x12e000801b0122 0x187432b84bb1d3a 0x26c3dd4073807e) (w 0x23401f861d00e6 0x1d4417407395d2 0x12a03ec07300ef 0xfc30e80970976))) (q (q (w 0x2a2411681c28097 0x21640c582b510e6 0x12e025807502d2 0x25c439805f0fa9) (w 0x1f4025803f0c3a 0x1f5202fc08d00e6 0xfdc25540859e02 0x8b411e8cf31b56)) (q (w 0x2a243a887bd0f82 0x117419a85351e02 0xad40b4843508ca 0x1cc046804b010a) (w 0x28c04c805f00fa 0x1f4025805f010a 0x12025c08d00e6 0x12c016882f007a)))) (q (q (q (w 0x147c0808c807b 0xd3c032403d807a 0x1ac11c80910bd2 0xda00dc0010036) (w 0x195c64c84f504d2 0xc7402a801b088a 0x187432b84bb007a 0x2a042ec401b807e)) (q (w 0xc74046801b0062 0x1d40c8401b807a 0x1aa00dc03d0036 0x223422980b314b6) (w 0x7d4046831d08a6 0xf409a85cb0036 0x234c02283be8037 0x20ba018c4c7086a))) (q (q (w 0x20ac00080971bfa 0x1d7440b802e806f 0x19cc01880a6805f 0xbc0c880a30156) (w 0x23401b831d0166 0xfc00d882b0c3a 0x2abc0e18872805f 0x21645df8d551026)) (q (w 0x14400080f1012e 0xbc0ad801b00f6 0x25c1994031811a 0x3c40ad8dfd006f) (w 0x400d802f011a 0x25c01b85a30362 0xbc078815b0062 0x400d803f011a))))) (q (q (q (q (w 0x2bc05a84b6805f 0x3c9c0278043074a 0x1874023804d0426 0x206c01484610146) (w 0xfc40b8515011a 0x6c415800d105e 0x1ff2006c001005e 0x17403085f311e2)) (q (w 0x1d7440b8e6d0bb2 0xc7404680b300ae 0xbc01f8515001a 0x400d882b0b46) (w 0xf0c2be82d2801b 0x340ad82b513ce 0x36046801b005e 0x1da00dc0051055))) (q (q (w 0xa600d882b0092 0x6cc41189bd0001 0xa4017c30d1036 0xa60008799001a) (w 0x26e200bc017105d 0x4c059804105ca 0xa418e84f3105e 0xc641587990036)) (q (w 0x13e427e82170dad 0x3940718313029a 0x17e438183f90186 0xee42b58557072e) (w 0x72c02e83bf0042 0x2a142e2800b080a 0x114c2ec830d0a36 0xc7401881f50166)))) (q (q (q (w 0x205c006801b0052 0x9441687990eba 0x25c139400b8002 0x2df40218e048037) (w 0xf0441184050746 0x28c28a875d102e 0x4012882d1036 0x3400d8b8d105e)) (q (w 0xc7200dc7990016 0x5e03c801b002e 0xac46da8e3d0ff1 0xee2010c561088a) (w 0x34741cb83a900a6 0x101400a827b0152 0xc3420a83c10b8a 0x5c010882f0bb2))) (q (q (w 0x14543ae8817001a 0x6c18e87990016 0x2e0008025105a 0x5600689a50159) (w 0x2c3cc800d005d 0x2cc01d40178002 0x2843cc8017063a 0x5200dc00b001a)) (q (w 0x2cc049882f0016 0x1e6400b831d0036 0x1ac76480908017 0x5e0c5800a802b) (w 0x22c200dc92b0015 0x343400284051aaa 0x241ed809f0386 0x9ec40980a90056))))))))) (q (q (q (q (q (w 0x2164439801b0556 0x5140b1800d012e 0x5a004c00b15d2 0x21cc544822d0386) (w 0x2ba415a816310b2 0x16200bc00b0012 0x5c21b80131a2a 0x3c0454b83c300aa)) (q (w 0x26005800d0012 0x1ecc009cae90015 0x2c1958009012e 0x5e7a6800a8013) (w 0x22d400580350819 0x21cc006830d0366 0x404b8009002e 0x5c18681b3071e))) (q (q (w 0x4004800d012e 0x644de80708037 0x415a815b13ce 0x24006830d0366) (w 0x4005801b002e 0x1ebc11180148033 0x7ac3a6879b03d2 0xc0c0058081064e)) (q (w 0x3418681b30f4e 0xb3200ac0010f3e 0x240058081064e 0x69452a401b8032) (w 0x17cc319884f07ce 0x4181851b012a 0x842c780ea8043 0x1e4c656801b029e)))) (q (q (q (w 0x146c3d38303002a 0xc343cf8d1f0366 0xc9c3a6879b001a 0x2400c81eb0102) (w 0x1e6c12380010016 0x6400481eb0e9a 0x235a00ac0830016 0x1afc02d8015000a)) (q (w 0x25c46e844d10e2 0x3c00580f102b6 0x22ca002c01500b6 0xc3443881b300de) (w 0x16c00580f1001a 0x140008015001e 0x6400f81fc8033 0x2c078800510e2))) (q (q (w 0x3400a805b001e 0x1c00840058002 0x20441348ed51db2 0x1094494879314fe) (w 0x388418e82250146 0x24078800d0f62 0x1e000800b002a 0x2400380130321)) (q (w 0x540f687b0800f 0x2600b800d000e 0x196446b809d1021 0x3446e80f3005a) (w 0x7ac00280150016 0x340f680070012 0x10e40024009800e 0x3c418e81eb02d6))))) (q (q (q (q (w 0x2400380150016 0x2632003c0df000b 0x144cb87bb11a2 0x250c0024007800e) (w 0x2454a8b988013 0x12005c005017e 0x280c521400d8a12 0x2c006844d0572)) (q (w 0x3cfc002400b8002 0x3e00487d4801b 0x2c05f8aaf00cd 0x2c00780050002) (w 0xe2005c005017e 0x3e0008005017e 0x1e00280bf000e 0x1c005832b012d))) (q (q (w 0x2554052837c8017 0x1400580870812 0x1eec016807e8023 0x2fc00580090786) (w 0x3e0078009800a 0x285c5688d1f0005 0x2abc4c580271b02 0x2abc0338005017e)) (q (w 0x140008009017e 0xe004800f13d6 0x29fc3ff8063100d 0x2abc0048001034e) (w 0x2c18681b3017e 0xe00280010006 0x21c001806d0039 0xe002800b017e)))) (q (q (w 0x22a004c9450009 0x1400480bf132a 0x4404480688013 0x3e00280bf0016) (w 0x460078b2b0005 0x52c36b8ae501ed 0xad45e88f15029e 0xf7c5f88c3b0066)) (q (w 0x2fc0058409034e 0x24122800f0a2a 0x4442c878b0006 0x60008005000e) (w 0x11840ff8cf90045 0x102405f80870002 0x3f2000c0050016 0x20c0028001001a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h27 h28 h31 h44 h58 h59 h64 h66 h82 h90 h94 h96 h100 h113 h116 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4054,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1100 u150 150),Z2255,(R u121 Z2935 121)⟩,⟨⟨(R u7 Z343 7),Z4119,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),Z2401,Z3239⟩,⟨Z599,Z1765,(R (R Z2641 u113 113) u116 116),Z3603⟩,⟨(R u1 Z828 1),Z2029,Z2791,Z3930⟩⟩,⟨⟨⟨Z88,(R Z4070 u96 96),Z88,Z88⟩,(R u71 Z1171 71),(R Z2299 u173 173),Z3088⟩,⟨⟨(R u65 Z422 65),Z4135,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1495 u94 94),Z2439,Z3295⟩,⟨(R u14 Z671 14),(R u37 Z1873 37),Z2658,Z3690⟩,⟨(R u27 Z919 27),(R u57 Z2080 57),Z2810,Z3949⟩⟩,⟨⟨⟨Z161,Z4087,Z161,Z161⟩,Z1198,(R u14 Z2339 14),(R u57 Z3124 57)⟩,⟨⟨(R (R Z488 u66 66) u78 78),Z4151,(R (R Z488 u66 66) u78 78),(R (R Z488 u66 66) u78 78)⟩,Z1595,Z2483,Z3322⟩,⟨(R u71 Z745 71),(R u37 Z1906 37),(R Z2722 u181 181),Z3823⟩,⟨(R (R Z992 u28 28) u148 148),Z2145,Z2843,(R Z3987 u100 100)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4103 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 (R u27 Z1250 27) 57),Z2367,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨Z551,Z4167,Z551,Z551⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2563 u58 58) u178 178),Z3390⟩,⟨(R u14 Z773 14),(R u101 Z1941 101),Z2768,Z3913⟩,⟨Z1051,Z2183,Z2888,(R Z4005 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4058,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1124 u82 82) u94 94),Z2262,(R u121 Z2941 121)⟩,⟨⟨(R u71 Z364 71),Z4123,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R (R (R u27 Z1367 27) u31 31) u59 59) u155 155),Z2409,Z3254⟩,⟨(R Z625 u5 5),Z1791,(R Z2645 u116 116),Z3635⟩,⟨(R u65 Z854 65),Z2034,Z2795,Z3934⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4074 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1182,(R u101 Z2311 101),(R Z3101 u122 122)⟩,⟨⟨Z440,Z4139,Z440,Z440⟩,Z1502,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3302⟩,⟨Z705,(R u37 (R Z1888 u5 5) 37),Z2662,Z3752⟩,⟨(R u27 Z932 27),(R u121 Z2102 121),Z2819,Z3953⟩⟩,⟨⟨⟨Z184,Z4091,Z184,Z184⟩,Z1203,Z2343,(R u121 Z3138 121)⟩,⟨⟨Z497,Z4155,Z497,Z497⟩,(R (R (R Z1627 u28 28) u31 31) u160 160),Z2487,Z3328⟩,⟨(R u71 Z751 71),(R u37 Z1911 37),(R u101 Z2742 101),Z3866⟩,⟨Z1001,Z2152,Z2858,Z3991⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4107 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 (R u90 Z1268 90) 121),(R Z2379 u78 78),Z3187⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1724,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3449⟩,⟨Z777,(R u37 (R u7 Z1973 7) 37),Z2772,Z3918⟩,⟨Z1067,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z2907 u116 116),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4062,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1135 7),(R Z2271 u100 100),(R u121 Z3027 121)⟩,⟨⟨(R u71 Z368 71),Z4127,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1440,Z2418,Z3259⟩,⟨(R (R Z646 u69 69) u78 78),Z1819,Z2650,Z3651⟩,⟨Z876,Z2057,Z2799,Z3938⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4078 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1187,(R u101 Z2322 101),(R u57 Z3106 57)⟩,⟨⟨(R u14 Z451 14),Z4143,(R u14 Z451 14),(R u14 Z451 14)⟩,Z1509,Z2464,(R Z3313 u96 96)⟩,⟨(R u7 Z716 7),(R u101 Z1892 101),Z2666,Z3756⟩,⟨(R Z964 u91 91),Z2117,Z2830,Z3957⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4095,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1215,(R u14 Z2347 14),(R u121 Z3149 121)⟩,⟨⟨(R u27 Z509 27),Z4159,(R u27 Z509 27),(R u27 Z509 27)⟩,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),(R u57 Z2499 57),Z3359⟩,⟨(R u14 Z762 14),(R u101 Z1933 101),Z2755,Z3899⟩,⟨(R (R Z1020 u82 82) u116 116),Z2161,Z2869,Z3995⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4111 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z1280 121),Z2385,(R (R Z3207 u94 94) u122 122)⟩,⟨Z587,Z1728,Z2594,Z3501⟩,⟨(R (R Z805 u78 78) u96 96),(R u101 (R u71 Z1999 71) 101),Z2778,Z3922⟩,⟨Z1077,Z2218,(R Z2911 u116 116),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4066 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1163 71),(R u37 Z2278 37),(R u121 Z3039 121)⟩,⟨⟨(R u1 Z389 1),Z4131,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1470 u31 31) u157 157),Z2432,Z3263⟩,⟨(R u14 Z663 14),(R (R Z1839 u44 44) u164 164),Z2654,Z3666⟩,⟨(R Z885 u26 26),(R u57 Z2067 57),Z2804,(R Z3945 u96 96)⟩⟩,⟨⟨⟨Z157,Z4083,Z157,Z157⟩,Z1194,Z2332,(R u57 Z3116 57)⟩,⟨⟨(R u90 Z469 90),Z4147,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u14 Z1516 14),Z2473,Z3317⟩,⟨(R u71 Z733 71),(R u101 Z1899 101),(R u37 Z2706 37),Z3816⟩,⟨Z971,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2836,Z3983⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4099,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1227,Z2356,Z3166⟩,⟨⟨Z526,Z4163,Z526,Z526⟩,(R u37 (R u1 Z1672 1) 37),Z2547,Z3384⟩,⟨(R u14 Z769 14),(R u101 Z1937 101),Z2764,Z3907⟩,⟨Z1028,(R Z2168 u122 122),(R (R Z2883 u64 64) u184 184),Z4001⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4115,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R u90 (R Z1338 u82 82) 90) u122 122),Z2392,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z595,Z1735,(R (R Z2615 u59 59) u179 179),Z3524⟩,⟨(R u1 Z817 1),Z2023,Z2784,Z3926⟩,⟨Z1088,Z2222,(R u57 Z2926 57),(R Z4050 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4055,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1102 u150 150),Z2256,(R u121 Z2937 121)⟩,⟨⟨(R u7 Z344 7),Z4120,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),Z2404,Z3244⟩,⟨(R u14 Z600 14),Z1773,(R (R Z2642 u113 113) u116 116),Z3613⟩,⟨(R Z833 u145 145),Z2030,Z2792,Z3931⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4071 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1172 71),(R u101 Z2304 101),Z3097⟩,⟨⟨(R u65 Z424 65),Z4136,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1496 u94 94),Z2444,Z3296⟩,⟨(R (R u14 Z673 14) u142 142),(R u37 Z1879 37),Z2659,Z3691⟩,⟨(R u27 Z922 27),(R u121 Z2093 121),Z2811,Z3950⟩⟩,⟨⟨⟨Z162,Z4088,Z162,Z162⟩,Z1199,Z2340,(R u121 Z3132 121)⟩,⟨⟨Z493,Z4152,Z493,Z493⟩,(R (R Z1600 u91 91) u96 96),Z2484,Z3324⟩,⟨(R u71 Z746 71),(R u37 Z1907 37),(R u101 Z2729 101),Z3824⟩,⟨(R (R Z994 u28 28) u148 148),Z2147,Z2845,Z3988⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4104 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 (R u27 Z1251 27) 57),Z2369,(R (R Z3183 u58 58) u190 190)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u101 (R u65 Z1703 65) 101),(R (R Z2565 u58 58) u178 178),Z3424⟩,⟨(R u14 Z774 14),Z1958,Z2769,Z3914⟩,⟨Z1054,Z2188,Z2889,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4059,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1127 u82 82) u94 94),Z2265,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z365 71),Z4124,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u90 Z1434 90),Z2411,Z3255⟩,⟨Z637,(R Z1813 u100 100),(R Z2646 u113 113),Z3639⟩,⟨(R (R Z859 u82 82) u113 113),Z2035,Z2796,Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4075 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1183,(R u101 Z2316 101),(R (R Z3102 u116 116) u122 122)⟩,⟨⟨(R u14 Z441 14),Z4140,(R u14 Z441 14),(R u14 Z441 14)⟩,(R u14 Z1503 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3304⟩,⟨(R u7 Z707 7),(R u101 Z1889 101),Z2663,Z3753⟩,⟨(R u27 Z935 27),(R u121 Z2106 121),Z2821,Z3954⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4092,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z1205,(R u14 Z2344 14),(R u121 Z3142 121)⟩,⟨⟨(R u27 Z499 27),Z4156,(R u27 Z499 27),(R u27 Z499 27)⟩,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R u57 Z2490 57),Z3351⟩,⟨Z758,(R u37 Z1913 37),(R Z2748 u113 113),Z3868⟩,⟨(R Z1017 u82 82),Z2154,Z2859,Z3992⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4108 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 (R u90 Z1270 90) 121),(R Z2380 u78 78),Z3198⟩,⟨Z573,Z1725,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3488⟩,⟨Z778,(R u37 (R u7 Z1974 7) 37),Z2773,Z3919⟩,⟨(R Z1072 u69 69),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z2908 u116 116),Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4063,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u7 Z1139 7),(R Z2274 u100 100),(R u121 Z3028 121)⟩,⟨⟨(R u71 Z369 71),Z4128,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1445 u91 91) u96 96),Z2420,Z3260⟩,⟨(R (R Z647 u69 69) u78 78),Z1822,Z2651,Z3661⟩,⟨Z877,(R Z2059 u100 100),Z2800,Z3940⟩⟩,⟨⟨⟨Z141,(R Z4079 u100 100),Z141,Z141⟩,Z1189,Z2325,(R u57 Z3110 57)⟩,⟨⟨(R u14 Z453 14),Z4144,(R u14 Z453 14),(R u14 Z453 14)⟩,(R u14 Z1510 14),Z2466,(R Z3314 u96 96)⟩,⟨(R u7 Z720 7),(R u101 Z1895 101),Z2667,Z3757⟩,⟨(R Z968 u91 91),Z2122,Z2832,Z3958⟩⟩,⟨⟨⟨Z289,Z4096,Z289,Z289⟩,Z1220,(R u14 Z2348 14),(R u121 Z3150 121)⟩,⟨⟨(R u27 Z512 27),Z4160,(R u27 Z512 27),(R u27 Z512 27)⟩,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z2503 57),Z3375⟩,⟨Z764,(R u101 Z1934 101),Z2758,Z3900⟩,⟨(R (R Z1022 u82 82) u116 116),(R Z2164 u122 122),Z2875,Z3996⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4112 u100 100),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u90 Z1317 90),Z2386,(R (R Z3209 u94 94) u122 122)⟩,⟨Z588,Z1729,Z2601,Z3505⟩,⟨(R (R Z808 u78 78) u96 96),(R u101 (R u71 Z2000 71) 101),Z2780,Z3923⟩,⟨Z1080,Z2219,(R u57 Z2923 57),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4067 u96 96) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1165 71),(R u37 Z2285 37),(R Z3050 u91 91)⟩,⟨⟨(R u65 Z415 65),Z4132,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1471 u31 31) u157 157),Z2434,Z3291⟩,⟨(R u14 Z664 14),(R (R Z1842 u44 44) u164 164),Z2655,Z3668⟩,⟨Z887,(R u57 Z2070 57),Z2806,Z3946⟩⟩,⟨⟨⟨Z158,Z4084,Z158,Z158⟩,Z1195,(R u14 Z2333 14),(R u57 Z3117 57)⟩,⟨⟨Z470,Z4148,Z470,Z470⟩,(R u14 Z1520 14),Z2474,Z3318⟩,⟨(R u71 Z736 71),(R u101 Z1901 101),(R u37 Z2712 37),Z3818⟩,⟨Z973,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2837,(R Z3984 u96 96)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4100,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1229 u96 96),Z2358,Z3178⟩,⟨⟨(R Z540 u91 91),Z4164,(R Z540 u91 91),(R Z540 u91 91)⟩,(R u37 (R u1 Z1677 1) 37),Z2551,Z3385⟩,⟨(R u14 Z770 14),(R u101 Z1938 101),Z2765,Z3908⟩,⟨Z1032,(R Z2169 u122 122),(R (R Z2884 u64 64) u184 184),(R Z4002 u96 96)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4116,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z2394,(R (R (R (R Z3233 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z596,Z1755,(R (R Z2616 u59 59) u179 179),Z3525⟩,⟨(R u1 Z821 1),Z2025,Z2786,Z3927⟩,⟨Z1089,Z2250,(R u57 Z2927 57),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4056,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1106,Z2259,(R u121 Z2938 121)⟩,⟨⟨(R Z360 u136 136),Z4121,(R Z360 u136 136),(R Z360 u136 136)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2406,Z3246⟩,⟨(R u14 Z605 14),Z1787,(R (R Z2643 u113 113) u116 116),Z3632⟩,⟨(R u65 Z849 65),Z2031,Z2793,Z3932⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4072 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1174 71),(R u101 Z2307 101),(R (R Z3099 u116 116) u122 122)⟩,⟨⟨(R u65 Z430 65),Z4137,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1497 u94 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3298⟩,⟨(R (R u14 Z674 14) u142 142),(R u37 Z1880 37),Z2660,Z3696⟩,⟨Z924,(R u121 Z2096 121),Z2813,Z3951⟩⟩,⟨⟨⟨Z163,Z4089,Z163,Z163⟩,Z1200,Z2341,(R u121 Z3136 121)⟩,⟨⟨Z494,Z4153,Z494,Z494⟩,(R (R Z1604 u91 91) u96 96),Z2485,Z3325⟩,⟨(R u71 Z748 71),(R u37 Z1908 37),(R u101 Z2734 101),Z3825⟩,⟨(R (R Z995 u28 28) u148 148),Z2148,Z2855,Z3989⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4105 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1253 57),Z2372,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1712,(R (R Z2567 u58 58) u178 178),Z3425⟩,⟨Z775,(R u37 (R u7 Z1962 7) 37),Z2770,(R Z3915 u100 100)⟩,⟨Z1056,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2900,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4060,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1128 u82 82) u94 94),Z2268,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R u71 Z366 71),Z4125,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u90 Z1435 90),Z2412,Z3257⟩,⟨Z641,(R Z1814 u100 100),Z2648,Z3644⟩,⟨Z868,Z2051,Z2797,Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4076 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1184,(R u101 Z2317 101),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z444,Z4141,Z444,Z444⟩,Z1504,Z2462,Z3307⟩,⟨(R u7 Z710 7),(R u101 Z1890 101),Z2664,Z3754⟩,⟨Z940,(R u121 Z2109 121),Z2824,Z3955⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4093,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1209,(R u14 Z2345 14),(R u121 Z3143 121)⟩,⟨⟨Z500,Z4157,Z500,Z500⟩,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R u57 Z2493 57),Z3352⟩,⟨(R u14 Z759 14),(R Z1931 u166 166),Z2753,Z3895⟩,⟨(R (R Z1018 u82 82) u116 116),Z2156,Z2862,Z3993⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4109 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 (R u90 Z1271 90) 121),Z2382,(R Z3205 u122 122)⟩,⟨Z578,Z1726,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3495⟩,⟨Z791,(R u101 (R u71 Z1988 71) 101),Z2776,Z3920⟩,⟨(R Z1073 u69 69),Z2201,Z2909,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4064,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1145 7),(R Z2275 u100 100),(R u121 Z3036 121)⟩,⟨⟨(R u71 Z370 71),Z4129,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1447,Z2427,Z3261⟩,⟨(R u14 Z656 14),Z1825,Z2652,Z3663⟩,⟨Z880,(R Z2060 u100 100),Z2802,Z3941⟩⟩,⟨⟨⟨Z155,(R Z4080 u100 100),Z155,Z155⟩,Z1191,Z2329,(R u57 Z3111 57)⟩,⟨⟨Z455,Z4145,Z455,Z455⟩,(R u14 Z1514 14),Z2467,(R Z3315 u96 96)⟩,⟨(R u7 Z723 7),(R u101 Z1896 101),Z2700,Z3769⟩,⟨(R Z969 u91 91),Z2126,Z2833,Z3959⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z4097,(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,Z1221,(R u14 Z2349 14),Z3155⟩,⟨⟨Z515,Z4161,Z515,Z515⟩,Z1659,Z2511,Z3380⟩,⟨Z765,(R u101 Z1935 101),Z2760,Z3901⟩,⟨Z1023,(R Z2166 u122 122),(R (R Z2880 u64 64) u184 184),Z3997⟩⟩,⟨⟨⟨Z334,(R Z4113 u100 100),Z334,Z334⟩,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z2388,(R (R Z3210 u94 94) u122 122)⟩,⟨Z593,Z1732,Z2607,Z3506⟩,⟨Z811,Z2011,Z2781,Z3924⟩,⟨Z1083,Z2220,(R u57 Z2924 57),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4068 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1167 71),(R u37 Z2291 37),Z3052⟩,⟨⟨(R u65 Z418 65),Z4133,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1473 u31 31) u157 157),Z2435,Z3292⟩,⟨(R u14 Z665 14),(R (R Z1843 u44 44) u164 164),Z2656,Z3670⟩,⟨Z917,(R u57 Z2074 57),Z2807,Z3947⟩⟩,⟨⟨⟨Z159,Z4085,Z159,Z159⟩,Z1196,Z2335,(R u57 Z3118 57)⟩,⟨⟨(R u90 Z476 90),Z4149,(R u90 Z476 90),(R u90 Z476 90)⟩,(R Z1522 u26 26),Z2475,Z3319⟩,⟨(R u71 Z739 71),(R u101 (R Z1904 u69 69) 101),(R u37 Z2714 37),Z3820⟩,⟨Z976,(R (R Z2142 u58 58) u170 170),Z2839,Z3985⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4101,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1235,Z2361,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R Z544 u91 91),Z4165,(R Z544 u91 91),(R Z544 u91 91)⟩,(R u37 (R u1 Z1678 1) 37),Z2560,Z3386⟩,⟨(R u14 Z771 14),(R u101 Z1939 101),Z2766,(R Z3909 u96 96)⟩,⟨(R Z1044 u5 5),Z2170,(R (R Z2885 u64 64) u184 184),Z4003⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4117,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z2395,(R (R (R (R Z3234 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z597,(R (R Z1760 u66 66) u100 100),(R (R Z2618 u59 59) u179 179),Z3545⟩,⟨(R u1 Z823 1),Z2026,Z2788,Z3928⟩,⟨Z1091,Z2252,(R u57 Z2928 57),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4057,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1123 u82 82) u94 94),Z2261,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z363 71),Z4122,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),Z2408,Z3247⟩,⟨(R u14 Z609 14),Z1788,(R (R Z2644 u113 113) u116 116),Z3633⟩,⟨(R u65 Z851 65),Z2033,Z2794,Z3933⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4073 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1175 71),(R u101 Z2310 101),(R (R Z3100 u116 116) u122 122)⟩,⟨⟨Z436,Z4138,Z436,Z436⟩,(R Z1498 u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3301⟩,⟨(R (R u14 Z676 14) u142 142),(R u37 Z1885 37),Z2661,Z3742⟩,⟨(R u27 Z926 27),(R u121 Z2100 121),Z2815,Z3952⟩⟩,⟨⟨⟨Z164,Z4090,Z164,Z164⟩,Z1202,(R u14 Z2342 14),(R u121 Z3137 121)⟩,⟨⟨(R u27 Z496 27),Z4154,(R u27 Z496 27),(R u27 Z496 27)⟩,Z1620,Z2486,Z3327⟩,⟨(R u71 Z749 71),(R u37 Z1910 37),(R u101 Z2736 101),Z3854⟩,⟨(R (R Z996 u28 28) u148 148),Z2150,Z2856,Z3990⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4106 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u57 Z1254 57),(R Z2377 u78 78),Z3186⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1723,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3427⟩,⟨Z776,(R u37 (R u7 Z1971 7) 37),Z2771,(R Z3916 u100 100)⟩,⟨Z1058,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z2906 u116 116),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4061,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1132 7),(R Z2270 u100 100),(R u121 Z3026 121)⟩,⟨⟨(R u71 Z367 71),Z4126,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u90 Z1436 90),Z2414,Z3258⟩,⟨Z644,Z1817,Z2649,Z3645⟩,⟨Z871,Z2053,Z2798,Z3937⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4077 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1186,(R u101 Z2320 101),Z3105⟩,⟨⟨(R u14 Z447 14),Z4142,(R u14 Z447 14),(R u14 Z447 14)⟩,(R u14 Z1508 14),Z2463,(R Z3312 u96 96)⟩,⟨(R u7 Z714 7),(R u101 Z1891 101),Z2665,Z3755⟩,⟨Z947,Z2112,Z2829,Z3956⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4094,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1212,Z2346,(R u121 Z3144 121)⟩,⟨⟨(R u27 Z503 27),Z4158,(R u27 Z503 27),(R u27 Z503 27)⟩,(R (R (R Z1630 u31 31) u64 64) u160 160),(R u57 Z2497 57),Z3353⟩,⟨(R u14 Z761 14),(R u101 Z1932 101),Z2754,Z3896⟩,⟨(R (R Z1019 u82 82) u116 116),Z2158,Z2863,Z3994⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4110 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1279 121),Z2383,(R (R Z3206 u94 94) u122 122)⟩,⟨Z584,Z1727,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3500⟩,⟨Z802,(R u101 (R u71 Z1997 71) 101),Z2777,Z3921⟩,⟨Z1076,Z2217,(R Z2910 u116 116),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4065 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1148 7),Z2276,(R u121 Z3037 121)⟩,⟨⟨Z386,Z4130,Z386,Z386⟩,(R (R Z1469 u31 31) u157 157),Z2430,Z3262⟩,⟨(R u14 Z662 14),Z1831,Z2653,Z3665⟩,⟨Z883,Z2064,Z2803,Z3944⟩⟩,⟨⟨⟨Z156,Z4082,Z156,Z156⟩,Z1193,Z2330,(R u57 Z3112 57)⟩,⟨⟨(R u14 Z458 14),Z4146,(R u14 Z458 14),(R u14 Z458 14)⟩,Z1515,Z2472,(R Z3316 u96 96)⟩,⟨(R (R Z728 u31 31) u143 143),(R u101 Z1898 101),(R u37 Z2703 37),Z3811⟩,⟨Z970,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2834,Z3980⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z4098,(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,Z1224,Z2350,Z3158⟩,⟨⟨Z523,Z4162,Z523,Z523⟩,(R u37 (R u1 Z1666 1) 37),Z2541,Z3382⟩,⟨Z768,(R u101 Z1936 101),Z2762,Z3902⟩,⟨Z1027,(R Z2167 u122 122),(R (R Z2881 u64 64) u184 184),Z3998⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4114,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R (R u90 Z1337 90) u94 94) u122 122),Z2389,Z3211⟩,⟨Z594,Z1734,Z2613,Z3519⟩,⟨(R u1 Z814 1),Z2022,Z2783,Z3925⟩,⟨Z1087,Z2221,(R u57 Z2925 57),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4069 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1169 71),(R u37 Z2294 37),Z3085⟩,⟨⟨(R u65 Z421 65),Z4134,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1494 u94 94),Z2437,Z3293⟩,⟨(R u14 Z668 14),(R (R Z1844 u44 44) u164 164),Z2657,Z3689⟩,⟨Z918,(R u57 Z2076 57),Z2808,(R Z3948 u100 100)⟩⟩,⟨⟨⟨Z160,Z4086,Z160,Z160⟩,Z1197,(R u14 Z2336 14),(R u57 Z3123 57)⟩,⟨⟨(R u90 Z482 90),Z4150,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1594,Z2482,Z3321⟩,⟨(R u71 Z742 71),Z1905,(R u37 Z2716 37),Z3821⟩,⟨Z982,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2841,Z3986⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4102,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 (R u27 Z1248 27) 57),Z2366,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨Z546,Z4166,Z546,Z546⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2562 u58 58) u178 178),Z3388⟩,⟨(R u14 Z772 14),(R u101 Z1940 101),Z2767,(R Z3910 u96 96)⟩,⟨(R Z1046 u5 5),Z2181,Z2887,Z4004⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4118,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u27 Z1355 27),Z2398,(R (R (R (R Z3236 u31 31) u59 59) u64 64) u191 191)⟩,⟨Z598,(R (R Z1761 u66 66) u100 100),(R (R Z2619 u59 59) u179 179),Z3550⟩,⟨(R u1 Z827 1),Z2028,Z2790,Z3929⟩,⟨Z1095,Z2253,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4053 u100 100)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
