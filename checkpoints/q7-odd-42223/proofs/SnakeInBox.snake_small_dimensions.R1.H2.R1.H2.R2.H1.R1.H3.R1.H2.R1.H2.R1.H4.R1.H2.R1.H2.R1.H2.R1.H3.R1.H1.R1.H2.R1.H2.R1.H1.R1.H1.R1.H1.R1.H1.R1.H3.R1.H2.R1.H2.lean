import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15436734566) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1466515) (lf 8302034753247350751392) (lf 3359035)) (node (lf 15944596496403) (lf 69823350956063) (lf 62129722662957) (lf 3375473)) (node (lf 6375858207) (lf 1794255) (lf 1666398938913718322) (lf 100065759117336)) (node (lf 10920940892388331913224) (lf 1540278906820018198) (lf 9482770506746634698944) (lf 105565330604086))) (node (node (node (lf 581639) (lf 126458199326806) (lf 581639) (lf 581639)) (lf 855785096552530070) (lf 13134568224772871192612) (lf 3424585)) (node (lf 47830433718291) (lf 1441187619047604256) (lf 139104396091597) (lf 3391869)) (node (lf 123705863938193) (lf 663631) (lf 8255266875) (lf 94568469331996)) (node (lf 59926672416811) (lf 15101272277) (lf 3195149) (lf 12482895930))) (node (node (node (lf 42334217805837) (lf 138554572243056) (lf 42334217805837) (lf 42334217805837)) (lf 12953526425) (lf 130857387475110) (lf 3539285)) (node (lf 1261025489527685140) (lf 6778626117) (lf 110620845065368920025317422) (lf 11274616839)) (node (lf 55528357404707) (lf 6107603027) (lf 17249050875) (lf 94569274638376)) (node (lf 12819226795) (lf 9224371956933029675162) (lf 3490073) (lf 15033958464))) (node (node (lf 3288473609) (lf 1581213) (lf 7449960547) (lf 3375461)) (node (lf 1286173) (lf 5436383241) (lf 13577312605488242360368) (lf 14362402902)) (node (lf 100616656707747) (lf 1531274456545656852) (lf 1153061708313116862) (lf 100067101294636)) (node (lf 62126769446929) (lf 139103322218653) (lf 3424553) (lf 15435874371)))) (node (node (node (node (lf 1597587) (lf 16913129596) (lf 1597587) (lf 1597587)) (lf 1515699) (lf 9445746396616225063072) (lf 3350935)) (node (lf 46731190542357) (lf 69823216705583) (lf 68726792429613) (lf 3482023)) (node (lf 12819095703) (lf 7315529805) (lf 16778936498) (lf 13087473688)) (node (lf 96768366002312) (lf 122610110881943) (lf 3252619) (lf 13893025846))) (node (node (node (lf 1630343) (lf 15302656100) (lf 1630343) (lf 1630343)) (lf 12416639145) (lf 1876164) (lf 3162443)) (node (lf 47832446984211) (lf 1441187619047604256) (lf 130307497500845) (lf 3506557)) (node (lf 1335331) (lf 1712335) (lf 17114816747) (lf 10469531676)) (node (lf 11068532859376786243596) (lf 1794139) (lf 3244303) (lf 15033909306))) (node (node (lf 9961593105864873607174) (lf 11585104751532957909034) (lf 57731273498665) (lf 3473751)) (node (lf 88520954929301) (lf 55531042086981) (lf 140203907735783) (lf 12214255623)) (node (lf 55528357404677) (lf 14430150867) (lf 69826438225983) (lf 11274838056)) (node (lf 1450033) (lf 68725718556749) (lf 3277083) (lf 138551351017536))) (node (node (lf 11879456905) (lf 2072733) (lf 16846266603) (lf 3506533)) (node (lf 10478164982626875768844) (lf 1477237857080344584) (lf 141303419347121) (lf 15301927012)) (node (lf 127005875298467) (lf 119311307415701) (lf 141304359002337) (lf 13087637548)) (node (lf 132503030800529) (lf 52232909938719) (lf 3309867) (lf 16913031292)))) (node (node (node (node (lf 2483101701) (lf 15034122324) (lf 2483101701) (lf 2483101701)) (lf 1499191) (lf 7181492323) (lf 3473729)) (node (lf 10537312403) (lf 96114251522628260181950494) (lf 132507057873125) (lf 3473779)) (node (lf 35736342749209) (lf 7315628109) (lf 1769656) (lf 117657945423896)) (node (lf 32438747504683) (lf 972895731106496662) (lf 3350935) (lf 125356540198966))) (node (node (node (lf 2751537157) (lf 17047486590) (lf 2751537157) (lf 2751537157)) (lf 101717107875993) (lf 13208364209916567371846) (lf 3293515)) (node (lf 118209782161559) (lf 565315) (lf 62129856929895) (lf 3408255)) (node (lf 6644097059) (lf 1712209) (lf 16846119099) (lf 116558702215196)) (node (lf 4228259887) (lf 6376087635) (lf 3490065) (lf 138550948364346))) (node (node (lf 1695889) (lf 12819325083) (lf 7584161893) (lf 3162463)) (node (lf 119307280490633) (lf 125358017388738) (lf 9372026984762365821102) (lf 12885426183)) (node (lf 56627600613411) (lf 14430134419) (lf 141304358985967) (lf 116559507521576)) (node (lf 62126769446959) (lf 123709890978005) (lf 3178785) (lf 14227767363))) (node (node (lf 1812127763) (lf 35738356244535) (lf 1941613) (lf 3424615)) (node (lf 2214846487) (lf 745549) (lf 1153054011731607728) (lf 16107233392)) (node (lf 1384489) (lf 972894631594852500) (lf 141304358904033) (lf 117659287601196)) (node (lf 3959873587) (lf 140202833862875) (lf 3457325) (lf 14228774996)))) (node (node (node (node (lf 78582687194285503361908741) (lf 138552693194836) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1396149973036711958) (lf 59930162274341) (lf 3211591)) (node (lf 14295474325) (lf 7084410014100092207262) (lf 130307900350637) (lf 3449251)) (node (lf 35736342700049) (lf 14832738501) (lf 8389615723) (lf 131951596797976)) (node (lf 10994736881380318601250) (lf 14564384981) (lf 3514795) (lf 139650191573046))) (node (node (node (lf 2751668233) (lf 139653278580836) (lf 2751668233) (lf 2751668233)) (lf 12416524441) (lf 15973802182) (lf 3391829)) (node (lf 7895918115861830975622) (lf 1614019) (lf 69826572574767) (lf 10200743943)) (node (lf 12013854883) (lf 132506252353741) (lf 208915598884972) (lf 126454307012636)) (node (lf 7449468967) (lf 104576584825608357357961242) (lf 3375385) (lf 12885549120))) (node (node (lf 1695919) (lf 1532061) (lf 1925227) (lf 3318163)) (node (lf 50031738724379) (lf 963883583311200390) (lf 62129856716849) (lf 1695879)) (node (lf 56628540203047) (lf 1531274456545771588) (lf 140204578824383) (lf 126455112319016)) (node (lf 62126769446957) (lf 139103322218709) (lf 3260711) (lf 1835075))) (node (node (lf 10403111059) (lf 35738356211759) (lf 59930565189677) (lf 3309933)) (node (lf 4228112411) (lf 12175328519692063703106) (lf 1007667) (lf 17046757502)) (node (lf 10920688686960707141640) (lf 52232641372183) (lf 141304224686305) (lf 131952938975276)) (node (lf 3959840787) (lf 9371950412022486253726) (lf 3424567) (lf 1835215))))) (node (node (node (node (node (lf 1204359) (lf 16107044943) (lf 1204359) (lf 1204359)) (lf 12282388643) (lf 9445746397716005191840) (lf 3391803)) (node (lf 46730922074131) (lf 34638576148527) (lf 68727060930637) (lf 3408241)) (node (lf 10805829783) (lf 1925327) (lf 2056403) (lf 102264782405656)) (node (lf 101716705222823) (lf 1540282755446259734) (lf 3187075) (lf 12214362166))) (node (node (node (lf 1122439) (lf 131955757547606) (lf 1122439) (lf 1122439)) (lf 828762948696850582) (lf 13134568226422339960868) (lf 3457353)) (node (lf 30238650343447) (lf 175926223028272) (lf 132507057627309) (lf 3416479)) (node (lf 123705863905425) (lf 647239) (lf 17114833147) (lf 100066027552796)) (node (lf 59926672416781) (lf 123709622493337) (lf 3326221) (lf 13893058618))) (node (node (node (lf 9887797112474236461060) (lf 139654083887216) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12416524441) (lf 130857387475110) (lf 3359063)) (node (lf 1261021641035644936) (lf 6778691653) (lf 110621361574202983892762670) (lf 11275395112)) (node (lf 24741763391493) (lf 5704933395) (lf 17249050861) (lf 100066832859176)) (node (lf 12819226791) (lf 1810525) (lf 3522841) (lf 125357211287616))) (node (node (lf 3288604689) (lf 2072769) (lf 7449960491) (lf 3391845)) (node (lf 51129237069845) (lf 1477237857751449668) (lf 13577312604388730732592) (lf 1835015)) (node (lf 127004935774371) (lf 119311307530437) (lf 1148555359906676926) (lf 102266124582956)) (node (lf 132503030849705) (lf 139103053717661) (lf 3457321) (lf 16107044931)))) (node (node (node (node (lf 1597603) (lf 17046683727) (lf 1597603) (lf 1597603)) (lf 12416606357) (lf 6913040483) (lf 3375425)) (node (lf 46730922074117) (lf 69823216705567) (lf 59930162339885) (lf 3539313)) (node (lf 14966579351) (lf 5436448781) (lf 2097368) (lf 10201194520)) (node (lf 101166412513416) (lf 119311441649815) (lf 3285391) (lf 116560447045686))) (node (node (node (lf 1122313) (lf 15436873830) (lf 1122313) (lf 1122313)) (lf 12416639129) (lf 15839568068) (lf 3195211)) (node (lf 47832447049751) (lf 175926222913568) (lf 9298240007368015970476) (lf 3539325)) (node (lf 2617548835) (lf 1695943) (lf 17114816731) (lf 13087506460)) (node (lf 11879686315) (lf 6376104027) (lf 3260687) (lf 125356808634426))) (node (node (lf 1187975) (lf 11585104751532957909018) (lf 7584161895) (lf 3490135)) (node (lf 84122774184073) (lf 55531042021381) (lf 132507192058031) (lf 12214919222)) (node (lf 10773096719422698307588) (lf 14698586323) (lf 1720444884832075870) (lf 13087604776)) (node (lf 35737416622125) (lf 51132995575837) (lf 3326235) (lf 139650862661696))) (node (node (lf 11879587985) (lf 16979959965) (lf 16846282987) (lf 3539301)) (node (lf 10805813397) (lf 1477237857751449608) (lf 1153054011731837136) (lf 15435874311)) (node (lf 6715398561535624495238) (lf 121510330671253) (lf 17249067249) (lf 11543371820)) (node (lf 7084346957107568115856) (lf 69825364418591) (lf 3326251) (lf 17046683715)))) (node (node (node (node (lf 2483134469) (lf 125358553464916) (lf 2483134469) (lf 2483134469)) (lf 34638307680295) (lf 6913024035) (lf 3506497)) (node (lf 14295408787) (lf 140200551866551) (lf 139104396091627) (lf 3506547)) (node (lf 18143888220177) (lf 7315496973) (lf 17181638840) (lf 15033630744)) (node (lf 32438613270563) (lf 999917878962077846) (lf 3391749) (lf 126456051843126))) (node (node (node (lf 22541666230281) (lf 126459138850916) (lf 22541666230281) (lf 22541666230281)) (lf 12416639145) (lf 13208364209916567371814) (lf 3342667)) (node (lf 118209782145171) (lf 581699) (lf 69826572574827) (lf 3441023)) (node (lf 6644129827) (lf 7583965261) (lf 9372081034554964132026) (lf 117658213859356)) (node (lf 7449485359) (lf 6376087579) (lf 3358995) (lf 139650460008506))) (node (node (lf 1302663) (lf 9224227823600260169882) (lf 62129454227497) (lf 3211615)) (node (lf 7969822190145161576596) (lf 1630279) (lf 1974385) (lf 12886007872)) (node (lf 30239724216359) (lf 8043744303020015894674) (lf 141304358985951) (lf 117659019165736)) (node (lf 35737416605737) (lf 139103322218715) (lf 3391779) (lf 14228676692))) (node (node (lf 5570256915) (lf 35738356244527) (lf 62129722712165) (lf 3457383)) (node (lf 4228128799) (lf 745551) (lf 1153054011597390000) (lf 16912449543)) (node (lf 26940786663461) (lf 990909030104334484) (lf 17249050865) (lf 15033794604)) (node (lf 3691405347) (lf 140202833862871) (lf 3522861) (lf 14362001487)))) (node (node (node (node (lf 73735) (lf 139652204838996) (lf 73735) (lf 73735)) (lf 1396146124410372118) (lf 13134568226422340206660) (lf 3227975)) (node (lf 954848893111279762) (lf 9371810785588751483038) (lf 139104396091621) (lf 3187075)) (node (lf 10625473221738958618640) (lf 15906480325) (lf 8389615707) (lf 138548666662936)) (node (lf 1053937981860438178) (lf 15101272279) (lf 3522821) (lf 105565599039546))) (node (node (node (lf 83572548509830) (lf 131956831289446) (lf 83572548509830) (lf 83572548509830)) (lf 1515689) (lf 15973802150) (lf 3424597)) (node (lf 1253401) (lf 1630403) (lf 69826438324327) (lf 10201653272)) (node (lf 97867944738979) (lf 1080978823360118928) (lf 208915598884956) (lf 131951865233436)) (node (lf 7449600047) (lf 14967087323) (lf 3408153) (lf 13893107776))) (node (node (lf 927837191354318982) (lf 2072763) (lf 7449976939) (lf 3342687)) (node (lf 10404368998033204142098) (lf 1035941177349128326) (lf 13577312605488510992464) (lf 14227767303)) (node (lf 88858040197222780681601030) (lf 1531274456545771540) (lf 1153061709118554334) (lf 131952670539816)) (node (lf 62125695672337) (lf 123709890928797) (lf 3309863) (lf 1835203))) (node (node (lf 12013723795) (lf 35738356211743) (lf 68726792478765) (lf 3211631)) (node (lf 6375596059) (lf 1695949) (lf 811091) (lf 85772107743256)) (node (lf 10920940892388331929636) (lf 1540282755446358086) (lf 17248952545) (lf 138550008840236)) (node (lf 1499315) (lf 141302345490653) (lf 3473719) (lf 15301640271))))) (node (node (node (node (node (lf 1335431) (lf 16107823216) (lf 1335431) (lf 1335431)) (lf 12282388627) (lf 9445746397716005126304) (lf 3522875)) (node (lf 46731190509587) (lf 34638576148511) (lf 68727060930605) (lf 3441009)) (node (lf 12819112095) (lf 1053962173398220994) (lf 2056371) (lf 105563317338136)) (node (lf 828759099802173576) (lf 119311441748119) (lf 3195139) (lf 13087719478))) (node (node (node (lf 1237127) (lf 138552827412566) (lf 1237127) (lf 1237127)) (lf 855785096552431766) (lf 1933541) (lf 3490121)) (node (lf 47830836387863) (lf 175926223028256) (lf 139104127590605) (lf 3441021)) (node (lf 123708011454617) (lf 778319) (lf 16980599019) (lf 102265050841116)) (node (lf 11068532859376786292772) (lf 14564368537) (lf 3162383) (lf 116560715481146))) (node (node (node (lf 9887797121270329483268) (lf 139654889193596) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1531963) (lf 62129454243941) (lf 3408215)) (node (lf 1261025489527685128) (lf 5704818693) (lf 132507192090855) (lf 11543085063)) (node (lf 55528357437477) (lf 6107619411) (lf 1153060609606910172) (lf 102265856147496)) (node (lf 16040452263) (lf 68725718605909) (lf 3195163) (lf 126456722931776))) (node (node (lf 5436088337) (lf 1417373) (lf 7181459499) (lf 3424613)) (node (lf 51129237020685) (lf 1477224662940811272) (lf 141303419363565) (lf 1835143)) (node (lf 100617059377319) (lf 117112149942421) (lf 17249067261) (lf 105564659515436)) (node (lf 106114751766697) (lf 1826911) (lf 3506473) (lf 16107724912)))) (node (node (node (node (lf 106663500726406) (lf 17047347326) (lf 106663500726406) (lf 106663500726406)) (lf 1515669) (lf 7181475939) (lf 3408193)) (node (lf 46731190509573) (lf 69823216672815) (lf 68726792233005) (lf 3359091)) (node (lf 1318945) (lf 6241755205) (lf 2097336) (lf 13892780056)) (node (lf 101166882300040) (lf 999917878962176198) (lf 3293443) (lf 117659958689846))) (node (node (node (lf 22541666164741) (lf 16107962480) (lf 22541666164741) (lf 22541666164741)) (lf 1515703) (lf 1892455) (lf 3244363)) (node (lf 84023517438318590189256710) (lf 106115691389105) (lf 9298226494919463764140) (lf 3359103)) (node (lf 2885984291) (lf 1827023) (lf 17114816699) (lf 10469629980)) (node (lf 15906250925) (lf 6241869907) (lf 3293455) (lf 126456320278586))) (node (node (lf 1302673) (lf 94905178124557991190806554) (lf 62129454243881) (lf 3539287)) (node (lf 119307280507029) (lf 125908377247941) (lf 140203907735727) (lf 12482723847)) (node (lf 1368103) (lf 14295916691) (lf 1720444884832075838) (lf 11274936360)) (node (lf 62125695688749) (lf 68725718556701) (lf 3391773) (lf 1695811))) (node (node (lf 14027071633) (lf 1135012671697289372) (lf 16040943787) (lf 3359079)) (node (lf 14832345237) (lf 1477237857751433224) (lf 1153054011731837104) (lf 15436144742)) (node (lf 8486285992611741450374) (lf 990910679573217476) (lf 17249067233) (lf 13892943916)) (node (lf 8855301943827497320592) (lf 12913148743045081579550) (lf 3375405) (lf 17047249022)))) (node (node (node (node (lf 4630618117) (lf 126458065109076) (lf 4630618117) (lf 4630618117)) (lf 34638307581975) (lf 106993846205060452603936802) (lf 3522881)) (node (lf 10537345173) (lf 140200551866527) (lf 132507057873069) (lf 3539315)) (node (lf 35736342732825) (lf 14027432133) (lf 2056315) (lf 125354526933016)) (node (lf 58827831877675) (lf 999917328870719638) (lf 3416479) (lf 131953610063926))) (node (node (node (lf 1677860873) (lf 131956697071716) (lf 1677860873) (lf 1677860873)) (lf 12416639129) (lf 13208337187768711561254) (lf 3178833)) (node (lf 118209782210711) (lf 680003) (lf 62129856929839) (lf 3473791)) (node (lf 87650737709102135901454371) (lf 7583965201) (lf 2072701) (lf 15033663516)) (node (lf 4228243499) (lf 6107586587) (lf 3211543) (lf 12885450816))) (node (node (lf 1433735) (lf 1581243) (lf 7047258153) (lf 3277151)) (node (lf 32437673631771) (lf 6912925767) (lf 62129856946257) (lf 1597575)) (node (lf 56628540153895) (lf 1744981) (lf 141304358887615) (lf 15033761832)) (node (lf 62125695672361) (lf 123709890977949) (lf 3309861) (lf 14362001475))) (node (node (lf 82814444134824463330082835) (lf 35738356244511) (lf 68727060930667) (lf 3506535)) (node (lf 6375612447) (lf 876623) (lf 1007715) (lf 16912539772)) (node (lf 22542605918217) (lf 990910679573102740) (lf 17249050849) (lf 125355869110316)) (node (lf 3691405331) (lf 140202699612375) (lf 3359031) (lf 14362992726)))) (node (node (node (node (lf 188423) (lf 15034138710) (lf 188423) (lf 188423)) (lf 1396149973036613654) (lf 13134568226422340206628) (lf 3375433)) (node (lf 1237015) (lf 1581121) (lf 132507057823949) (lf 3219847)) (node (lf 123705863954589) (lf 15906611405) (lf 8389615675) (lf 139648178307096)) (node (lf 1053944579064430763) (lf 123709622509721) (lf 3547567) (lf 12482797626))) (node (node (node (lf 24740957921293) (lf 138553901154406) (lf 24740957921293) (lf 24740957921293)) (lf 1515673) (lf 130857387475110) (lf 3473749)) (node (lf 18143619768341) (lf 1728707) (lf 61030076833839) (lf 10469212167)) (node (lf 24741763391523) (lf 1728595) (lf 1711436586065690716) (lf 138548935098396)) (node (lf 12819243183) (lf 16846135515) (lf 3424537) (lf 116561118134336))) (node (node (lf 5435957261) (lf 12550774941) (lf 7315742819) (lf 3514795)) (node (lf 10404369013426501156891) (lf 7047094343) (lf 13577312605488510992432) (lf 14228185172)) (node (lf 88859811084653856798556166) (lf 1531270608053633044) (lf 1153061709118554302) (lf 138549740404776)) (node (lf 35737416572945) (lf 139103322218701) (lf 3375401) (lf 15301640259))) (node (node (lf 14161207443) (lf 69823350956087) (lf 68727060930661) (lf 3285391)) (node (lf 4228112407) (lf 1794253) (lf 811059) (lf 92369177608216)) (node (lf 10920940888539839889416) (lf 12617996332616565440534) (lf 17248952513) (lf 139649520484396)) (node (lf 1532083) (lf 123709890961617) (lf 3506487) (lf 15302516836))))) (node (node (node (node (node (lf 1335443) (lf 16912449615) (lf 1335443) (lf 1335443)) (lf 12550824099) (lf 9445746397715736690848) (lf 3277119)) (node (lf 15944596496389) (lf 69823216705591) (lf 68726792429645) (lf 3457393)) (node (lf 10671579287) (lf 1679437) (lf 1728691) (lf 10201096216)) (node (lf 101166882300070) (lf 122610110881991) (lf 3227907) (lf 12214460470))) (node (node (node (lf 1368199) (lf 139652339056726) (lf 1368199) (lf 1368199)) (lf 855784546461073558) (lf 15839568068) (lf 3539273)) (node (lf 47832447000599) (lf 1441187619047604256) (lf 139104127590573) (lf 3473789)) (node (lf 7084274890716363292816) (lf 909391) (lf 16980599003) (lf 105563585773596)) (node (lf 11068532859376786292748) (lf 15101272217) (lf 3211535) (lf 117660227125306))) (node (node (lf 647199) (lf 11584834533905444192282) (lf 7047274597) (lf 3424599)) (node (lf 1261025489527668744) (lf 6778560517) (lf 140203907735787) (lf 11543830572)) (node (lf 55528088969221) (lf 5839151123) (lf 2089087) (lf 105564391079976)) (node (lf 16040583343) (lf 68725718605853) (lf 3244315) (lf 131954281152576))) (node (node (lf 82209907429036952849055752) (lf 2072749) (lf 16040960235) (lf 3457381)) (node (lf 10478164982626875818004) (lf 12101532530699875680264) (lf 132507192107217) (lf 15301640199)) (node (lf 127005875314855) (lf 121510599237829) (lf 141304359002353) (lf 11543273516)) (node (lf 132503030833321) (lf 69825364451415) (lf 3522857) (lf 16912449603)))) (node (node (node (node (lf 872488965) (lf 117661971955796) (lf 872488965) (lf 872488965)) (lf 12349489300) (lf 6778806307) (lf 3440961)) (node (lf 10268876947) (lf 69823216672799) (lf 110016382146554406048989228) (lf 3391859)) (node (lf 35736342749213) (lf 5167947789) (lf 17181638840) (lf 116558433779736)) (node (lf 1400875) (lf 999917878962176150) (lf 3326211) (lf 15033876534))) (node (node (node (lf 1677795333) (lf 16913268860) (lf 1677795333) (lf 1677795333)) (lf 12953526455) (lf 61029808365607) (lf 3260747)) (node (lf 100615985504407) (lf 17248559281) (lf 1957999) (lf 3383707)) (node (lf 2886000675) (lf 1958095) (lf 16846250171) (lf 13892812828)) (node (lf 3288719399) (lf 6241869851) (lf 3326223) (lf 131953878499386))) (node (node (lf 1433745) (lf 12819325099) (lf 7047274537) (lf 3359067)) (node (lf 119307280507017) (lf 116561924366530) (lf 140203773485287) (lf 12483354682)) (node (lf 30239321546787) (lf 14698602707) (lf 1720444884831944766) (lf 13892911144)) (node (lf 35737416622121) (lf 68725718491165) (lf 3522845) (lf 1695939))) (node (node (lf 1543675923) (lf 1564735) (lf 16846250155) (lf 3408231)) (node (lf 2214846491) (lf 647245) (lf 9445818464107209818288) (lf 16107044871)) (node (lf 8486322024707295297670) (lf 990910679573217428) (lf 17249067201) (lf 116559775957036)) (node (lf 1466419) (lf 12913288357382577569822) (lf 3391789) (lf 14227767375)))) (node (node (node (node (lf 4630814725) (lf 131955623329876) (lf 4630814725) (lf 4630814725)) (lf 1396149973036711974) (lf 1876069) (lf 3547567)) (node (lf 14295441557) (lf 140200551833775) (lf 139104127639781) (lf 3252619)) (node (lf 35736342732817) (lf 15906513101) (lf 8523849851) (lf 126454038577176)) (node (lf 10994736874783114616866) (lf 123709622509781) (lf 3482023) (lf 138550679928886))) (node (node (node (lf 2751602697) (lf 138553766936676) (lf 2751602697) (lf 2751602697)) (lf 1581241) (lf 13208364209916567142438) (lf 3342673)) (node (lf 6715326495144419672198) (lf 811075) (lf 69826572574823) (lf 3539327)) (node (lf 11476983971) (lf 12396716465226540220432) (lf 1711436586065690716) (lf 125354795368476)) (node (lf 4228243495) (lf 8255135771) (lf 3277079) (lf 13087801408))) (node (node (lf 1695903) (lf 1532077) (lf 7584161833) (lf 3293535)) (node (lf 32437539397651) (lf 98531217821735768159698950) (lf 62129856913457) (lf 1695751)) (node (lf 56628540137507) (lf 51132995510293) (lf 141304358756543) (lf 125355600674856)) (node (lf 35737416605713) (lf 123709890928845) (lf 3227943) (lf 14362894422))) (node (node (lf 10134659219) (lf 69823350956091) (lf 68726792478821) (lf 3539303)) (node (lf 2080595991) (lf 876635) (lf 1007699) (lf 17046683655)) (node (lf 26940786663433) (lf 1761367) (lf 17249050817) (lf 126455380754476)) (node (lf 3959840803) (lf 9371954918371161129118) (lf 3408183) (lf 1835087)))) (node (node (node (node (lf 319495) (lf 125358687682646) (lf 319495) (lf 319495)) (lf 855785096552530086) (lf 13134550210374361710628) (lf 3408201)) (node (lf 30238247673875) (lf 35738356162593) (lf 132507057823917) (lf 3375485)) (node (lf 123705863938201) (lf 1695823) (lf 8523833403) (lf 92369446043676)) (node (lf 1417261) (lf 14564384921) (lf 3178765) (lf 13087752250))) (node (node (node (lf 24740957888517) (lf 139653412798566) (lf 24740957888517) (lf 24740957888517)) (lf 12953526441) (lf 15503769766) (lf 3490133)) (node (lf 18143619751945) (lf 1613893) (lf 69826438291503) (lf 10470088732)) (node (lf 55528088969251) (lf 5839167571) (lf 208915598770268) (lf 139648446742556)) (node (lf 11745452199) (lf 16846151899) (lf 3473689) (lf 117660629778496))) (node (node (lf 2214731785) (lf 1581229) (lf 7315742763) (lf 3309923)) (node (lf 10404369013426501148690) (lf 7047094341) (lf 13577312605488510795824) (lf 14362001415)) (node (lf 88859811120685952352403462) (lf 12544200348022960848916) (lf 1153061709118423230) (lf 139649252048936)) (node (lf 62126769446953) (lf 123709890863261) (lf 3408169) (lf 15302418532))) (node (node (lf 1220629) (lf 69823350956079) (lf 62129722662989) (lf 3342703)) (node (lf 6375596055) (lf 1925325) (lf 679987) (lf 94568200896536)) (node (lf 10920940892388331929608) (lf 1540282755446358038) (lf 17248821441) (lf 102266795671606)) (node (lf 1466531) (lf 9445746397716005191888) (lf 3522871) (lf 15435874383))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x862423c1d90545 0x85a424c37f09fe 0x554219884b89fa 0x213e11d8510909b) (w 0x476090811d00b5 0x163a090c51d0a71 0x10922c7c0010b22 0x1a5c316485188e2)) (q (w 0x214e00082f90b0e 0x13e026804f0531 0x18e242ac49b0849 0x216630688578d46) (w 0x185242dc09d0431 0x1a2433346158b3a 0x161e2c4858690bb 0x1a742d345898002))) (q (q (w 0x217e00080490b0a 0x183a430c22d0a19 0x1abc2fa48638d32 0x85c433c60b10cb) (w 0x19b6357866c90d3 0x8ec286486b8cc2 0x21be04b820e90db 0x1a82438c3a50a1d)) (q (w 0x21ce30686a18d46 0x7242794875854a 0x16662cc863e90ef 0x143243cc49f0849) (w 0x16442d7487b846e 0xf341ad45af8092 0x1a34280487d867e 0x220611e850c90ff)))) (q (q (q (w 0x1a7a441c3cd0a75 0x14ec34688858d5e 0x1a8c2dd468d8a02 0x22261a4838c910f) (w 0x1422445c6af0c15 0x1a64323488d8696 0x223e0b3843e8c8f 0x1acc2fcc6990bf1)) (q (w 0x224e08a82aa9123 0x1aca44ac1fb0441 0x1ab244bc6710d32 0x16742ff48998d5e) (w 0x226e1cf85108bff 0x22761b78507041d 0x1ab2338c6990ce1 0x222e2a686ad9116))) (q (q (w 0x1a0a44fc8990d01 0x154c28448a18d42 0x229623384389147 0x1442453c3490721) (w 0x22ae11e88a9874a 0xdba456c8730555 0xf6c1b748af87b2 0x22ce30582a49163)) (q (w 0x10a245ac4990849 0x42405c48b786c6 0x83a45cc21f0446 0x18aa45dc1fb045a) (w 0xbe42d388bd8d3a 0x1abc2dc48bf8092 0x21942ee45f58bea 0x230e116850e9183))))) (q (q (q (q (w 0x1762462c88b0545 0x15b440d45d98cfa 0x1b3c00648c79022 0x1a64332479f8f3e) (w 0x1b743f8805a8ccb 0x232e2bb85129193 0x32466c5750a25 0x1a8c2f747d38fa6)) (q (w 0x171634e85c48bdf 0xdba467c33f06b9 0x1a8c33148d18696 0x17c246ac68311a7) (w 0x173a2f8c6a70d12 0x41402d45cf8b3a 0x1aa20dec1bd020b 0x1a2431e48d78cba))) (q (q (w 0x80c11148d98cce 0x7940c648db82c2 0x237634486a683cb 0x17c60d485f10a71) (w 0x14e246fc86b0869 0xa82470c5170912 0x148c2a248e384e2 0x239e1d388cc91cb)) (q (w 0x632474c1670315 0x1a8c2e648eb83ce 0x129e25384248b9b 0x1a7a476c5650a15) (w 0x23c62a788ef9132 0x23ce29285270609 0x18ca47ac099041d 0xd241b745918b22)))) (q (q (q (w 0xa1c3e543e387c6 0x23e61f9855e91ef 0x18ac17c48fb8ad2 0x23fe143821891fb) (w 0x1a9431dc6990c75 0x14ec43982a69203 0x2042481c51d04e2 0x153a482c8170af2)) (q (w 0x147c124490789f2 0x242e19f837e9213 0x2436030805f0551 0x217a487c5170a71) (w 0x85c054815902ae 0x18a417c49118432 0x78c02d46298b06 0x78e235850880b7))) (q (q (w 0x1802489c8650d3d 0x9f41514885910a 0x245e24984ea922b 0x245a262c4c509d5) (w 0xb341b64917898e 0x16ac33e86069233 0x46a148c0490522 0x16942c185d10072)) (q (w 0x5ec0c081b70092 0x1abc321406580ca 0xf641d083748b07 0x190e2be850c8c0f) (w 0x246e0aa844f02f9 0x5ea462c4f91189 0x14e248ec44902aa 0xa8a48fc41d09ea)))))) (q (q (q (q (q (w 0x9c429c892190e6 0x23c429c49238a3a 0x248a478c51d050e 0x85a492c1d9090a) (w 0x218c2de492782aa 0x304495c2a11253 0x24be32e85c0925b 0x162e17c858b0c5d)) (q (w 0x87a317c1430301 0x1294212493182c2 0x24d61d3850e9267 0xd8249bc039018d) (w 0xe7c2874939857e 0x24f616188ce9277 0x24fe20f84fb06b9 0x250616184510845))) (q (q (w 0x177a4a1c40b0835 0x221c31c494591a6 0x178c34485be910f 0x18e4331893e928f) (w 0x198e08a82a48c73 0x1df2316c62d05f1 0x1cfa4a4c14504ce 0x252e134871d0112)) (q (w 0x74c38e80390301 0x21b43be823d0ebe 0x150413387cb0a1a 0x18e42ca85df04c6) (w 0x25222cac5230586 0x21b22cac5950a46 0x148c2ca875f0a82 0x15062a0850c8b2b)))) (q (q (q (w 0xaa431cc8630bc1 0x150411e894a90c7 0x15d441845418a46 0x15062a085949293) (w 0x1d7c2cac57310d9 0x150422884551086 0x23040bf45418a46 0x7c41388155124e)) (q (w 0x203449988f29297 0x148c2a088390fda 0x178634c85e08a83 0x178a479c6390301) (w 0x17e449345978b2e 0x90c43845e38c1e 0xb5420584309267 0x169e2d38048929b))) (q (q (w 0x16f22cec59d0b85 0x11f429c45bd8d32 0x170646b85c08b87 0x14dc333c8dd0ccd) (w 0x253e1b4842891bb 0x8624a8c2d50869 0x58445c4953814e 0x14e445084e292ab)) (q (w 0x25660a6817e92af 0x15fc4adc39b0a1d 0x257e480835a92bb 0x13fc1ad49618a7a) (w 0x250e161894292c7 0x2596051809f10bd 0x254a4b3c4f706b5 0x9c40f882a110ce))))) (q (q (q (q (w 0x1044209885292d3 0x83c28383708827 0x8840e1810492d7 0x8dc46541058446) (w 0x24744a2841c9197 0xaaa4b6c40b0892 0x22524b7c0c51252 0x219c1524895845a)) (q (w 0x18cc17c497192a6 0x25ce1cd838e8c67 0x18724bac5f50189 0xb8c1bd89778b06) (w 0x25e6264843885c7 0x153a4bdc09d0701 0xf941c7497d8a2e 0x2741c7497f813a))) (q (q (w 0x122424288349303 0x261619f83809307 0x18fe31f88d70a7d 0x235e197832909e1) (w 0x109a4c3c33f06b5 0x12bc2204989857e 0x16ae33e85aa9317 0x101a33ec5170a75)) (q (w 0x109a203c32d0652 0x1a6c2e8498d893e 0x22fa2e8c0490b4a 0xe4a4c7c3eb07ce) (w 0x257c29d49918162 0x9401382269327 0xbe42c885ea844f 0x1a7433d4591832e)))) (q (q (q (w 0x17ae17c84c10c56 0x36c00085870b8d 0x171e357887e8b0f 0x1802035c06b0379) (w 0x185c30241bd8d5e 0x181616182e88c03 0x18ae30186a30d61 0x194a2c2c5850001)) (q (w 0x21fe1f682f9117a 0x12245ec52d0ac5 0x29c1bf45ab8b56 0x102c2194995867e) (w 0xb6a4ccc4b7132f 0xaec16c42db8576 0xfe619683f885b3 0xb42268c32f09a1))) (q (q (w 0xaf41a942d18572 0xfde19683f686a7 0x5aa0b7c02702dd 0x9c0b6416b804e) (w 0x2de01280b682db 0xcea05cc0250171 0x8c01d433b8652 0xee15c82ce8047)) (q (w 0x2b2167c2931179 0xc8419b40ad803a 0xb5e01082d6866f 0xfb21f7c32507dd) (w 0xc9c26143ed864a 0x130619384c08987 0x57220ac2b70829 0x7c0ad415d803e))))))) (q (q (q (q (q (q (w 0x57e00f815e82b7 0x245a45ec1f111fd 0xadc20948ff8ace 0x17ae19385ea8827) (w 0x19248bc01d12c9 0x163400040658642 0x16362c980188003 0x12200cc59b0031)) (q (w 0x169402445938b52 0x1262d680488b37 0x1d2033c5b100cd 0x174c09a40758b66) (w 0xbe631882f8826b 0x10521dcc64f0771 0x1a3c28044158cbe 0x16a634a85008b4b))) (q (q (w 0x14022d6c6930a01 0x1abc03a45018d22 0xee635783b880eb 0x19ca2d8c6890c45) (w 0x1a2434345b38d12 0x188e32e86248ba7 0x19a312c65d0c95 0x1a8c30140678cba)) (q (w 0x1636351858c8c07 0x169209ac6a30269 0x1a6431045a58d46 0x17ce30b85f28c43) (w 0x622f3c6170bcd 0x1a6c32840198c2e 0x166e34d859a8c2f 0x16122d0c69d0b41)))) (q (q (q (w 0x1a7447e45858d3a 0x186e34b861a8c63 0x195a2ebc6970bad 0x1964000464b8cb2) (w 0x12632c80488003 0x168a17cc65905f1 0x18242e545a38c12 0xae615c800c8b97)) (q (w 0x3215ec2bd0019 0x1f3c00642bb8576 0x193e3b4800c8c13 0x32328c74b0019) (w 0x1f7c00646578fda 0x1976395800c8cb3 0x3232fc7d70019 0x1e1400646738f6e))) (q (q (w 0x1a26384800c8d0f 0x32347c7e90019 0x1f9400646918fb6 0x260048304801b) (w 0xc12005c00b0609 0xacc16b43058daa 0x1b6430442d78646 0xb6e19582da8c13)) (q (w 0xaea16cc32b05b1 0x1b6418242bb8052 0x193e363864e860b 0x195a328c6c30ca1) (w 0x1ba432c46578df2 0x197635f865c8cb3 0x1f4a32fc6e10cbd 0x1b4c33946938dba))))) (q (q (q (q (w 0x1a1e36586868ce7 0x1a3a344c6bb0d11 0x1b94348468f8dea 0x36378800c8d23) (w 0x19ca032c0f300c9 0x2434946958012 0x1d5c23e875a8d2f 0x74423a88be8d33)) (q (w 0x1fdc371885e8d37 0x133c21c469d8fb2 0x20444828408899f 0xf40338331066a) (w 0x7c40a982168d47 0x1a8c04389168d5f 0x1f4401c80c7018a 0x4f40bc46a38fde))) (q (q (w 0x1abc01c86a3029e 0x184c43285bd0bc2 0x4540e9860b0c1e 0x1ef20bcc2710cc6) (w 0x1d4438781791196 0x6020bcc76f0e62 0x15d428546a3828a 0x203c1cd88108d8f)) (q (w 0x1b4e08a81d312d2 0x5e436982630f79 0x20643c587310ede 0x5e63d2870f0ea2) (w 0x1c4a369c5730a15 0x16f449b46d58d8e 0x1b7615286d98c1e 0xe41558929018d)))) (q (q (q (w 0x1b74138876303a6 0x1c6a370c089022a 0x18ca36ac6e10daa 0x13dc290835b0796) (w 0x6441238249076e 0x2240f8858f122e 0x15042844247813e 0x1944484820106a2)) (q (w 0xd412381290326 0x3040638753005e 0x6f442b85bd12a6 0x182c306860f10ca) (w 0x9c43318089022a 0x1d2437e875d03e2 0x1d043a2874d0d82 0xc6c01d42478daa))) (q (q (w 0x1cdc1dbc429084a 0x1cec22b8181028a 0xa8c30785e10da6 0x1cf40e982710072) (w 0x1c8439286fb0e3e 0x22449b4247848e 0x454155860f0b7a 0x1b5639183cb83a6)) (q (w 0x91c3b087430e02 0x8dc3e0424782f2 0x15dc2ba87c08dd3 0xe0237ac50b0de3) (w 0xcfc05385fd0c4a 0x15fc41746f985aa 0x1f2411b850f0e13 0x98c3d846f58dea)))))) (q (q (q (q (q (w 0x22f23a5c79b0e57 0x245a3b4c0c30bea 0x64442f4785829e 0x1f3e13187048f6f) (w 0x1e023e9c2630ec9 0x91c37a47d784c6 0x161e1d98586848f 0x254c399839b0e69)) (q (w 0x9c4151860b10ca 0x74c370872503e2 0x1f7e43d87be8fb7 0x1aba374c6e90a19) (w 0xe6c37447e58506 0xf942af46e98fbe 0x160c4a9899504de 0x15043e585b910ca))) (q (q (w 0x7c401c87690186 0x2243748263014e 0x1ba443d87c88dd3 0x1f7e38487c88dd3) (w 0x1c9a374c6e90de2 0x1fa63a586e904c6 0x1fa43a586e90e79 0x1d2e0a987848dd3)) (q (w 0x1e160bc87db0dd1 0x226428f898b0a99 0x1c6424d87148fb7 0x19c0d48335028a) (w 0xde2388037007a 0xb1401881430b19 0xda033c08d007e 0x19c2c48593022e)))) (q (q (q (w 0x53c3ed85410a8a 0x85c05580a9029a 0xe6c38882d90432 0x1c2c35c87070e26) (w 0x1abc309860d0bde 0x182c43289270e2e 0x9c40f881d30546 0x19e2ba8712806f)) (q (w 0x1c0c37d87cf006e 0x91c0bc87850e36 0x1c8c1e587d6806f 0x5e401b87970e02) (w 0x1f4c3708720806f 0xdc3bd86ff0ec2 0xe6c3aa403782f2 0x21944a983cb8ea6))) (q (q (w 0x7c413886630c16 0x98c3a3458d8dfa 0x1d0c38f875d0b1a 0xde12380370e8a) (w 0x2062123c00b0d2d 0x2432e458d84ce 0x243cf46138016 0x2434446978016)) (q (w 0x99c38d46af8016 0x45436c86628f0b 0x9c436e47d38112 0x1cf43d88089022a) (w 0x1b763c2858d04ce 0x1aea3c2c2370a25 0x5e401b86bf0dc2 0x74c15141798422))))) (q (q (q (q (w 0x92c301860c8d7f 0x14223edc1d30546 0x1afc3b947e983fe 0x232e257843a8fdb) (w 0x15cc28648fd8a9a 0x5e61348178920b 0x115430246dd8dba 0xd4400582bc8c0b)) (q (w 0xe4c1c78029069e 0x5e413586dc92cb 0x9943e9873c82f3 0x1b76138871b1032) (w 0x36c1f685cb0cb5 0x153c04f80a30766 0x211428f88bd0fb6 0x254c44c882f0ada))) (q (q (w 0x7c435f860b10ca 0x12044a047db84e2 0x1c6c3ed850a9317 0xe6c41747db81c2) (w 0x21944a988250fb6 0x9c40f886bf0c16 0x1b8439e47db8e36 0x1ec436e877b0fb6)) (q (w 0x5e60bc88190e36 0x1a563dd800b0d29 0x1bd236ec2690e4d 0x98c3de82690dd2) (w 0x1bd600486588dc3 0x1d61a1809f00e9 0x1b860bc86e10f9d 0x6023edc34f0a11)))) (q (q (q (w 0x9324cdc03908ae 0x17a42e4819701b6 0x1cf20cbc0490b56 0x984374424d8112) (w 0x1ba63e482370a1e 0x267622a82c3127d 0x5544cfc40b0869 0x1a1631086849343)) (q (w 0x206438d87df0dd1 0x15320bcc1790dc2 0x3940d446e1896e 0x19c28646e98df6) (w 0x1b82033c701045a 0x147c13b82a30d5a 0x11c425784dc8d5b 0x10fc0e284d08fbf))) (q (q (w 0x150c21249a38872 0x198c13587348a87 0x20c2135c5750fda 0x165c308826b04ee) (w 0x15d401c84570302 0x1dca135c1df0aca 0x20a40a287ed84ce 0x9ae2ba854304d6)) (q (w 0x14422a1c51f0dc1 0x5143b849a5845a 0x9ac03349a7903e 0x2d41fb838c84d7) (w 0x235646a84dc816b 0x9ae0bc826b0de1 0x16e2378c5750f51 0x9ac37849a98b06)))))))) (q (q (q (q (q (q (q (w 0x9ae2ba8573105a 0x1e2400580090d0d 0x26ae08a87348de3 0x88c08480770171) (w 0x27406149ad843e 0x534107822300fe 0x10724d7c1fb02fe 0x16744d749b1828a)) (q (w 0x28420949b38bce 0x10c419982c507ce 0xbac174837b0702 0xcfc313864d0cee) (w 0x1f5a209c4b705aa 0x1b543b047d790c2 0x107a36ac26704d2 0x218436a49b58cd6))) (q (q (w 0x234c30f406780ce 0x1f5a36ac2e9083e 0x163c31b406780ce 0x1f5e0b982aa8c6f) (w 0x19e0bc826b00cd 0x9ae13f82810b25 0xe424dbc4af0871 0x2842c440b5816a)) (q (w 0x7400d80c29373 0x24005800c9377 0x26fe2218800937b 0x26ba4e0c22f0a19) (w 0x16f42f0803908ae 0x20424e2c60f1387 0x271e116850d0aea 0x1e2a4e4c2770cc5)))) (q (q (q (w 0x19e0bc8067138e 0x1f4a4e3c89f09b9 0xa2c2a747d384ee 0x12cc23984dc9397) (w 0x273e04e80c0939b 0x57a4e8c4b70a95 0x9bc44a49d38bae 0x271415149d5813a)) (q (w 0x1c6c38487c904ee 0x97c3e44709845a 0x1c240ea81df0ef6 0x27162b6882e8e13) (w 0x26ba384c709108a 0x1c2428649d78072 0x1c263cb87b1045a 0x83a4ecc57d1381))) (q (q (w 0x15ec41749db80fe 0x1c24420822d0a1a 0x19e0bc80670f2e 0x1c7a0bcc2770a85) (w 0x99c3a0470984d2 0x15d43aa49dd83b2 0xf2a4efc22d0a1a 0x17221e5c35d067e)) (q (w 0xecc06d815d0bb2 0x27c05181b9025e 0x92c0bc854f0a9a 0x226445e82171212) (w 0xa943058865037a 0x176628f827103e2 0x277c1338269006d 0xde03386c30eba))))) (q (q (q (q (w 0x147c14484b90a99 0xc9c192854a80cf 0x3cc07a854e8513 0x147c07f89ca8a97) (w 0xd041d5835a8d87 0x44407f80c09397 0x77408c82a893bf 0x44413a82a493c3)) (q (w 0xad4158835c93c7 0xd6c186835c93cb 0x14224f3c631061b 0x9a439049e9857a) (w 0xc9c27049eb84ce 0x98c36e49ed8642 0x7400d80c48dbb 0x27c613b86be93df))) (q (q (w 0x16242d384b50c59 0x440bf44b58b0a 0x1854151401182f6 0x149429386ae93e7) (w 0x4ac0af45258e1a 0xcc08c80c682bf 0x1e7e048879e8d5f 0x1e6a4fac13f0839)) (q (w 0x77c3b249f784c6 0x9bc2ae49f983aa 0x128400586f493f7 0x26f237ac8350ffa) (w 0x26f624d84a5100a 0x1f0a4fec3390809 0x26f437a49ff884a 0x26f624d85448deb)))) (q (q (q (w 0x1a3a123c7f1048d 0x1a3e404800b0012 0x163c1a1808306b9 0x11fc23984190c66) (w 0x2806142821888e7 0x280e0c0812b02fd 0x281601681470301 0x281e3bd82650e79)) (q (w 0x862504c1190b25 0x5ea3a5c2170e96 0x18ba505c13d029e 0x282c2c4862f805a) (w 0x26ec4f288be9417 0x279620789f49377 0x53c4fac287042d 0x120c29b4a0d83ee))) (q (q (w 0x2443484a0f8792 0x3dc1254a118e6a 0x1cd4132877281ef 0x285613287789427) (w 0x99439f4a178e76 0xaaa50dc77d1433 0x22fa50ec1dd0232 0x22fa50fc6e30fb2)) (q (w 0x22fa510c6ef0fc6 0xd62511c6f70fd6 0x1a840904a258682 0x123c17c8678944f) (w 0x123e143854c85f3 0x249a33cc2650e61 0x51c49f4a2983e2 0x28ae46988570596)))))) (q (q (q (q (q (w 0x28b60e7827f0545 0x22fc08882810549 0x8540bf4a2f945a 0x121412f87629463) (w 0x1af439488be9467 0x18b42078588946b 0x28e61328764946f 0x156a51dc14d043d)) (q (w 0x10d251ec4c70a52 0x28c5004a3f89f6 0x6cc2f54a0183e2 0x3be077824a9483) (w 0x1692521c51d1105 0x1a4a0fcc1f90686 0x109438a4a458122 0x9d407782a4948f))) (q (q (w 0x292616b82ea81df 0x28ba525c40d1361 0xafc2144a2f943a 0x287a527c35d149b) (w 0x18ec1ac4a1f8fee 0x18ec1b04a518d4a 0xa0c2c94a538d4a 0x22b429d4283850a)) (q (w 0x249c4488542850b 0x143252ac1f1050e 0x77c4494a578ade 0x27b434282ea9127) (w 0x2082342c3210646 0x17f24aec82b12ba 0x7544ab4a598c4a 0x294429d4a5b890a)))) (q (q (q (w 0x24da52ec341078a 0x18ca52fc089022a 0x92c22f80db0b96 0x92c03885cb8492) (w 0x106c27d835894c3 0x2996161845514c7 0xd74533c8870185 0x29ae1cd850a94d3)) (q (w 0x10fc21c81c502d5 0x26c624489b094db 0x2241e68a531485 0x31c03f88ba94a7) (w 0x14e445084da94df 0x2174353853889b7 0x29ce4d8848914e3 0xba253ac4af0861))) (q (q (w 0x262622782d51312 0x13724bbc97705d5 0x29de48788a19142 0x14fa53cc2610e49) (w 0x13fc1bd4a7b915a 0x19d42ff8625124e 0x29f60aa84350cee 0x13ec4938a5906f5)) (q (w 0x29f62278a7d09fa 0x29fe0f981f50b09 0x5140ea848112d9 0x294050885e92db) (w 0x18b41f48592814b 0xe041c183470b12 0xd141a3885287d3 0x7ec11582229503))))) (q (q (q (q (w 0x11e623c8a4a9507 0x31a525c4f90a99 0x17ea542c02d010e 0x249c21b8a878b66) (w 0x40c05b4a8982aa 0x1142d085a68207 0x11607380e901f2 0x142a117c22f0a1d)) (q (w 0x7a402d4a8b8af6 0x4de09b819a80b7 0x66e4a98a591329 0x222209bc1bf026d) (w 0x21cc29c41bf8732 0x76424282a703d3 0xf344af8a42854f 0x14743cb495f8112))) (q (q (w 0x23cc1554a598efe 0x55421f87ac91e7 0x7fc15c4a8d829a 0x25ae107896b0402) (w 0x1092547c63902fd 0x29d42ad48a5914a 0x2a4617e82d094eb 0xc661b7831905a1)) (q (w 0x143a549c1df1335 0x251c0624a958aca 0x2a5e22a80390302 0x24d254cc60f0541) (w 0x15942ae4a9b847a 0x19d63128674953b 0x29f254fc3b70f55 0x8a44aa4a7d85aa)))) (q (q (q (w 0xd242844aa183fe 0x2a962ba8a6a9547 0x302553c56510c1 0x1e9a4d4c37f1352) (w 0xe842874aa985aa 0x9f42f189149557 0x8cc3bf4aad83be 0x297c0608745014e)) (q (w 0x45446786410b3a 0xb0c13487250112 0xd6c44380c0955f 0xe842854ab1822a) (w 0x266a55ac7a51567 0x1d1255bc66b0bce 0x21b43a24ab98476 0x2af61aa83b69577))) (q (q (w 0x1e6c55e8aaf0f55 0x1c0c2868a6b0f4e 0x2ad42ba850b074e 0x14d43954aaf8aea) (w 0x215c322472b955e 0x2abe19f835b06f6 0x107c17481750869 0x192446985b10b66)) (q (w 0x8f443841758c8a 0x2ad624084dc90e3 0x5d255fc3e50ab5 0x8720bac4470816) (w 0x19b42184ac190ce 0x13ec2184ac38816 0x2b1e1a4836c958b 0x1872564c4250f55))))))) (q (q (q (q (q (q (w 0x7240c64acb8cda 0x2b3e19f837a959b 0x10a1c5c38b087d 0x1092568c59b0b3e) (w 0x2da24bc9a3092e 0xe441c6810b00ee 0x1cae39587a895a7 0x10a421284a50075)) (q (w 0x19d633a838295ab 0x2b5e487827d10e9 0x2b26238847d1591 0x1a8439587b1121e) (w 0x15bc2854ad98c1a 0x253625b894c95b7 0x26624b5c09712d5 0x225c21b4999888a))) (q (q (w 0xe9c28848978dc2 0x8d456fc7a915bb 0x77c56c82a2846b 0x2b861cd89a495b3) (w 0x283c23a83c5145d 0x28be28b890f0a76 0x1ea2570cae10f51 0x1e9a571c79b0afe)) (q (w 0xe642884ae195c2 0x2b9e2bd87a895cb 0x22e4574c0771175 0x2b841bb81fb0d9e) (w 0x28cc3d84aeb846a 0x2bac1114a338e56 0x312575c23303f6 0x22fa576c2a51252)))) (q (q (q (w 0x14e2259c4b90966 0x1a6c45f8aef8a32 0x11d4577469b83a2 0x9fc14088be95df) (w 0x2bce1d089a495e3 0x2a3c5174af58f52 0x26cc10f86ab029a 0x2b6413781fb045a)) (q (w 0x1e840ef84570072 0x8d438186cd0f3a 0x15ec3d7856d0f66 0x1ec43d4857f0f36) (w 0x8d657a87a50e56 0x14ec3cf83cd0e49 0x10dc33786a11176 0x5340b084b705aa))) (q (q (w 0x145c4478aeb0f5a 0x1b3c16c8af50f4a 0x1ec411a874506ee 0x1ecc2bd87af0e56) (w 0x1e7e57087a90ada 0x1e7c225888f0f59 0x1b3c16c82350e8a 0x15ec3d78ae106ee)) (q (w 0xe6c3d442358f52 0x14323cfc8cf0f4e 0xf9453a4a2f8466 0x8d611a886094eb) (w 0x144a547c5b30c79 0x77c4624ad98afe 0x2ab613e8aad096e 0x1ea2570c57b0a25))))) (q (q (q (q (w 0x12dc44b4aeb8ada 0x8f456f8702912f 0xc443194adf8e06 0x243c29d83ab08b6) (w 0x226428b897d0a9a 0x2bd630686a10c16 0x143257bc51b0a75 0x90c2884af98486)) (q (w 0x2bf62b68a9a95f7 0x143257fc56b10d9 0x90c44d4b018ad6 0x1b8425b89c69137) (w 0xfcc1cd83929607 0x169c53f821a960b 0x51c09f81dd122e 0x17fc2f3817d02fe))) (q (q (w 0x1ea2583c27b04f2 0x12bc2b08aa907e6 0x2c1c33b8433086a 0x9bc13e87b30ad6) (w 0x554366879d0f42 0x2b7c01c82350efe 0x28c40624aa98816 0x22fa518c59d0bce)) (q (w 0x22c2c24b09878a 0x2c360618b0b8106 0x280c08c82150b4e 0x16742f38a3102fe) (w 0x372518c27b04f2 0x1d41ad83af079a 0x51c54f40758686 0x165c54980750b0a)))) (q (q (q (w 0x2c2c06185b90b7e 0x1ec40a782150426 0x190413d83550e56 0x1dfc56f80391462) (w 0x1e843ce86cd046a 0xe443d340758b8a 0x233c04e82d3067a 0x30c174835d0f3e)) (q (w 0x37656f808b058a 0xe6c109c56d0a15 0x29c3d387a9042b 0x86c56f82350efe) (w 0x219449780dd14fe 0x1d40bf85dd0bca 0x1904313827d0f66 0x1dfc56f80391462))) (q (q (w 0x1e843ce86cd046a 0x15841f987a680eb 0x12bc26182d50ada 0x138417587a908ea) (w 0x19ec2d3833509c6 0x28c4313868b00ea 0x9e413e827b0f66 0x1b343ce87a104de)) (q (w 0x8d43bf872b0f62 0x87203acadf0072 0x2a34261c17f1182 0x19ee3d382d9014e) (w 0x1b3c2b6850b0736 0x2b7c01c82350efe 0x271e4e3854c8f3f 0x5543d68ac91196)))))) (q (q (q (q (q (w 0x1cac3d88517029a 0x245a546c2350efe 0x3744f081f30972 0x188c30782170a9a) (w 0x219444c8857125e 0x17742ef85e50bc2 0x145c546817f0986 0x1d43d4879f0f66)) (q (w 0x1cac3d8879d0f42 0x2b7c01c82350efe 0xf944b987a880eb 0x22643d3897d0692) (w 0x130c2ee809d014e 0x1dfc39587b102fe 0x23f206ecadf046a 0x1ec428b89f30d6e))) (q (q (w 0x5543d6814d0e56 0x8d43bf87b301ba 0x2b7c01c80750f4a 0x17961d087a881bb) (w 0x1dfc01c86cf0cf5 0x142a311c23515be 0x188c1cc879f95d6 0x37603a87a501ba)) (q (w 0x37413e879f0f65 0x1e942f282350efe 0x264458407580ea 0xe64573850a81bb) (w 0x1e7e2bd8a6a8c47 0x1d4458c7af0f52 0x8d43bf86cf0cf6 0x25e233dcadf0072)))) (q (q (q (w 0xb0c3d682e905a6 0x1ecc56f80391552 0x23f611a877f04fa 0x25ce05382d51309) (w 0x28c431388fd153d 0x1b343ce87a10f4a 0x2b7c03a87af0072 0x179411a877f0cf6)) (q (w 0x9f43d9856b0a16 0x1dfc03a87af0cf6 0x224410e4075846a 0x145c13e85e58a9a) (w 0x10e43d9814d095e 0xb640538979087e 0x1cac3d886cf0f4e 0x188c56f82350efe))) (q (q (w 0x115c3d7844f0f5a 0x11543d583b700ea 0x4fc429407580ea 0x77c458462388ee) (w 0xeec1fb467b80ea 0x229c569810b06de 0xfde1a48399037e 0x86c3d5c4ff0701)) (q (w 0x160c3d6815505aa 0x3142dc897910ca 0xe413e829f0f66 0x1dfc05381df0f5e) (w 0x1e92458cadf046a 0x17f41d0862512e6 0x29c0aa821d0f52 0x23f656f82350efe))))) (q (q (q (q (w 0x142c47e89790f59 0x5342f249e18ad6 0x1eb421c843f095e 0x2b7c053850b11fa) (w 0x1ecc28b82350efe 0x1b3c16c88b113c2 0x77c3d7867b0f4e 0x15ec39587b100ea)) (q (w 0x1d40ef87af0f52 0x2dc084855e80eb 0xe341c9850306a2 0x13f421a467b87e6) (w 0x19242ff85b30436 0x2a1c21a46cf8c9a 0xe0427f84fb0436 0x1b3e05382d50d9e))) (q (q (w 0x295a458c2370c85 0x15fc28648fd846e 0x1d43cd82370f52 0x42e08580b680eb) (w 0x217e0a9814f10bd 0x2b624f0c65307dd 0x29e43cd49f3847e 0x1d442787449463)) (q (w 0x2a7e03a8ab8951b 0x2a363d3839b1519 0x1442554c23f0a19 0x1ea454f8ab98742) (w 0x15b42864a9f8f4a 0x9f43d9823b0f52 0x8d43bf80750e8a 0x2b662b6886c9593)))) (q (q (q (w 0x2bb2573c0750e8a 0x9943928aeb822a 0x29c0ec87631592 0x2b2656f82350efe) (w 0x8ec3d4857b0a19 0x2b243d780750e8a 0x2b7c0448a789593 0x261c1e68a78961f)) (q (w 0x299c587872b0f62 0x29c564879b161e 0x2a7c56f82350efe 0x29e61cd851094cf) (w 0x1d43a2823b0f52 0x243a533ca670f4e 0x8ec53c4ac98cce 0x1e9c1cd89f29623))) (q (q (w 0x2c4e2228b0293e7 0x15f455dc0751575 0x30c58787a4962b 0x1dfc05385130742) (w 0x1d1411f8adf046a 0x14e4355859d00ea 0x15fc39587b10a2e 0x1d143d489f30f52)) (q (w 0x28cc3d749f380ea 0x2aea4f9c9f3162a 0x27ce4f987b30ade 0x2aca519c399109d) (w 0x2b9c3d94abb8ada 0x16f430782a304fa 0x1e6c53382350efe 0x254a587c7a913e6))))))))) (q (q (q (q (q (q (q (q (w 0x182c2c7886503e6 0x1ecc13e82a315ea 0x1e84041808b15ce 0x299c56f86cd0f3a) (w 0x1cac3d889f30f36 0x2a7c11a877f0f52 0x2b7c0538b0f0186 0x1ea454682350efe)) (q (w 0x299e57387a893e7 0x2a3628c847b0a71 0x2b9e1a4839906dd 0x62a533ca670f65) (w 0x24545714af5829a 0x1aac30a82350efe 0x143453385170a72 0xac566872b0f62))) (q (q (w 0x2b3603a874513e6 0xac03a818d0e89 0x28c1f64ae393e6 0x1dfc56f821d014e) (w 0x162c32a8af5046a 0x1a8429d83110756 0x2b8c0e489150c1a 0x22644be854d08b6)) (q (w 0x1d143ce87a110ca 0x145c4f9802b00ea 0x9f4566872b0f62 0xeae53382350efe) (w 0xf142bd869b0f5d 0x1ea454f81110622 0x245448682a50a76 0x9f41d5860b0d3e)))) (q (q (q (w 0x1dfc366879d0f42 0x145c4f98adf046a 0x143439587b114ce 0x7943b14235959a) (w 0x1e6c2be87af090a 0x1cac3d88acd046a 0x27cc01580750e8a 0x1d43a2823b0a1a)) (q (w 0xfcc2b8855a80eb 0x8d62eb859283cb 0x14e2188c23111d1 0xf1c57b43ab89f2) (w 0x1cae2068a368d9b 0x1d8e1ae84fb0835 0x146628c84770a71 0xe541c6839d016d))) (q (q (w 0xaf415d865f07e6 0xe7618280090016 0x10923bfc52b0fb5 0x22944d1479d88ce) (w 0x184e39786128f43 0x59c0fd8ae90445 0x22e406783108e5f 0x7ec11180250a22)) (q (w 0x88c397838b02ce 0xc46288816703f6 0xe2e42b88d3127d 0x88c03e81e309a1) (w 0x81410f81c70aaa 0x61c034818a80fb 0x78e10182ba80d3 0x7c449389130a75))))) (q (q (q (q (w 0xfc4295855e8aab 0x1ebe1cb88ae8e5f 0x92a05cc1070171 0x172445f80db0a42) (w 0x111421940db8b56 0x1a7c33681078816 0xcb42ad4433896e 0x15f44164521865e)) (q (w 0x111420e45c98f82 0x229623e87db8816 0xae2457c5650a19 0x23a61b7836d0126) (w 0x24363de85771031 0x27ce2bd857f0f8d 0x28de23e8ac91149 0x299e3e181d90ee9))) (q (q (w 0x2a7e41785731059 0x1a1a564c2690e45 0xf344c94acd83fe 0x18fc1ad4adf8112) (w 0x29da31fc089079a 0x147403a4ae388fa 0x2bd612b807495d3 0x2bde28b847d1625)) (q (w 0x2c3e13f84bf0a99 0x87c336814d020d 0x2bdc26e826f0d02 0x41e25b847d088a) (w 0x243a03cc0790171 0x28fc1c040b9890a 0x24c61018930947f 0x22924aac20312a9)))) (q (q (q (w 0x87a589c47d14e2 0x7b20b2c165052e 0x83a0f6c18700d2 0x2b32048c2010122) (w 0x9c1114acd8402 0xc641b84b15804a 0x2ba657485388633 0x298a58bc3870ab5)) (q (w 0x14f4352863b0cca 0x29c33a843094c7 0x12bc55f467585aa 0xf340448960957f) (w 0x18942d64b19867e 0x4d433745ad8702 0x55c0c98141086a 0x2ba209ac1f10816))) (q (q (w 0x42410f4ae984b2 0x8c0c54b1b8446 0xb0416388528317 0x111c20589508583) (w 0xd44059839492a3 0x1a6034818a8167 0x284445d418b82c2 0x25560038954963b)) (q (w 0xea4cfc447133d 0x2c7e2148425093a 0x10fa477c8ef0a85 0xa416c4b21829a) (w 0x22e658a88b885b3 0xe02527c4fb149d 0x2b162c1866d158a 0x107620584470839)))))) (q (q (q (q (q (w 0x203400580090cad 0x2c9622786ce9647 0x2c9e1e883d70015 0x1d7c592c1551649) (w 0x147413885549653 0x2cae24884248aab 0x5ea596c66d133d 0x2a3c1ae4b2f8bce)) (q (w 0xcfc16a82c3086a 0xf345584a8f8816 0x2cc62ff85a89563 0xa416d4b3392a6) (w 0x1a5e3d1869685b7 0x1722522c0991489 0x8cc18845c993e6 0x250e22389428623))) (q (q (w 0x25324f9c51b14b9 0x144aa494d888a 0x41658a810492ab 0x288251ac72d1469) (w 0x202c5114a219006 0xad615a8a809447 0x263a52ec0071541 0x74052498f864a)) (q (w 0x217e00f885e814b 0xb02259c3270965 0xc9c25a42c18562 0x1a6e0f0869a896b) (w 0x14b4294852b0d2d 0x1ebe1a487ae9503 0x2ac252ec00514b9 0x112c2094aa18112)))) (q (q (q (w 0x2ac60fd8acc8827 0x245a465c14d1195 0x7cc0a381dd039e 0x249c10e891b02fe) (w 0x55401c85ff0bce 0xd245698318959b 0xe45838acc966b 0x218c0bf4acd82aa)) (q (w 0x3142fa821c960f 0x1a8e22a86a2966f 0x1acc483c907124d 0x10d433b86710bfe) (w 0x19c620581550892 0x157c33bc52d00e9 0x250259cc26f04e2 0x15b44304b3b928a))) (q (q (w 0x186419a8a48967b 0x22c58580a7122e 0x16f431080c7018a 0x183c0aa8153029e) (w 0x77c01c82a9160e 0x17d410c461988ae 0x46e2e8811a9493 0x174624e84910d1d)) (q (w 0x8be2bf83a1045d 0x87c09d81c10535 0x8b456e41c19636 0xf3419f89928d1f) (w 0x20e413e8790960f 0x12241618a629637 0x12240a285f094c7 0x13c418b84ec8be3))))) (q (q (q (q (w 0x235625b88d4862f 0x1e3a515c08b1455 0x1f0259fc7990ada 0x1b8a5a0c7cb0ada) (w 0x1df25a1c6f70ada 0xe7c16c4b458ada 0x2d2623e8422968f 0x2d2e22b84551069)) (q (w 0x1d5c3ad84450eb1 0x1124229883a969b 0x20cc2268834969f 0x2a5a6cb4d169e) (w 0x1d5a5a7c4990952 0x2d462698b4b08a2 0x2d4e3aa81df1059 0xfb25aac4b715c5))) (q (q (w 0x274c1354b57814e 0x5fc4a380c293a7 0x230448e49478072 0x1f6e46a87da9183) (w 0x2356151887311c1 0x86a5acc39b05b1 0x243a5adc1f5013e 0x2d7e48a8b5d90e6)) (q (w 0x8ec0c384e910d9 0x2d8608a896889d3 0x9bc1388a810ac5 0x13a627488048ac7) (w 0x28bc540c57b0ff1 0xcac197843896c7 0x14441b48b1e96cb 0x5bc0ff8429041e)))) (q (q (q (w 0x12b45b2805916c6 0x8ec18182fb0a6a 0x235c0c1850c963f 0x201458f88090ae6) (w 0x10e40b7418389d2 0x16419781fb03fe 0x75c45f416f8656 0x60e0c1874e89d3)) (q (w 0x145c34b82cf1019 0xcb417d832f0a3a 0x182258fc3010606 0x2a0446b4b638276) (w 0x1d3c0c181e711af 0x6b446b4183900a 0xb5446f8942835b 0x10e440041e78816))) (q (q (w 0x6b60d6880491bf 0xcbc278826303d5 0x5c402c80510652 0xc0c17d84ad0ae6) (w 0x234c4a144ad882e 0x20140d684ac96cf 0xe141a941ad8306 0x10a4284820f06d2)) (q (w 0x225410f816d000e 0x16411689a503f6 0x235a1a9cb650602 0x16402889d903d6) (w 0x74c5af438582e2 0x12b445887ba895b 0x13c415681ea895b 0xcbc2b585611602))))))) (q (q (q (q (q (q (w 0x1640288329065a 0xab4256880c855b 0x17443b683850f12 0x6b43fe86f5093e) (w 0x11c440283010606 0x243a0c1c18302e2 0x49420341ad8d42 0xab60f889f4824b)) (q (w 0x158a1c2c1550439 0x127e19682fb065e 0xca41978a8109d5 0xe0a0c1c183100a) (w 0x14b414c44ad813a 0xcb419785610a42 0x492275c05900ae 0xd4405b4125874e))) (q (q (w 0x13ac40640b78726 0xde086803686a3 0xcac02b832d016d 0xe4e5b28800816f) (w 0x11f41ac89010a6d 0x4943fc44eb8586 0x13c612a8074824b 0x14863c48b250725)) (q (w 0x1fe44ad87f510c2 0x496092870d046e 0x1e240b58b25137d 0x16419781fb03fe) (w 0x83a0b5c1710656 0xe9c386816b01da 0xca41968407080a 0x83a076c95b0fea)))) (q (q (q (w 0x47c386816b01d6 0x3ae4ad87f501da 0x8f4386822d0a41 0x2dc1c640ed81d6) (w 0x8f407687f50736 0xcac19680eb045a 0x18643f840b78ff2 0x49c08a84070742)) (q (w 0x15c0288a9b0e1a 0x184c3e686d7063e 0xbec1808303016e 0x1e241a8827d0306) (w 0x1fe409287bb10c2 0x3ae2428a76816f 0x3b625b844d03aa 0x60c076825f0ed9))) (q (q (w 0x15bc40685771012 0x1822076c393016e 0x1fe208fc1ff0402 0x2d54092c80d0ada) (w 0x3b43dd81df016e 0x60c5b28801089a 0x2ab41a98788824f 0x15b440685330536)) (q (w 0x16402b83030ff2 0x1eec05b81710602 0x60c5b2880101da 0x15e09387fd0a6a) (w 0x174c26e84b70249 0x49e0c18611024b 0xf3429f81250d4d 0x224c38688ab0fe2))))) (q (q (q (q (w 0x184c3b68485024e 0xbec02b825904ae 0x77c05b83010606 0x200422680ed0f76) (w 0x1fe202bc18316ca 0x2dc02b88090aea 0x2de242853880af 0x1092076c1df0545)) (q (w 0x1ff2092c25f0956 0x147405b416b884a 0xa6e095821a816f 0xdea18fc4830a7d) (w 0x32c0c2432985aa 0x58409d82230356 0x254047826d0c12 0x15c3a78229041e))) (q (q (w 0x8c0c240cb83f6 0x144304813b0356 0x7ec02b874f0452 0x2d8a0c2c29d04da) (w 0x1dc0c28265033a 0x83c02c83030446 0x7ec02b874f0452 0x182202cc29d0196)) (q (w 0x2c1c3fa40cb8122 0xcb404980b30fe2 0x182403f8b1f0656 0x1640b080cb0c26) (w 0x83c180830305f6 0x7ec02b874f0452 0x3aa02cc535048a 0x32e25b80b383b2)))) (q (q (q (w 0x20340fd810702d5 0x12ac197832d059e 0x1db40ec853509a6 0xbec02c869704ae) (w 0x1d3c11483030602 0x110a02cc18300ae 0xcbc02c880102ce 0x16602b874f0656)) (q (w 0x1d3c11d811f041d 0x15c3a740eb80ae 0xa8c24f880c823f 0xda401d416b922a) (w 0x8ec28882fb0852 0x344011403b823e 0xee01d80ea8047 0x34600085d50295))) (q (q (w 0x171c00b812d00e6 0x102c22288a50836 0x67c02b87cd0dae 0x92412586a50cca) (w 0x11f429c869f037a 0x7c401d87fd0306 0x95c3d182710a3a 0xcbc46f80590f12)) (q (w 0x5ac3c440178656 0x5c3b681d900b2 0x1aac30a80578306 0xec3fe847d0a72) (w 0x49c15140eb8306 0xec3fe847d088a 0x60c00b876d03b2 0x203424f829d06a2)))))) (q (q (q (q (q (w 0x1643c480eb0a2e 0x15c0a68868802f 0x127c00b88010882 0x3ac27c8517101a) (w 0xcac19780590f12 0xc0c17d8124802f 0x1eec29a818309a6 0x8c0c6403b802e)) (q (w 0x1444028820f055e 0x1eec08f823f0a1a 0xa1c57b4023802e 0x61c3c488010392) (w 0x8c0b781fb0872 0xcac1978a57101a 0x1e8c01d87fd0306 0x5c3dd823f04aa))) (q (q (w 0xe8c4b54017823e 0xee2eb826a8047 0x1442028c23b023d 0x15d428640578466) (w 0x1443fc80171012 0x20bc1cd8824802f 0x1664a2841e80a3 0x5f2013c027087d)) (q (w 0x217420d40eb8b2e 0x47600b811c823f 0x1aa082c0170209 0x5c005406b802e) (w 0x49600b89648017 0x16a004c0170011 0x5c1ce405b802e 0x4b600b8b26824f)))) (q (q (q (w 0xe3200bc017169d 0x2fc172410b8216 0x5ae1b384268297 0x5be22a84470eb1) (w 0xa820c1c45f05f1 0x15944e241858392 0x61c4a48844830f 0x5341378224830f)) (q (w 0x15fc2b78830833b 0x20e42b688288357 0x9b60d58b40844b 0xabe40883e10e61) (w 0xb3e01280290721 0x22e2172c5671379 0x13240f242f982d2 0xb34254842683cb))) (q (q (w 0xc0625288e485f7 0xc14004800b0571 0x2c34842b9859a 0xf7418043038012) (w 0x2415d88888603 0x4b61eb8397025a 0x10a20f1c20503c5 0xcae29582058572)) (q (w 0x78e0b381e3087d 0xae4196c5290a11 0xd465698370865f 0x156a096c3d10259) (w 0x22fa1a9c5230ad2 0x294433e436788b2 0xe4e450853886d3 0x9bc25783e50ac1))))) (q (q (q (q (w 0xe762918a9c872f 0xe8e2b5856d1059 0x101e13c81d10545 0x156a213c0090d11) (w 0x10aa221c52b07ea 0x2c21344598932 0x117e04989e8884f 0xbe224cc57310c1)) (q (w 0x2641f142f9800e 0x127e0fd81c087c7 0x2c1a07bc0f714c1 0x199c21144a58a2e) (w 0x1a440b48a828957 0x148645d808f019a 0x1df2272c4e50849 0x4fc2c4456384ae))) (q (q (w 0x844c286de8acf 0x45c2c94577803a 0x77413545c7821e 0x17e02f811a84d7) (w 0xa8c15281dd0235 0x175616181748ba3 0x2042304c2650ee1 0x2b54414461390de)) (q (w 0x334541814d151e 0xe9440888bb00fe 0x20ac1cf881d089e 0x1cd230cc7550a42) (w 0x22ec03f8095160e 0x204430c882f0a2e 0x20c41cf83a5103a 0x153c0ce84348c33)))) (q (q (q (w 0x19b41bd84f709f6 0x96c3d2419d8b06 0x67644c819c8d2f 0xa8c03181cb0235) (w 0x23c34846d7854a 0x25342d985008deb 0x263c4e845018816 0x104419a8333161e)) (q (w 0x12dc21884e109ea 0x72402d882d0896 0x16cc2e986b3031a 0x33c4c286490c8e) (w 0x1f64118809d015e 0xe9440886e50dc6 0x16e1cf881d05aa 0x16c46d86f51175))) (q (q (w 0x8c4290882b0f82 0x1bc1c0405b8c32 0x2b2c174406f868e 0x33446d8656815f) (w 0x8c402d88bb011e 0x11244d8405b8c32 0x9ac15540cd8816 0x33e51685c7054a)) (q (w 0x4ea0c6c267105d 0x77c356418f831e 0x9ae41088230463 0x6762c184ad0339) (w 0x1dc4208c40b14e5 0x20943a98821103e 0x2692256c8250a2e 0x93c09d405b80b6)))))))) (q (q (q (q (q (q (q (w 0x7060b089310382 0x42127c3b7103d 0x1d82270c5ab03ba 0x2264483452184ca) (w 0x53421e461990ca 0x2a442f443d895e 0x47a372c2170432 0x161208fc63d09ea)) (q (w 0x2b42da85b709c2 0x7cc0fa80ff097e 0x249c30c8385109a 0x19b4432827d02aa) (w 0x3fe4db854c815b 0x1afa25fcb210559 0x24143d044e18c2a 0x138627086aa8b6b))) (q (q (w 0x74c46a83b71051 0x9f4134882f1426 0x16c3c787550f82 0x9643cd45b781c2) (w 0x16de1d285b68deb 0x1d2386c8750cf9 0x38c1ac474f84b6 0x6f442b824b06ba)) (q (w 0x147c151860b0c1a 0xb0c12d87a903e2 0xedc482882916a6 0xe7c40e833f047a) (w 0x38e3c7827d1022 0x1b9406781f30b11 0x23404288650c2a 0x45c087869f0d56)))) (q (q (q (w 0xf34386867d094a 0x1f643fb80e3105e 0x1e3c13e88110dc6 0x1cd41cf881d0eaa) (w 0x38e2db805b0f82 0x38a252c15512a1 0x5544cb40e3874a 0x1db611e85108b6f)) (q (w 0x8f406940e381c6 0x222c35f4789812a 0xab4448854e8f47 0x25fc4be47bb8a3e) (w 0x1f3643288990432 0x219430c897f0709 0x22f44bf854e8fe3 0x179c05647f58a3e))) (q (q (w 0x1ff651685ea8ff3 0x20060ef847d16bd 0x2c0a0b1c163087d 0xedc3c848058902) (w 0x20361688ac69013 0x2a7c41581d90d59 0x16d629a886d0b6a 0x12fe3058865097d)) (q (w 0x76428082a31056 0x14060f8851f04fa 0x20a428089051059 0x1406408833f0b6a) (w 0x1a44100808f041d 0x99c2808772811f 0x2d1c40e825b0f52 0x1e3c0718243073e))))) (q (q (q (q (w 0x38c57d87c100b6 0x16d621e854c8a03 0x804434c1ff0d21 0x21be11c886f10eb) (w 0x1692280c0e30a02 0x18340f882ad085e 0x284c12c86d70f52 0x1b8c3fb80bb0e6a)) (q (w 0x7cc34e442f84fa 0x1c3404681171222 0x2a421783cd160e 0x26142a68b0f0156) (w 0x1fdc43285831132 0x145c13e86e30fb2 0x2422054c2d5067e 0x1ea42a581f10c56))) (q (q (w 0x284c12c86d70342 0x19f448783cd0e6a 0x182c34f8915054a 0x9f437187f70176) (w 0x26dc41540ab8a2e 0x2ac44c80a90a9a 0x20445a3851704fa 0x226c40e85110f1e)) (q (w 0x1f0402d80e30486 0x2b5a02dc501105e 0x21bc02d40a98912 0x2304493405b81c6) (w 0x16e02d88308157 0x31a071c5b30b7d 0xac0c4402d805a 0x16f410b80c7029a)))) (q (q (q (w 0x626305860f10ca 0x26ac217c3cd0e19 0x2a3427445018e6a 0x9dc12d870289d3) (w 0x18ae13b874e8a97 0x11236bc05b0e25 0x287400a830f03a6 0xd8415582a5145a)) (q (w 0x173442b860f01d2 0x1c3604485bb0b7a 0x1d2a437c1d30d45 0x215c4b3488994fe) (w 0x226e01c8a6e9123 0x1a7204dc09b1175 0x13e40f9854d0372 0x20c05e8219043a))) (q (q (w 0x28ac444469d8116 0x22862ee85df10ca 0xa82452c2690e69 0x99c3b981d30db2) (w 0x1b663aa8089022a 0x20b40ec86ad0e9d 0xc442ca87731056 0x192c2ed48ab84ce)) (q (w 0x176e06c815d07da 0x19c125854f0326 0x28044848b6102f2 0x1ea428f81f1055a) (w 0x2306053892c8c97 0x1654416825b0c95 0x2194455878f02e2 0xa943058899037a)))))) (q (q (q (q (q (w 0x1654416464b822a 0x1b643f6864b03b2 0x165636b88a50c56 0x1cf2016c08b0059) (w 0x6cc2f2464b84b2 0x160443641af835e 0x179613287228367 0xf3414246d78ec2)) (q (w 0x1cd44d5851703a6 0x95c12c882f0ee6 0x1c4c13b87a904b6 0xa1614e854700b6) (w 0x1c423183b3032d 0x92c4be854d143a 0x22f43f28a011212 0x21940de88990c2a))) (q (q (w 0x7c428b869f0d56 0x3de07b88bc832f 0x1a7c0cb88651419 0x3de0f880f6832f) (w 0x118e30785bd14bd 0x153236cc85116bd 0x219444c82ad1196 0x22ae35f860b114b)) (q (w 0x99c1328501105d 0x235e08c85a69197 0x20a4350885115d1 0x140415188d50c1a) (w 0xa14465877303a6 0x151c14e805b0e26 0x237e23182a091b7 0x20bc13487351356)))) (q (q (q (w 0x232c3b981d311b6 0x151c02d8713050a 0x5341564285853a 0x241e4d582a491b7) (w 0x1ea2488c2c31051 0x232e12b88cb04ee 0x1aac2ce89cf0441 0x145c1e680890a76)) (q (w 0x8a441787351356 0x1e3c0fe825b04b2 0x9bc13b827d0f52 0x70458e492d8eaa) (w 0x24b428080e103f6 0xa7411d805b0e26 0x70614287550a8e 0x1a8448481a10a71))) (q (q (w 0x264a0d0c5170c06 0x1a741f683b1078a 0x17dc358895312fa 0x75c2d7865b0342) (w 0xa8c15289e30396 0x232c3b986e30fee 0x9643d481f10a2e 0x1c4c142892d0a02)) (q (w 0x6862a3829d00b6 0x27c1d783c90b95 0x2804125853b0a72 0x21940de86a1117a) (w 0x7c40d0860b0c1a 0x38428b87d90fee 0x24b428082590f52 0xa7402d8713050a))))) (q (q (q (q (w 0x72c27441a18a8e 0x6840e0878e8397 0x6842ca882e8343 0x2c1a0d0c547053a) (w 0x2c43b881c180fe 0xed41a180de8163 0x1d1412c871e81bf 0x51424087da850b)) (q (w 0xebe25b8a768687 0x2b8a1d8c47d1285 0x2a3a1dac4b7088a 0x121437f43ed888e) (w 0x15ec43044e984ae 0x16562ba88608a03 0xf1429d469d8342 0x15c5ac888e8e8b))) (q (q (w 0x1f40f188b88fb7 0x15c1cd8b590882 0xcfc194407d82ce 0x34c0e0873a82cf) (w 0xb544c2809d0f12 0x48c04e810481a7 0x208c16a80d3130a 0x22644be83e51322)) (q (w 0x15ec1d381fb0b06 0x1dd2069c5171536 0x48e39b810584ca 0xb0c23e8a711691) (w 0xf3452888828383 0x12240a284aa83c7 0xf244c7432991c2 0x12ae0ec8ab48883)))) (q (q (q (w 0x12ac2408b670d05 0x1a9433289428f13 0x232e47084891173 0xa9a0f1c33f03c5) (w 0x21406885890b8e 0x13ec207835f011a 0x70431d86650836 0xb0c44183cd0d4a)) (q (w 0xfe2042c45108fa 0x3462a284050a4e 0x23ba0e0c3dd0a89 0x1c7c03a888304ee) (w 0x12143a0826504ae 0x1d8a153c75b0a2e 0x22ec31d866500fe 0x2d4416185390d4a))) (q (q (w 0xd7e3ad87570d32 0xfe63d08b590a21 0x1a9431d86650ec5 0x171e23e82c30a72) (w 0x23be228820f00fe 0x52401780191369 0x13a453b4019807e 0x113411884b70e06)) (q (w 0x1c6c38c871703be 0x1d412b80b08293 0x145c1378277112a 0x2c437080d28163) (w 0x684441869f1132 0x1a3c0a440b18a2e 0x76405840d38342 0xa9c225871f14ee))))))) (q (q (q (q (q (q (w 0x1d6c3ac8095096e 0xb6c06986fd0eba 0xec0ad40b19176 0x34e43988828077) (w 0x96439041499126 0x52405984e984ae 0x24b625b844d0a2e 0x26921a1c44d0685)) (q (w 0xe44d9841300a2 0x104e40386f3089a 0x251652f89291125 0x1ab403a892d0825) (w 0x20d2209c0b103be 0x1cea496cb4d0822 0x26cc355888304b2 0x1de40e9844f0072))) (q (q (w 0x454217494984ae 0x178422789d6885f 0x74c35f860f0b7a 0x10bc39d82650ef2) (w 0x145c4a4807504ee 0x104e05884131082 0x9dc35f88730171 0x96413280750eee)) (q (w 0x20ec28b81490e72 0x2c60588413107a 0x95c3a0844b0165 0x1a7c44c817900ea) (w 0x12dc28b82a70a72 0xd44b742a78eb6 0x170406044138232 0x1d7415387588b83)))) (q (q (q (w 0x8c457a40b18162 0x113425b80b30ec2 0x99439c42a7955a 0x121435087771106) (w 0x145c48a8b5f0c1a 0x12145af494983be 0xa9c4a48792929b 0x26841bc80ac9293)) (q (w 0x19b430c85e1070a 0x9f4305860f10ca 0xa9407a85d0815b 0x138444145d1945a) (w 0x96412b873b0ef2 0xf3430585d089c3 0x1eec156855510ca 0x1bbc28b84e100ea))) (q (q (w 0x13860aa827d1006 0x145c48780ef0b95 0x145c4968a1692cb 0x9f441d84e1085e) (w 0x9240c1890e925b 0x1a8430586bf0a2e 0x21941e483c50c06 0xab42aa81f10bee)) (q (w 0x24b420b825900ea 0x554270842f0e76 0x1f8c41d879504fa 0x60e05889491006) (w 0x1c7c20bc2650e81 0x1a8405c888309c3 0x1d6413e86e10d62 0x145c0c187430eb6))))) (q (q (q (q (w 0x2ab43cb41838162 0x60c3ae8841107a 0x3dc03a40b18162 0x14ec1e2825701ef) (w 0x21940de86a10eee 0x182c3068483090a 0x77c28b891516be 0x52413e87e10ffe)) (q (w 0x8b415387930e2e 0x27b20c1c517047a 0x2c2144c289113e 0xf1443f41838306) (w 0x29c05184bb0792 0x1a841c2854d0a76 0x183443288990c32 0x264a051c5170c16))) (q (q (w 0x1a7c4328385017a 0xa9e1e283410a76 0x219430c8b570709 0x16cc227884c8907) (w 0x153435b86b50bfe 0x14ec1e488bf08b6 0xa9c241869f121e 0x287408885af0cb6)) (q (w 0x145c0518a2d054a 0x1c643ca80a384fa 0x200c377823d045a 0x2c40c1883b0fc6) (w 0x7840888b088307 0x101c152853b15de 0x145c507827d122a 0x1adc35886150d42)))) (q (q (q (w 0x1bf43a1827d0dc2 0x1b0428b823d045a 0x1d643ad874d0e92 0x5fa0c1c0b10306) (w 0x8b43cb42a78072 0x1d74420883d155a 0x1c42058c0b10306 0x22ec03f8b0714f2)) (q (w 0x1d412c868f0df6 0x8b413b85170342 0x101e1d3876c8307 0x9f40d081830e02) (w 0x120e12c87368307 0x243c238847d148d 0x77c151860d0d42 0x120c3ee80f68b67))) (q (q (w 0xf14212868f0f22 0x243c29d847108fa 0x6f43508883141e 0xa8c305860d10ca) (w 0x16cc0ef85170342 0x101c0d040f78306 0x3d40f0811a8307 0x25f415182a50972)) (q (w 0x1aac44c86150a9a 0x1bf225cc5170d3e 0x3de07b86198306 0x77c144c4570511) (w 0x3de28b80f70e9a 0xe40bf801f13a5 0x9fc13e845313ca 0x287435286650bce)))))) (q (q (q (q (q (w 0x145c29c86ab0c2a 0x10ea32dc47d03be 0x29dc257803912b2 0x145c29c86ab0bce) (w 0x1db65ac87a08d1f 0x151c241822d07f1 0x9dc03a85170292 0x21fe0d0842d0cb6)) (q (w 0x21440ef84570d1d 0x10b432d887f0f22 0x196e07b80b104fa 0x48a347c2650e6d) (w 0x243c238847d084a 0xa8c30686a10172 0x48e28b814903be 0x1dd243fcb3b1525))) (q (q (w 0x179c153489f84ae 0x196c091492d8d56 0x145c0ef828901ee 0x8b41fc835e8247) (w 0x145c2a3827d0e86 0xd7e12b87408513 0x196e124812f02b9 0x185415181d9082d)) (q (w 0x145c34c85390d56 0x1d220bc42f0e3e 0x12bc1af843b11b6 0x76443288990a9a) (w 0x145c29c8b5f0d3e 0xfe4116874310a2 0x6841448547082e 0x3de05880f70246)))) (q (q (q (w 0x199415681730845 0x248c34f86a510ca 0x17aa091c5170a72 0x92c2a6897d0766) (w 0x21940de88990fca 0x25f2144c1f10a2e 0x1aac44c86150ba2 0x60c38c44178d3e)) (q (w 0xf343868a5e91b7 0x99439d870d822a 0x2d2c16183290ef2 0x151c11683f9106a) (w 0x10824a4c8030dde 0xb2c0a384c108c2 0x169c444854d0cfe 0x219444c86650b5e))) (q (q (w 0x1a940888119039e 0x14e456b8b5f0d3e 0x2852165c27d0a2e 0x1bbc41a82cb1306) (w 0x10bc39d87e31006 0x74c50a442184fa 0x1084428873b16be 0x25243ca827d085e)) (q (w 0x1d6c46d842d0342 0x12d207bc0b101ee 0x138c0a383350666 0x12042c843339282) (w 0xecc038833308fe 0x15342a7814f0d86 0x1f9445e82490496 0x234c2e989cd055a))))) (q (q (q (q (w 0x184443281bd1132 0x77c151860b0c1a 0x10ea038c1f10a3e 0x1c6a199c4250fbe) (w 0x251a0c1c0f70306 0x53412c8b4b049a 0x225410f83f9013a 0x1d43cb81fd045a)) (q (w 0x151c137827704fa 0x26ba126c84103be 0xa8a210c5bd0bc2 0x2d2c01c84210c1e) (w 0x21040ef822d07f2 0x106c27e874a87f3 0x182c43282c3066a 0x1186229860d11a6))) (q (q (w 0x135419a88c50e95 0x219401c82c305da 0x114c50286210c16 0x77c151860f0bc2) (w 0x12d6231864a88ff 0x153c0a7809f0b0d 0x280415688bd0496 0x12d403a851f03e2)) (q (w 0x1bcc2298a0508c6 0x22640de88650fce 0xa8c30785e10c16 0x2934174446383be) (w 0x1e8422b803905a6 0x183c3108463106e 0x1e5c42081df0546 0x1d740c1824d07f2)))) (q (q (q (w 0x3dc2a381a10162 0x2a4c1c585de8163 0x282207bc4530586 0xb0c0f141838222) (w 0xe9c11e8ae0849b 0x9f443087010717 0x6821fcc1a10af6 0x3d408d44638a02)) (q (w 0x28b40f1867103ba 0xb0c16a82a3054a 0x1c543888449015a 0x1ae4383870b0e02) (w 0x1c8a25ac5170e2e 0x1aaa126c78d049a 0x1e42260c69f0ff2 0x24d425a424d849a))) (q (q (w 0xfe40d0857b12b6 0xe1226ac0b108c6 0x25f407886b70bfe 0x130444185d10236) (w 0xa8c1528a2d03ba 0x12d42248377015a 0x1c1c38587010e2a 0x135411e87170d72)) (w 0x2c423183f90a2e 0x15b 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,128657491853459),(5,128657491853475),(6,131952268165232),(8,10920940892388331929605),(11,1067479020399337635),(12,2109620692288900911336410864320517),(17,1013427026496004230),(19,15503769735),(22,10330559509787811454981),(27,66498742336053757327933473),(29,172876403687308263373659493583087598698502),(34,25942680003083386629978382538154258800297690316804),(36,14942214005766452543494),(39,864796144299327633),(40,138553028739158),(43,14497013929),(44,10957834409676634619940),(45,139653010686105),(47,193132549993065123368197496838),(50,49183545415205995788127585141929508870),(51,1720444884227678255),(52,101166412513432),(53,105015240040582),(55,1540278906014310419),(56,11601929379992006760204385397622033341676096135174),(58,1523770),(60,117658147291287),(62,636373724265271512185955491992),(66,11419342040929202492386846388946210742241704779782),(71,123157651669145),(72,12349317267),(77,954863736786714770),(81,172884213672569541309197736341168533479430),(82,1764762774112797123438590556241924),(84,38388006913682203868504096),(85,255046175757377596626382954532),(86,41875347385985127365260641455218958360),(87,1616849445528829960),(88,9298239969427683188801),(89,38388006967750141697073197),(90,628941247846624910751009652919),(91,1711436585461309485),(92,1711437685778685997),(101,38388006967746843095081005),(102,13134644787066249257001),(103,980545229865414659284123492358),(104,42540448223625630260994933500086059166),(105,1445724208050642973),(109,234970917046957106232311787439121556788302328103043078),(110,1013428677710069917),(111,10404346509174138716187),(113,2941209),(117,15680200859556904206344),(118,1441214007528112169),(119,96725650673923516201844767),(123,279804977391680460562670755860),(127,14094352912688194994238),(129,819743653069250706),(130,125354862477356),(131,3732416506928170816044710557950000),(133,534855084482612888824553070738),(142,1013405584475791494),(143,12581233460404688822340),(144,208915598770235),(145,21104030001712480224651633627192811561),(146,8634076144375032283286),(147,631420150498008126055739801686),(150,8634089658472852021461),(154,257522661737771761182796259363),(155,128654404575399),(164,309521886228190317278174355481),(165,99134869002740745380241429),(173,10846928735012546469922),(174,10847144907794660253730),(175,10847144912193109418021),(177,127006881947811),(178,9408668240540568248489),(179,1540287703718486101),(181,1062975420973654229),(182,1035923583082487970),(183,126455112343653),(186,12654930360856406949929),(188,14093884491596093202491),(193,119686534126683053747281926),(194,1441249191900200992),(195,17248010364),(196,6511089288745418182652524214034452),(197,828762948092846232),(198,15033802876),(199,97867676278827),(203,34803424006416377186233013894530062466707037036550),(205,28412966877252667945926681),(206,8377090783555639093826377032065094),(208,123153825833025),(213,17248559230),(214,229256698241132),(215,38387896057571878182969366),(217,9372081028506978877609),(222,3383611),(223,122060220833990),(224,9445872513899808170189),(229,517249968732870609721648218416342255255558),(241,4612235505416387723293),(242,9408965510005369086167),(243,32644834516288612099334182),(244,176480005865580),(246,72542633555360055442088102),(252,15385134050510079746067),(258,128658230165717),(265,17114603736),(266,17114603735),(274,141302546022500),(275,104465887019143),(279,123709353894071),(280,4685981958109330366505),(282,10883930309550351187974),(291,1053962173800874068),(294,564565342160800261114658725942),(295,117661972070486),(309,594280739987388841112851931177),(310,17248010304),(321,119686534117683002794442758),(322,92362869375004),(324,4605276767710428841955603459915091588908769321),(328,2555776747748960717202868393869318),(333,11437229051169701388310),(339,10920940892388331929625),(342,1396185707433091110),(343,1139532215987372060),(346,262469585527588075253608267780),(348,1053968221517553861),(349,13355991186),(350,116009349562502),(352,262473817026211139639362863110),(357,95044101696335029082255290293544949626389825323212806),(359,118761685926023),(360,15302492357),(363,179227241136199),(364,1753287),(365,1884359),(369,31435539689724468865318980),(370,9408979025752724644060),(380,69823362117971331224199320),(381,125908377247917),(384,9445881522747860590797),(385,128657894621388),(386,128657491853447),(390,1531270608053706772),(392,15503646889),(395,1153054011731583152),(396,1026939476592181396),(399,1711436585461579853),(404,38388006927212794832330793),(405,1148555909394112725),(406,140203504844978),(407,77077470591120199711760562),(409,111229698831723519602917424),(411,1513271052884082704),(413,131955422757008),(417,38387564200851424833544233),(424,534855084593347405261384892568),(425,1148557009174143198),(431,102815611846696),(435,4766589109642071602924424840478726),(436,4686035995258887225412),(453,16175079577),(457,37783433377478385121165360),(459,1153061699789250623),(462,140204713033918),(465,17249067120),(469,208915598770227),(471,38388006967749042185756720),(472,13134644792563942072405),(474,4686036006804967432240),(475,1876180),(476,124826092304153396034289690),(485,102766701310822941001580564),(497,1139529467410686109),(500,31240779555874797202712214339394358102521114836996),(502,3800484190580992426004),(503,1576329145188302878),(507,76775054655265005635027096),(508,8891902647414286704664),(515,1843353),(520,37783433336942139713888297),(521,292760365736050705),(522,14905446649199623692322),(523,63307059474784868482371181841458855942),(526,1603340847884836900),(528,1042401130417969196137072238600),(531,1053962173263577112),(535,38388006841624610300207129),(537,14056991003448674394150),(542,127006881472551),(544,172884213733441533455185132102503672971270),(545,1153061708313092311),(556,129207985799341),(559,9224331401442813452422),(560,29322636738073722514166510676771023285396944658436),(561,1085468124033753153),(569,31058169933765299298639091808047630361364256571396),(572,13134563722822712401961),(575,1416251145849323010085834309923037779310485529),(577,125356875743260),(583,14093884496544365240375),(587,9372085532107076313286),(588,16980517047),(591,76773873933023955104612515),(594,13208332683068834242601),(595,16980418733),(597,111225344864159682825560109),(598,5111736741454959920970074975699030),(601,2576145827663652890332513010057222),(604,63307059474795447062921678106940080134),(607,11843850135695629180983),(609,257510268550921167363928932360),(610,9445818463007631270096),(615,140203505017030),(616,1144046262788374702),(621,37783433377478385121165392),(624,92361929850908),(626,141303419363557),(628,12549718044),(629,37783433377473436244942930),(632,1581114),(640,16175079607),(652,208915598762085),(656,100066094661676),(658,1139548708125474840),(672,139105066270805),(673,14093884491596093177915),(677,9334737118263744389144),(682,37782732306603249683062825),(689,139650527117356),(691,982954919004692093313122091012),(699,188030850342919),(705,3383639),(706,14499438098204019703812),(708,14647012050793696116740),(709,14794766178158820032578),(710,116559843393620),(711,15089733908562725355524),(713,14610172612439680614406),(714,16980385975),(715,3481897),(716,3514709),(717,14351918195407746891782),(718,3547417),(720,3219725),(721,3350797),(722,1878068121400131634),(723,14462598659850004201478),(724,1945622115810689074),(725,14794640053176776130566),(726,36875853451942889156657174),(727,15089787958356128956422),(728,3481929),(729,376372159949723328969200443416),(730,115460939060741693392797735),(731,108202919607636520111366185),(734,3449113),(736,1715889051892105236),(737,1711436586065731685),(738,3219739),(739,37783433377475086116364308),(740,17247895616),(741,28683330126454147512456834814838538996538088325138),(742,3416349),(743,3547421),(744,53171695932648482594356836512873775110),(745,3481969),(746,12654930360857413599273),(747,3252519),(748,2576145813759862172041821817110553),(749,138850992030626155711849744626115418497051),(752,3449129),(753,11843273600171703156777),(754,100067168403484),(755,3547433),(757,277332120402588647808542720046),(759,3416365),(760,37783433323401100503883788),(761,3547437),(762,2547993),(764,3449143),(767,3547447),(768,3547451),(769,3416379),(770,12101519022649772417032),(771,1139534415078654100),(772,117658280968236),(777,1008907483547377748),(778,3547457),(779,3187039),(780,6198678012652691980312),(781,3252551),(784,3449161),(785,1393944954803470532306562123364968728857985028),(786,3514711),(788,14352044320389790793794),(789,139096744271935),(790,14610298737421724516418),(791,89464347790447414392070149),(792,14499618272979467206722),(793,15053020595190753755202),(795,12433402761948549922820),(796,2629929),(797,3449173),(799,4612172453921891262489),(801,16174817464),(803,3449175),(805,138551015473180),(807,94568872820780),(808,92369849565224),(811,139648849559678),(812,125355198398564),(813,52178162165069621084274032736100220967),(814,89070912028700),(815,117658617004118),(817,1441187619047448601),(818,3449189),(819,3121509),(822,3383655),(825,105563989098560),(826,272378244514564324466885058585),(827,17114816570),(828,116559843065884),(829,633902377437122862257838407832),(830,208915733127260),(834,508963937799503880),(835,100066430959670),(836,89070643593240),(838,4612235511464171552818),(839,125355936219164),(840,15033712786),(841,116559105376340),(842,1053962173263904832),(843,139102448681018),(844,8855464068462991482920),(845,517249969199395741771411336494911381028870),(846,1139511319562199105),(848,3416445),(849,10920927381589718278152),(854,4685981958109330366512),(855,10330469437794794242065),(863,1441187619047579689),(867,16980386008),(870,208915598630941),(871,3837386685925653004313),(873,16980517080),(874,31435797993674498824765448),(875,100059182366748),(876,8449180811635489955888),(878,16979066908),(880,14093884496544566927422),(882,421964591918609231565097876458729044574212),(884,49849214274198931265674694322282496021),(888,1053962173263822902),(890,105563652882490),(892,11474338732443420778521),(900,139099495530524),(902,2576175530366135140552912060751878),(917,2048768509300306193827614299308036),(919,1153061707440677054),(930,1711436586065551445),(935,2072634),(945,881516070650823149021578166292),(948,38385571736276898901295112),(950,9372026980363983921369),(959,140202431144114),(962,17181638849),(964,279807698175922038053754380333),(974,16040943845),(975,16175079639),(976,1144046262251462854),(977,38387896273750158727290921),(981,1540278906014556182),(983,1139534415213011092),(987,106179065807071620372715647736749119029252),(989,4685896367176019271718),(998,8377170021392622178192123668914226),(999,139098421985304),(1001,38386531012023421044498457),(1003,11806208963692498034720),(1005,127008694001833),(1012,16778936483),(1014,16980377644),(1016,8377170021392622178180029041008681),(1018,7748648056709222342685702887006263),(1022,435582533425139049110608048297327223906345),(1024,38388006967745191277420585),(1026,2576168111189339567435273189326893),(1028,116560447176758),(1030,8412706208291262996684),(1059,1441214007528112173),(1060,103374594981762692249214998),(1061,1396170314471628838),(1062,886458763938104537795170590761),(1063,1769641),(1064,1876077),(1065,2150158270771006118228631549427716),(1066,16980517093),(1067,3416405),(1068,2793793),(1069,1396198901773951026),(1070,3481957),(1071,1582191373794258791636246970105860),(1072,2097335),(1073,1337604827618082848),(1074,3383607),(1075,2629943),(1076,15033852050),(1077,2941285),(1078,2097321),(1079,10920927390935567114248),(1080,17181614233),(1081,3121473),(1082,1835187),(1083,1153054011597389873),(1084,16175112365),(1085,2097345),(1086,12544348967910376710164),(1087,279807093602250681709454721049),(1088,2097305),(1089,1711436586065502237),(1090,3121467),(1091,2793753),(1092,534975389966743305964895399206687726419972),(1093,1445725307562475582),(1094,137453652058290),(1095,127006882062505),(1096,1878068670753316884),(1097,11806425149668885504025),(1098,12752183446),(1099,314473646385417427663358246950),(1100,3383679),(1101,1261108503729405977),(1102,990910679573004436),(1103,125356875743276),(1104,35901445769176532592669667027500610193177257836550),(1105,1157565306933756082),(1106,124830113842996743147839543),(1107,972895731307823254),(1108,14295695513),(1109,4685551092088150208753027676217385),(1110,209461327560736),(1111,17114833080),(1112,1974465),(1113,226503757905952),(1114,15772459181),(1115,125908645748947),(1116,1715930838569099349),(1117,1499284),(1118,1396185707433091094),(1119,2150158270771006118235229424582662),(1120,215421214167868895066453123092),(1121,17181638839),(1123,141301472280660),(1124,954858789118541908),(1125,4686036001307274944557),(1126,139103322177720),(1127,1531271707766587412),(1128,990912329042010260),(1129,3416421),(1130,38388006913682204338290733),(1131,970568567251504534098876243974),(1132,2924885),(1134,1607853794636169308),(1135,210469454010695844921174368281),(1136,1711437685778587693),(1137,11806208973589176516640),(1138,1153061709319864540),(1139,139103321915545),(1140,8117540287063797284998),(1141,1085468676877262984),(1142,17114833112),(1143,55617155306180213851594837),(1144,4686036004055584038967),(1145,31434469602905265302405128),(1146,117110337847453),(1147,9371810715761507786807),(1148,9445881521098324631742),(1149,9408979025751650787518),(1150,2089153),(1151,1148557009375551696),(1152,3121493),(1153,37782326356633139330547744),(1154,16980517048),(1155,11806925099256913575961),(1156,11585127269531094761514),(1157,1540282755446382614),(1158,1157541660788949056),(1159,208915733127276),(1160,125359358648389),(1161,3121463),(1162,1441221704109449264),(1163,1582191373794443236556237485244420),(1164,8449599696438547857613),(1165,10920936392636995239944),(1166,89464311135655545251635236),(1167,114861087508179586827198500),(1168,209461327675440),(1169,4612172442925231693872),(1170,4612194960923368546349),(1171,11437445230550093021225),(1172,2629913),(1173,1265547233580154912),(1174,14056887384918955704345),(1175,3514649),(1176,855785096552456355),(1177,140751783927961),(1179,1261030437799796756),(1180,1531332181376016404),(1181,140751918268569),(1182,1531279404482338836),(1183,881516070503235676835785506836),(1184,13134590746619500208164),(1185,1603340847884836949),(1186,4169347002363564761113),(1189,257522660409556646080314417160),(1190,38388006967725399396974637),(1191,125908645748885),(1192,1612345298226176038),(1193,11437373172956055093273),(1194,7896035226495780937880),(1195,37783433377477285340905520),(1197,140752589611192),(1198,1035934029516161110),(1199,4612068869479650795545),(1200,37783433354950489835978772),(1201,1531274456545517588),(1202,2329632703227797259934021294946212510811313366972219228178),(1203,1531291499445788692),(1204,26296534919090384597680153),(1206,4169428086949006385193),(1207,2398292919958219440136),(1208,26296534932601183614009369),(1209,12618036865013412978713),(1210,1400637077976170504),(1211,1544791852162007048),(1212,140203907670214),(1213,1540314091527749702),(1214,1720444885033271358),(1216,999917878962176023),(1217,1080989263283986477),(1218,1540278907021344790),(1219,1531274456680013844),(1220,99140625102983328589750280),(1221,13134590742770135441444),(1222,132506520682669),(1223,2576128491667288936085706539925510),(1225,4612235508165166907412),(1226,12617996332616766644249),(1228,13208440776058035019814),(1229,10920981424784978247705),(1230,107606942186582413404307476),(1231,1612345298226036774),(1232,108202698242202934377373737),(1233,1144046262452805830),(1234,1769655),(1235,8412679162495584509989),(1236,28412966863725374375903252),(1237,1008892082800304153),(1238,64684320575458385446764693),(1241,1072111691360818322734651219976),(1244,982950687764291910316884803588),(1245,3791507817615253956627998588333557120564887568),(1246,9445872513900143747292),(1248,17181450423),(1249,127246231740479703190151193),(1251,314473646385444452012183240752),(1252,11806488200064876650521),(1253,1531276106215890964),(1256,14093884496544566927454),(1257,172880391634971897449285331096375063085062),(1258,12281438231),(1260,16174817463),(1261,12349489173),(1262,9334809168161200807976),(1263,10330604558978157584404),(1264,1765480329537863710),(1265,1441187618846138393),(1266,13134568226422339739683),(1267,7971828805501675551770195547144212),(1268,1125997774250328198),(1269,16978903068),(1271,153933775577095),(1272,11806488200064876781609),(1273,68725584339012),(1275,139100703686714),(1276,864785694038827049),(1277,1153061709118554175),(1278,77380144799411771899748512),(1279,129755257798720),(1280,1396148323769114649),(1281,10920940892388331905032),(1282,89464348029139843910148101),(1283,138546786959388),(1285,540417582215828345356596821566431277760518),(1288,123156175167516),(1289,15032746012),(1290,131951932342316),(1291,131948911886364),(1292,139649587593244),(1293,139646432804892),(1294,1441187617638129681),(1295,67703757013528611200942096),(1296,594245072691046850945888796688),(1297,628911625031406149845175746576),(1298,1531274456948449348),(1299,229256563884091),(1300,11437445230550361497641),(1301,126034354072502717410123781),(1302,1441221704109383721),(1303,17181368489),(1304,102258876825628),(1305,14430150825),(1306,386269332112014665571836854288),(1307,4686036006804967432228),(1308,105563652882476),(1309,855785096552529959),(1310,1153061708514549982),(1311,886468435123296013548869959702),(1312,277332120402588647808542720049),(1313,1711436583582261277),(1314,89070979162196),(1316,1265545583842967574),(1317,1720444884026376243),(1318,1876037),(1319,1531349774031822868),(1321,4612068861783069401113),(1322,4685981958108927680553),(1323,17114341560),(1324,1135009372893569078),(1325,37783433377475084706750505),(1326,963870936913961112),(1327,10330559522982555000857),(1329,37783433336941039598608429),(1330,107606942218116410311876649),(1331,8412580083305594781745),(1332,25692699239097478362071048),(1333,17181712599),(1334,1040440377788924066),(1335,1261108503125368840),(1337,37783433336941040000933929),(1338,7261736540485656967374321648132166),(1339,38388006967750141965828144),(1340,15101255864),(1341,4612172457769041264672),(1342,3800452665382057467945),(1343,14499438109751106387972),(1346,10330361346456203501573),(1347,2941239),(1348,272378244514438206082985115689),(1349,16175079640),(1350,208915598762029),(1352,15302615237),(1353,10920981434130827083801),(1354,140204712853688),(1355,30527148017367840857464854),(1356,1891547581784653856),(1357,17181712537),(1360,37782068178780597851987990),(1361,137453383622834),(1362,16980386007),(1363,17114833079),(1364,17181450409),(1365,140752589594808),(1366,4685981958109330333737),(1367,3468402264857574424596),(1368,1466422),(1369,17181712597),(1371,13171484201777543544857),(1372,15101239480),(1373,17114603733),(1374,1876053),(1375,1153061709117513823),(1376,1445689568937689110),(1377,15237506058024618074182),(1378,124825649627337670324174870),(1380,139100435169308),(1382,589386341560348899265459015512916360372230),(1383,1540282755446382662),(1384,1582216129874555527191914881269764),(1385,65289927305006456155340949),(1386,16980418772),(1387,4686036004053637849120),(1388,17114603689),(1389,17114529985),(1390,15101001881),(1391,4612235504316674449433),(1392,132506252411064),(1393,38388006967750141697368112),(1394,14430150840),(1395,120960709206164),(1396,208917746393196),(1397,2398355968703735185416),(1398,2398355970353002627080),(1399,208915598811243),(1400,21103644591356310488466182758950109190),(1401,15101239479),(1402,1417274),(1404,17181253785),(1406,17114603673),(1407,17114734761),(1408,17114734776),(1409,314473646385435442613838135344),(1410,1148541614467629206),(1413,118780098020886115820675078),(1414,7971680246349215079729945590693894),(1415,14093884496543895527471),(1416,15101255849),(1417,4612235519711247114276),(1418,101167352135815),(1419,77380661420844622343233735),(1420,37783433354947741056475161),(1421,9371972910221762240575),(1424,15503769639),(1425,1144042962843959422),(1426,463918594066292761),(1428,76772988219047902739619865),(1429,16175161573),(1430,1860043277731414054),(1431,15975348768584749072420),(1432,1400686560898859058),(1433,302086991478316143573624832025),(1434,68916741679864736646611096),(1435,18740379517029239962648584),(1436,9445881505694423179319),(1438,17114603703),(1439,141299459014710),(1441,17248010247),(1442,1157548810836099116),(1445,131956697014313),(1449,1080987067146051633),(1452,15101272263),(1453,1396146123604959251),(1454,176480140107884),(1455,4686036004053637849136),(1456,26296534919090384597655577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eec19b817705d9 0x187415185d103ba 0x97438182890c16 0x146424386290c6a) (w 0x10b44f98417121e 0x1c0438587070d72 0xb0c19486ff0df6 0x1c4416181e308aa)) (q (w 0x134c54d879f0e2a 0x140428b81a10af6 0x2c41fc81a1015a 0x220a056c355076e) (w 0x3c608a80890b82 0x2c208dc4210c1d 0x17920bbc1a10a02 0x78e161878d03c6))) (q (q (w 0x1e3436f87d50145 0x1d82144c8210fe6 0xca428b8b2503c6 0x179c2d441e38586) (w 0x53c0f9813f02fa 0x22c316872b0b12 0x29a424384770106 0x1f843c980a70596)) (q (w 0x27cc0f186eb0ffe 0xcfc28b80390586 0x95c3bb41e38512 0x5be0b781e2870b) (w 0x207c0f1cb250f21 0x28a0b7c16f1066 0x1c8c35e872d0e52 0x2be05789a08147)))) (q (q (q (w 0x684269879f02dd 0x5be05680b102ee 0x280c2d380a51619 0x18542ce85e7143a) (w 0x2624238890e82ef 0x5da1fcc6270d56 0x105e2f381d30c5e 0xe443c83f90ec2)) (q (w 0x1e1c3648783089e 0x9f413f82810f26 0x185435f85208503 0x28c01c8b2507f2) (w 0x28e28b833f15be 0x8744248153131d 0x123423d88650b06 0x1afc5af84130c16))) (q (q (w 0x29c43c877703a6 0x28c37587e10f26 0x6843cf82890502 0x2b4058816f08c6) (w 0x1c3419486d68147 0x1e1c36484550586 0x5be2a3827d1636 0x8741f381b90bd5)) (q (w 0x21242a68a8d091a 0x22643508b5f014e 0x1e4440f88650b06 0x2354305860d0fba) (w 0x6e628b81d30d7e 0x53c0f98b310439 0x20c045858f0e56 0x27cc140ca690c66))))) (q (q (q (q (w 0xe4161848708ee 0x1cdc19f80a70596 0x93435e872d0e52 0x93621785170e66) (w 0x29c24384770501 0x1b143b382cb067e 0x145c3b087710ed6 0xa0616189f30072)) (q (w 0x1532144c42f0bc9 0x189c44c86150ffa 0x186c16b82e90c3a 0xb2c24384770c5a) (w 0x145c3f986df0faa 0xb2e16189f30072 0x180c2d282b70b95 0x121c2fb832507d6))) (q (q (w 0x7c409188bd0336 0x29a4041825d00ea 0xa24165833f014e 0xe416189f30502) (w 0x6e4217842d0a2e 0xd541db816f049a 0xf244b24123885a 0x20c1f386030c16)) (q (w 0x66c2fb88650cfa 0x7c445e81970ed2 0xe4053889f00ea 0x1b9c3ee8791103e) (w 0x48a0cbc42f0ff6 0x5bc0dc819708aa 0x48e1aa83b7085a 0x17fc35985b50439)))) (q (q (q (w 0x48a0b7c64d0c8e 0x15ec26988610f3e 0xde44be41238342 0x65e31386b705d2) (w 0x2c405681230145 0x18c22d84408147 0x19f44be854d161e 0x1acc15182a5121e)) (q (w 0x191432386150d42 0x9f428b89730c9a 0x8740f9815c80c7 0x164c43285d712a6) (w 0x23840d781d70d3e 0x29c13e851711aa 0x17e435980fe815b 0xd7c03a88bd01ff))) (q (q (w 0x1d5c4ca83eb015a 0x18c3ac83b702de 0x1e7c3a982d9014e 0xd54280874304fa) (w 0x1bf43a687490d82 0x28c0d085170716 0x72427640638162 0x6841c580b08147)) (q (w 0x5760288a8a8247 0x217c2d388a102f9 0x6bc2b38182835f 0x46442f84c3039e) (w 0x2c8459b41af8222 0x29a4041808b035e 0x20dc0d7c4550586 0x2c94053883d076e)))))) (q (q (q (q (q (w 0xb64280879704fa 0x1bcc3ae83550072 0x48c38d88070fce 0x18c0ae833f06ee) (w 0x1a74031c1a10162 0x96c03887028163 0x1c2c38087150a96 0x2d2c38c86b90e0e)) (q (w 0x48e11e88e680e3 0x2c40d0806300e2 0x142a038c355076e 0x16448e40b18eda) (w 0x16620581d3028a 0x344279804d03d5 0x149421c83390996 0x1314213404d8a8a))) (q (q (w 0x1341ee83d307fa 0x1b9401f81a8809b 0x198433588650be6 0x43c02684710846) (w 0x12fc150810d022e 0x2d641cd871103e2 0x51402c87170da6 0x115416185010e02)) (q (w 0x1c1c2a3829d0e2a 0x1bfc0e9854b0e16 0x1c0c13486fb04ce 0x18c2ba807104b6) (w 0x1c403188550342 0x13609181a0807f 0x51405581f10e9d 0x134031405983a6)))) (q (q (q (w 0x103c31b403f807e 0x46418483370106 0xbb4467841f0846 0x19043358a2b0542) (w 0x26cc2ef860f0c4e 0x74c0a286a30842 0x2b22026c2c30072 0x1c62ca8795128a)) (q (w 0xba4159847f08c1 0x183c515862105da 0x77c15186850c1a 0x2ae161827d0072) (w 0xa82068c9291391 0x183c156899d02e6 0x16f4432885711a6 0x22452f85b90b76))) (q (q (w 0x1cea087c27d022a 0x96c03a810f04d2 0x1cda055c0630156 0x2ac41a894504d2) (w 0x18c0d0807100c6 0x1d82038cb4b007e 0x269c0a2895b045a 0x215c469893d127e)) (q (w 0x15d40448a5f0b76 0x1cca055c2c308aa 0x1c84116895b009a 0x2ac39187290d7a) (w 0x11542ba826904ce 0x74c495404d89a6 0x1cdc3ba811514be 0x134055c26904ce))))) (q (q (q (q (w 0xe6c4a98732809b 0x1a8c2ee86d310ca 0xe413489eb03a6 0x2ac0f88277021e) (w 0x96c03a8277009a 0xfc03881a100c6 0x1cec1188738809b 0x9a412d80750fa6)) (q (w 0x21542a385750162 0x684031804d00e3 0x8b4466403f807e 0x2ae01f8618809b) (w 0x22433188590795 0x9dc3ab82c30e12 0xda087c25b00ea 0x14d438f85d907c2))) (q (q (w 0x4bc2ed40378176 0x92c0bc80670a9e 0x280415689531212 0x182c43281bd1132) (w 0x1d0c0f880370cc6 0x2ac1aa810f009a 0x1d413b851f0eb6 0x684031803f04b6)) (q (w 0x29c24c8742806f 0xf2c320859d0182 0x1d4c16181150112 0x1c7c05587570736) (w 0x684031803704d2 0x18c01b86d3007e 0x1d644ee86ac806f 0x1d43ad85470162)))) (q (q (q (w 0x18c0d0857504b6 0xdc42a8037007e 0x145c477403780c6 0x1c6c38c8715007f) (w 0x112c3c44063874e 0x220c23e88b88157 0x12dc055877b0a2e 0x20dc05987748157)) (q (w 0x2ae25b844b0156 0x2ce41e8b5f0f25 0x1cf439b88cb0e41 0x18c28840ab8156) (w 0x1c6a031c1fd0476 0x19c042410f8b86 0x43c34f84b91132 0x1c6c35c87070e16))) (q (q (w 0x9dc28f803702e2 0xdc11d81a115ba 0x21456e8714810b 0x21601b823b0342) (w 0x1d40428add0e31 0xdc11d81a100c6 0x21613e88c080c7 0x2ae12b82590155)) (q (w 0xfe0fe823b007d 0x2243cb808500a1 0x7643ed8511022a 0x9643bd883d0e7a) (w 0x2ac12b823b007e 0xaac08a8482807f 0x299c05c86ab0c2a 0x95c01f88370eea))))))) (q (q (q (q (q (q (w 0x170c503403f853a 0x1a842e989c90956 0x1adc35886b50c2a 0x147c25b8179088a) (w 0x2fc176408580ea 0x135c26c82c30b8e 0x18842a682a3054a 0x1aac35288990c2a)) (q (w 0x9dc28f85c30d3e 0x3fc4a940ab80ea 0x1e5c5ac805103e2 0x2ac41e87db0a22) (w 0xdc11d81a1010a 0x14603a82770a3e 0xa74356868f14cd 0x412055c277085e))) (q (q (w 0x20cc3ed8791124a 0x20dc21787370156 0xfc03a827700a2 0xfe03180370342) (w 0x2b5c41181110159 0x1f6c28887950736 0x1de44c188cb1076 0x8ec0b881a104ae)) (q (w 0x20d440186ef006e 0xe6c056882280a3 0x1f6c28889e30f2a 0x232c355883b0c2a) (w 0x9dc2178a1711c2 0x200c41a805100ea 0x18c01f88410dde 0xdc0b881a10476)))) (q (q (q (w 0x4ac13e803a807f 0x22644cc854d003e 0x7840e883210cda 0x28dc1da84db0d3e) (w 0x12dc23e8517121e 0x44446b403b888a 0x8cc03e8a2e80a3 0x20c045872a80c7)) (q (w 0xb0c22887630836 0x2ae2bd886c80fb 0x68207fc57b145d 0xfe01f80370156) (w 0x2b5a082c2650e65 0x2b624480ad0222 0xda087c57510d9 0xfc0d0857510da))) (q (q (w 0x145c3cb4037957a 0x112c16a86cf112e 0x1a611d8068807f 0x254a08bc9131179) (w 0x77c01d41238df2 0x17a095c4b715c6 0x248405c401b8036 0x272c4dd405f83b2)) (q (w 0x22406040b993be 0x2d64545412f822a 0x6862b4830082f3 0x16da0dcc20305f1) (w 0x111c0f341e18892 0x80e15b872a83cf 0x18a126c2870f75 0xb1c00c406381fe))))) (q (q (q (q (w 0x3fe22a8acc8033 0x6212ec1d50685 0x196c1564019810e 0x862043c1f10a3e) (w 0x1f6c0d9428189f2 0xb2e1cd88cc8513 0x11f427583c900f9 0x2e00589e880fb)) (q (w 0xd743b1834108e5 0x4fc0a3885711a6 0xb0c52f80f70b76 0x21fa07bc08908a6) (w 0x2c2c02842f9828a 0x226452589528603 0x2924097430990ca 0x6f42eb80868643))) (q (q (w 0x27aa043c18310ca 0x7c21a4329908e 0x15ec55540218042 0x32e22680ca8687) (w 0x14ea1bcc4490821 0x1124205841f0cce 0x1361d0804c8717 0x1c3c28883a10e25)) (q (w 0x2b7402d43cb806e 0x16e1e58547053a 0x138a1e5c1d311a9 0x174c211818105c2) (w 0x183c30888d30bc2 0xb8624081450c1a 0xf86380827d0b65 0x1bf41f08a8b0e31)))) (q (q (q (w 0xe84116823d0476 0x1b1a1f0c23d0e26 0x8f41f0871b0742 0x8f4387823d0e26) (w 0x102c598892687c3 0xdc1f0805a87d7 0x14c415c836c80b7 0x1e321f0c5030a5e)) (q (w 0x274a1fcc1df0db2 0x15e44de427f84fe 0x2a4c0d685de8823 0x1d4440b81ad88fa) (w 0x10be01b88191026 0x99439881e91125 0x145c0a2847d0ede 0x20644098751102e))) (q (q (w 0x31a217c42f006e 0x95c03f807501a2 0x34602d81151176 0x2194184843d0439) (w 0x2c840be4309814e 0x2c9440a83090bba 0xe40bc839b101e 0x14043c5850b04fa)) (q (w 0xdc409875108aa 0x10f602d842f0af6 0x16e406281150cf1 0x29c59288150612) (w 0xe40bc839b101e 0x142c3c5827d0ea2 0x1d4428081450ede 0x10bc2bd80371026)))))) (q (q (q (q (q (w 0x2052217c43d00b6 0x151c14e82890256 0x4ae01b8819102e 0x2b5c34f81d1010d) (w 0x1d404285c316be 0x9f402f876f04ae 0x114423e812b0f16 0x206440988170a2e)) (q (w 0x16c01b86db0fde 0x1a2042c42f02e2 0x2ac0424087829a 0xdc4084085885e) (w 0x26e2042c0850257 0x254406780c502a2 0x1aac33686150b3a 0xe2c33e82c70d3e))) (q (q (w 0x33e08a80390a2e 0x12ec4c78af112f9 0x74633688990862 0x3140be81510149) (w 0x7442dc85dd150a 0x77406783c7079e 0x102c08a88f3039e 0x29616a80390892)) (q (w 0x1464366848715e1 0x546052881c819f 0x54401080e313dd 0x1f6408a84490816) (w 0x41425640218fee 0xde40108a12820b 0xeec40640218a2e 0xd240df80b505fa)))) (q (q (q (w 0x151c57980210732 0x2542010c42d05b6 0x1aac33686150fae 0x2841c040b58d3e) (w 0x18b415a81750b12 0x14643668419090e 0x51c08a80b50a72 0x12b2050c2d5027e)) (q (w 0x28205ac17101a2 0x145c05a86e30fb2 0x1fdc02d8039085a 0xde45798a130892) (w 0x16c04280210a2e 0x1a8406785388043 0x25bc06281dd0b76 0x2d608a851715da))) (q (q (w 0x84067c3991349 0x18e41524021810a 0x1e320a8c27d1236 0x1e1c3c186c9014a) (w 0x29608a803902a2 0x18b410b81f50b11 0x11dc30586cd10ca 0x2b5c15286ab090e)) (q (w 0x1b7c13e80ff02aa 0x4fc0a381150f1a 0x1b24050413f814a 0x29428b813f164a) (w 0x1fcc33a87868143 0x1e0a052c327064a 0x112415982b1015e 0x2c9436b40af8072))))) (q (q (q (q (w 0x29405780a1020a 0x1124205842d02e2 0x28602d851706f2 0x284057c3991669) (w 0x2ec21682db0042 0x224a010c05b010a 0x5f2050c47d16ba 0x9bc0a682a50c72)) (q (w 0x7ec11688950446 0x4fe1d08a8a820b 0x31400f80eb0b7d 0xe4082809d016a) (w 0x193a00fc11508aa 0x22ec3bb80930372 0x16c05d814501a2 0xd0c50f40eb845a))) (q (q (w 0xbbc17982f51006 0x7c0e781dd008e 0xe411680eb11e6 0x16c050811508aa) (w 0x8b41a187d8803f 0x16c050801f0fc6 0x11e04c88ba803f 0x26b432e81690e71)) (q (w 0x8b445d80930132 0x7c02d80bb03f6 0x21200fc021010a 0x2bb200fc01f019e) (w 0x208c13e80eb814e 0x1fdc05a41058f2a 0x2074371878f014e 0x284082813f0fb2)))) (q (q (q (w 0x285a05ac039022a 0x51e3ca827d0796 0x6b439181450a41 0x2d409f81471002) (w 0x263c1a2837e816b 0x14e428c8487143e 0x1a7c0888119145a 0x2bb40b786e30c16)) (q (w 0x1e3c13e80a70612 0xe44158517103a 0x546400878e828f 0xb6405a87d9028d) (w 0x18cc502858e816b 0x7cc0fa86cd1482 0x1f3435085e10a9a 0x182c306860f1132))) (q (q (w 0xa942438477028f 0x200c377827d15ae 0x45405087950fc6 0x37439d40a18a2e) (w 0x200406e872282df 0xd240bc80a102de 0x1fdc0a340a18732 0x121c23b86e30fb2)) (q (w 0x1e3c13e8ad7054a 0x54422a8517022a 0x1cd404c8318828f 0xd2405780a1028e) (w 0x115400f80b50732 0x8402d80850176 0x36049800c803f 0x18542188549120d)))))))) (q (q (q (q (q (q (q (w 0x1a7c355866d033a 0x342010c40b11c2 0x843b988eb0056 0x111c40e875505aa) (w 0x20b411680e100b6 0x11c39a40218076 0x1d52010caf30042 0x84579882b0622)) (q (w 0x1c7a010c01f010a 0x33c01040a1822a 0x160c1f44021810a 0xbc01a80b58c16) (w 0x121c23b815702b2 0x2b5c3678aed054a 0x1d0c05382d504fa 0x29436087490ea6))) (q (q (w 0x2d2068c40b088e 0x121c23b815702b2 0x9f456b86cf054a 0xbc01a80a705aa) (w 0x208c3ca87e30dde 0x102c22380a5020a 0x29411d8ae0814b 0xb8a052c03b01a2)) (q (w 0xcf415f833107ca 0x3741ba84090806 0xb542bd809907b6 0xe843a9875b0e3e) (w 0x1cec28388f4816b 0x2d411d8ae102de 0x29408681150742 0x2961d0803b088e)))) (q (q (q (w 0x2bb43b9802b11d5 0x1e3c13e80a9014e 0x8ec08a882d103a 0x1e3c0548a128057) (w 0x1d408b88e08153 0x1e3c12c8a13014e 0xac05489ab103a 0xec3aa802b80b6)) (q (w 0x1c7a01dc05b014a 0x2b5c08a80a584ca 0x4fc05686990e82 0x1d3436087530e86) (w 0x2b61d0884e8153 0x134c0d940a98152 0x1d5414e85470056 0x21402d803b0152))) (q (q (w 0x2b5a015c021003e 0x1d0c34c80dd0142 0xe641a48179109e 0x1d5201dc0bb015e) (w 0xe6401d85110476 0x16c00f80210056 0x2c6c075401f810a 0x8608a8af30f22)) (q (w 0x20d4132805f0ee9 0x1cdc5798b1b027e 0xe440f85470042 0x254a010c82900b6) (w 0x2b4414402b8f56 0x8604280210eae 0x17c0f88af50ee9 0x20d4449860b0f9a))))) (q (q (q (q (w 0xe6406e81790e6e 0x2bc414805b0692 0x151c06787911636 0x214010805b0176) (w 0xec51987568077 0x7e042801f0042 0x861168ab90109 0x20ba01dc1d311e5)) (q (w 0x2222010c01f0042 0x14443285e1140a 0x2bb4209860b0c1e 0x115426181530546) (w 0x24ac06240a18072 0x21040ef80a08153 0x1f9c4038837027e 0x2094053827d0de6))) (q (q (w 0x2140108797105e 0x20ba010c01f00b6 0x843ae823b1572 0x1fd2010c01f010a) (w 0x2bd405ac89910ca 0xaa430582e10ef6 0x210439e81df022a 0xd241bb815d01ba)) (q (w 0x115402d827d0732 0x33c3cb8837105e 0x3460428021003e 0xe64068884f0eb9) (w 0x7e042801f0042 0xf940df4021876e 0x3465798020810b 0x77c24280cb0165)))) (q (q (q (w 0x2ab412b87608167 0x22ca059c0b3070a 0x5bc3f880cb822a 0x9f436788230692) (w 0x20ec3ca844f02aa 0xd7a059c3a10166 0x1adc30a891503b2 0x1d0c25b827d0a9a)) (q (w 0x145c059875b0eb2 0x138c19a827e8167 0x4f42f085d302fe 0x224c479860f0c22) (w 0x115c12c8723022a 0x9f43c386c90072 0x10b4242805f03be 0x17c36c876080bf))) (q (q (w 0x87202fc25703be 0xb640a683491302 0xf9425784390876 0x219444c897d0a9a) (w 0x9f40e982a30c16 0x145c02f87950ef2 0x253202fc3a104ae 0x1d043ad874303b2)) (q (w 0x17e059825700be 0xae43285830055 0x3441d08a8b00bd 0x17e010801f00b6) (w 0x2ce0bf814d0665 0x2c94126808504d5 0x8c416d879502aa 0x27445383f8810b)))))) (q (q (q (q (q (w 0x182c43288bd12a6 0x20ec0f881df122a 0xb6c09f80850f26 0x2ca042c2770742) (w 0x2ce0ef803908ae 0x183c30885e10ba6 0x3ae0ef82a301c3 0x182c35f89c9142d)) (q (w 0x4fc0758795114a 0x21613b8517010a 0x18543a089c90149 0x1b8435686b703b2) (w 0x76427040eb84ee 0x229430589151392 0x4fc3ad80eb0eb2 0x9dc28b80850e86))) (q (q (w 0x16c02f807501a2 0xaa02fc021003e 0x2b402f402b814e 0xfec096405f8042) (w 0xd24284852f07c2 0x26ac01c896e810b 0x95c04e877303a6 0x9641378755112a)) (q (w 0x16f444d8754815b 0x2b44d582a50c1e 0x222c15240ad84b2 0xae2068c517022a) (w 0x119c28480eb8a62 0x1e3c592882a820b 0x2b41cc8117903a 0x22dc1038104825b)))) (q (q (q (w 0x10e453684250852 0x4140968754820b 0x2b61cc82d9015a 0x2bb430a8a4d032d) (w 0xe413b81150cc6 0x74c08d89f0820b 0x8b422781051426 0x41640e882b0072)) (q (w 0x9dc096c7a31425 0x41421c84af01a2 0x1d5413b82d90a2e 0x12bc068812c820b) (w 0x4143aa81170872 0xb64056807504ee 0x145c00f805b0732 0x1d52056c05f0042))) (q (q (w 0x13942c040d1822e 0xb64068850b0872 0x2694068c547053a 0x14bc2988204820b) (w 0x4141a481fd0a12 0x1d544558772820b 0x21e4096c2770f1e 0xfdc16d850b0b02)) (q (w 0x41403a89a501a2 0x2ec2a3829d015a 0x8428b801f00b6 0x24c34840ad80be) (w 0x15c4a788ba81a3 0x4f612c8906820b 0x1a409e814d1581 0x20743c7827d014e))))) (q (q (q (q (w 0x4f651981050176 0x2640488869041d 0x8ec30589c90e6a 0x1e3c0f8895310ca) (w 0x4145198277103a 0x17c056813d00ea 0x8600f805b0042 0x108439e860f1125)) (q (w 0xe40ef822d04b2 0xe84545884108ae 0x20f202fc0371032 0x9dc11882a301c2) (w 0x17c03a40ad83be 0x16c5458841015a 0xdc40c83a1003e 0x4fc3d0405f8042))) (q (q (w 0x2094592883d015b 0x3863cb875d05b2 0x32a042c1fd0109 0x37403a873d016a) (w 0x3841a4850b010a 0x1d7402f879704fa 0xe8400f805b0a8e 0x17e01080371032)) (q (w 0x9f405d8087007d 0x20641d080570f2e 0x2ac420403f806e 0x2094056883d007e) (w 0x206402d854705b2 0x8400f805f006e 0xdc40c805f1466 0x7e010882f0042)))) (q (q (q (w 0x862cd8635066d 0x264a01dc1450075 0x142201fc3c50682 0x11ec31940578a5e) (w 0x20c2c7405f891a 0x1e2a042c937005a 0x18ac00f4087945e 0xec133876e8157)) (q (w 0x1d444098731022a 0x204c01c845504d2 0x205a01dc0370ea2 0x218c35140ad806e) (w 0x1b419d40cb83a6 0x100c1ff8607062a 0x153c06383e500fe 0x182c30788990b7a))) (q (q (w 0xf641d085750552 0x1c8c05380a080db 0x1ccc39b86bd0e52 0x77c342806d022a) (w 0x2baa050cb4b0072 0x208c3ca873b014e 0x13401c851f0142 0x182c43288bc8143)) (q (w 0x1c7c3a189c9014e 0x2c9439c40dd8ea6 0x282070c7330e46 0x9a402680dd027e) (w 0x25d445e403b8076 0x1cec01c80a7022a 0x2863ad88230f2a 0x4f640f80cb0ee1))))))) (q (q (q (q (q (q (w 0x51e3c880cb0ec1 0x5463c780a71039 0x2a430785bd14de 0xe44d58b530552) (w 0x1d5401d80a984d2 0x99c09e41578076 0x2bb4053878e827b 0xe44d58499027a)) (q (w 0xec0ab875504d2 0x7c02d825b00ea 0x8c440a403b8156 0xb642a380ad0f42) (w 0x77c08a806c815b 0x147c01c80a101c2 0x2b40268269092e 0x215403882d90a8e))) (q (q (w 0x2bb2050c0a900db 0x9a401c89ab02a2 0x1b4050857310c2 0x13413480dc80db) (w 0x1b43aa80370ea2 0x16c01d825b00ea 0x1eba01dc0ab003e 0x2a9400f404d841a)) (q (w 0xb843f6406d8076 0x77c4d582a91052 0x4ac416839907c6 0x2ac00f806d1696) (w 0x4aa050c05b0076 0xe64369406d80da 0x7c050803b00da 0x13401b875080db)))) (q (q (q (w 0xec050c7550596 0x1e2a036c06d003e 0x8b440a8817155a 0xb2c3cf80b100e2) (w 0x1b409585470aea 0x1c602d801f0076 0x4b2026c04d0595 0x33c1fb82db094e)) (q (w 0x13412d80750a3e 0x1c402d80bb0a8e 0x28401d806d003e 0x7a01dc03b003e) (w 0x136095803b021e 0x1b611d83a11199 0x11440ec88051055 0x1c628f88290ee6))) (q (q (w 0x28616c8267111e 0xca2038c26700e1 0x1e3c184860b0cc6 0xb640508071103a) (w 0x16c12d807500da 0x7c01d804d0156 0x3600688ba80e3 0x13403680711059)) (q (w 0x8ec482801f0076 0x241a038c01f0076 0x1e3c15688650c16 0x96c1348075020a) (w 0x2ec0388069029a 0x13403680ab00b6 0x8ec572801f0076 0x32a00fc04d0076))))) (q (q (q (q (w 0x145c2e1403b8072 0x16602c8772809b 0x16e3d382590e65 0x1042036c3c51449) (w 0x106a038c52707a6 0x1b4101841f0c46 0x7dc0c989088143 0x2ae12c8a348153)) (q (w 0xc7a056c51b0e89 0x15c447c40b18792 0x1b7c29688f88197 0x33e37b86e31686) (w 0x37635789291439 0x2b457780b11375 0x183c42b86a10b7a 0x3740ef82ab0c1a))) (q (q (w 0xfc18688be821f 0x4b62b688f88257 0x3c607884f71541 0x18400783130089) (w 0x16742e780c701d2 0x220c29f89670c82 0x3c400e83cd0112 0x3c1878044827b)) (q (w 0x31c074836100c2 0x1a942ce85cf0c76 0xf34044813d0d56 0x220a007c0f1003a) (w 0x183442b86a112ce 0x22400780458556 0x2d1447c400f879a 0x95c3be87730ee2)))) (q (q (q (w 0x18635088830a2a 0x182007c00f09d1 0x22400f8857130e 0x6c41554061879a) (w 0x13a4030860d001e 0x32c39a400f84de 0x96402d873f0e76 0x96439f4061848a)) (q (w 0x2bfc3a940cb8a5a 0x54657f8748827b 0x5440e58aff0d81 0x7645468a231442) (w 0x86a0a8c1d303ae 0x2bfc39d41318262 0x91414282590e7e 0x544246853e82af))) (q (q (w 0x7c0ab4151815a 0x3c0e981d902b3 0x20c43cf884282df 0x7c030852d104e) (w 0xcc2d5406184de 0x29c1f7896f0caa 0x7c13c827b132a 0x16f44f7860b0b06)) (q (w 0x1e0a0bac2ab0c1e 0x226c391417d912a 0xf242468a7a832f 0x5d412c8196833b) (w 0x1a84056860f0b7a 0x5640b782ab0c1a 0x4b439a406180c2 0x91412c805b0e7e)))))) (q (q (q (q (q (w 0x5d600f826f02b3 0x261432982b30c61 0x9ec4ca80a707de 0xf944854197803e) (w 0x22542b6809d0abe 0x96439f87350e46 0x14e428a8175032e 0x2a340ce8061090a)) (q (w 0x18342c186a1015a 0x7c0b782ab0c16 0x18fa030c00f04de 0x68c2d385c501be) (w 0x173c07380e901f2 0x6c41e680890d56 0x54407e80f081bf 0x9bc00f80cf01be))) (q (q (w 0x75c03083cd048a 0x224022800f0362 0xaaa022c061079a 0x1854352817d0396) (w 0x7404e80fd014e 0x190431d848d0a36 0x261c31f899301e2 0x2241e68045067e)) (q (w 0x3e007826f00c2 0x6ec26f82df09b9 0x1862368136808b 0x454067c0cb02b1) (w 0x4c434640df803e 0xf140458b0b14fe 0x65c05c80510a36 0x167431d89950aee)))) (q (q (q (w 0x1aac35288650b06 0xddc13c81190d3e 0x55a05cc0a7067e 0x3e6007801f022a) (w 0xfbc17882f70171 0x26142d582b30caa 0x1a7c2c189950aee 0x9e408c8111003e)) (q (w 0x2aa05cc0a706ee 0x2e40568a8d0162 0x9bc13c80df01f2 0x3c08a81190222) (w 0x69400980428157 0x9bc06740df834e 0x4c649889e881f3 0xdf209bc2590d79))) (q (q (w 0x233c16e83ef017a 0x167c30b804513e6 0x1374009830b0086 0x174c0d381a509be) (w 0x1a9c2c185f30c76 0x121434f86ab0d4a 0x4e0da81bb067e 0xdec26f82dd09b9)) (q (w 0x17b42f785830d06 0x168c32a80df07de 0x6d40dd86330b16 0x10c12c87288087) (w 0x4c0568a8d0162 0x3e419f81370522 0x7c0558157090a 0x4640888115048a))))) (q (q (q (q (w 0x662009c00f053e 0xf2410d80df029e 0x2a3429c853f09f2 0xacc158814a8087) (w 0x123402f83371376 0x215c2d88043090a 0x19242ce85ff0be6 0xfbc4ca864d0c8a)) (q (w 0x19542f4859f0c6a 0x16ac024859b0b5e 0x4dc54680ad014e 0x7c13c80cf0172) (w 0x44408a824504de 0x4c007829f0232 0xf2418783588027 0x157403082528087))) (q (q (w 0x22542b6821f00f2 0x1cfc4d58723045a 0x32c07c837704b2 0x7c05d819f0026) (w 0x3c08a81fd04de 0x3e007811509d2 0x1cb404483cd155d 0xc8c09687f304b2)) (q (w 0x7c405852d064a 0x3e137800f0fee 0x6540c98b0b0255 0x10c06f40138a3a) (w 0x1442d08013034e 0x18ec35585f30232 0x22b428e85390d4a 0x12140ec80138a72)))) (q (q (q (w 0x37401f88be8087 0x59c20b864c807f 0x13243c98039089e 0x11636487830f0e) (w 0x1e54024c4850025 0x1e0c3c381d3008a 0x1d0c19f895f0d92 0x11628e856d10da)) (q (w 0x148202fc4570e85 0xcfc4af8723008a 0x15741f288610f1a 0x116096856d0abe) (w 0x9cc13a82710f1e 0xe24461406184de 0x4c203cc8950abe 0x24411681fb044e))) (q (q (w 0x2ae3aa8091845a 0x1cd205cc0f10e75 0x1d402280ab01e2 0x24b2055c895013a) (w 0x1dcc242853908ae 0x32e28e882d03be 0x99405c81491425 0x1e42b580cb033e)) (q (w 0x53444a809d0a3a 0x2e60fd822d043e 0x2074242833f0025 0x1fdc3ec86e30ee6) (w 0x4e28e882d03be 0x15ac00982650e69 0x2ac05c886101e2 0x1140308895013a))))))))) (q (q (q (q (q (q (q (q (w 0x9c413a827304de 0x1e62009c00f00ea 0x12442140458122 0x1d7c0e988610af6) (w 0x1cfc132877d008a 0x29e4413833f12be 0x202c37b80750a3a 0x7c3cc822d0fd6)) (q (w 0x9c4009801f1062 0x9bc03a827304ea 0x2b3c3f94013801e 0x8417540458646) (w 0x1a9430a8621143a 0xba2024c0390d56 0x16f4310893706ae 0x11c443b82ab0c1e))) (q (q (w 0xb54024853b0a72 0x25e401c8793089e 0x1e1c3ca81790672 0x1d0c2b683070d92) (w 0x22fc0198a028093 0x17840568aef10a6 0x22c306860f0d42 0x77c08782ab0106)) (q (w 0x1e0c3c3804900be 0x1263a183070d92 0x113c16a897702cd 0x101401c879307ca) (w 0x840bc833912f2 0xc1c36487870f2a 0x192010c7430ada 0x255c49684b102be)))) (q (q (q (w 0x1aac2f384750726 0x22c05f817680c3 0x9d43558061007e 0xa7c19f895f04e2) (w 0xfe13981830bae 0xfc0568aef117d 0x43408c802100be 0x257c39183df0092)) (q (w 0x1d0c10a878d067e 0x9cc28a856d10da 0x1b243c1878704ea 0x9c429586f1060e) (w 0x9c43c780130a52 0x2cf4010c00f00ea 0x3c4508820e807f 0x24c4110809d007e))) (q (q (w 0x141413780210452 0x15b44ad40498026 0x133408e405f845a 0x20b2030c561080a) (w 0xfc010822d1602 0x1cd413280ca8123 0x87c0a687550292 0xfc04884d3045a)) (q (w 0x141413780210092 0x3c03a80130a2a 0x514597866a8043 0x1d0a01fc449019a) (w 0x19ea024c79515fe 0x12744c440918736 0x19242ea85b10f22 0xf7c03040ab85aa))))) (q (q (q (q (w 0x221c4c340618672 0x2241e680b994be 0x59c1f280610e46 0x1e4c048878d0156) (w 0x1e540bc89790072 0x18605d86f10d96 0x1cfc13280430ef9 0x29e4413833f12be)) (q (w 0x202c37b85011086 0x8b400f87b30fd6 0x9c43cc801f1062 0x843d9827304ea) (w 0x7c00780130a2a 0x4e1928044801f 0x86291852d0f61 0x3c010826f0259))) (q (q (w 0x10c12d88248087 0x3c4174043801e 0x10e03a825b0086 0x20ba022c56b10c1) (w 0x20943cb800f00be 0x17e0218271001e 0x7c2a088fb0f1d 0x2fc2b28078817f)) (q (w 0x2a03cc01f0a82 0x9c403c40098012 0x2e02f804304de 0x17c0058aa70f19) (w 0x20f2005c04304e2 0x4bc3254043964a 0xf944ca864d0b3a 0x84053826f0abe)))) (q (q (q (w 0x61c00782710f62 0x8600f800f0f2e 0x3c00f818710c1 0x1d3a010c00b0042) (w 0x26a202fc72304e2 0xf9402f81150112 0x1d0a02fc55f04d2 0x9a4391886d14be)) (q (w 0x24f43c840798aca 0x151423386f10342 0x159413487230112 0x10406c8366817f) (w 0x3a407386f1007a 0x215c05f83c307ba 0x1c8c04487870b9a 0xf6133876104d2))) (q (q (w 0x9cc01e85bb00f1 0x74397825b00ea 0x45404e817d01fa 0x9bc1ce82690e46) (w 0x29c00f85410aca 0x2200ec0a70f1e 0x9bc02f4009860a 0x7400f8541067e)) (q (w 0x2c0108aa70aca 0x1ea4138878e8017 0x7c0078186803b 0x9c443087988043) (w 0x2c422825b0f66 0x2e010801f001e 0x3e05880ad0d35 0x13ba010c3df13f9)))))) (q (q (q (q (q (w 0xf6010833900d6 0xa941518111001d 0x194c58589e6801f 0x3ec232813307de) (w 0x7a435f40418766 0x5e4048405f890a 0x15ac57f813d0eaa 0x20b4492878e80d7)) (q (w 0x249441140799426 0x1e410a878d0ee2 0x964132807500d6 0x7c409140bf8176) (w 0x5e44bc82850eb2 0x134c57f80490eaa 0xeac4a940cb8016 0x182c30688650d42))) (q (q (w 0x33e0ec84850546 0x92412585770081 0xadc30188570c4a 0x2ccc2fb85fd064a) (w 0x29c0f882190336 0x1d0c020c33f06ee 0x1d428e807915b2 0x7c05f80cb04b2)) (q (w 0x21cc57440798016 0x20b40ec84850546 0x1e40228b3d1426 0x85439a40798016) (w 0x32e03c80bf8e66 0x1d4020c51d0081 0x33c390825701bb 0x2c00f87230196)))) (q (q (q (w 0x1e438f8aff0e76 0x37e59e87348197 0x182203cc0790196 0x113c02d894b03a6) (w 0x25e43c688210072 0x15b405d81790122 0x14742e1824e8197 0xa8c30686a100b6)) (q (w 0x32c10a882303be 0x16e03c800b06aa 0x142c2648b1712f1 0x12f442940cb8ad6) (w 0xc341e282c5122e 0x46405e835b06ba 0x213415084ff03e6 0x19b442b860f124e))) (q (q (w 0x177c2f0809f10ca 0x2c0bf84c30bba 0x27e22781550072 0x14e445f845d03f1) (w 0x1a8430580ef01b6 0x73c2fb88650c06 0x249c1e283c903ba 0x1f644158555013e)) (q (w 0x1e3c0f886e30fee 0x7aa05ec00b0a3a 0x13c0e1831704ca 0x14a42b0843b0606) (w 0x25e40658443070e 0x2f42b5850b0992 0x5c414e825900ea 0x7d40f98852809f))))) (q (q (q (q (w 0x2bbc05880ad0022 0x219435085e1124e 0x554305860d0c1e 0x2d4c41582a3089a) (w 0x1f643fb86e3105a 0x2444174401182e2 0xb5c01c84570166 0x2c4056862d0c36)) (q (w 0x178431085d315de 0x183430786110d42 0x2d4c00882a3085a 0x2c3ec87f7105a) (w 0x2074027878f02e2 0x4605f807900b6 0x372027c08b10bd 0x16e005801f04b2))) (q (q (w 0x1bc43c884911311 0x192405585d50b62 0xb541f283f1159e 0x2ae0bc89790f26) (w 0x109430e8ac30f21 0x101419884e705d6 0x47401086f107aa 0x156c25784c7099a)) (q (w 0x12740a340b38d96 0x1564086803d0946 0x14a437880610042 0x113c05580b30a56) (w 0x1b2c3c9803905aa 0x134c0bc897900b6 0x2852010c56d0016 0x13a01ec0ed0d7e)))) (q (q (q (w 0x4c15980c303ea 0xac2de8953043a 0x182c30788650b06 0x2bb40888119007a) (w 0xe405383770016 0x170c40440138042 0x1834350825914b2 0x84009879501da)) (q (w 0x4403c800b06aa 0x4c02d878e8027 0x25e407040138022 0x144016402182f2) (w 0x54c31686310b12 0x2c405681f503e6 0x16f44a9821d15de 0x183430788650d42))) (q (q (w 0x8439d80ed0c16 0x1cb439180a70e6a 0xddc00987290d7a 0x4603c800b0022) (w 0x1474509805f1059 0x2cf4022825900ea 0x1e400880df0016 0x5e44bc80428023)) (q (w 0x4e3ae879702ba 0x280c06181530601 0x2c01c84570986 0x17f42cb892f03be) (w 0x29c4b489530bf6 0x1ec40f88215104a 0x4c42081df04b2 0x1bcc0058ad90eba))))))) (q (q (q (q (q (q (w 0x20bc3cb87e7100e 0xbe2016c0110e7a 0x2cf4417403d8902 0x25e2008c011005a) (w 0x8a4107402d82f2 0x244010404383f6 0x2bfc38f81790176 0x862b482690932)) (q (w 0x1cda022c56910d9 0x11438f83b7007a 0x27ac010873b06aa 0x42010c01104d2) (w 0x46010873504d2 0x2a82010c0d30549 0x70201ec33f014e 0x9441e040458942))) (q (q (w 0xa5409383d3069e 0xfcc51e88fb06ee 0xd3c004404f808a 0x42416d83950a0e) (w 0x794022804f0532 0xfcc1a981c7147a 0x2244306404f91f6 0x861e682a50042)) (q (w 0x2ec024803d00d5 0x17d4493403d89a6 0x1e3441081f114be 0x258c493405b8016) (w 0x16e42dd886510ae 0x2c3c6882114be 0xf3401e80b90112 0x5e457f80910026)))) (q (q (q (w 0x15b404480bb005a 0xf6010875c8027 0x4408a80890041 0x77c46f405f8016) (w 0x21b401e805f1082 0x22408a800b0026 0x1aa009c56d0022 0xc8201ec0bb00b6)) (q (w 0x16e00581f1014e 0x24f437880710f21 0x16ec0558857147a 0x16c0248a5f0072) (w 0x22412d8075007a 0x1504027804509a6 0xa74016856d003e 0x1d3a01ec0130022))) (q (q (w 0x3dc40f404580b6 0x1fcc3ea88230ea6 0x3dc3c840498dbe 0x1b243c387430f2a) (w 0x85402480450f06 0x441aa886d076e 0x4e01e80130ada 0xa5c0b680070135)) (q (w 0x8b40fd88950446 0x4e59e8012800f 0x263201ec08910f9 0x16ec3b988571272) (w 0xf3404f8a5f03a6 0x1b8c417878f0eaa 0x4404487d90fee 0xd82024caff0026))))) (q (q (q (q (w 0xf3416180ff0c82 0x20bc3c788290eaa 0x2243ec87f70dc6 0x4c008882b0092) (w 0x1643aa404995fe 0x20ac005878f1052 0x4c024885504ce 0x84417404995fe)) (q (w 0x22408a800b0aca 0x21b4027c0130022 0x1d544a2882c80b3 0x124009801100b7) (w 0x114417404980b2 0xc5a022c78f103a 0x16f4181860f030a 0x110c0658a5f0a52))) (q (q (w 0x2ec2b584c900d6 0x4c00881150016 0x16a024c3770092 0x44024804f10da) (w 0x8402240498026 0x4404481150016 0x1432009c0130092 0x4540058021030e)) (q (w 0x8b400f80110112 0x1a9400740118026 0x2c33586650c2a 0x170c480807c801f) (w 0x27cc20d84f509f6 0x20e2009c2c308a2 0x2c9441f83b7035e 0x1e7c413833f014e)))) (q (q (q (w 0x5e4436875f0072 0x1bdc00583550af6 0x443cc87eb1016 0x7c0088831003e) (w 0x7c00888310a02 0x54c02880848043 0x115c01c8a0302fe 0x7c3f5880b0dee)) (q (w 0x18c4319804583be 0x17840588aef015a 0x183430786a10b7a 0x61c588875f01da) (w 0x202c005879914d6 0x7c01088430fd6 0x1261cd89a50022 0x10406785630f65))) (q (q (w 0x106008800b003e 0xa8c08a81d91435 0x84421800b054a 0x10d2027c011003e) (w 0x18343368857149e 0x22ec03f804f0c16 0x112c05d8069029a 0x4400f80211086)) (q (w 0x13c1d88838809f 0x1e64031883f05aa 0x1bdc05d800f0082 0x8442187eb1016) (w 0x4400f8049104e 0x3c0c3886c801f 0x8b44e1400f803e 0x18c431980450f32)))))) (q (q (q (q (q (w 0x178405680b115de 0x183430786a10b7a 0x1fac405800b01da 0x210c007875f03be) (w 0x2e008801f0042 0x211413489450e7d 0x210c007875f0016 0x20c4008801f0042)) (q (w 0x4a005c011003e 0x2a1c0f0400f88fa 0x4e00b842a8023 0x863c58ab30f1d) (w 0x2aaa020cabb0ea9 0x64c16040458ada 0x14f403983ad032a 0x1694124824b0836))) (q (q (w 0x17dc30188d30d42 0x7c4223840b0432 0x20b2024c4890a3a 0x20bc3b98aff124a) (w 0x2cfc010404f95b2 0x96403a804f0043 0x1d42027c5470016 0x2c02780418082)) (q (w 0x14629182e4809f 0x2912027c269009d 0x59445d81ed02c2 0xa741198b0103f6) (w 0x1d4202cc04f0016 0x13c02c800b008e 0x1d4513860c809f 0x1661378293054a)))) (q (q (q (w 0x219435082810a71 0x16e152860b0c1a 0x29fc2c2829b0351 0xbc04080e50b4e) (w 0x21944b780c10826 0x16f430685ef0c16 0x9ec08a82ab0c1e 0x2072017c05b04f2)) (q (w 0x21b202dc8110732 0x2acc417405f8746 0x1cc455d873480c3 0x2c463886c80c7) (w 0x29c017406b8a8e 0x1fdc3718ae5103a 0x1a8429f80450fb2 0x4540ec82ab0c1a))) (q (q (w 0xbe11d806b090a 0xbc3b780450ee5 0x2c010800b0476 0x61c03040218a8e) (w 0x2c03180211032 0x86027805f0a8e 0x142017c56510d9 0x82028c49b02d6)) (q (w 0x2c0204021805e 0x117c10740218042 0x8440058086805f 0x231c00580210ea2) (w 0x82020c00b0a8e 0x7ec017405f90c2 0xb3c2a985571262 0xb6c1cc8349037e))))) (q (q (q (q (w 0x32017c3110466 0x16451d400d8ad6 0x260c16a866d133e 0x207441582250c16) (w 0x151c0ec82ab030e 0x343b9856b0ada 0x15b44d581fb020a 0x17c01789550622)) (q (w 0x8cc05d804f0082 0x17c2b687550042 0x8623e8812801b 0xbe005806b0ea1) (w 0x1064a988670cc5 0x622027c2570019 0x7c44b482a50392 0x2c3c7805b003a))) (q (q (w 0x8ec13289ab0a22 0x3402780751576 0x25c440e4059805e 0x7bc4d5878f003a) (w 0x11411d807f041e 0x13c519823b04ca 0x166017800d00b2 0x22ea02fc23315c9)) (q (w 0x11402f895501a2 0xbc05d80590466 0x17e596861c80b3 0x1d52030c56b0a15) (w 0x16401783990426 0x1d4c0f8804080c7 0x1d43a1827100c6 0x340528059009e)))) (q (q (q (w 0x1143aa400d80b2 0x3402c802f045a 0xbe1168b14801b 0x1d1a020c2711451) (w 0x13e3e18765028a 0x48202cc489123d 0x1f243b2879b0912 0x236449e40638f86)) (q (w 0x1c61cc82d880d7 0x1c72039c3a51529 0x1e600f881b0016 0x153a040c23d115d) (w 0x216145824b01f6 0x85c124814d031d 0x21e0f886010bfe 0x14fa048cb25101d))) (q (q (w 0x964393409b890a 0x29620387c0813f 0x2ae33286a50099 0x3aa056c9a50f01) (w 0x223415c40b18a5e 0xe443687468167 0xb0c19f80a714d2 0x2e605287050f02)) (q (w 0xac56283970705 0x2542015c0a70b06 0x172428540bd81c6 0x32e22782a6817f) (w 0x2c943df839b0f81 0x29443087050f02 0x1422067c0bf0b92 0x142a069c50b06c6)))))))) (q (q (q (q (q (w 0xe843e0405180a2 0xd6205fc0bf076e 0xf9c42b88530792 0x66c2fb840d081e) (w 0x7c414388bd1666 0x1bd428b80a7067e 0x20c39386dd0f92 0x1efc05c80890116)) (q (w 0x1ed40168a6b0f96 0xb0c3c086d10f72 0x29438280bf0f86 0xb63e3850d045a) (w 0x1d1c01680cf0f89 0x1f02016c7c110da 0x1f1c01687bd027e 0x2242cc8360805b))) (q (q (w 0x2e61e685370d52 0x123a016c5c90059 0x1b1c3e040bf8a3e 0xcf44bd8222819f) (w 0xc3c21140db8a0e 0x40a06ec48b0352 0x143203bc0c900ee 0x21ac20e40c98482)) (q (w 0x122446e40df92a2 0x39e131881881c7 0x242406a80d70f6d 0x33206ac51f0496) (w 0x114420d40e381c6 0x51402c40e988fa 0x6a075c6a111a6 0x5ec0c080f3036e)))) (q (q (q (w 0x6e2f386150546 0x3be1a680130579 0x3c612588850a71 0x1f12079c66501d1) (w 0x20ea07bc83f003e 0xf344ec8961090a 0x1eb441e87770a3a 0x1f1412a826304be)) (q (w 0x20840058089067e 0x20ac1d3839b0e2e 0x20fc01b87c481f3 0x1f1201bc56d0afe) (w 0x3e4005873904c2 0xdc54d850f0e2e 0x3da01bc82b045a 0xdc40a822f008a))) (q (q (w 0x3ba01bc22d1056 0x62a077c34b06ca 0x1ac4c540f78452 0x20542bf8aaa80d7) (w 0x12144ae87171632 0x97c3bb86431076 0x20f412a87ad0a3a 0x20ac130873904c6)) (q (w 0x214c164841481f3 0x242405481950002 0xf9c06b808d037a 0x23c407889610d3e) (w 0xcfc521868d06d2 0x121428e81f1079a 0x8c40a4001850e 0x1f8437686eb0002))))) (q (q (q (q (w 0x20ec13087390ffe 0x1ddc131883d0c86 0x1eb407c895d04be 0x20ac01b879304aa) (w 0x452b883e8003 0x2bf44154001846e 0x7c41f800b0e2e 0x2aec40a80010f8a)) (q (w 0x43e2801f107e 0x2ac401740019056 0x98432e40238d96 0xa40128b04805f) (w 0xbe044802e804b 0x9e3768029004d 0x2c32b8afd0d75 0x140018693003e))) (q (q (w 0x7c00686568053 0xd6201bc0050006 0x15fc3c24089823e 0xb0c0178a68811b) (w 0x2a621682da805f 0x2078c4c90001 0x10fc00040f98872 0x3f621d800081f7)) (q (w 0x207fc1690001 0x133c000410392f2 0x43e53680008213 0x208ec9a30001) (w 0x1e84000411f8372 0x49e0b180008247 0x382000c8a50001 0x10b408b40e1885a)))) (q (q (w 0x1e2168006822f 0x2c94287823d0d11 0x9432f856d004e 0xc339801f0cae) (w 0xc3288023000a 0x24ca012c08d000a 0xa434486570ada 0x2343398037003e)) (w 0x14001802502e2 0x4b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,124826276897700418307973175),(3,631413499856248537032015659111),(4,1126028564334477490),(5,5704785945),(6,140192094945305),(7,7220847338065697045258963463118854),(8,11474370266437979136041),(9,1031444174590025891),(11,1067479020399337635),(12,31435797993660752312082437),(13,71946574835595644338802806714423017496),(14,1008908583326720063),(15,1040449),(16,8412670129459619012692),(17,1105974),(18,15101264007),(21,8377269068681112386909499680022553),(22,12885819456),(23,3914906190207019896118791001784328),(29,30527775301246887563362329),(30,12544348967910376710169),(31,37782732347126299540922406),(32,11437445232199628939305),(33,12282306708),(34,140202833780920),(35,14295687325),(36,20771276772415950912966960439881809926),(38,1711437685778686053),(39,8412580083309285474341),(40,9445881522748665929941),(43,129206710657202),(44,114861087508177387602157604),(45,123159865638996),(47,1481740909032292390),(48,17114734808),(49,114857251049329201851498560),(50,49183545415205995788127585141929508870),(51,1720444884227678255),(52,11342758040),(53,34155881038276063360483348),(54,1531292598890307652),(55,1540278906014310419),(56,14564368583),(57,1148557007496085657),(58,1523770),(59,100066363891861),(60,139652205051969),(62,32522202727457796615533376603334396063664797065222),(64,17114833049),(66,115464000900499602628034591),(67,130872787748327662394236983),(68,304565894498710824090092585028),(71,123157651669145),(72,64685353232786858495516697),(77,1711436585461579821),(79,105565666148380),(80,266421884743309767549864571620832230993162666822909956),(81,1153054011731836977),(82,12886155328),(84,1630311),(85,1607854894349164645),(86,118760141226038),(87,8412683688642717597848),(88,1130529414847176891),(89,9224426005075957686450),(90,1022603762377029074482115338295),(91,1711436585461309485),(92,37783433354946640403996697),(94,1265568126918647846),(95,1720444884026351671),(100,17181450393),(101,10920936388788704559129),(102,13134644787066249257001),(103,139102718001216),(104,123159597826197),(105,1153058957856121010),(106,28683385836118142332270315980964047803659843584004),(109,103370942931812847759056966),(110,881503981245039526144649830436),(111,3984960646214058295332),(112,64684246666843660593889305),(113,37783433332437439970910249),(115,116561185570900),(116,13134644792563807830084),(117,15385147564608570368041),(118,1441214007528112169),(119,8449568168489692340358),(120,140203907735654),(121,15532721522146049540164),(123,100616656674968),(124,15973531750),(125,13288915046),(126,15973269606),(127,100616522457190),(129,140203907399782),(130,125908377067689),(131,3732416506928170816044710557950000),(132,140203504746598),(133,534855084482612888824553070738),(135,891812793053102182),(139,8265105215404607086617),(141,794813122560893141157247393800),(142,1144046262452535398),(143,7896035226495378194534),(144,208915598770235),(145,1144046262116991078),(146,8634076144375032283286),(147,108862993883238),(154,257522661737771761182796259363),(173,10846928735012546469922),(179,1540287703718486101),(195,17248010364),(198,15033802876),(213,17248559230),(222,3383611),(223,122060220833990),(241,68915486796802436274397209),(243,3984960646214058680358),(257,250093812170447533423001124868),(282,10883930309550351187974),(291,1053962173800874068),(302,4685981958111746170921),(310,17248010304),(321,119686534117683002794442758),(343,1139532215987372060),(348,1053968221517553861),(349,13355991186),(350,116009349562502),(360,15302492357),(364,1753287),(381,125908377247917),(385,128657894621388),(405,1148555909394112725),(406,140203504844978),(407,77077470591120199711760562),(424,534855084593347405261384892568),(465,17249067120),(471,38388006967749042185756720),(474,4686036006804967432240),(475,1876180),(476,124826092304153396034289690),(496,9261296970277639069883),(501,302088503152099495923960660009),(502,3800484190580992426004),(528,1042401130417969196137072238600),(531,1053962173263577112),(537,14056991003448674394150),(556,129207985799341),(559,9224331401442813452422),(572,13134563722822712401961),(588,16980517047),(591,76773873933023955104612515),(594,13208332683068834242601),(601,2576145827663652890332513010057222),(616,1144046262788374702),(629,37783433377473436244942930),(632,1581114),(673,14093884491596093177915),(705,3383639),(708,14647012050793696116740),(710,116559843393620),(713,14610172612439680614406),(715,3481897),(716,3514709),(726,36875853451942889156657174),(734,3449113),(737,1711436586065731685),(740,17247895616),(745,3481969),(746,12654930360857413599273),(752,3449129),(753,11843273600171703156777),(755,3547433),(759,3416365),(760,37783433323401100503883788),(761,3547437),(770,12101519022649772417032),(777,1008907483547377748),(778,3547457),(797,3449173),(801,16174817464),(808,92369849565224),(811,139648849559678),(812,125355198398564),(815,117658617004118),(818,3449189),(822,3383655),(825,105563989098560),(827,17114816570),(835,100066430959670),(836,89070643593240),(840,15033712786),(841,116559105376340),(842,1053962173263904832),(843,139102448681018),(848,3416445),(849,10920927381589718278152),(863,1441187619047579689),(874,31435797993674498824765448),(878,16979066908),(880,14093884496544566927422),(884,49849214274198931265674694322282496021),(959,140202431144114),(962,17181638849),(974,16040943845),(999,139098421985304),(1012,16778936483),(1061,1396170314471628838),(1063,1769641),(1064,1876077),(1065,2150158270771006118228631549427716),(1067,3416405),(1069,1396198901773951026),(1070,3481957),(1072,2097335),(1074,3383607),(1078,2097321),(1079,10920927390935567114248),(1080,17181614233),(1082,1835187),(1085,2097345),(1088,2097305),(1097,11806425149668885504025),(1098,12752183446),(1099,314473646385417427663358246950),(1100,3383679),(1102,990910679573004436),(1105,1157565306933756082),(1107,972895731307823254),(1108,14295695513),(1112,1974465),(1114,15772459181),(1115,125908645748947),(1117,1499284),(1118,1396185707433091094),(1121,17181638839),(1123,141301472280660),(1124,954858789118541908),(1128,990912329042010260),(1129,3416421),(1137,11806208973589176516640),(1138,1153061709319864540),(1140,8117540287063797284998),(1142,17114833112),(1147,9371810715761507786807),(1150,2089153),(1151,1148557009375551696),(1153,37782326356633139330547744),(1158,1157541660788949056),(1159,208915733127276),(1164,8449599696438547857613),(1169,4612172442925231693872),(1171,11437445230550093021225),(1181,140751918268569),(1182,1531279404482338836),(1184,13134590746619500208164),(1185,1603340847884836949),(1189,257522660409556646080314417160),(1193,11437373172956055093273),(1204,26296534919090384597680153),(1206,4169428086949006385193),(1208,26296534932601183614009369),(1219,1531274456680013844),(1221,13134590742770135441444),(1226,12617996332616766644249),(1228,13208440776058035019814),(1229,10920981424784978247705),(1234,1769655),(1237,1008892082800304153),(1238,64684320575458385446764693),(1246,9445872513900143747292),(1248,17181450423),(1251,314473646385444452012183240752),(1256,14093884496544566927454),(1258,12281438231),(1261,12349489173),(1264,1765480329537863710),(1266,13134568226422339739683),(1275,139100703686714),(1276,864785694038827049),(1277,1153061709118554175),(1279,129755257798720),(1285,540417582215828345356596821566431277760518),(1289,15032746012),(1292,139649587593244),(1304,102258876825628),(1305,14430150825),(1307,4686036006804967432228),(1308,105563652882476),(1311,886468435123296013548869959702),(1313,1711436583582261277),(1321,4612068861783069401113),(1322,4685981958108927680553),(1323,17114341560),(1325,37783433377475084706750505),(1326,963870936913961112),(1329,37783433336941039598608429),(1330,107606942218116410311876649),(1337,37783433336941040000933929),(1338,7261736540485656967374321648132166),(1339,38388006967750141965828144),(1342,3800452665382057467945),(1343,14499438109751106387972),(1348,272378244514438206082985115689),(1352,15302615237),(1353,10920981434130827083801),(1355,30527148017367840857464854),(1356,1891547581784653856),(1361,137453383622834),(1364,17181450409),(1371,13171484201777543544857),(1374,1876053),(1375,1153061709117513823),(1384,1582216129874555527191914881269764),(1385,65289927305006456155340949),(1386,16980418772),(1389,17114529985),(1395,120960709206164),(1402,1417274),(1404,17181253785),(1407,17114734761),(1408,17114734776),(1409,314473646385435442613838135344),(1417,4612235519711247114276),(1420,37783433354947741056475161),(1425,1144042962843959422),(1426,463918594066292761),(1428,76772988219047902739619865),(1429,16175161573),(1436,9445881505694423179319),(1439,141299459014710),(1449,1080987067146051633),(1453,1396146123604959251),(1456,26296534919090384597655577)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2c339857f10d9 0x15402983a11192 0x941d386890096 0x1962013c0050006) (w 0x19441db8039005e 0x2c19f8673004e 0x197c4648689014e 0x941cd83a1074e)) (q (w 0x14c02580050006 0xc348802300aa 0x42c1c84003800a 0x8b40228690800b) (w 0x7c32b800b0d26 0x961cc80048047 0x340b88b25021d 0x7c012865f0cae))) (q (q (w 0xaf405d800b0d26 0x8c00186870576 0x9e2be811c8047 0xaf2010c021102d) (w 0xc47440298006 0xde001845e805f 0x28fa001c00301dd 0x3142dc85830cda)) (q (w 0x225410f809d029a 0x210a022c22d03f6 0x1f1c38c801f001a 0x12e0b8823f0486) (w 0x1fdc3ec80ab001d 0x98c417400f8dc6 0x156078855a80a7 0x262a046cab71281)))) (q (q (q (w 0x39439a40ab828a 0x16641ac82690352 0x1ac33586690be6 0x76424081450156) (w 0xcfc416818d0ee6 0x20bc11e893b103a 0x1c4c00f81870586 0x39602987c10016)) (q (w 0x2044072886d0ea9 0x14c3e0801f030e 0x5c400640e59052 0x1d5400e803a81df) (w 0x9a44d5883101de 0x61c4388713105e 0x7602987c1003e 0x7401d89d5152d))) (q (q (w 0x51413489ab04b6 0x21c438980ef0eaa 0x6343b981d901ca 0x61c418882f105a) (w 0x20a402987c1003e 0x96c24c801c81cb 0x1dcc414800b1022 0x1f0441780e504ce)) (q (w 0x204389401d80a6 0x7c4178831003a 0x2b5200ec0530f82 0x7411e883100e6) (w 0x14c3e0801f105e 0x25a4430878e80e7 0x26ac02d825b00ea 0x7402880ef16a6))))) (q (q (q (q (w 0x2c40882691062 0x7c0c380730e26 0x142c02987c1105e 0x14c3e0801f030e) (w 0x8041978370803b 0x6fc0128ad307ea 0x7ec45140258692 0x2a40df80251186)) (q (w 0x183c15540258692 0x8b402384211356 0x113401281170072 0x1d540308b53105a) (w 0x2b6c3e080bb01de 0x10a409c80b2804b 0x42407d810f0aa2 0x1dfc197405181f2))) (q (q (w 0x14e1a4820b0852 0x21d43bf832d0605 0xd240298371059a 0x14444d2805105b2) (w 0x1f0407780250a16 0x8dc288402595b6 0x94418801f0f82 0x741d78830804b)) (q (w 0x12140ea8a57105a 0x190c12f882d0ee6 0x2a62028c755003a 0xe8c28640538842) (w 0x114137805303be 0x7c41880471356 0xe422780510f82 0xb541cc8755022e)))) (q (q (q (w 0x1161aa802500b6 0x14600f80ef1061 0x112c03a8287112d 0x9b42e482550a2e) (w 0x1e3c0a680510f82 0x114436810500d2 0x16c16a80bb003a 0x1d52022c355004a)) (q (w 0x114116823b022e 0x1422022c0250732 0x7fc41884670656 0x43c00f8425116e) (w 0x8dc116823b0f82 0x14e1cc82d901f2 0x20c4013801f0f81 0x1422013c55108d6))) (q (q (w 0x143401388b710ea 0xb6402280f900a6 0x83a012c0250732 0x2d4c5b0402781a2) (w 0x284c12f80750f82 0x20c2022c19f04ae 0x3ac2ef4053803e 0xe400e80698d46)) (q (w 0x94414875508aa 0x172443d40738ee6 0x1cc0ea81d30f82 0x20c2039c7550ee6) (w 0x1f0400f8b530ad6 0x20c2059c50d04be 0x1f0400f8b530206 0xe6416c80b3046e)))))) (q (q (q (q (q (w 0x248c57a40b380e6 0x40c416847d01cb 0x1f043c7801f1062 0xb6400e8237045a) (w 0x1cc01288290732 0x1143c740b38166 0x20c42b58027023e 0x143412f87c1003e)) (q (w 0xe6405d80730166 0x11643a835500b6 0x11411d8127004d 0x9e1cc82d910ea) (w 0xe8c28540458a22 0x1f040ef80e480e7 0x138a059c01d08fa 0xaac35f889300ca))) (q (q (w 0x3ac30685df0d06 0x77c0598773028a 0x20c4039845308fa 0x8b43e0878f003e) (w 0x213c3aa8045046e 0x20a400e86e3004e 0x2cc3b94027804a 0x26943c7404592da)) (q (w 0x1f040778755008a 0x94414802715b6 0x230c0578116808b 0x1d5402283a30152) (w 0x2ec56d87c101de 0x144a022c027004a 0x7c3e082370b92 0x8d2032c0451062)))) (q (q (q (w 0x2fc4e8815b0202 0x19b444c89990dc2 0x76c0e6869f0282 0x243c58980750ee6) (w 0x1fdc12a825f076a 0x7c3e085170dc6 0x1ce25b801d08fa 0x1cc12e825f0ee5)) (q (w 0x20c400f87c100ca 0x9c0128829008a 0x36c4d68372808b 0xf0c0a682bf0b06) (w 0x38c06f86d50cc2 0x14742448145019a 0x95412f80750ee6 0xb54223840b003a))) (q (q (w 0x2f2032c22d03f6 0x1fc4d680c7029a 0x1f0402389ab041e 0xe411681fb00ca) (w 0x20a41cc80bb022e 0x11402d8027004a 0xd4061404786aa 0xac02485b90506)) (q (w 0x1b8c3fb88310356 0x1f0416a8447003a 0x122032c0a700a2 0xd1c2c48065050e) (w 0x1e3c05381f10b5a 0x1fc068812914ba 0x2ec37187d90fee 0xd5402d82d50732))))) (q (q (q (q (w 0x6412a80750a3a 0x102c223825f0ee6 0x1f041308735004e 0x114023875500a2) (w 0x19600e80251052 0x44c01585b90189 0xa0c41881ab006a 0xd1c2c48049050e)) (q (w 0x29c0f881350b5a 0xb5437187d90fee 0x102c22380190a3a 0x22ec3c74019803a) (w 0x1cd43b980650032 0x954130825f00ea 0x11c3aa80510f82 0x20a4013804500b6))) (q (q (w 0x298a00cc355004a 0x3c4164025879a 0x2c3e0801d0c86 0xeda007c8311022) (w 0x2e2013c8290032 0x1cd44288429057e 0x9b428b87c104c2 0x2044005875510da)) (q (w 0x20a2015c01d0032 0x21b42b7802b001e 0x2c3e082370eaa 0x2992007c0191022) (w 0x14dc352863b0cca 0x2044007801d079a 0x1724286400f8032 0x3c13087348057)))) (q (q (q (w 0x1f0411b802b08fa 0x7400c88110016 0x3c28e84f0801f 0x204400587c1003a) (w 0x14a007c0270032 0x2c0a00cc5c90746 0x145c226848503aa 0x1c4c11e808e804f)) (q (w 0x64286402b801e 0x660078713047a 0x14441cf89871039 0x14ec01ac6a50c76) (w 0x25439a83cd00fe 0x1c4c0ff823d041e 0x116015801d001e 0x95c3b980350135))) (q (q (w 0xf34022851d00ea 0x83c03f80950e6a 0x3c389823d003a 0x184c015801903fe) (w 0x7fc0078713047a 0x9b4554400f8056 0xcc2c94019853a 0x3a200eca0b02fe)) (q (w 0xae31e84f510ba 0x2019c287010d 0xd63c08001850e 0x1422022c0710a15) (w 0x7c3dc404780f6 0x1262b6857f1016 0x3a028c3a7001d 0x15b400740498092))))))) (q (q (q (q (q (q (w 0x16e2ba800e80a7 0x3a032c3a1001d 0x15fc00740718736 0x1ee2bc800e80e7) (w 0x3a03fc3d9001d 0xf6c00740878af6 0x2be1ee800e811f 0x3a059c3d7001d)) (q (w 0xfcc00740b987f6 0x2fe1f8800e817b 0x3a061c3fd001d 0xf4c00740c787a2) (w 0x36e1ff800e81a3 0x3a06fc405001d 0x1fc157400f8802 0x21628f808481c7))) (q (q (w 0x3963dc800b0e15 0x144a080c4e70ab5 0x1c4287410580a2 0x16c285410b846e) (w 0x31c106836e8227 0x19428541178696 0x392094c049024f 0x4a43f78237047a)) (q (w 0x146028851081cb 0x12602480e50a19 0x1d92072c2610e75 0x994094c6ff0016) (w 0x1245684095812a 0x4b602482028257 0x214a03ec04900f9 0x124050412f8092)))) (q (q (q (w 0x35602480d48143 0x7200dc0490035 0x343be401d8092 0x12600f81df03b2) (w 0x41600f88c70209 0x4c605980c71645 0x91a099c07105b1 0x24209ac4a3092a)) (q (w 0x97c3de409180e2 0x1ef400f881a826f 0x4209ec8b115fe 0x1542ad8927095e) (w 0x9c440d852b017e 0x204c45887bd003e 0x1e9409e875103e2 0x1e2a008c13504ae))) (q (q (w 0x46008813590c2 0x3b409ec86d0ea1 0x1854430878b04e2 0x4440b85390d56) (w 0x4dc12b87a50a3a 0x28a008c58d076e 0x185449382a301e2 0x14e434f86ab10ca)) (q (w 0x206428e886d0ea2 0x9c40f8801104ce 0x95c3d288610f16 0x1e940ef89228023) (w 0x41438740a384ae 0x28c3a8800d0476 0x21843c58011102e 0x1ef2008c2671032))))) (q (q (q (q (w 0x4600880a391fa 0x4440d801f026d 0x206421280208023 0x46008847104ce) (w 0x7c413885e301d9 0x246048850a8043 0x1d4404888810e1d 0x1ef400f881b15fe)) (q (w 0x4cc08140919162 0x1e2c048850b01e3 0x1ef400f881b10c2 0x4ba008c0111162) (w 0x1832048c0d701b2 0x1d44229889301d6 0x35e00f881b01de 0x35c387823d0209))) (q (q (w 0x96c12c88190e62 0x35e008876f102e 0x35c3d282710269 0x44409540d99026) (w 0x36401d8119022a 0x3742118191058e 0x17bc46981a50352 0x120436d8a930bbe)) (q (w 0x51406b87a503b2 0x205c22980110ede 0x206c07787511026 0xee440870f003e) (w 0x9543de40a38146 0x15241dc40d78076 0x4ac06a8091078e 0x19c00a80850966)))) (q (q (q (w 0x29dc27e84fb00ba 0x11e44f280dd0846 0x114c52d8a730be2 0x145c240814503aa) (w 0x199409e8899037a 0x1a7c35586a50be6 0x206c06b87a5016e 0x205c36d87d10146)) (q (w 0x39c40980110ede 0x206a00ac03b0f7a 0x22c43de801f01e2 0x1a5a01dc0150a16) (w 0x206422481d31296 0x21bc2ef88d3019a 0x1c3c01d88130072 0x1dbc40d8aff0ea2))) (q (q (w 0x22c43de801f0022 0x27454b405d802a 0x9a43988007022a 0x1d44387801f1036) (w 0x33440c805d0f16 0xe443785df11a6 0x204c0a2870f0076 0x206c57f875103a6)) (q (w 0x5445887bd003e 0x2c02003c0110ede 0x7c40d8007047a 0xedc00a88b10f7a) (w 0x46038838c800f 0x14200ac07f0a89 0x643e5403b8472 0xec38e800b0033)))))) (q (q (q (q (q (w 0x45403987ca80bb 0x19e436803b0e3a 0x23c11d80651139 0x206c033873f0132) (w 0x7c44b8406780ba 0x276c060407f84e2 0x8ec033860f0b7a 0x206c5198827014e)) (q (w 0xec38e879900ba 0x1240438842810b 0x7f412b80850556 0x28cc413807f0f66) (w 0x21b402e881b0f32 0x9b401d871d00ce 0x3dc011404990da 0x2c40d80430126))) (q (q (w 0x12400c803b0e3a 0x141c10080048033 0x10e11e80508047 0x10c38e81151431) (w 0x17612d89f68093 0x19e5188255013d 0x3f2014c34d0051 0x8ac0284085895e)) (q (w 0x136219804c8123 0x1cc3be801f0ec9 0x8f437f409f80a6 0x142a04fc09f0a1a) (w 0x2de03280a380a6 0x4a400f876f0efa 0x27e04f80bb0eca 0x3062858065076d)))) (q (q (q (w 0x27a066c23f0a25 0x1cc43640d5846e 0x366039850c81af 0xb4204fc0d5013e) (w 0x147c00040d585fe 0xce28f803281bb 0x143a025c04b0a19 0x2d6c00e40e780ca)) (q (w 0x1a0434588650bce 0x9c26e828d051e 0x11340aa848503aa 0x74c01f401d896e) (w 0xd6401584ea804f 0x37a015c33f0586 0xf24096403f8662 0x1b4074808b0106))) (q (q (w 0x215c469893d06b2 0x59a041c2c3067e 0xb542c1866d14ea 0x12bc4fd884a8117) (w 0x21943368437086a 0x13ec07986a481bf 0x145c23e84eb0a6e 0xd241a840f18586)) (q (w 0x1c428540f38732 0x17e02f860481ef 0x1c12007c077001d 0x3437e4077814a) (w 0x3f612b809e801b 0x2c38a410580ea 0x20e400f87c28223 0x210c00f802c822b))))) (q (q (q (q (w 0x4a645888168233 0x27a095c267013d 0x2bc213412d88b2 0x1ec47240af81a2) (w 0x148c03d810081a3 0x12842498427017e 0x250c04586608203 0x194388870f088e)) (q (w 0x11c408080db01ee 0x109c05f80550816 0x1c5406884a10926 0x15603d8523137a) (w 0x2bc47f80c311d9 0x7c3e7405580aa 0x3da02ac0550e3a 0x9a4374407b80b6))) (q (q (w 0x19a42f9859906b2 0x514055806b0cd6 0x1c4419f886d0dfa 0x1c54161848100f6) (w 0x98c38281d900b6 0x2a2202ac0550e32 0x1ae16a8a7d157e 0x1561aa83b700a9)) (q (w 0x16c02a81270e1d 0x97c04f40558256 0x4e009809e80f7 0x27a045c27111ed) (w 0x1cc3e340af84ca 0x332061c7190016 0x336094807300ca 0x33405d80c310d9)))) (q (q (q (w 0x30c57c87188187 0x30c14e85c88187 0x30c02981188187 0x1cc064404b8096) (w 0xf407240c38232 0x210c45e85f710ae 0x1cc0858823014e 0x205c061871909e2)) (q (w 0x27043ca40c38232 0x30e08c80730186 0x1f1c00588810e31 0x205c061805311fa) (w 0x27a064c8410187 0x67c4fc40cd8952 0x36e17d809e81a3 0x27a00bc017013d))) (q (q (w 0x67c02740e5916a 0x18e0cf8062809f 0x27a001c003013d 0x5cc02640498092) (w 0x1361168107146e 0x1343c08a550209 0x7c2828425022a 0xc6c18e836c809b)) (q (w 0x1efc59280ac813f 0x1a541df80a9037e 0x1d1c0268469013e 0x7c03b8503109e) (w 0x3a026c06500e6 0x1874173838f0662 0x234400082d305b2 0x48c03a83bf077a)))))))) (q (q (q (q (q (q (q (w 0xae401c84570f02 0x8b407282bf0162 0x145428185110852 0x194427874700ee) (w 0x3f4299400f803e 0x140c1b68a9101aa 0xdac45d8034813f 0x1e0201ac01f0a2a)) (q (w 0x4ec07f80ad8066 0xd41b880930ce6 0x1aac297846f00ea 0x2cc29b86950d3e) (w 0x11f404f83c3018e 0x194026800f022a 0x1414039801f0f7a 0x49201ac5150a06))) (q (q (w 0xefc0f8827110b6 0xae459f82d90f66 0x39406d811d0162 0x9b42888429045a) (w 0xdac017404d80ca 0x53411688bb093e 0x1ecc01080cb167e 0x19428180730162)) (q (w 0x9b400c875f03be 0xdb40968130805f 0x170c41c804d005e 0x183c43286a10bc2) (w 0x224c032860b0c1a 0x9b438e881b0ebe 0x140c01a873f0032 0x1e43de402f8a2a)))) (q (q (q (w 0x5e00b8424806b 0x13628380ad0f95 0x1c74413807f167d 0x13403fc01f0092) (w 0x4542e1804d8d56 0x1d428e8029002e 0xd2c03980fd1176 0x13429c40178692)) (q (w 0x1d7a014c0730a3a 0x1c7439f8a5d1126 0x19b430a899904da 0x1a7c355811f029a) (w 0xa429c822d135a 0x1d428e847d0a0e 0xd94009811501fa 0x141c0578073006e))) (q (q (w 0x4e00b83490696 0x170c29f88510229 0x254c2fb86a1002f 0x1efc3c081f1050e) (w 0x22ec03f87cb00ee 0x2cfa014c51d00e6 0x7c02482a504e2 0x1f2c45e8780806f)) (q (w 0x1aac4328615006e 0x27400b80730d3e 0x1cc28e8029071e 0x1941b780b90786) (w 0xf0c46840179176 0x8f429f8b2300f2 0x14440728471019a 0x45409184250266))))) (q (q (q (q (w 0x238c30686a10b86 0x2cfc28e81df0042 0x12442280190ebe 0x1cc08c805b003e) (w 0x14e201bc8bb010e 0x109400084710d3e 0x1a7a026c7cb0a2e 0x13408a85c30002)) (q (w 0x22ec3c080870232 0xdc3e487cb0a2e 0x1d1c52a805b00e6 0x21c08c88bb0f02) (w 0x603980370f96 0x1a7c01480710169 0x5c3de8a43079a 0x2bc10787270a0e))) (q (q (w 0x1e0414380010476 0xdc3e580a50f92 0x1cc08c805b1176 0x5340424001810e) (w 0x85c2a68543002f 0x46434f88651132 0x16c3e48517010e 0x1cc04581f10f96)) (q (w 0x290c04a87268053 0x150c0078508806f 0x45400180330d6e 0x24c33985c303fe) (w 0x22c0148037006a 0x29400080870232 0x1cc3e487cb0a2e 0x4c284400380b6)))) (q (q (q (w 0x46402d8035005e 0x3e0fd808700e6 0xf43df80711349 0x3c52186a50c76) (w 0xc3c08a390e4e 0x16c05280770f92 0x240c59f400380e6 0x1e439f8091079a)) (q (w 0x1240008355012a 0x211400c875f03be 0x464001805b003e 0x1fa2007c08700e6) (w 0x24c01786570026 0x3c40d8097015e 0x4001801f108a 0x21c039811900b6))) (q (q (w 0xe0938001820a 0x1efc01580c10229 0xf0c285802d00e2 0x1ef4000812b0f92) (w 0x142a007c2370006 0x43401f40138002 0x265406282ed07ca 0xb0c32285bb0c3e)) (q (w 0xe422b81150106 0x1c43df80a70182 0xc3de800f0026 0x1d1c3688077005a) (w 0x1f2411687810476 0xe11b80010256 0xc007c12700f1 0x42868001047a)))))) (q (q (q (q (q (w 0x1efc58c87268003 0x4443e140038016 0x234c01880a08027 0x1754243806f10ae) (w 0x79c1f6866f00be 0xb0c0aa84a505aa 0x49c003402988aa 0x254c2e187148057)) (q (w 0x182c30688650d42 0x113c035402f81da 0x40c01780c88063 0x4cc3888031076e) (w 0x7c413880a300e2 0x8b411d8701001a 0x1c005871b0a3a 0xce029850d00a6))) (q (q (w 0xbc1f581030191 0xedc0f882710026 0x8b411d800d0e02 0x4cc38d80330a2a) (w 0x28c0388711067e 0x1ec09580fd00ea 0x14c00388810016 0x4029850d0002)) (q (w 0x11c423e89fe805f 0x147401680710006 0x3f403a812b0f92 0x40298007015e) (w 0x142c03d802f00ee 0x405b800100a6 0xe07086fa8003 0x1c02009c0131025)))) (q (q (q (w 0xbe3c0878b0016 0x1c52019c04b0eb5 0xaa01ac81f03c6 0x124c004402b8016) (w 0x5408b82090942 0x2c00380e700ca 0x22c4016852300aa 0x262b5888109a6)) (q (w 0x22c4016802b0e35 0x242b5888109a6 0x562b581268013 0xa8407a8a7f13c1) (w 0x2fc59c8a7d0062 0x37c30585470752 0xae22782d502aa 0xac213849d0849))) (q (q (w 0x2c35c870703a6 0x109a015cb2b0286 0x14ac21484250636 0xae0058b2b0056) (w 0x219406f80410ced 0xd4015817b0bba 0x113c0aa82d50052 0x4cc03881030e22)) (q (w 0x2c38386b900c2 0x74c00a8007005e 0x22c4016822d001a 0x22040008aff09a6) (w 0x260048b010ad6 0x5638d800b1031 0xb2014c0870a19 0x24007402b846e))))) (q (q (q (q (w 0x134c01580870086 0x2ca43cc40098052 0x7600e8000801f 0x1cfc077803b0df5) (w 0x2202014c727003e 0x35c014402b80a6 0x1405880468053 0xe641a480f3114e)) (q (w 0xbe11b8726800b 0x1422018c73f003e 0x2a41cc83490046 0xa438f85230006) (w 0xc05480048047 0x1cdc39280290e3e 0x8c39e80270042 0x8dc393800b0e62))) (q (q (w 0x2439d81550002 0xc437d80290e3e 0x14c01840038e46 0xcac09c80d28043) (w 0x43c08480fb0852 0x2c0174023808a 0x8401183b6804f 0xe00180310052)) (q (w 0xdd2010c0270df5 0x1cf2011c0e3041a 0xafc032802301d6 0x266c2ef88d30846) (w 0x40ea8481028a 0x114c37d80210e62 0x2439d80030e6e 0x8f411680290e3e)))) (q (q (q (w 0x7c39340038a1a 0xc02980730e7e 0x86039810a8007 0x44a011c2610005) (w 0x177c549402780ca 0x1e4013884501d6 0x114c00081450176 0x2442180190ebe)) (q (w 0x206c55b80aa804f 0x1f2c136823701ce 0x210c0ea8145004e 0x400c875f0012) (w 0x1f2c136887a804f 0x3e00781228053 0x2b9c41382d91176 0x2400c8099011e))) (q (q (w 0x209c16c800e805f 0x5c26e400f8012 0x18442f085d302fe 0x61c44984850c1e) (w 0x115c03281d50a16 0x1403a40318072 0x2ec3cc800f1296 0xe4004884308ae)) (q (w 0x224a002c0a90ebe 0xc4002822d0236 0x210c0ea84570072 0x400c875f0012) (w 0x1e4014802f0006 0x2ec01388390052 0x14021871c800b 0x3e0578002800b))))))) (q (q (q (q (q (w 0x2c00280810df9 0x661318747003e 0x2c002802b0df9 0x14437e4027803e) (w 0x14f4352863b007a 0x1d43a983cd0a3a 0x98412a80210006 0x12140138747046e)) (q (w 0x401980190eba 0x1cc07340198012 0x8611b80190ea2 0x7c002823d0019) (w 0x12013c0210e8e 0x843a3801f001a 0x9c00c87511152 0x74c06887c6801b))) (q (q (w 0x8605989188033 0x1c62013c4570f8d 0xa014c71508a6 0x2f4002402b84b2) (w 0xe1348002805f 0x7c0028053000d 0xce00487188063 0x1ef201ac5971525)) (q (w 0xc448640378062 0x1602980048063 0x7143ce854709a1 0xee00480fb01f2) (w 0x1f22008c02f0021 0xbe1618a5300b6 0x9b43e483cd01e1 0x1dc016802f00ba)))) (q (q (q (w 0x13ec03e402f8f86 0x199416180e900da 0x147403186a50c76 0x1b74033802b0f92) (w 0xb43da86d1005e 0xbe3e180770002 0x13c240808d00ed 0x21b43a380090032)) (q (w 0xb43e18001005e 0x19401b402f957a 0x194067403d805e 0x269201fc02f006e) (w 0xef41f04041807a 0x7f402b8aa30d2a 0xbc01b8349007a 0x271c00b817e808b))) (q (q (w 0x1e6c06e82870bba 0xb641a48021008a 0x142c13685170076 0xbc01b80690f86) (w 0x1f240168485007a 0x40048019007e 0x1dc01c80410f02 0x4200bc009004e)) (q (w 0x2c9400e87bf0692 0xbc01b87b50da2 0xfc3e4802d00ee 0xf44d287810152) (w 0xf44274011802e 0x1d2008c0110e8e 0x49c00940178056 0x7c0028043053a))))) (q (q (q (q (w 0x6611b80d88027 0xaaa009c0130f86 0x16200dc6150036 0x74c00d866b0d56) (w 0x15438d401b828a 0x6e014801a803b 0x4a010c0130016 0x8b4073401b8036)) (q (w 0x1a9c01a8795000a 0x74c0a281211246 0x6c00980170912 0x440078021006e) (w 0x49a007c0090086 0x3c00a8017800a 0x3402180110006 0xb0c0448a628007))) (q (q (w 0x1994055400f8912 0x41e6809b0d4a 0xc019800b003a 0xdc00580430026) (w 0x3400281270022 0x9427b800e8003 0x144364003879a 0x8dc07340018002)) (q (w 0x40d5887a800b 0xe00180228003 0xb413180091081 0x12005c001003e) (w 0x400f801100e6 0x16004800b0186 0x32004c031000d 0x400f801101ae)))) (q (q (w 0x19404680088017 0x12040218785003a 0x2c0ea8013028a 0x7c0088073000a) (w 0xc00340098002 0x24039823701ce 0x7c008800b08a6 0x1ec00980050002)) (q (w 0x1600f80108007 0x61db80010006 0x400b80190009 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h36 h44 h48 h58 h59 h60 h64 h66 h82 h90 h94 h100 h113 h116 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4123,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u121 (R u90 Z1271 90) 121),Z2483,Z3589⟩,⟨Z441,Z1563,Z2766,Z3826⟩,⟨(R u7 Z725 7),(R u101 Z1895 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3943⟩,⟨(R Z996 u28 28),(R (R Z2194 u44 44) u59 59),Z3314,Z4035⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4142,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1390 u123 123),(R Z2566 u58 58),Z3654⟩,⟨Z497,(R (R Z1627 u28 28) u30 30),Z2793,Z3874⟩,⟨Z799,(R u37 (R u7 Z1962 7) 37),(R u57 Z3123 57),Z3961⟩,⟨Z1080,(R u124 Z2261 124),Z3373,Z4054⟩⟩,⟨⟨⟨Z267,Z4163,Z267,Z267⟩,(R u124 Z1439 124),(R (R Z2645 u116 116) u123 123),Z3715⟩,⟨(R (R Z569 u28 28) u44 44),(R u36 Z1724 36),Z2829,Z3899⟩,⟨Z871,(R u57 Z2070 57),(R u94 Z3188 94),Z3980⟩,⟨(R u71 Z1169 71),Z2325,Z3437,(R Z4072 u48 48)⟩⟩,⟨⟨(R u7 Z340 7),(R u94 (R u90 Z1538 90) 94),(R u37 Z2712 37),Z3775⟩,⟨Z652,(R u36 Z1831 36),(R Z2884 u64 64),Z3924⟩,⟨Z945,(R (R Z2143 u44 44) u58 58),(R Z3262 u123 123),Z4000⟩,⟨Z1202,Z2371,Z3510,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4129,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u94 (R u90 Z1315 90) 94),Z2487,Z3613⟩,⟨Z453,Z1568,Z2771,Z3830⟩,⟨(R u71 Z748 71),(R u37 Z1908 37),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123),Z3947⟩,⟨(R (R Z1019 u82 82) u116 116),Z2203,Z3322,Z4040⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4147 u48 48),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u90 Z1422 90),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3661⟩,⟨Z509,(R (R Z1631 u28 28) u64 64),Z2798,Z3878⟩,⟨Z811,(R u101 (R u71 Z1988 71) 101),(R u121 Z3142 121),Z3966⟩,⟨(R Z1102 u30 30),Z2276,Z3385,(R Z4058 u48 48)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1469 u30 30),Z2651,Z3721⟩,⟨Z573,Z1729,Z2837,Z3905⟩,⟨Z883,(R u121 Z2093 121),Z3231,Z3985⟩,⟨Z1182,Z2346,Z3446,Z4077⟩⟩,⟨⟨(R u71 Z366 71),(R u94 (R u90 Z1545 90) 94),(R u101 Z2734 101),Z3782⟩,⟨(R Z678 u30 30),(R (R u36 Z1842 36) u44 44),Z2900,Z3928⟩,⟨Z958,Z2158,Z3293,Z4004⟩,⟨Z1227,Z2395,Z3524,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4133 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1341,(R u57 Z2499 57),Z3617⟩,⟨(R u90 Z472 90),Z1579,Z2780,Z3839⟩,⟨Z764,(R u37 Z1913 37),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z3952⟩,⟨Z1025,(R Z2220 u123 123),Z3328,Z4044⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4152 u48 48),(R u36 Z157 36),(R u36 Z157 36)⟩,Z1428,(R Z2615 u59 59),Z3668⟩,⟨Z529,(R u37 (R u1 Z1666 1) 37),Z2807,Z3882⟩,⟨(R u1 Z827 1),Z2011,(R u121 Z3150 121),Z3971⟩,⟨(R u7 Z1137 7),(R u37 Z2287 37),Z3397,Z4063⟩⟩,⟨⟨(R u71 Z322 71),(R u94 Z1476 94),(R u36 Z2659 36),Z3750⟩,⟨Z587,(R (R Z1761 u66 66) u100 100),Z2856,Z3909⟩,⟨Z921,(R u121 Z2106 121),Z3239,Z3990⟩,⟨Z1191,Z2356,Z3469,Z4085⟩⟩,⟨⟨(R u1 Z398 1),Z1554,Z2753,Z3787⟩,⟨(R u7 Z710 7),(R u37 Z1875 37),(R Z2910 u116 116),Z3932⟩,⟨Z970,(R Z2167 u122 122),Z3298,Z4009⟩,⟨(R u57 Z1248 57),Z2411,Z3531,Z4115⟩⟩⟩,⟨⟨⟨⟨Z61,Z4138,Z61,Z61⟩,(R (R Z1364 u28 28) u59 59),Z2560,Z3644⟩,⟨(R u90 Z485 90),Z1600,Z2786,Z3861⟩,⟨Z775,(R u101 Z1936 101),(R u57 Z3110 57),Z3956⟩,⟨(R Z1049 u5 5),(R u124 Z2252 124),Z3337,Z4049⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4157,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u90 Z1434 90),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3708⟩,⟨Z541,(R u101 (R u65 Z1692 65) 101),Z2815,Z3895⟩,⟨(R u65 Z851 65),Z2051,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3975⟩,⟨(R u7 Z1148 7),Z2299,Z3432,Z4068⟩⟩,⟨⟨(R u71 Z332 71),(R u94 (R u90 Z1532 90) 94),Z2700,Z3756⟩,⟨Z609,(R Z1813 u100 100),Z2869,Z3920⟩,⟨Z935,(R (R Z2138 u44 44) u58 58),Z3252,Z3994⟩,⟨Z1197,Z2367,Z3503,(R Z4089 u48 48)⟩⟩,⟨⟨(R u65 Z424 65),Z1558,Z2760,Z3816⟩,⟨(R u7 Z719 7),(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57),Z3938⟩,⟨(R Z991 u28 28),Z2188,Z3304,Z4013⟩,⟨(R u57 Z1254 57),Z2434,Z3575,(R Z4119 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4124,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 Z1276 121),Z2484,Z3591⟩,⟨Z444,Z1564,Z2767,Z3827⟩,⟨(R u71 Z736 71),(R u101 Z1896 101),(R u121 Z2940 121),Z3944⟩,⟨Z1001,(R (R Z2195 u44 44) u59 59),Z3318,Z4036⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4143,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1391 u123 123),(R Z2567 u58 58),Z3656⟩,⟨Z499,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2795,Z3875⟩,⟨Z802,(R u37 (R u7 Z1971 7) 37),(R u121 Z3132 121),Z3963⟩,⟨Z1092,Z2262,Z3380,Z4055⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4164,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u124 Z1440 124),(R (R Z2646 u113 113) u123 123),Z3716⟩,⟨(R (R Z570 u28 28) u44 44),(R u36 Z1726 36),Z2832,Z3900⟩,⟨Z876,(R u57 Z2074 57),(R u94 Z3199 94),Z3982⟩,⟨(R u71 Z1172 71),Z2329,Z3439,Z4073⟩⟩,⟨⟨(R u7 Z342 7),(R u94 (R u90 Z1539 90) 94),(R u37 Z2716 37),Z3776⟩,⟨Z659,(R (R u36 Z1839 36) u44 44),(R Z2885 u64 64),(R Z3925 u48 48)⟩,⟨Z947,Z2145,(R Z3263 u123 123),Z4001⟩,⟨Z1215,Z2374,Z3512,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4130,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u90 Z1317 90),(R u57 Z2490 57),Z3614⟩,⟨Z455,Z1569,Z2772,Z3832⟩,⟨(R u71 Z749 71),(R u37 Z1909 37),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),Z3949⟩,⟨(R (R Z1020 u82 82) u116 116),Z2205,Z3324,Z4041⟩⟩,⟨⟨⟨Z141,(R Z4148 u48 48),Z141,Z141⟩,(R u90 Z1423 90),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3663⟩,⟨Z512,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2803,Z3879⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1997 71) 101),(R u121 Z3143 121),Z3967⟩,⟨(R u94 Z1104 94),(R u37 Z2278 37),Z3386,Z4059⟩⟩,⟨⟨(R u71 Z319 71),(R Z1470 u30 30),(R u36 Z2653 36),Z3722⟩,⟨Z574,Z1732,Z2839,Z3906⟩,⟨(R Z885 u26 26),(R u121 Z2096 121),(R (R Z3232 u59 59) u64 64),Z3986⟩,⟨Z1184,Z2347,Z3449,Z4078⟩⟩,⟨⟨(R u71 Z368 71),(R u94 Z1546 94),(R u101 Z2740 101),Z3783⟩,⟨(R u94 Z690 94),(R (R u36 Z1843 36) u44 44),(R Z2906 u116 116),Z3929⟩,⟨Z964,Z2161,(R u124 Z3295 124),Z4006⟩,⟨Z1229,Z2401,Z3525,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4134,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1352,(R u57 Z2503 57),Z3618⟩,⟨(R u90 Z476 90),Z1592,Z2781,Z3840⟩,⟨Z769,(R u37 Z1915 37),(R u124 (R (R Z3104 u116 116) u122 122) 124),(R Z3953 u48 48)⟩,⟨Z1028,(R Z2221 u123 123),Z3330,Z4045⟩⟩,⟨⟨⟨Z158,Z4153,Z158,Z158⟩,(R u124 Z1429 124),(R Z2616 u59 59),Z3670⟩,⟨Z535,(R u37 (R u1 Z1672 1) 37),Z2808,Z3883⟩,⟨(R u1 Z830 1),(R u36 Z2023 36),Z3155,Z3972⟩,⟨(R u7 Z1139 7),(R u37 Z2291 37),Z3401,Z4064⟩⟩,⟨⟨(R u71 Z327 71),Z1499,Z2660,Z3752⟩,⟨Z595,Z1765,Z2859,Z3910⟩,⟨Z922,Z2112,Z3240,Z3991⟩,⟨Z1193,Z2358,Z3479,Z4086⟩⟩,⟨⟨(R u1 Z405 1),Z1555,Z2754,Z3789⟩,⟨(R u7 Z713 7),(R u37 Z1879 37),(R Z2911 u116 116),Z3935⟩,⟨Z971,(R Z2168 u122 122),(R u124 Z3301 124),(R Z4010 u48 48)⟩,⟨(R u57 Z1250 57),Z2414,Z3534,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4139,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1365 u28 28) u59 59),(R Z2562 u58 58),Z3645⟩,⟨(R Z488 u66 66),Z1603,Z2790,Z3866⟩,⟨(R Z780 u48 48),(R u101 Z1937 101),(R u57 Z3111 57),Z3958⟩,⟨(R Z1072 u69 69),(R u124 Z2255 124),Z3338,Z4050⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4158,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,(R u124 (R u90 Z1435 90) 124),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3710⟩,⟨Z546,(R u101 (R u65 Z1698 65) 101),Z2817,Z3896⟩,⟨(R (R Z859 u82 82) u113 113),(R Z2060 u100 100),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3976⟩,⟨(R u7 Z1149 7),(R u101 Z2304 101),Z3433,Z4069⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u94 (R u90 Z1533 90) 94),(R u37 Z2703 37),Z3757⟩,⟨(R Z621 u5 5),(R Z1814 u100 100),(R Z2880 u64 64),Z3921⟩,⟨Z938,(R (R Z2140 u44 44) u58 58),(R Z3258 u123 123),Z3995⟩,⟨Z1198,Z2368,Z3505,(R Z4090 u48 48)⟩⟩,⟨⟨(R u65 Z427 65),Z1559,Z2762,Z3820⟩,⟨(R u7 Z720 7),(R u101 Z1889 101),(R u57 Z2926 57),Z3939⟩,⟨(R Z992 u28 28),(R (R Z2191 u44 44) u59 59),(R u124 Z3307 124),Z4015⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2464,Z3577,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4125,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 Z1277 121),Z2485,Z3596⟩,⟨Z447,Z1565,Z2768,Z3828⟩,⟨(R u71 Z739 71),(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121),Z3945⟩,⟨(R Z1017 u82 82),Z2200,Z3319,Z4037⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4145,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1392 u123 123),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3658⟩,⟨Z500,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2796,Z3876⟩,⟨Z803,(R u37 (R u7 Z1973 7) 37),(R u121 Z3136 121),Z3964⟩,⟨(R Z1098 u30 30),(R u124 Z2265 124),Z3382,Z4056⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4167,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1447,Z2648,Z3718⟩,⟨(R (R Z571 u28 28) u44 44),(R u36 Z1727 36),Z2833,Z3901⟩,⟨Z877,(R u57 Z2076 57),(R Z3205 u122 122),Z3983⟩,⟨(R u71 Z1174 71),Z2335,Z3443,Z4074⟩⟩,⟨⟨(R u7 Z343 7),(R u94 (R u90 Z1543 90) 94),(R u37 Z2719 37),Z3778⟩,⟨Z670,(R (R u36 Z1840 36) u44 44),Z2887,(R Z3926 u48 48)⟩,⟨Z948,Z2152,(R u124 Z3291 124),Z4002⟩,⟨Z1219,Z2382,Z3514,Z4096⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4131,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u94 (R u90 Z1326 90) 94),(R u57 Z2493 57),Z3615⟩,⟨Z458,Z1571,Z2773,Z3833⟩,⟨Z758,(R u37 Z1910 37),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),Z3950⟩,⟨(R (R Z1022 u82 82) u116 116),(R Z2217 u123 123),Z3325,Z4042⟩⟩,⟨⟨⟨Z155,(R Z4149 u48 48),Z155,Z155⟩,(R u124 (R u90 Z1424 90) 124),Z2594,Z3665⟩,⟨Z515,Z1637,Z2804,Z3880⟩,⟨(R u1 Z817 1),(R u101 (R u71 Z1999 71) 101),(R u121 Z3144 121),Z3969⟩,⟨(R u94 Z1117 94),(R u37 Z2281 37),Z3388,Z4060⟩⟩,⟨⟨(R u71 Z320 71),Z1473,Z2654,Z3724⟩,⟨Z576,Z1755,Z2841,Z3907⟩,⟨Z917,(R u121 Z2100 121),(R (R Z3233 u59 59) u64 64),Z3988⟩,⟨Z1186,Z2348,Z3452,Z4082⟩⟩,⟨⟨(R u71 Z369 71),(R u94 Z1550 94),(R u101 Z2742 101),Z3784⟩,⟨(R u94 Z697 94),(R (R u36 Z1844 36) u44 44),(R Z2907 u116 116),Z3930⟩,⟨Z966,(R Z2164 u122 122),(R u124 Z3296 124),Z4007⟩,⟨Z1232,(R Z2404 u48 48),Z3527,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4135,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1358,Z2511,Z3619⟩,⟨(R u90 Z478 90),Z1595,Z2783,Z3841⟩,⟨Z770,(R u101 Z1932 101),Z3105,Z3954⟩,⟨Z1032,(R Z2222 u123 123),Z3331,Z4046⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4154,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u124 Z1430 124),(R Z2618 u59 59),Z3689⟩,⟨Z538,(R u37 (R u1 Z1677 1) 37),Z2810,Z3884⟩,⟨Z833,(R u36 Z2030 36),Z3158,(R Z3973 u48 48)⟩,⟨(R u7 Z1143 7),(R u37 Z2294 37),Z3424,Z4065⟩⟩,⟨⟨(R u71 Z328 71),(R u94 (R u90 Z1527 90) 94),(R u36 Z2663 36),Z3754⟩,⟨Z602,(R u36 Z1773 36),Z2862,Z3914⟩,⟨Z926,Z2117,Z3246,(R Z3992 u48 48)⟩,⟨Z1195,Z2359,Z3495,Z4087⟩⟩,⟨⟨Z410,Z1556,Z2755,Z3791⟩,⟨(R u7 Z714 7),(R u37 Z1880 37),(R u57 Z2923 57),Z3936⟩,⟨Z973,(R Z2169 u122 122),(R u124 Z3302 124),Z4011⟩,⟨(R u57 Z1251 57),Z2420,Z3572,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4140 u48 48),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1366 u28 28) u59 59),(R Z2563 u58 58),Z3652⟩,⟨Z493,Z1606,Z2791,Z3868⟩,⟨Z788,(R u101 Z1939 101),(R u57 Z3112 57),Z3959⟩,⟨(R Z1073 u69 69),Z2256,Z3339,Z4051⟩⟩,⟨⟨⟨Z261,Z4160,Z261,Z261⟩,(R u124 (R u90 Z1436 90) 124),(R (R Z2643 u113 113) u116 116),Z3712⟩,⟨Z547,(R u101 (R u65 Z1703 65) 101),Z2819,Z3897⟩,⟨Z865,Z2064,(R (R Z3183 u30 30) u58 58),Z3978⟩,⟨(R u71 Z1163 71),(R u101 Z2310 101),Z3434,Z4070⟩⟩,⟨⟨(R u7 Z338 7),(R u94 Z1534 94),(R u37 Z2706 37),Z3763⟩,⟨(R Z623 u5 5),(R u36 Z1824 36),(R Z2881 u64 64),Z3922⟩,⟨Z940,(R (R Z2141 u44 44) u58 58),(R Z3259 u123 123),Z3997⟩,⟨Z1199,Z2369,Z3508,Z4091⟩⟩,⟨⟨(R u65 Z428 65),Z1560,Z2764,Z3823⟩,⟨(R u7 Z722 7),(R u101 Z1891 101),(R u57 Z2927 57),Z3940⟩,⟨(R Z994 u28 28),(R Z2192 u44 44),(R u124 Z3308 124),Z4016⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2472,Z3578,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4128,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1279 121),Z2486,Z3610⟩,⟨Z451,Z1566,Z2770,Z3829⟩,⟨(R u71 Z742 71),Z1905,(R u121 Z2944 121),Z3946⟩,⟨(R (R Z1018 u82 82) u116 116),Z2201,Z3321,Z4039⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4146,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1393 u123 123),(R (R (R Z2590 u82 82) u113 113) u116 116),Z3660⟩,⟨Z503,(R (R Z1630 u30 30) u64 64),Z2797,Z3877⟩,⟨Z805,(R u37 (R u7 Z1974 7) 37),(R u121 Z3137 121),Z3965⟩,⟨(R Z1100 u30 30),(R u124 Z2268 124),Z3384,Z4057⟩⟩,⟨⟨(R u7 Z315 7),(R Z1468 u30 30),(R u36 Z2650 36),Z3719⟩,⟨(R (R Z572 u28 28) u44 44),(R u36 Z1728 36),Z2834,Z3902⟩,⟨Z880,(R u57 Z2080 57),Z3211,Z3984⟩,⟨(R u71 Z1175 71),Z2339,Z3445,Z4075⟩⟩,⟨⟨Z360,(R u94 (R u90 Z1544 90) 94),(R u101 Z2729 101),Z3780⟩,⟨(R Z675 u30 30),(R u36 Z1841 36),Z2888,Z3927⟩,⟨Z952,Z2154,Z3292,Z4003⟩,⟨Z1221,Z2394,Z3515,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4132,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R u57 Z2497 57),Z3616⟩,⟨(R u90 Z469 90),Z1572,Z2776,Z3835⟩,⟨Z761,(R u37 Z1912 37),(R u124 (R (R Z3101 u122 122) u123 123) 124),Z3951⟩,⟨Z1023,(R Z2219 u123 123),Z3327,(R Z4043 u48 48)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4151 u48 48),(R u36 Z156 36),(R u36 Z156 36)⟩,(R u124 Z1427 124),Z2607,Z3666⟩,⟨Z525,(R u94 Z1647 94),Z2806,Z3881⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z2000 71) 101),(R u121 Z3149 121),Z3970⟩,⟨(R u7 Z1135 7),(R u37 Z2285 37),Z3390,Z4061⟩⟩,⟨⟨(R u71 Z321 71),(R u94 Z1475 94),(R u36 Z2657 36),Z3733⟩,⟨Z581,(R (R Z1760 u66 66) u100 100),Z2843,Z3908⟩,⟨Z919,(R u121 Z2102 121),(R (R Z3234 u59 59) u64 64),Z3989⟩,⟨Z1187,Z2349,Z3458,Z4084⟩⟩,⟨⟨(R u1 Z389 1),Z1553,(R u101 Z2746 101),Z3786⟩,⟨(R u7 Z707 7),(R u37 Z1873 37),Z2909,Z3931⟩,⟨Z969,(R Z2166 u122 122),(R u124 Z3297 124),Z4008⟩,⟨Z1235,(R Z2406 u48 48),Z3528,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4136,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1363 u28 28) u59 59),Z2541,Z3620⟩,⟨(R u90 Z482 90),Z1597,Z2784,Z3854⟩,⟨Z772,(R u101 Z1934 101),(R u57 Z3106 57),Z3955⟩,⟨(R Z1046 u5 5),Z2250,Z3335,Z4048⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4156,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u124 (R u90 Z1433 90) 124),(R Z2619 u59 59),Z3696⟩,⟨Z540,(R u37 (R u1 Z1678 1) 37),Z2811,Z3886⟩,⟨(R u65 Z849 65),(R Z2035 u48 48),(R (R Z3179 u58 58) u64 64),Z3974⟩,⟨(R u7 Z1146 7),(R u37 Z2296 37),Z3427,Z4066⟩⟩,⟨⟨(R u71 Z331 71),(R u94 (R u90 Z1531 90) 94),(R u36 Z2666 36),Z3755⟩,⟨Z605,Z1791,Z2866,Z3918⟩,⟨Z932,Z2135,Z3247,Z3993⟩,⟨Z1196,Z2366,Z3501,Z4088⟩⟩,⟨⟨(R u65 Z415 65),Z1557,Z2758,Z3792⟩,⟨(R u7 Z716 7),(R u37 Z1885 37),(R u57 Z2924 57),Z3937⟩,⟨Z976,Z2170,(R u124 Z3303 124),Z4012⟩,⟨(R u57 Z1253 57),Z2432,Z3574,(R Z4118 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4141,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1389 u123 123),(R Z2565 u58 58),Z3653⟩,⟨Z496,Z1614,Z2792,Z3873⟩,⟨Z797,Z1958,(R u57 Z3118 57),Z3960⟩,⟨Z1076,(R u124 Z2259 124),Z3372,Z4052⟩⟩,⟨⟨⟨Z264,Z4161,Z264,Z264⟩,(R u124 Z1438 124),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3713⟩,⟨Z557,Z1712,Z2824,Z3898⟩,⟨Z868,(R u57 Z2067 57),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3979⟩,⟨(R u71 Z1167 71),(R u101 Z2316 101),Z3436,Z4071⟩⟩,⟨⟨(R u7 Z339 7),(R u94 (R u90 Z1537 90) 94),(R u37 Z2710 37),Z3773⟩,⟨(R Z625 u5 5),(R u36 Z1830 36),(R Z2883 u64 64),Z3923⟩,⟨Z943,(R Z2142 u58 58),(R Z3260 u123 123),Z3998⟩,⟨Z1200,Z2370,Z3509,Z4092⟩⟩,⟨⟨Z440,Z1562,Z2765,Z3825⟩,⟨(R u7 Z723 7),(R u101 Z1892 101),(R u57 Z2928 57),Z3941⟩,⟨(R Z995 u28 28),(R (R Z2193 u44 44) u59 59),(R u124 Z3309 124),Z4034⟩,⟨(R u121 (R u90 Z1270 90) 121),Z2482,Z3579,Z4122⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
