import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2296213 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16107044871) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15503515811) (lf 647239) (lf 132507192107185)) (node (node (lf 1302673) (lf 126456051843126) (lf 1302673) (lf 1302673)) (lf 11216124826914795126800) (lf 136903762043033) (lf 141304358904033)) (node (node (lf 100615985504407) (lf 14362992726) (lf 100615985504407) (lf 100615985504407)) (lf 4362575901) (lf 140202833862875) (lf 3375413)) (node (lf 6375596059) (lf 97926090784102505085681668) (lf 16040943787) (lf 3359079))) (node (node (node (lf 9463472261) (lf 10201194520) (lf 9463472261) (lf 9463472261)) (lf 58827831877675) (lf 101553310987325458780586000) (lf 679987)) (node (node (lf 11879456905) (lf 16644522042) (lf 11879456905) (lf 11879456905)) (lf 16174686353) (lf 6376087579) (lf 3187075)) (node (node (lf 1677893641) (lf 131955623329876) (lf 1677893641) (lf 1677893641)) (lf 139101174472877) (lf 1585320401323032608) (lf 3211591)) (node (lf 35736342732817) (lf 1646665) (lf 68726792233005) (lf 3482023))) (node (node (node (lf 1237127) (lf 116558702215196) (lf 1237127) (lf 1237127)) (lf 103915728511147) (lf 6107619411) (lf 2072701)) (node (node (lf 1677893651) (lf 13422362691) (lf 1677893651) (lf 1677893651)) (lf 1387141673934684180) (lf 53332555702301) (lf 3293449)) (node (node (lf 17044376608787) (lf 16644882534) (lf 17044376608787) (lf 17044376608787)) (lf 96111964126363120197550110) (lf 7315677221) (lf 3178833)) (node (lf 123705863938193) (lf 972888033719779464) (lf 62129856897071) (lf 3506557))) (node (node (node (lf 13490069641) (lf 123156845821996) (lf 13490069641) (lf 13490069641)) (lf 7449468967) (lf 1540282755446259734) (lf 1720444884832075838)) (node (node (lf 117108525703317) (lf 16913031292) (lf 117108525703317) (lf 117108525703317)) (lf 94905178124558541550665754) (lf 139103053717709) (lf 3277083)) (node (lf 51129237069845) (lf 140750441906336) (lf 15973802182) (lf 3473751)) (node (lf 3020202019) (lf 6241787981) (lf 9372022478413690945710) (lf 12214919222)))) (node (node (node (node (lf 1597573) (lf 16912449543) (lf 1597573) (lf 1597573)) (lf 127005875298467) (lf 1695943) (lf 141303419117745)) (node (node (lf 1187857) (lf 139650191573046) (lf 1187857) (lf 1187857)) (lf 106114751783085) (lf 136903762026697) (lf 141304224751841)) (node (node (lf 118208171532435) (lf 15436734566) (lf 118208171532435) (lf 118208171532435)) (lf 68723839311901) (lf 140202833862815) (lf 3522869)) (node (lf 86441664369572614550798358) (lf 918844288368394372) (lf 68727060930667) (lf 3506535))) (node (node (node (lf 10000375941) (lf 123155503644696) (lf 10000375941) (lf 10000375941)) (lf 129205167038635) (lf 132506252353741) (lf 2072789)) (node (node (lf 14027202705) (lf 13087801408) (lf 14027202705) (lf 14027202705)) (lf 417827) (lf 14967070875) (lf 3285391)) (node (node (lf 84122774184073) (lf 123159664394326) (lf 84122774184073) (lf 84122774184073)) (lf 1135011022429847708) (lf 123709622460577) (lf 3375433)) (node (lf 53330676293649) (lf 57729796874309) (lf 139104396091597) (lf 3424627))) (node (node (node (lf 40133852209157) (lf 131951865233436) (lf 40133852209157) (lf 40133852209157)) (lf 130303739125925) (lf 46734814781461) (lf 14020088513050138345532)) (node (node (lf 1946361877) (lf 14228676692) (lf 1946361877) (lf 1946361877)) (lf 11437260579116744491030) (lf 68725718491165) (lf 3162383)) (node (node (lf 10404368998033204142098) (lf 138554572243056) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4362592305) (lf 1603338648525766692) (lf 3227987)) (node (lf 123708011454617) (lf 12175328519692063703106) (lf 110620845065368920025317422) (lf 3408255))) (node (node (node (lf 42334217805837) (lf 138550008840236) (lf 42334217805837) (lf 42334217805837)) (lf 16040468655) (lf 122060287959238) (lf 140754603065566)) (node (node (lf 954848893111279748) (lf 13893173320) (lf 954848893111279748) (lf 954848893111279748)) (lf 103366643761306) (lf 9298167940976811344028) (lf 3178785)) (node (lf 88521223397517) (lf 565315) (lf 130857387475110) (lf 3318163)) (node (lf 368677) (lf 7315628109) (lf 62129856913489) (lf 12886007872)))) (node (node (node (node (lf 1597587) (lf 85772107743256) (lf 1597587) (lf 1597587)) (lf 96768164659336) (lf 53331750395977) (lf 9445818464107209818288)) (node (node (lf 3288604689) (lf 109963645616186) (lf 3288604689) (lf 3288604689)) (lf 12953460909) (lf 123709622395033) (lf 141304224555201)) (node (node (lf 7895918115861830975622) (lf 2031823) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723570745373) (lf 9371954918371161129118) (lf 3522875)) (node (lf 10671579287) (lf 56630687899719) (lf 8389533805) (lf 3244399))) (node (node (node (lf 13221666949) (lf 138548666662936) (lf 13221666949) (lf 13221666949)) (lf 837765199746654370) (lf 132505178546321) (lf 8523849851)) (node (node (lf 1812111379) (lf 116561118134336) (lf 1812111379) (lf 1812111379)) (lf 3959840803) (lf 68725987057755) (lf 3416479)) (node (node (lf 119307280507017) (lf 138552827412566) (lf 119307280507017) (lf 119307280507017)) (lf 69823350956079) (lf 9445746397716005126304) (lf 3490121)) (node (lf 123705863954589) (lf 119311039013063) (lf 1135039063399416012) (lf 3449251))) (node (node (node (lf 84122371432581) (lf 100067101294636) (lf 84122371432581) (lf 84122371432581)) (lf 8707709976289488486540) (lf 12544200348022960848916) (lf 16980484285)) (node (node (lf 5704458261) (lf 15033983072) (lf 5704458261) (lf 5704458261)) (lf 12282282134) (lf 139103053766869) (lf 3326223)) (node (node (lf 120409073885339) (lf 139654889193596) (lf 120409073885339) (lf 120409073885339)) (lf 4362477601) (lf 61029942616135) (lf 3391829)) (node (lf 2617548835) (lf 1925325) (lf 140203907735787) (lf 3539327))) (node (node (node (lf 95117487743109) (lf 12214362166) (lf 95117487743109) (lf 95117487743109)) (lf 1071953480082866342) (lf 119311441764553) (lf 17114710238)) (node (node (lf 47830836371475) (lf 126457259802696) (lf 47830836371475) (lf 47830836371475)) (lf 68723839311931) (lf 69825498701915) (lf 3260711)) (node (lf 6936696433977169445004) (lf 1614019) (lf 7584161865) (lf 3490145)) (node (lf 11611185285) (lf 15906513101) (lf 62129722499121) (lf 14227767303)))) (node (node (node (node (lf 872488965) (lf 105563317338136) (lf 872488965) (lf 872488965)) (lf 11812520072) (lf 62128917192777) (lf 1007699)) (node (node (lf 10805715085) (lf 117660227125306) (lf 10805715085) (lf 10805715085)) (lf 132504104607917) (lf 8265118743802991411352) (lf 141303419248833)) (node (node (lf 13745439023113) (lf 17047347326) (lf 13745439023113) (lf 13745439023113)) (lf 103916399599773) (lf 12986944728738600452128) (lf 3522881)) (node (lf 53328528793629) (lf 127008023060679) (lf 68727060930605) (lf 3375473))) (node (node (node (lf 188423) (lf 105563585773596) (lf 188423) (lf 188423)) (lf 26941055131685) (lf 8855446076609906966672) (lf 8523833451)) (node (node (lf 10403111059) (lf 131954281152576) (lf 10403111059) (lf 10403111059)) (lf 499749) (lf 53332555767885) (lf 3547567)) (node (node (lf 972861642219094152) (lf 16644833376) (lf 972861642219094152) (lf 972861642219094152)) (lf 69823216705583) (lf 811043) (lf 3260747)) (node (lf 88521223381137) (lf 119311039013001) (lf 1957999) (lf 3391869))) (node (node (node (lf 110511187370117) (lf 11543371820) (lf 110511187370117) (lf 110511187370117)) (lf 4228259887) (lf 52232641470535) (lf 69827243663455)) (node (node (lf 83418980732527781374738436) (lf 16107724912) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 532505) (lf 123709890928797) (lf 3277079)) (node (lf 981871590655615122) (lf 141300197728417) (lf 13208337187768711561254) (lf 3539285)) (node (lf 11476967587) (lf 1925339) (lf 131407411994799) (lf 10470088732))) (node (node (node (lf 112711552966797) (lf 13893025846) (lf 112711552966797) (lf 112711552966797)) (lf 62125695672337) (lf 136904298930391) (lf 141304359002305)) (node (node (lf 84023517438318590189256710) (lf 139651399532616) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 33539064438813) (lf 69825498701855) (lf 3178801)) (node (lf 1302559) (lf 5704851525) (lf 7449960491) (lf 3424613)) (node (lf 56628540203047) (lf 15906611405) (lf 13577312605488510795824) (lf 15033171975))))) (node (node (node (node (node (lf 1106053) (lf 16107233392) (lf 1106053) (lf 1106053)) (lf 12282355879) (lf 778319) (lf 141303419363537)) (node (node (lf 1433745) (lf 131953610063926) (lf 1433745) (lf 1433745)) (lf 11216124835161333678096) (lf 123709622493385) (lf 141304358904001)) (node (node (lf 118208171548823) (lf 15033172047) (lf 118208171548823) (lf 118208171548823)) (lf 8389140541) (lf 123710025195679) (lf 3424565)) (node (lf 4228112407) (lf 112713432342661) (lf 130857723322538) (lf 3408231))) (node (node (node (lf 10000343173) (lf 13892780056) (lf 10000343173) (lf 10000343173)) (lf 10994736874783114616866) (lf 101553901283135817486237712) (lf 1666398938913718322)) (node (node (lf 14026940553) (lf 138550948364346) (lf 14026940553) (lf 14026940553)) (lf 132504104607889) (lf 104576584825608357357961242) (lf 3195139)) (node (node (lf 2214797321) (lf 16644735060) (lf 2214797321) (lf 2214797321)) (lf 139101174472861) (lf 123710025179297) (lf 3227975)) (node (lf 53328528777233) (lf 44535120453701) (lf 139104396091627) (lf 3506545))) (node (node (node (lf 1368199) (lf 117658213859356) (lf 1368199) (lf 1368199)) (lf 97318390292621) (lf 5839151123) (lf 1711436586065690716)) (node (node (lf 46730922074131) (lf 13423370312) (lf 46730922074131) (lf 46730922074131)) (lf 1499191) (lf 68725987057693) (lf 3326217)) (node (node (lf 32437539397651) (lf 138553901154406) (lf 32437539397651) (lf 32437539397651)) (lf 1581121) (lf 7315431461) (lf 3244369)) (node (lf 123708011454621) (lf 972891882211819656) (lf 69826572574767) (lf 3539325))) (node (node (node (lf 13490135177) (lf 126455380754476) (lf 13490135177) (lf 13490135177)) (lf 7449600047) (lf 122610110881991) (lf 1720444884831944766)) (node (node (lf 117108257235077) (lf 17046683715) (lf 117108257235077) (lf 117108257235077)) (lf 12617998506) (lf 139103053652125) (lf 3293467)) (node (lf 85837127663781805736280084) (lf 1153027620096835744) (lf 15973802150) (lf 3490135)) (node (lf 3020202019) (lf 7315529805) (lf 1974385) (lf 12482723847)))) (node (node (node (node (lf 1204359) (lf 16912539772) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 1827023) (lf 1153054011731837136)) (node (node (lf 1140957193) (lf 105565599039546) (lf 1140957193) (lf 1140957193)) (lf 12953460911) (lf 119311307448473) (lf 141304224751809)) (node (node (lf 118209782145171) (lf 16107044943) (lf 118209782145171) (lf 118209782145171)) (lf 4094009373) (lf 140202699612375) (lf 3359031)) (node (lf 10805829787) (lf 954873085387358340) (lf 8389501035) (lf 3539303))) (node (node (node (lf 11074117765) (lf 126454038577176) (lf 11074117765) (lf 11074117765)) (lf 102816082649251) (lf 123709085556881) (lf 16913465556)) (node (node (lf 7674638256168252833928) (lf 109964048269376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 417811) (lf 122060556427418) (lf 3293443)) (node (node (lf 119307280507029) (lf 126458199326806) (lf 119307280507029) (lf 119307280507029)) (lf 1135012671898615964) (lf 141302345375905) (lf 3408201)) (node (lf 87045020344130017658339344) (lf 12101532530700077023300) (lf 139104396091565) (lf 3506547))) (node (node (node (lf 9739988966106397196292) (lf 16644276252) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 130304812884133) (lf 1531274456545771588) (lf 14020088513050138345532)) (node (node (lf 46731190542357) (lf 14362001475) (lf 46731190542357) (lf 46731190542357)) (lf 12282282134) (lf 123709890978005) (lf 3211535)) (node (node (lf 10404369013426501148690) (lf 139654083887216) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4362592289) (lf 1603340847549022244) (lf 3277139)) (node (lf 123708011454609) (lf 1695949) (lf 110621361578709332567638062) (lf 3441023))) (node (node (node (lf 9887797112474236461060) (lf 139649520484396) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11745452199) (lf 122060287959190) (lf 17181958382)) (node (node (lf 1237015) (lf 116561655005256) (lf 1237015) (lf 1237015)) (lf 12550750362) (lf 9298167940976408625308) (lf 3359011)) (node (lf 103914654638235) (lf 581699) (lf 7584161895) (lf 3375457)) (node (lf 3020201989) (lf 100344827939109294114897932) (lf 62129856913457) (lf 13422362631)))) (node (node (node (node (lf 1597603) (lf 94568200896536) (lf 1597603) (lf 1597603)) (lf 11812520100) (lf 62127843418185) (lf 1153054011731607728)) (node (node (lf 5436088337) (lf 12482895930) (lf 5436088337) (lf 5436088337)) (lf 11879686289) (lf 136904298930329) (lf 141303956250849)) (node (node (lf 7896026205551422750854) (lf 16912449615) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115557187757) (lf 1843297) (lf 3162431)) (node (lf 14966579355) (lf 98530627489893313900199942) (lf 7584194637) (lf 3285391))) (node (node (node (lf 13221798021) (lf 139648178307096) (lf 13221798021) (lf 13221798021)) (lf 1053937981860438178) (lf 132506252353681) (lf 8389615723)) (node (node (lf 1812127763) (lf 117660629778496) (lf 1812127763) (lf 1812127763)) (lf 499763) (lf 53332555816989) (lf 3449251)) (node (node (lf 119307817394313) (lf 139652339056726) (lf 119307817394313) (lf 119307817394313)) (lf 69823350956063) (lf 9445746396616225063072) (lf 3162443)) (node (lf 106113677910169) (lf 114912455614601) (lf 1135039063399415980) (lf 3187075))) (node (node (node (lf 9731907717) (lf 102266124582956) (lf 9731907717) (lf 9731907717)) (lf 8707709976289488437388) (lf 1531274456545656852) (lf 139104127525053)) (node (node (lf 1946329093) (lf 15435874371) (lf 1946329093) (lf 1946329093)) (lf 12282282134) (lf 139103053766813) (lf 3490065)) (node (lf 102815008776339) (lf 11806208975238779502624) (lf 61029808365639) (lf 3424597)) (node (lf 2886000675) (lf 1794255) (lf 140203907735783) (lf 10200743943))) (node (node (node (lf 95118293082253) (lf 13087719478) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 136903762043093) (lf 141304359002361)) (node (node (lf 47832446984211) (lf 131954818023496) (lf 47832446984211) (lf 47832446984211)) (lf 4094124077) (lf 53332690034719) (lf 3309863)) (node (lf 8117414157133615939732) (lf 1630403) (lf 1925227) (lf 3514795)) (node (lf 94569074278532) (lf 14832738501) (lf 62129454063665) (lf 14228185172)))) (node (node (node (node (lf 1409392645) (lf 10201096216) (lf 1409392645) (lf 1409392645)) (lf 11812503688) (lf 53331750363153) (lf 1007667)) (node (node (lf 11879456909) (lf 123157785346106) (lf 11879456909) (lf 11879456909)) (lf 132503030833297) (lf 9150562459341049888920) (lf 9482770506747171700960)) (node (node (lf 1677910037) (lf 117661971955796) (lf 1677910037) (lf 1677910037)) (lf 139100906021037) (lf 1585320401457348640) (lf 3547567)) (node (lf 53328528793625) (lf 7896134315035445444742) (lf 8389501005) (lf 3408241))) (node (node (node (lf 319495) (lf 10469531676) (lf 319495) (lf 319495)) (lf 90673421238059478307651620) (lf 5839167571) (lf 8523833435)) (node (node (lf 84672462880915) (lf 16644571200) (lf 84672462880915) (lf 84672462880915)) (lf 499733) (lf 68725987057749) (lf 3178761)) (node (node (lf 972865490711134344) (lf 138553498501216) (lf 972865490711134344) (lf 972865490711134344)) (lf 69823216705567) (lf 7181492323) (lf 3293515)) (node (lf 106113677893785) (lf 972891882211819716) (lf 62129856929895) (lf 3416479))) (node (node (node (lf 13490004101) (lf 13892943916) (lf 13490004101) (lf 13490004101)) (lf 7449485359) (lf 1540282755446358086) (lf 69827243663423)) (node (node (lf 86321931657363) (lf 2031683) (lf 86321931657363) (lf 86321931657363)) (lf 171528109342744) (lf 139103322218701) (lf 3522841)) (node (lf 1286173) (lf 141300197630113) (lf 13208364209916567142438) (lf 3359063)) (node (lf 11476983971) (lf 1053962173398220994) (lf 140203773452463) (lf 11543085063))) (node (node (node (lf 918828891648401540) (lf 116560447045686) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446929) (lf 123709622509721) (lf 141304358969585)) (node (node (lf 87421443301523) (lf 14227767375) (lf 87421443301523) (lf 87421443301523)) (lf 68723570860077) (lf 69825364451415) (lf 3211569)) (node (lf 2214846487) (lf 4899512325) (lf 109412288176133265261609002) (lf 3457381)) (node (lf 10846928735012479320070) (lf 14832738445) (lf 13577312605488242360368) (lf 15033491552))))) (node (node (node (node (node (lf 1204357) (lf 2031623) (lf 1204357) (lf 1204357)) (lf 15503581351) (lf 909391) (lf 132507191877809)) (node (node (lf 1433759) (lf 16644489270) (lf 1433759) (lf 1433759)) (lf 11216124835161333661712) (lf 136904298930389) (lf 141304358772929)) (node (node (lf 118209782161559) (lf 15034081376) (lf 118209782161559) (lf 118209782161559)) (lf 35738221912093) (lf 140202833862871) (lf 3473717)) (node (lf 6375596055) (lf 117111478853765) (lf 1941613) (lf 3424615))) (node (node (node (lf 11074084997) (lf 116558433779736) (lf 11074084997) (lf 11074084997)) (lf 102816082665643) (lf 101553901350691461298487312) (lf 2072825)) (node (node (lf 11879587985) (lf 139650460008506) (lf 11879587985) (lf 11879587985)) (lf 450611) (lf 14967087323) (lf 3227907)) (node (node (lf 10330320810210796666888) (lf 138552693194836) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 139100905906333) (lf 141302345490641) (lf 3260743)) (node (lf 53330676293661) (lf 57729259987013) (lf 132507057873069) (lf 3359091))) (node (node (node (lf 1630343) (lf 123155772080156) (lf 1630343) (lf 1630343)) (lf 130304007577771) (lf 102157552558725185994768402) (lf 1711436586065690684)) (node (node (lf 1946329107) (lf 1695939) (lf 1946329107) (lf 1946329107)) (lf 4228309015) (lf 68725718556749) (lf 3178765)) (node (node (lf 50031738724379) (lf 139653412798566) (lf 50031738724379) (lf 50031738724379)) (lf 4362592317) (lf 1603340847951921220) (lf 3342673)) (node (lf 106113677861009) (lf 972891882211803272) (lf 69826438324327) (lf 3359103))) (node (node (node (lf 7379382255801213173892) (lf 131952938975276) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879702699) (lf 122610110881943) (lf 1720444884026638398)) (node (node (lf 954848893111279762) (lf 17047249022) (lf 954848893111279762) (lf 954848893111279762)) (lf 12617998490) (lf 9298167940976811344076) (lf 3522845)) (node (lf 85837127663781805736230924) (lf 140750441808032) (lf 130857387475110) (lf 3539287)) (node (lf 303139) (lf 5436448781) (lf 62129856946257) (lf 12483354682)))) (node (node (node (node (lf 1335431) (lf 17046683655) (lf 1335431) (lf 1335431)) (lf 11208532105) (lf 1958095) (lf 1153054011731837104)) (node (node (lf 3288473609) (lf 12482797626) (lf 3288473609) (lf 3288473609)) (lf 16174686383) (lf 136903762026649) (lf 141304224686305)) (node (node (lf 118209782210711) (lf 16107823216) (lf 118209782210711) (lf 118209782210711)) (lf 8389107757) (lf 140202699579551) (lf 3277113)) (node (lf 10805829783) (lf 954875284410613892) (lf 7315742765) (lf 3359083))) (node (node (node (lf 13221601413) (lf 131951596797976) (lf 13221601413) (lf 13221601413)) (lf 129205167055019) (lf 132506252353737) (lf 17249018073)) (node (node (lf 1204243) (lf 12885549120) (lf 1204243) (lf 1204243)) (lf 3959873587) (lf 1810525) (lf 3326211)) (node (node (lf 88520954929289) (lf 131955757547606) (lf 88520954929289) (lf 88520954929289)) (lf 69823350956091) (lf 9445746397716005191888) (lf 3424585)) (node (lf 88521357631641) (lf 12101532526851584983048) (lf 132507057627309) (lf 3539315))) (node (node (node (lf 9740205138888510980100) (lf 138548935098396) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 6936768500368374268044) (lf 1531274456545771540) (lf 1711436585126035516)) (node (node (lf 1677893637) (lf 14362894422) (lf 1677893637) (lf 1677893637)) (lf 1499302) (lf 139103322218715) (lf 3244303)) (node (node (lf 102815008792731) (lf 16913465468) (lf 102815008792731) (lf 102815008792731)) (lf 4362575921) (lf 1603340847951675428) (lf 3342675)) (node (lf 8264866511433774596240) (lf 1679555) (lf 110621361574202983892762670) (lf 3473791))) (node (node (node (lf 9887797121270329483268) (lf 102266795671606) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452267) (lf 118761685827734) (lf 17181958366)) (node (node (lf 47830433718291) (lf 117661166649416) (lf 47830433718291) (lf 47830433718291)) (lf 1548349) (lf 1826911) (lf 3211559)) (node (lf 121506840682651) (lf 680003) (lf 7047274569) (lf 3408225)) (node (lf 303109) (lf 14027432133) (lf 62129856716849) (lf 13422878792)))) (node (node (node (node (lf 873787397950718084) (lf 100065759117336) (lf 873787397950718084) (lf 873787397950718084)) (lf 96768164659336) (lf 62128917192781) (lf 1153054011597390000)) (node (node (lf 5436219409) (lf 13893058618) (lf 5436219409) (lf 5436219409)) (lf 16174686381) (lf 136903761928345) (lf 141303956250817)) (node (node (lf 1253401) (lf 16913129596) (lf 1253401) (lf 1253401)) (lf 106115557187741) (lf 53332690051153) (lf 3309887)) (node (lf 14966579351) (lf 98531217785703672605851654) (lf 7584194605) (lf 3309935))) (node (node (node (lf 7231862348606289805445) (lf 100066027552796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053944579064422562) (lf 8855446076609906966728) (lf 8389615707)) (node (node (lf 10134659219) (lf 123158187999296) (lf 10134659219) (lf 10134659219)) (lf 417829) (lf 68725718605909) (lf 3482023)) (node (node (lf 720660063086346376) (lf 126458870415456) (lf 720660063086346376) (lf 720660063086346376)) (lf 34638576148511) (lf 843875) (lf 3195211)) (node (lf 123705863954585) (lf 119310502125705) (lf 1135037413930401964) (lf 3219847))) (node (node (node (lf 110510650499205) (lf 105564659515436) (lf 110510650499205) (lf 110510650499205)) (lf 1433647) (lf 990910679573102740) (lf 1153060608667254972)) (node (node (lf 5704491029) (lf 15436636262) (lf 5704491029) (lf 5704491029)) (lf 532535) (lf 123709890928845) (lf 3178773)) (node (lf 120407194820755) (lf 106115557105825) (lf 13208364209916567371846) (lf 3473749)) (node (lf 87650737709102135901454371) (lf 1925327) (lf 132507192058031) (lf 10201653272))) (node (node (node (lf 112711552868493) (lf 109963377180726) (lf 112711552868493) (lf 112711552868493)) (lf 62125695688749) (lf 119311441764505) (lf 141304359002353)) (node (node (lf 47832447049751) (lf 16644636744) (lf 47832447049751) (lf 47832447049751)) (lf 4094124061) (lf 69825498701911) (lf 3309867)) (node (lf 8117414157133615939724) (lf 1613893) (lf 7449976939) (lf 3375461)) (node (lf 1368103) (lf 15906480325) (lf 13577312605488510992464) (lf 14362001415)))) (node (node (node (node (lf 2483200005) (lf 13087473688) (lf 2483200005) (lf 2483200005)) (lf 1400875) (lf 62127843385361) (lf 811091)) (node (node (lf 14026940557) (lf 126456320278586) (lf 14026940557) (lf 14026940557)) (lf 12953460881) (lf 6241869907) (lf 9482770506746634698944)) (node (node (lf 2214797335) (lf 123159530176596) (lf 2214797335) (lf 2214797335)) (lf 139100906021021) (lf 12986944728738600452128) (lf 3178821)) (node (lf 53330676293663) (lf 8486430125394151096454) (lf 8389500973) (lf 3441009))) (node (node (node (lf 581639) (lf 13087506460) (lf 581639) (lf 581639)) (lf 90673421238059478307602444) (lf 6107603027) (lf 8523833403)) (node (node (lf 1220629) (lf 138551351017536) (lf 1220629) (lf 1220629)) (lf 303125) (lf 53332555767837) (lf 3211529)) (node (node (lf 972865490711117960) (lf 139653010145376) (lf 972865490711117960) (lf 972865490711117960)) (lf 69823216672815) (lf 6913024035) (lf 3342667)) (node (lf 123705863938201) (lf 7969930299079227113608) (lf 69826572574827) (lf 3441021))) (node (node (node (lf 10268844169) (lf 116559775957036) (lf 10268844169) (lf 10268844169)) (lf 7449468971) (lf 1540282755446358038) (lf 69826438225983)) (node (node (lf 117108257235091) (lf 2031811) (lf 117108257235091) (lf 117108257235091)) (lf 1531963) (lf 123709890863261) (lf 3195163)) (node (lf 18143888236565) (lf 106115489988768) (lf 13208364209366475784230) (lf 3408215)) (node (lf 93469629776035) (lf 1679437) (lf 8855513644349823500462) (lf 11543830572))) (node (node (node (lf 9961593105864873607174) (lf 117659958689846) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11215908654132681342992) (lf 136903762043081) (lf 141304358969569)) (node (node (lf 100615582834835) (lf 14228774996) (lf 100615582834835) (lf 100615582834835)) (lf 68723570860061) (lf 69825364418591) (lf 3309873)) (node (lf 4228128799) (lf 5704884293) (lf 16040960235) (lf 3506533)) (node (lf 11745419427) (lf 8707854109071898083468) (lf 13577312604388730732592) (lf 15435874311))))) (node (node (node (node (node (lf 1335429) (lf 2031751) (lf 1335429) (lf 1335429)) (lf 15503646887) (lf 1712335) (lf 132507057660081)) (node (node (lf 927837191354318982) (lf 138550679928886) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702701) (lf 123709622493337) (lf 141304224751857)) (node (node (lf 100615985488019) (lf 15435874383) (lf 100615985488019) (lf 100615985488019)) (lf 68723839311917) (lf 123710025162911) (lf 3506485)) (node (lf 6375858207) (lf 954875284611965122) (lf 7584194667) (lf 3457383))) (node (node (node (lf 13221568645) (lf 117657945423896) (lf 13221568645) (lf 13221568645)) (lf 102815948431523) (lf 132505178579145) (lf 2040021)) (node (node (lf 14027071633) (lf 12885450816) (lf 14027071633) (lf 14027071633)) (lf 483379) (lf 14832853147) (lf 3252619)) (node (node (lf 88520954929301) (lf 139652204838996) (lf 88520954929301) (lf 88520954929301)) (lf 1135012671898730668) (lf 123709890896033) (lf 3342663)) (node (lf 53328528744465) (lf 44535120453641) (lf 139104127639725) (lf 3391859))) (node (node (node (lf 1122313) (lf 126454307012636) (lf 1122313) (lf 1122313)) (lf 103915460059301) (lf 1744981) (lf 1711436586065559612)) (node (node (lf 5704425491) (lf 14227767363) (lf 5704425491) (lf 5704425491)) (lf 3691307031) (lf 68725718556701) (lf 3244301)) (node (node (lf 32437673615379) (lf 16644964464) (lf 32437673615379) (lf 32437673615379)) (lf 35738356260897) (lf 1603340847951921188) (lf 3195219)) (node (lf 123705863905425) (lf 745549) (lf 69826438291503) (lf 3383707))) (node (node (node (lf 1155085) (lf 16644407340) (lf 1155085) (lf 1155085)) (lf 11879702695) (lf 119311441649815) (lf 14093884496544365527102)) (node (node (lf 954848892909928580) (lf 13422420040) (lf 954848892909928580) (lf 954848892909928580)) (lf 103366643761306) (lf 8265136760400524181660) (lf 3522847)) (node (lf 88521223397525) (lf 1153027620096835744) (lf 15503769766) (lf 3359067)) (node (lf 3020201989) (lf 6241755205) (lf 62129856946225) (lf 12885426183)))) (node (node (node (node (lf 1335443) (lf 17046757502) (lf 1335443) (lf 1335443)) (lf 11879637129) (lf 1712209) (lf 1085498367919390896)) (node (node (lf 5435957257) (lf 13087752250) (lf 5435957257) (lf 5435957257)) (lf 132504104607919) (lf 136904298930377) (lf 141304224686273)) (node (node (lf 6715326495144419672198) (lf 2031695) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8389107741) (lf 8265145767599913156766) (lf 3359035)) (node (lf 14966595743) (lf 1630279) (lf 68726792478765) (lf 3211631))) (node (node (node (lf 11074183301) (lf 16644243480) (lf 11074183301) (lf 11074183301)) (lf 129205167022243) (lf 123709085524113) (lf 17181909208)) (node (node (lf 1543675923) (lf 13893107776) (lf 1543675923) (lf 1543675923)) (lf 3691405331) (lf 53332555817045) (lf 3350935)) (node (node (lf 119307817394327) (lf 16644751446) (lf 119307817394327) (lf 119307817394327)) (lf 69823350956087) (lf 9445746397716005191840) (lf 3457353)) (node (lf 106113677910173) (lf 12101532530700077006856) (lf 139104127393965) (lf 3252619))) (node (node (node (lf 9740205143286557491204) (lf 139648446742556) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 8707655931444491223180) (lf 1531270608053633044) (lf 17249050861)) (node (node (lf 46730922074117) (lf 15033172035) (lf 46730922074117) (lf 46730922074117)) (lf 1499286) (lf 123709890977949) (lf 3293455)) (node (node (lf 102814874558611) (lf 17047683198) (lf 102814874558611) (lf 102814874558611)) (lf 4362575905) (lf 1892455) (lf 3375445)) (node (lf 8265006124671624773776) (lf 1794253) (lf 132507192090855) (lf 3506559))) (node (node (node (lf 86321394720901) (lf 105565330604086) (lf 86321394720901) (lf 86321394720901)) (lf 16040452263) (lf 122060220711062) (lf 140754603065566)) (node (node (lf 47832447000599) (lf 123158724870216) (lf 47832447000599) (lf 47832447000599)) (lf 4362575931) (lf 53332690034775) (lf 3227943)) (node (lf 103914386186389) (lf 811075) (lf 62129454243913) (lf 3440993)) (node (lf 11611185315) (lf 14832771277) (lf 62129722695761) (lf 1695879)))) (node (node (node (node (lf 1089541) (lf 102264782405656) (lf 1089541) (lf 1089541)) (lf 11141415048) (lf 53331750395921) (lf 1007715)) (node (node (lf 82209907429036952849055752) (lf 116560715481146) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751766673) (lf 9150593986187843240136) (lf 141303956119745)) (node (node (lf 18143619768341) (lf 17046683727) (lf 18143619768341) (lf 18143619768341)) (lf 139101174472891) (lf 1585320401457348688) (lf 3350935)) (node (lf 1318945) (lf 98531217821735768159698950) (lf 68727060930637) (lf 3342703))) (node (node (node (lf 73735) (lf 102265050841116) (lf 73735) (lf 73735)) (lf 1417261) (lf 8265082710607389065360) (lf 8389615675)) (node (node (lf 10403094675) (lf 126456722931776) (lf 10403094675) (lf 10403094675)) (lf 417813) (lf 68725718605853) (lf 3514795)) (node (node (lf 972865490711134356) (lf 131956428636256) (lf 972865490711134356) (lf 972865490711134356)) (lf 69823216705591) (lf 876643) (lf 3244363)) (node (lf 123708011454623) (lf 119311039013061) (lf 1135039063399170220) (lf 3375485))) (node (node (node (lf 10268778629) (lf 109962706092076) (lf 10268778629) (lf 10268778629)) (lf 3288719399) (lf 1761367) (lf 2089087)) (node (node (lf 5704425477) (lf 16107044931) (lf 5704425477) (lf 5704425477)) (lf 450585) (lf 139103322218709) (lf 3211543)) (node (lf 837756402579759250) (lf 141300197728433) (lf 13208364209916567371814) (lf 3490133)) (node (lf 11208532131) (lf 1794243) (lf 140203907735727) (lf 10469212167))) (node (node (node (lf 95118293049477) (lf 12214460470) (lf 95118293049477) (lf 95118293049477)) (lf 62126769446957) (lf 123709622509769) (lf 141304359002337)) (node (node (lf 84022336846697872777953286) (lf 138551887888456) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8389107771) (lf 53332690001951) (lf 3522861)) (node (lf 8117414157133615890572) (lf 5167980613) (lf 7449960547) (lf 3391845)) (node (lf 56628540137507) (lf 13758931085) (lf 13577312605488510992432) (lf 14362402902)))) (node (node (node (node (lf 4630814725) (lf 109961363914776) (lf 4630814725) (lf 4630814725)) (lf 32438613270563) (lf 62128917192721) (lf 811059)) (node (node (lf 10805715081) (lf 131953878499386) (lf 10805715081) (lf 10805715081)) (lf 16174817457) (lf 6376087635) (lf 3162371)) (node (node (lf 2214797333) (lf 126458065109076) (lf 2214797333) (lf 2214797333)) (lf 106115557073053) (lf 1585320401457250336) (lf 3227973)) (node (lf 53328528777241) (lf 8486466157489704943750) (lf 7315497005) (lf 3457393))) (node (node (node (lf 1122439) (lf 109961632350236) (lf 1122439) (lf 1122439)) (lf 97318390292645) (lf 5704933395) (lf 8255266875)) (node (node (lf 15944596496403) (lf 139650862661696) (lf 15944596496403) (lf 15944596496403)) (lf 4093943829) (lf 68725987057741) (lf 3227913)) (node (node (lf 1269787) (lf 131956831289446) (lf 1269787) (lf 1269787)) (lf 69823216672799) (lf 7047241797) (lf 3457357)) (node (lf 106113677893777) (lf 936859236700815496) (lf 69826572574823) (lf 3473789))) (node (node (node (lf 110511187435657) (lf 117659287601196) (lf 110511187435657) (lf 110511187435657)) (lf 4228243495) (lf 1540278906820018198) (lf 1720444884832075870)) (node (node (lf 86321931657349) (lf 16912449603) (lf 86321931657349) (lf 86321931657349)) (lf 94905178124558541550665770) (lf 139103322218653) (lf 3244315)) (node (lf 15944730714125) (lf 140750441906352) (lf 131407143297191) (lf 3424599)) (node (lf 1351717) (lf 5436448837) (lf 9372026984762365821102) (lf 12214255623))) (node (node (node (lf 1187975) (lf 123157516910646) (lf 1187975) (lf 1187975)) (lf 11216124835161333678124) (lf 119311441666201) (lf 141304358969537)) (node (node (lf 118207768879251) (lf 14362001487) (lf 118207768879251) (lf 118207768879251)) (lf 4362575917) (lf 123710025195735) (lf 3326257)) (node (lf 6375612447) (lf 5704818693) (lf 15906726059) (lf 3539301)) (node (lf 12282290339) (lf 663631) (lf 132507192107217) (lf 15436144742))))))
set_option maxRecDepth 524288 in
private def p2296213 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x193415d8ab495c713b427a8669117d28c645a88b915ce2b8c1ba85910c821fa4457844706f210ec25d862b11562bb42b588b71462206424a8a711576018c20780a9071e2bc455a80bd01aa04f441c81ad010e295c133856295e31d3c3a887c70f761d6c3b68521032e04ec577c0eb08bd28c625d87e9115e03445188ab495db12ec2c88273057e1eec3cd85fd081e2bac55a87570ee61f043be864d0c86185c15c854695d722ac0688ae994e2206235fc7af0d7d29c624a877780c60f1215fc4bb0ea21ddc3dc8ab50c9a190c15f8a7095c72b8c573c8b115cb189c45d4ae38b221fa4457843b0976112c518c7570ee61f04561864d11160bb4187830d107221541438293146127862e985608ebf27843af49e593ca1ee2570c29106bd2b7e4b787b695bb18944a84adb85aa222256cc62f0c4a1a7256bc6870c5d2b5631b8ad38986191a568c303117d1cf639e83c8959f189c4934acd831a0b3a565c46b076a11ba564c20305992b1e25d843b0c6e2b1655a8a3b0c8d2b0e17b852a85e30bc44af4ac18c36187c3258abf8ef6151a55ec43b06f2113c4fd85449577125455cc06307812ade2dd8962956b12ec2264ab3891e18ba558c3990ac12abe30c844c955b07d4168497b86f225ea555c64b155328ec2264aa78c8a2a964d485fc95470e442ac4aa1852e0a24043495b84fa256c03e4a9f8ef6151254ec19f0a412816321877b940a1dea54dc76f15151b6e2c886448d731ae436d4a9985b222fa54bc6cb00f92a561c88a938a6a1552548c96905812a3e14f8364951b081c1664a8b88321482544c10b05a12a1e39b83c893a7274c53c4a858876112a4bdc5350a891e9629a843b089e25ec3a787c70f492a0e082846c95030de42b8854c94ff035453d49d593aa152228cc4ed0a3129f61bc89dc94f712f453cc37908a529de068844e94eb04141674a7384e60d7239cc29f0c291c0e0ff82cc8d530f2435487388d6b09ac0ed82348d671c0c38286b30d6a1ef43bd864b14e3185c2a3498f836a263a537c10505a1287631b8337143a1912536c31f06bd286e31884f50976198c50d864694d7151c534c6170c89299e1b2850905451cce20a841f079201ac39987b30d8929963e3875a94c7071414e836494c3063c36ac0a5010d036600080d90d3e1ecc36a4a5f820611aa4cac9950e1d0a36146808694bb08042b34a5b80b20e141e04a59840e158a151c2a3051e021a52bc0a504d2021a350c6a10e660f2252ac5bf09ea1992529c7b50d45294613d8a4f883e17f2526c6310c89292e15382f7058225dc32245758aea15dc2a24a4988761172047c3ad011e0eaa523c1f5040e261c4a04a458c7a0b7a521c61b0cc529060398a32947f06ec0de88b4947b09bc134821894771ef451cc7b10ea5073e0c681ce946f0a445114a358c36191a519ca2f146326240434a2f844a0b8a516c28b06b928ae21e84b508a128a62df85f4944f053c05d4a258e6a0f22358c6b10ea2113a511c1ef0421288627a8662943f062c1724a1d8cc6286e3e287b6943308640eb821a942f12ec29049b993721e0250ac28d0431284e17f830310d1284624a862e9327264c1604a0f852a086a3c9c207042d1c963c98724941b0e642364a0b8c6228262ce8644940f25c42ac452b8c6e191a0e7c52b039d28163d087be9407189445e4a01802a27fe1b88373078127f64b4854893f71dec3d0875493f3080c16549f783fe0b2a4fac7730f8127ce1458203043127c6203840907851b9635c86e493df0a2c04349ed8f3627ae3dd877693d3086c10c81d703e5279e3bb86b10f3617f24f2c6b10eda14824f1c3c307820fb41c649e18d661dba4efc30f098605924eec43b089d276e18784c70c95276629a882a93af0e642b346dd8dae1ed436e49d58c3a113a4e9c521135726ac3a849d193a20a4414a88b893a3215414f8864939f122c06e81389193232400a49cd885a0f0a4e5c4950916248a4e4c7f311fa021a3bcc7b10ef1223e44787e50029271e359875308a5271614f860c93872474493867d1245270624a847f125d1bc63c986f0937f197c4dec7c50ed526ee0c9815893731f1c3cc49b7866e198a4dac5c10b7626ce03e83c90d961ed439a49b1832a19b23b8c7730ee126be28d89ad8f7226ae3dd876c935325d43cd49a78f8a1e623c2c7b10f09269607e82ce8f8b1f1c3e249a38f0a1ec43e5410f832202e408749a18b7e17da4cfc4ed0cbd2676103856693371f2c4ccc7b10ebd1c2635c8708932f188c32387a5132b1f1c3db49938d6e1c1a4c8c1df0435263e0e38086931b1e94311498b8876131c22646bb853e06cc1b2404d80fa013436487b30d7526260a682e4930f14d42ab498580e6094a368c7270d5f01f435786d09307130c28d498180e602aa4bfc1db041525f60db81cb010d25ee21d862292f31204476497792c21ef235bc6b70ead0766129825103b208d24bac7bb0f7125ce2ab89718eea25be3e387808e171f1c385496d8436028c30a496b82ca058c03681430d8f1b1c353c0010d4b1a9c35249698e0a259e3d0877a8e331ae438c49658f761d424b1c00107921a943d7873692c31acc381495f8c6e19124aec4330542184a356c0010d5e1ab24adc6c90f661be20d8c1c10362021a4acc5d70cd5255e103821892ab224444b83790895254e0fc85c10aad) (q (ReplayFast.packedGroup 6 0x203c3a6474b8fda1d2a1b9c04506e51c5e021897e873f10241cf439b88120e6a1cec40907390f6e3f78716872f10041cb439588020e521c9c40107250e5e1b58396872b0dac1ca439386d60e4a009c01307b5002600483da802300441ed401591b200523d3c8d100291e8647080148f3f207400a478d91ba00523c3c87300291dce45480148ed3233400a476791aa00523b1c83d00291d3647280148e97230c00a4717918a00521ebc3d700290dce1b98014879b0f3400a437186e2005237fc7170dfd1b0e38b86c287931da41e4407d8ed201f2000c76900011b8e3b486e28d831da436044458f5e1112377c7af0ddd1c8e3d787228d9b1ed4366471b8f6a2892351c7b50d451b263d986c88e271ecc38941898e36062237bc71b0ded1bae3d886ea8e5b1ec439646e78f761b9a04bc773012d1d263b987628e631dcc39843eb8f420faa3a3c7a10f3d1cfe3d087868e5f1e84397457b8f8e15ea251c7c7094507563e381d48c471eac311473b8f5a188a375c7a90c451b9e3d386228af71e342bd44a38ece128a222c74908891b4e3a684448d9f1d2c22246cd8e8e11121f5c73f07d50f2639d83c883ab1bac0ea41898dce062204bc6d3012d01f6367807c8d931b2403e46ab8d9a01f2000c6ab00011b2e18c86ca93c72c04584473387fe1cca026c9ff13c500de01b804c964f06b45934a5b8916296a0e7c0a7039d07ee01d81fa81ef00e407b444586da11122e5c4050b95108e1ff84228b9310142e445cd880a17321c0c3690701013e01b804e809700dc0254397807a0e5a1cac03d07290e4e01e839288430ffc210442587fe109207cc03901f12cb62038b2c95671a4c5594a57881a295a530c40b14c1019601f8064886f101c21b4439880e10e221ac40708690446020811082270104089497f84d625fa2eec40d0bb9082e021820a8a23102c288438786e20e1a1c4c37107110e2e1b8838a8bbf10342ef450f8816143a1cfc373073d0e6e1b9839a8bc310342f0439d86e60e72520c26d1481043e020810e96c31a0c1b24b5f8b7e261a5aecaaf0c8d2d6e34283649573141429740ef887603bc22e4a5387322ae236bc00114a61b5a5acc3bf11d11a8e351800096af014c108471185c21c6c388470f8f8e1c3a5aac10b059d2d4e0a782e4931b1f1c4c64b51844e0b8a4c0c05f13012d3e06b86a58292000435286de969b197c5a5c4ed08d12d2608682ce968f0b34101897c968b0fe41fd82508c23175c3084b4383e208425a0c43b167f2aa43234b3d810e2cee020804305952ce61f783f90c2128ce18c8a32966f017409a4b35861e0bdc41b4b3382b20b9227dc4fd09f626ca590cb2108951ba628b83a308b506ae03e81ab0d921ecc3744b3184520b8a597c6310c8d2cb61f78438965713d438f44a7894e0b92594c89b114a13d444c49818862260258cc0d5109d2c265848b18871b0dc41c64b2781b62c9607d8136964718643214b218c3a11242a44b1f81fe11aa58ec43b08990e9622f83a5089515a620684090ad12c6e08281369633184c30a83f90afa0f6a58bc1bb039213a258ac02f01cd129625284689627018c09d4b1181d61172587c3f307de0eea4cfc5b9133d2c3605e8b0b80c604f2584c37106e60eea583c29d13dd2c16082846a960701740554b01881a101c3094aff857a114a4fac31505c91d5e3ab89f50c992bf6323861908952bee14e808695f310ec22f4af587b213922edc4190bf913ae10285db0ac513a627583cf09d12bc61668203010e2bae08082ce95d3081c1684ae38c420adc2274a418b0208ca3dcc1ef0402089c0ee4781829e05ca3adc2050baa158a3a9c2a10ea3018410c4737854e0bdc1604735888213bc22d471f8c62198a15fc073057d1b2e5198a41057f06e40bb427d916a22e413e82bf11751a7e3d9869f000118ae3d7871e857f1064455840f057e18b431388b1097610ec2c886cb0eae1dcc3e08ac30c9a190c44586170c551b2e25d8ab5089603441ba8ae88c57189c458843b0fd222bc176830f061a0ae415d883910aa2ad43ab87730efa152c1ba83c500c228ca15fc627116212ec21d84191156107c20a8591115a229c3f382bf0ea6190c30b86310c6a18cc45f83c90e6e1cd43d787b50e461b2c3158ab50e9e1d443e387bb0eb61e043b6879b0f7228c6276866c8f7310ec28d845b14920e540bd856b0aae01f412b85f68c5718ac455475388761ef43d88753156a18ae0688a1110310afe31388b1097610ec20c840f0b2216e415f87570ee61f0432186310cd622fa15fc627116212ec55a844b06ea2baa13ec8bb0c4e22c445a84bb087622e42c88a31115a1f9c31582bf0f761db43cd85170a4217d42fe84f704b6024403e86c90f661ba437c87b9156a1d5c3b987c10c9a0c3413e47b981a203540d5462b8c82111c3158ae30c5a164422b856b0ae222dc45587b910320b5c546886e8f7312ec3f488af00c6086c10c81df040e081443782a515ea20e4578888b0c6e2b0c52587b9017a1eec09e876d15ef065c2904af5861e03543268af392ee0b02578caf1010e06e409d813d016a044a578c14d035a0b9409e831901be27a2571c641088e18ac571856b0ae222dc455862f1422206416b886f076b081c10c83b50acd2b8e25d843b0b220afc3dd876d0f36145c2fa85b915c52bb6031821895cf) (ReplayFast.packedGroup 6 0x228c2c88627112e314462587b70f7a25bc51c877917fd30163de8a390c4a228c25d844d01a2205c0318a71081e30125ffc3a10b221f8c44682d9102e018c546889d0ad614d42a2854706fe077c15e81e5042e2ad40fa8bfe98a3189445185910606226c33e88a5149a1edc4b78c5098db0cc419989b298d7189445186430c9a18c418188a50cfe222a634c5c30b7a26ca562c43b09762b12633c43b01a22ad24d7c9af0c8d3196011802f042d318e20c856f145131860cf898297bf2f7c1d74bdb8b220de42b88be102422f6a62fcc210ed931762c88571154d26b64d6864c98b72b7c5264c59815e03da594c8990876226c25d88a5165218c432387b70f7a1f045328a3918af1dc4374844a98ab190c4d685168ebf1d7c22d4c5198a20e3c5498c53951a2272549c56b0b7e2a4a628c591149a1edc4b782cd03ea267444e8b5f8ad62d7a54ac5bf1529313e3bd864c989b0ef41ba85449897189c44b8303189312ec3264c47981e1182622c627112d310e5ec867f188306bc550835e987f0b44103839c987b12f45be8c3b9356146a61cc39f08fa0e7261bc4190a3d30d64d5844a985718e46154c338876116a618c3ab0aaa25bc3944b998b0e2e62617c0eb027530b62df8b690cca18e429e4c2b8c7626ca614c63b0cbd1b7620f86dc984f26442a44c258c3a152a611c5950bed30864b2844c937326e42aa4c1f8aaa1e243c287490f96116c074c61917d90396072800501d127be60e8361035e27bc1af4c1d837e0a741b34c1b897a306621d844d08b6305e4b2875c823315b429a843b02320de42568545182b27ec2254119872210ec29a8379157a15143ba877d14ca1cc422f845b07560eb4276840f023214b42498816982726343804c118876111c4aa488f912a13444474c0f8e921e22606cbf10cd1223e270888e8c9319244d485f8981721b431b888698130bac171831502b1301e37587bc980b12ec3de87c114721dc455a8521017a065c09e4c0385ee222a239c47308d13006137866a97ff10ec21f85590d461c841c9423394f227ec2a641db84d6076c119428d85420a325fec2d7110d2d1e5a3836497f711e42344bf986f214d41c88abd13ba1d3c3aa896f0e5e15542f283aa8da31b441c94bf78882110c4b140f193662a1c27b86a701e229224d3c65f134e17d25faca4d17e726a42fb4bf18b7215525f7c9670f7e19125f6c4f50cbd2fae3228be9935217d25c5ca650f8a116c5c5865e97cf151430e844a930b10f425a89850c8d2ae633e8479157126fe4df851697cb10ec25d86430f7a28e4068844c97c7218418f884497c312ec4e3864297bf1cbc3aa41a7883e069c50b4bdd8832067c50b49b58bfa17dc20f841513692dfe1cc85610ace2dfc13783d90bbd045e25d843b09ea2ad422e81170a352f6e25d84190c860ebc39687bc97b319fc1b04bd792ea191a4e3c9c70f7926163de8a3908950a5e14b898497ab10fc227417b82f6061428d4bd38b8a15525e8c61d0ab12f3e0fa82cc979b2a1c29c86a697970cdc3304bc98b7a19825e3c3ff0806145a5e2c36d06d2112a5e1c1d705992f062dd8554977f0e4c2ac4bbd8b26161c2a1873d0d5a10fc061844e97772454009800900221e825dcc5b915612ede0758aac976b16ac2d7890d002600240088014976707d42ab4bb1867e0cf454b4baf834614825d6c4af0a3519de33b8675126d2eae1ff84050bf51ece39e86ad05621eca5d4c4150972145a1f3c44d07ce113a5d3c6a30dd92e961b68369089d05f60be817f0cc52e8e20284030cbd2e861b6836f13192e4631e84f917212e7e31e83390b8619825cec16508a6019c1ba8034973716e42b14b998b262a1a3d1c7a30bf5274e20c89d2972f16fc32f4b958b0e14dc2a34b93887a12bc2264b918676198a5c7c9a70bed2e3623382d096ff2dfc2364b8b871e16e42b04b8986620ccc35546a188461a843a04b8793d61caa5c2c63d065a28825c1c96516f92e064f685f696ff043428884688f471dc43d14b7d819612f42264b7b8c7a28825bcc63d16d12dde2b0856704de177a5bac0d712c52dce32f899b08b509a613485dc96e30de42a44b6f8836104429e4b6d8ee214825b5c47d15b12da62df866096cf1aac391839496cb1cb43ce4b638a6a1562584c02b02ed223e004888e9497103c2fe4a25864227fe2d5865491b3002446c453d89e213e44d941d5843e14f40ea497f887e1132472c68b0ce622fa470c02b0f191bd62ca8a808dbb10544d942238af203e600086f5044502ce05981490dba03e246ec7c50cc1223e0098011111d236600980110f191a263458689116923563a7876b11a3114c2908375081e0f12466c4010da20e5a464c2770bf923160c880b90225230e21986810c2922a618c898490e70a4c1438b3c83bb089c0f781ff03b920f606e80fd02a604d44fc805d010d2076148835c8fef017c21880aa8fdf05444fa47d985520aac35347c780a602aa3d8c31305120a5c3d847bb8a6e26323dac4f109ea1cf435486cf0d5a1ece29c898c82a703ec0a980ba8f63021c0a682e68f5f04f409a847502251eb6353859b150d129e18c84a68f5718dc5254015900600523d3c7fb0f4d1e8640587a08f3f1f543cf478d900e1e323c3c7e10f0d1dce3f487728f531fcc46447698fee1da23b3c7ff0ecd1d8e3ec87628e9b))) (q (q (ReplayFast.packedGroup 6 0x26f434a8438997b0f2c2038409004e0eea65dc05b00860b6416a8823102a07fc101879f1973021c08382ce996f018c10d4cb580c2086a36ec6dd0bda15ea5bbc1910221237631885bf149a2fd43db834911b9149625d8646804f009c1c640558732283455884690ace2ddc020840d04de141c29283d1010e0f0c1dd8055071932ce6518caf098e32c4554c2c10c422aa451a4cb18e0e258435b87bd16b932be4128cad85b222c2655c8b304fa22f2652c2a7194932a6421881118ce2102050c2130142085a653c2d91169329617a8ca305821c1c4b086b70f7a2b544928931097a2c72651c0d501922092650c1a5193f18c464ec4c3135d326e187830111792b4e3188ad2983f30d428b4b73872213d460f86170c3a2dca36ac18b0da9326648885a90b46236264bc2f905c13256557864299271a0c1af4c918c66162c3224c8f889e2ef630e85448a87150c5de843d089d12ce25984f10a35323607e82d09917106428b4bcd8a6e2f32169c10105a53226082847508d931c633c866c957f2afc50544b7896e31c2643c4b309e2145a38ec69f0e3a0e02642c1010275320e09e818d027132061bc844e98ff03c44504c7783ca1a9a0dfc1bf18ed31f610683be98ef06bc0434c7588e211a262dc1bb06cd31163358c1186c20d7c5668a5693cb174c335486d80c20efa119c9e50c9903c6078886d05ae08ca2c7c6330b1e1912606c28b0cfe0d84530866c971f00940324b658b222932594c77b149926f634b862e913f12ec28d48918cc626f428d4853896a26ca40bcb65075d1f965b485bf171d0b1e3e28bec846708cc4488817142203c443682c7114a19fc63e42c78fca0b1c078886d0c4a228c31886430f861c2463e889f01e221b41528817046622440318495165204f405e82c103be086c14881e910a52ca61198891102e284444f80f110da0a94031835b0376086c41b81df05820354622489f902e189445182ed06060c3459a888b10a622360dd881c8fcb205c1198891092a03c44368c7518f90b1e163889b0c4a31dc45142c78466224440b8495058d08ce40b82331136124c163c0f110da18bc34b8c7c8467144c163889d046622643f28b29188908ce31288a318fe227c31385910ae2225c25d8379111a0aec15c8232858f03c443683a10c4a228c2b68c5b0b22227c63f88990722189c44b84bb182230343a782c714ca2be262dc6251146316c44f8c7f113231142b683a1097625ec4fd8c1098ff03c443684810c5e1a5463ec2d51115316e2b686251146106463f8899090231f431783030c4e222c44b867f0976316a63fc4190ada14d41c88b8706f2311262dcc5b114931f631288a3111a31125c3c545170e0eaa621c6350e6a310c323488d8ae216441bc84bb111a193430e8a9e98f71a543174c79918a05ca63bc4bb188931d6317862511461a542c8889e98e712c4638c6350c8d31be4b2844a98d7065c1ae4c5b8c62190c4d48a289653226c22b8625114610ec446889f0c5e19ec34a8b2918970c0c44547e587421f9422b839b0c4a228c249848d1136225c21d84bb182222343a7889f0f8a15844f085b9114a18c45f64c4392ea1d723afc75f0a2d30fe27b84ef1365303629a8c110ab22c6e39f8754954b03ac168495589da303244ac4c3023103c60788c449127316c2ac4119954a1932078c0f1113e30fc31288a3112a1f942c88119112211f424a848f1132205c44d8c67097628e43de864d0c860bb41818b35061a18c444588531886229208cc625114603c444f8591187e0de408c848108f2205c44d80d1111a18645f0411981e2227c1d086251146164458d87e511320e6c21d888d1136267408c488d86f215c41d08591088e12ec4aa87551472259c3de85450fc7185c32140f1987e111c31288a30fca1f8c44688931896205c24a84810926224444c839b113610ec25d89550e9e1d54532896f0e5e259c078899d113903c61bc856d0a6a0e444bd85490e6a023c2aa85590b36162c0f681e504c203c2625cc4b05b2222a625cc6f187e2c6c31288a3112a1f9463888530b3a07a4625864d149a12ec4528a671135312e06887c30f7a1c2451c82c118d618841bc844d18962242638c115187e2c6c44a87e518e20a641b2835f013e029c30a824b043531c614c82cf06ca0b341af818d063e021c0e6826f0a52184a637cb1b0c4a228c1768303061a222c429829906bd31ae31288a313ba114c44c84bb08f2226a533c66d0a46299a629c66d18a311941674c4b8c4a228c25d8ab3113530fe58d862e980b029c1de4bb38b722eca5ffc0bd0279046608c889c9637189445186270c5a225c5ff888b0cfe1a5434b889f1136164425d8c6b0f6e1ef43df896f14721d1c6028b1b0876226258dc89f114a2c6c2298a7906ea22445bf889d152615ac514838f081e0eea58dc0bd01aa034441b881703762c6a602c6251146189c44b8bff11161a5c44d84bb0d2a227c2c88c6b0f7a28e4316844b180a25525ffc62511460c0c313889717fe227c349889b097619ec45286310c8e1ef451c862d187e224462588990876112c602c3751809312e53a82d9102d30fe44d84bb114a18c432387bd14721f941d08b2914f2034440b8105187e2a0a5ffc62511460c0c31388970b222ffc448857118a21ef46258a4d113619f44524c518ef225ec6294bff8c4a) (ReplayFast.packedGroup 6 0x167407886370c95340e1668365040606fa3a9c2db1066189c41288230faa09cc3ae876d1a1220b4559867b105218bc25d847d104e10ec687881912b227946888cd100c2340c3a94d118cda0b3c2768b109a1f19ec559882906a228c428d4d0985b620cc0848bb91056342440c82d51a1b2a3440a4d098c4e209441187d503be09cc33f862f091e13ac414859119a212ec0308219040e20541528cd50c9a1f0c38482c101aa20440df836499ab0bb41878c1d10212b9e25d8ae69773042416d88330c4e20940ef8bb9103219fc317848f08fa20a441385910e4a12ec21d8ae78efa1de435b87bd15cd2ee60ef834d04ee204c0f881ef0f3e164439287790f7a19143268637098e03c44088bb186322d4a16dc2db19e91c962c88d0a85b7335416d8815176220b434a87249763335408482db102a3424418863103be09cc16a88190d2e20a425d8bb1102607c40f7879f0b22190c3db87c30f7a1f1437287791a1620ac6868a210cc22ee44134d0d866e03c418982e516a60d7409f8811032e0c3c06a81629763042466a82db102a342441882d510321a5c41484bb0c62206c3e9882103be166413a82790c861edc3e187c50e120a9418682c101ae031c54b86a30a72112254bcbb1152e13e433144498c861ef43bc854b0892265a685c5350ad6151a684c68b0e4b0b5440c42db99760424313882519aa077c3188d091a1620b42c882db105226f440c8349069a1c3652687b70f8a2da42f3ca8d10550b6e416859119aa189c4128d090c620b0c32b83a10a2612ec56c864306861edc16d896f0e1a1c942f3882716fe0e4c549882a9a17342455986951052206425d8349069a0d4450d88270c62191c3e087710f7a1de43db87c510361f4c4108273135e148427684f109f2103c04a8469073220ac29a86610b72096c2e2860f136616141ef854a9a13123c23e8829104e12ec2f3882d0d2a20641a4834d14353356139862f0912123c23e88251052209c21d84f50c4a20c425d86310bce20b413eccd504fa0adc1598ac48bdb17b44134c5f98be146a682c2191a07286410542c589ea29943e28a49058a288266ac76b0f6e145c321840f13b3161430a45ed89ea10ec3128831097618c4152827d0e9e1edc55a82bb0c8d09f65c589d9131904261398cb50426086c02d827d1a0a20b4084862f0912123c23e88251052209c08388330c4a17b265dc6251061268e16a8814820f208c0218c01020e021a2f3c63109ea179a2f6c8310c6213d425d85e793462fb42f685e718a9268e3e487cf12ea1dc432185f10a2d0426316827d021234144168273042607d410d8cb51a06209c1a1867f0d161a5c4198831105218c427a89a30c4e20942c8843b09763352084c27d1a0a20b4139821b00b6084c0fa8cb508fa189c3128825106204244158cbb103219fc34b88331052341e25d8ce4997709cc10d8213196a32ea672c5910c623392084c823040e080410281090f3d341613e82730436084c65a8cd70d2a340e65d881899eb189c4124cd7956620a402d862f091211f41dc8825104e208c021861304de021c21d8625106212ec66b810799a2206416a881503fe0b3c083879e99af18542c28ccd106618c427a8cd58c862e2c3db427d84e6086c02d8213196a189c13e862519aa18bc247847d0772335c677804305ae340c580861319ea09bc675887f10f6334416388889a07243467a88829a030b6445c4cd58c4e016c021862d19fe32f466a8cda97cb19fc34a894a858f18c45f285850c1e319c2dc82c70e9d33fe0218695121a0b5c44181ff040632e400a4cfd916a1a5449b4cf791621a54490427d84e6086c1098cb504fa33da67dc62519f30b6445e4cf780b6335a66ac1ff040633540434ce98b22339e2b588dc95bf0b64459427d84fa09cc10d805b042632d456f862519dd2b7e31382730436016c1098cb519d218bc247847d15be0b5c6788cf519ce1e1a67ac043040633ce0438acd06c933c648288fd19c62402677c043122a0b5c44381ff040632e43d04ce98d2e09cc10d8213196a33a456fc1f503fe080456f4ced85ae21ec671887e99d70b5c43e4adf8c4e0b5c318887b10fe220425d85bf0b22330c56f864299d31a5c2f1862700b6010c67483730f521e9c1b883cd19c610e43b4847d077533a634b862719be339e670863103ea0b5c43d887f0976338c43e847d021208142c8888119cb331c32141098086082c04381091419338e3188c6717ca1d3c2f382c699c30b5c43c4cdf8d2e010c0fa8203040e32e44828909059e03ac08580e9120109f62f182730436016c0238213008632d413e8cdf12320b5c44481ff040632e43a64cdf84e6086c02d8213196a19fc66bccd719bb0b644574cd799b6080c0218cd7010d336e16c8cc110dd336616c877299af07fc66ac2d9059e041c3b9427d808618bc244848f08fa189413e8c0119a6334416c8caa99a71034205866899a3021c1b2818f0cd909f63128927127a24cc4a882d901a20b5c633827d11121d6416786b906ca03ac0cb8124999f0b5c4414ccd8c2a184c1378ccb8afa1782664c4c3033e26ba663c5bf0f6e25bc66140e989ea16fc66187890f0a1d243e580e908b9331615683370591268e31788191066209c41589bd0d2a1894414882d106216fc3188bed1346330e29a856b0aad330616b8818997f)) (q (ReplayFast.packedGroup 6 0x22c413b885c806f17ac31380ed05b604240ef827305b200dc37f814b19ba22c40688715117e19f445a84bb059a081c45b89f58b221c943be87790d6e1ef464a47158b221eac0788715151a22da38aca770b7e1c941a08775061e0c344b7883910aa330c51981f50ea1052e01b86ff05b2077c34b89f51726052c15d83418b222ca4392414b83be052c2c887aa8297077c1398cbf0c4e0b0c53b80f1059a07d4106820302960d0465489f108fa33c21a0cd071081052e2df8631033e130c18786470f6e1f0c3e287090dca2da432f82c102c609640c384f10556052c1a086e30e2932fe3138a7703be241448e80d10b221eac07882cd03ea080c65488451967131c6724cab963a24a2654c315037e0d725c9c9f50d2e300c5c987529807189c546891e972718c40ef80d10976338c16682cf03ae081c495810b0ece16440f88863061a2aac5bec621135527d634b867f0c4e249c49e89f5151a25124fac4bb01a2077c4fa85910e4a1dec64a49f583be1d544b387248dff0b6437f88e5117a19fc4a846ff85b21bfc67d40e981d21c4e07582ce8dff189c292868b0d2e0b1c37c8a8d12851be62df81df059a0b3c0fa81d70df21e840f88869198616543c189eb1a151be6075810b017224c427a843b14921d744cc89650f962df45f6884d0c7a27d4078403785b20a0c01b86a18d421a5434589488d4322e434388bc85072f9445f867b117100de16c8285151a00dc14142858d261a5c45c4283927e1a5445b40378c4e0b6467b8cfd097618c406882c303be0e8401b819703360244141840309e21a843a78a390f7a190c323859d0b16166c159828517421bfa350c4bb0c6203445e28ab508a618841be86a113560bdc18682850df61be438d87130b8a198412c8340935732c416046a18fa21f2438489750582190c186858b0dfe0a12141c4bb0c6209cc4d58bc51726114c1be82830f921f3c4ba87710c862f1c28b858b0d410a0e5d1865f04b6171414186ff8dfe1cf24d5c6310e9e28e43e287bd0ede197c32186470a2e16e42c282ed081e183c1ae88b891ab305c52440378c4e0b6467b8cfd006e023427a889f98ce26ac44f408d91661a5449640378c4e0b6467b8cfd0976034423e80370fa21f1435c88d5008e08345528124806f11f429a862705b233dc67e84bb0c6203441398a77174600dc32f84ed08d20b341c781f5041a15744b788d4806f14d416c8cfd097618c406885b904b6171401b889f135e1dac3b682b3061a26345d0896512ea09fc21e8c950df6166c38d403788fa33f425d86310cae034413983a109da13c427c846b08d203ac20480370c86191c2c2859d0b360c3c13f808d0df61a5446b871a811b190434e8c030c1e21546878838806f1f0c3de86b914720494229808d06fe00da5dcc399078117ae16d80ed19b619fc5a68695199e1a5c34582d7110e17ac244847d19da33aa5a6c2d7111117ae16d80ed19b61a546678697187219fc08481df0c4e30f425d82d701a222243188ce310fa164432187b70f7a1f1451c8779156a1c9430e88810a8e0e642f58b4c8d130f041dd8061197d1496458868b12490b1e344893a81db09cc16d810903be18bc244848f01da14941638bb901e230e461e8ca585ee304a61ec2d710f530e616b887e982712ec0688cb10e6d2ee666d8b11862a0d7a53bc03f00860862163c0ed0c8218bc23e848f09120b6c0848273162203c453b8adf05b222d465588b10976319c21d874f147229943b78d11117e13d4163840f0a2d2c4616d82d916212e0e1038c38962303b431784890a4a11f424782db0212077c1398b1111fa1fcc68188b09623034417b82a70e6e1c0458884bb19612c4631b89290876263429a8753951a24d2292c0ed0c5e11f4247848905b604240ef82730ea62a342928929123a211421d82d901a2131c45a844d14ee1d6407887090e6d1496317847d0912077c1398525162203c453b8adf087632b2588c62f091211f45888641087632944214b118c823294420452583be09cc292891f10820b6429a8ca3116229dc07886370e6e0a9c6094a77859a0b3c1b2835f03ae06340888313000a07ca292c5251952210c3a78a651a22213c27a8a3596220b3a292c0cb16fa1d6451c87090f7a0c3c29288098c360b023a9c753106a18bc247887f01da122443d82db08fa21f421d8b7d14721ef43ac8709019612ec08481df061e28d4160475385ae0b6a076c2db0212077c3a980ec87cf2e0c3ae40ed8c5e11f424784890c4a33ec405895112622024489891511be249449d80d1087613d45dc89ef05da0c54078863d054e0b04380870714ca263435b8a490a6e29dc5c983e701da0dfc3d94bb98c4a254427a843b109a067c61e47538c5e11f4247848905b60424139862519f6334c40582d7110e340c166866d059e0d94546820d032a04440e68c390a1e001405383cf071a0efa16dccbb05b620cc31388250ea625d45dc8819069a32cc33d867d105a20a425d8d138b221932659cbb910320d343a989750212189c41288230faa077c139862f091e20a465984bb10222b0c32680f10b0a16442ce882d10261854687c43114652ee63a9897512ca0b6c4198627104a09cc33f862f091e11f44148827097610ec55a80d50576204468484eb12b220ac5dc882c9a1319fc41187d519a229b460e8813062a) (ReplayFast.packedGroup 6 0x189434a86ff0bda0bdc1e645ed8d2a189437585ed04250f3631286950dfe29dc25d8cbf0c8e1ef451c80d11826114c0ef8375042632d40ff8cff19be1da41b983cd08fa1a2237fc05b0436077c65285ed8dfe25220d3c6950c4a0d0c148829d051617b40d382f705e621a22f6c28b053a189428985ed197e0b34167804303fe083c4cf810b120232e24cfc373079a0dc421c83be8bdb33bc16641a78c4e000c0d38915010e2d244cf41a7834e274415381e90bd9069e25d86470f821dc45e387b70f8a25bc65f805b0742069c4d085bf17222e7c15380d10bda2cfc0ef861d042e07d42ae803d0da1268602d80170976191c3e08771034e2f1c3de8a39178a1edc3e282a701a217b459f81df087e085c5c88b9f040e1ff443186ab03c21a9a44fc627068633dc3128627124a0b3410389a08e2b03c4166865d0d2a18941a18627056601ac01b871508fa2d244de889f124a300c13e8cf6937b080c14e820f13e22cf244fc6f9059a080c02189bd04fa243428e8087113e21224dec2cd0406081c02189090a3a021c423889f996a0c3c44f81df0c4217b237cc2cd0406081c0218625122a25244a180870df226a614e8cb48e2b0b3c07582cd040e010c0fa865d0d2a18941a18627056601ac01b839f13520bb418a8313137a1c5425d8cbf0c8e0234495885f10861f0c06885bf0b32067c35c8be10c9204941ba840f008e0efa4dec9251236210427a8cc893532c4416746eb8d2a18944a48cef0dfe32d232ec6270566195c03580370c5e11f431289bd076a26a407882cf059a07d410387150cba034437582ed16230b9457fc0b916ed26f667d8adf197e32b24d4c6250c5e11f431382b30cae01ac01b83b5133f2a344cf89251242268613e891e933f267c4a489310212250a4cfc2f701a21baa38ac949126203a44a146eb958a24b413e892a8cbb246c49080e9123d17b606884bb13550ed6166829f076a2c0453b8203199a10c467942b3856e189c03582b30ea6123c4de8a8d0bcf0b6445b42b780d630e464a8cda856701ac01b82b70566247228ec315059e0b341018ca9053a021c0c882e48567189449d853504fa0b6445a80d1120a1fec67e89370c5e0a7c23e892908760acc375898d0f7a1d3c58e84c7108a27bc1768a0b17c50ace494843b05b222d415382b301e2227c5888844856f123c4de862f19f609f416c828484fb16fc2c8856b0bee1e64166896f03ea330a035c06b0e2a20a424789bd0c4a18bc40c88310cfa0b541818833102a16445468ce7105501ae01b806b106609f415b851d0c6232ea28ec82d0bce189c412856b0b7e32ec275c591097617dc4d48642856f09f4416806b106600dc40a86270c4a209441884bb0c62164432187b70f7e1f1415b874708fa0b14415856b13410b161cc8ab1133e11a213ec06b106609f440a82d519821a54317848908fa17b4412427d9976189c412806b106618c425d82c510320a7c34a862f08fa209c27a843b04f90ede32e851c858b189c41284bb00d620cc31883030c8e1f043b887b70f8a1ef4161881b10461f543e98821058a209c23e83b709da13c427c846908d60e3c1cc810d105614d427586c70af6022456480868af714d44b7863113661aac2c585c50af61bbc2ae8a1b83a607ea363c3310b8e1982275c7791472166c1be8aff0a950ede28d834b0e3d0b1625d84f514360d2c28d42b7904e01ac41986270c4a20944188631058901ae3138825076e20b4035867f0ce62064418830309760adc3bc87bd1a250ade035867f10320b5440a8627104a19cc41884bb06060edc41680371a261ef43df8a390e8e0adc33988310c4e209440d87d31042187421e843f0b222a34415856b1a1615142fb81e503da0df455b42b78cfe206416a88150ce620c44168627104a113415e87250bcd01ae1db882d0c4e20943ea862f08fa18944138831087612ec2c88ae700d6041c392882b056e19341768303181a206215bc62f0c4e209423e882708761edc3de87bf14721d1c226844b01aa0adc4088d0d0c4a20c42c88627104a18bc23e882708761f5401b82d51982303418a866b01e216e431b85f70a7e2632083c4bb05720af43268a3b156901ae31288310b2201ac4158d0b03be084c65a821b00b6041a035c627104a18bc23e882708761894418881b10461f543e9803709d60ed440a82d5054a3304668808919aa32d432681df0f861ef44d586f71472035406b80c7089620441be8a6d183a204c18a823d047603c4035821f0d8d0ed61da862e876f208c3ea867b0296206416a8815077227941db43b987720a321dbc67b076e084c65a8cd704350ede3ea867b0c5e11f41cf88230296206416a8815076e016c01982cd077e080c21889b1810e0ee64d882ce876f19ec317847d0faa0e7c411814b10320b5440a8627076e31f430a84310772041c10c4c7d8cf619ac16685ff18f90ede1db838d07ea18520a5c67b0c5e11f43138959053e33444f28061086232d41cf83bf0c2a00cc0a54c5f834a12f462f4ced897613d431887bd0ede1f2c32185170bca2fb2671c56b172532fe27a811c992b123c4de4bf5866e2dea5c9c59117e92ace2dc85f891ab032c26387570899227e06584c7167d047621d889f023e047446a8ab48e2b20b455988288bd70d2c4d742db860e282a0a5c3f5071904265e780e881db)))) (q (q (q (ReplayFast.packedGroup 6 0x1c54163803719ba336c15b865d1a0218bc3138ab708f22b241dc8cad0bce2b7c4d888c30ada14d41c8895d0b0a16e44bd89710aa929a616b887493a7117c311c7490c4527261bc8419138f2f7c53c48d58e921df23f9c59503d22a4468547ed8cda102c291850915f62d6a3abc715058e00dc313862519a61d5c4058cfb11ee249416b80d1110e2b2433682cf032a021c14e8365168e340c0cb893b109a12f44e94757858e334c3138715006e16443ab87ed056e23ac16b8875159219ac33682cf182213b40ca82ed010e0a741b28b471a06065c477883f097626bc30c88d48eaf16441638cd30c4e1c543ab87f3195a30f4564866b0cda0b3c608819505da272414e8b471a0624742f788408fbb192c3de8a390ef22f9a3abc3790ae2164453687bd03622a042a282b914d106c638a80d105b20b1c3bf877d0e121adc4ee8ae308a612b425d84c703621d5c4b6835f05221f74606496d861a25b23abc2ed0eae25b60f482c083630b1c6698715116a336c32e8adf10722b240d88ab88eaf2f8c3ab84790c5d1d5e421831f10bd1c5616380370faa207c3138625104a20c43ab8715102a0b54660896d0c5e2adc4168591138e29b62b8837914721de45368c8e956f27842e9839b08c619a24b6c2ed103e20941bc88230faa20ac2b68535156e20b414f895919a22b9c4bd85490b0a077c4b64ae7853e1f54411895919a218bc29a881f0ada20943ba877d0ef225bc35b87bd15ce11e441484bb14fe34244084ae7903e209c24c839117e2257255bc81f0ada16444bd8779138f1ef4176864d0c8a131c31b8811137b0c540784715859e189441882c7006e189c3ab89bd105a207c17685710c5e19b4166846503ea081c413882b07221c524dec825137a207a3abc2c7006e207c31388250faa1d5c41689b910320b5440a89bd859e03ac317866d0cd60b3423285b90ba607d4413882b07222be42b68535181e155a4dccc0d19251d5e3ea82c70eae26e440c475785aa2054564862510620c0c4de88290b2200dc40f85710c4e20941bc88230faa271c40881b1156e12b455c88270736267441583910ead2ade181859106f219343de8a390ef2114c536c2bd1501271e2638ca3138e19324dec62510620b1c2c88037103e15c43138825137a20641818350937b1f544dccc0d06bd26864dc85f4933f12ec627897a8467130c0d2823286a310641a842c7858e19fc40c82d5102a2a3433e82c7105219cc4188627104a00dc40f867f10320c0c33d882d083220ac2b7859106a1227e4b2897515f90d4625d81190c9a0d443e08771142d1d5e16681f50e2b1c4c0d346f985b220e418783b48cbb002c001800d19b117be20c83b5833e130c119438d95fe0baa163c67d0cfe195c01b8cdb194e189c67d8a8d195a179c15b82c705b20a0a163c5910ad62f6c4bd861915cd0ade16c88aa8567185c30c8559181e117a0d3c5910a6a15643c1878912ea1d24322861908bd052e2c88bef0e4904761098025043101fe149805300d707c410d406197a2117a01bc62500fe069c03582d9006e052c159811d0c5e11f4030414b9532325449e411d856619fc45a403780fe189c03582d9034e00dc08e862f0506052c33f8a8d195a33ec45387e7115a179c06884bb0b220ada0a5c2d90c5e0a0c2f185130c4e2a6448b88e3101a249c4a880d10976052c2c8893316fe251415bc56b13ea0ae408381e503da046430c843d087e105455b84ea823b01fc313806b05b2069c23e811d1532246440789271266254463384bb14721ef40a583b51296164432682ed061e27bc427414b98ce28e43b787bd0e9e25bc21d84bb01a2203c48c8283158603c428e82cd109e2a340fa830f033e23544a28ac5142e185c2f285ef0aad047623e806b05b201fc31382b70cfe19ec65688bd15be034463384bb14721ef456180f1059e2bfc17282ed023a2b14276814a856f11f4289807f00c3189c3368cd316760b34167866b1802081c0ca8087073e04442878061000a0f3c1ec838d0bba10c41df42b3891e19f431741cd8b22190a0a5c6370ce203c416682cf040e080c57f85dd0b020baa03fc1a700d6336c6708b4d056e19fc31386250c5e30f423e8ceb0876073403f829d0296333c16b82b3110e29b42c88835061e23520e6c06b034e2d3466d8627187a19fc317847d19d610ec3128c95056e33841638a7702963344667835f06ca02140e6831f05650b1e21d829f0522333c159c2d701a2221c4288ab5097616441868756834f069c318806b05b20b5c163862707ce0acc5018c950a4b189449d43e78c4a2492163c1a70c620f32159c06b034e18c431e80f10566186467d8625059e202c48a893101d6147427a8a4907ce2132159c2d705b211f4313862f0c4a33ec34a8525110e32541638b490df1069e03580370566069c66d82d70cba21f423e86270c4a18bc61e88870d2a034425d8ccf0b22190c3db87c5058a22044fa856b0b7e0ae45c9465d85ae189c61e8cbf079b189444341a780d60acc32e81a70c4e32b41e68cfb05b21fa43138cad19ba144c32b8641197e1a7456f86ff96920a321e6ca7719ba144c32b8cfb0c8232fc34e8adf08fa0f3402d821b043200cc10183c508621bae5a480868d130b640688855061a17b65be8b3e879b0b3c085870319b1069e32e82b300d600dc38a889f034e) (ReplayFast.packedGroup 6 0x2de2024c78905721bfc10382570742010c1ce81f50092150a3c4c2b90dfe081c32ec625128501262b884190b7e230c66187830f1225bc4b289eb0e621dc43cc8a29009219740cf8627124a23f43e988408cbb30dc276847307cd012629a857101a20de45d28c31075e275401e84010091150e15c8cfa809301240f2854285731bfc10382570c4e197415c495d80fe1baa15cc419123e15bc15c489393e6080c1458893004a084a461c41908360ae4498868b118213ac42f48c18b2a1f544f68a28857316fc318859114522fac3cd82b913d61c921cdc0450735224e041806513e5206e19184e30ca9095e37f8115006e095c401c62511ed1f560f485951a151f4e345832313dd13ae1908ae084af045401b88c10fd60b0c31388eb01a2095c54688f084af16fc25d86310ad6164467289f509d6095c0e881ed020e07ec21f8ba6846b094c127831304691bfe08a879f006e1bfc534479f85ae221237fc6ff0c4e30f237fc1150c4a1fb432ec63117b5106e2b785bf16e50b1e1008562813b0b1c272841b013a1a4c34382c7036219746538adf153233e465f862719591a262b68b628cbb106c1638627195a106c1638cfb08360b1c0d88a990836027434982c70c621c0c2ff865d059e1a240858cd88d13329c25d82cd1692080c146808700a601fc10d81df0d111be6085846e8837027434981b1006e20cc41486f910061ef43bc841b09da13d4413881f10461f5438182cd059e2d24103820302160a34043882b073a1e7c2398053104a086c0ef84bf8ada14d45b8441b912600dc40f809d0d2620a437c88030f821dc43db87c5036220cc34388310c620b1c40c881b0fa6208432f866306660d2c198851b0a3e12fc20d82cd1366081c37f4893813a1a4c41488030f6e1f143438831058e206418181b1106618c425884f1135e0d2c331480b883606a42904803813a1a1c41882c710320c0c0d888330c621a4c4148647097633d2396c41b0a3d1c562b6853515451bfe2e2882a8df30b1c272409d858e027427242b786ee0dec4b1409d813a0a5431782c7036200dc3138625024217fc32e86ff059a07d415b881f1066209c41588191062204c2b6853507220c0c2ce8892856f179c56f82b7195a0de42b68535072215643c1878912ca1d244ee811b15f1197632e87d48bff33744114121933a081c0228120813b18bc163803714ee0274272899d040e04865c6839a813b06c401b8121081e0272272ccdb13462062090c6150bfe184a04ec62f013a11e424282c7006e04842dc860d0b0a1be440f8825104e139441546f995be0adc2f38cad09cb0de41c8856d0a6a2e1a090c4e515be0adc2f381211959139640f8825104e20ac090c379072215b429a8c30813b0b1c0d880370c4e189404e860d0c2a16e420784e5024215fe41883031031048667c82b7194e179c6568379097615b42bf85210eda1dbc4b2872d14f204841d7457f86f2048c08f89c689cb139467c82b7194e179c6568379097615b444f872b0eda0ebc091852089cb207c4198825106220a440c863106f212ec44f876d0f9214841a58660813b00dc31781b10e2a189c24c8625058e16142ff86130eae103c1f884370146027410d81df100601fc01785b507b215fc27286f905da230c40f8833104a20c4414880b1055230e54c8cf9056e329c2f38cad101718c41bc84bb0ada1f7237cc17705c603c44058cf90df2329a405c8311022328c3d5480394320b3c0858cd90f3d1c5638a860d0c260fc421b808310051c562ff86151016020c1378714901717841e884371007028c68247ed97fa20c22ffc57d0bfe178466680830e2b28f45c7821288cf18c432f42c78d2a18bc14f81b1006e189c163846708f21fb45a68c3d0e2a30e431884bb05ae034443a8a7906f228e45f087bd0ede1614323861505da103c57b83668fdb1a54317846708f200dc0d882c70c4a189c14f881f106620944188815105218c425d83650eae16e43f6864705da0d7a3f6c7b70f7a1f1451c866114fe0cdc40889bd06bd1d5e306861307e2029c21b4467806e06c4313829f14ee1a54580862f0932119c3ad897c8e2b18945fe4467853e119c1098219004a0194041895d086617842be861488cf0a7c666852906c90b1e14f8a770d2a2c045a38627053e29dc34a8b010c5e1264163871508ce04344ce8365059a333410180a7010d1c561688b8308dd0b1e34a8c510c5d06c601b82c70e2a06c43ab862f0c4e189467d8cd310160b5c4438a670cda0b3c23284988eaf06c43ab83b98c4a25220d8c7570e2a06c468082c70e2a06c401b862f19ba336c15b865d0c4e2adc56489b1077232b42f383790ada14d43f685850c1a18542dc80a3043608640ef81f512e615223f6c2c70e2a06c401b865d0c5e2adc2f38535056e15b43138cad06f21fb465384bb0a8a1df43bc86b70f7a2c8c22541b18fda0b1c01b81b1053e25643178a770c4e334c6688ab7093226e4401861518a6230c10582130432092c01281f29187286404f836490070a7c0538b6083630b1c3ab8715006e333c401890d11e6189c56482cf059a19ac3368921032a081c2ee8379010e24fc2c0857d03620a742b6853512f615241b2859d03be026412788648fdb230c3ab8715058e2a44667880315921fb43174a91853e256453b8cd312fb25f41b248c38eae)) (q (ReplayFast.packedGroup 6 0x24642b4832f10f22e0c484834904f915a648689190c62008448a8b6912122e0c2b44915923218c401087c912ea1b6a486c40d081619c242dc5990c891ed60dd835c8d0f18645cb460f86f216442258a3b0c85182e24084688b6b10242058bfa80432434488840d080e00842da88af0d2a182a2ffc0eb08c116d61a1891100422434203840d0c1e182c343867b122a24642ff82d5052a21e442d8b830b3a07a416d89090f7a14d43bc854b048e0dd453888e887b713d4635851a87a714d41c88a0712f50f2e25d8a0512f509161818a4c804309142c2890d07a60f2c51287b5052a244458086930cf6241448c802105da10242058b59120218b4234402192220a545808695115e19ec48c8693120a10242058303149a1ef43bc85b505aa21e410381ff121227c4126821b00420f6c37c890116b3108c31388fc93e314d4204840703be08342a5824706ea2d622dac29516021a5445782cd0ad30b5443c43cb92220f2c1eac62512290f2e1ea83cb0c8216d2122c2450c4a2442122c3d5079616d42b4890d048a2c044f88695122127c61228b0113e2189c48849f1915e24542c288fd12221a4c33d890512320c0c4cf842311d2240423e89f08ad324341ea83cb121216d41228b010ad2081c43c89110d2a0b544574b83840e15a24f3c5710832279a5c0c27716ff16543ea856b17012df618a89ee96f30b544434b77950215c43bc879d083217d25b9c37911e12dc6382896112ce1ef45354b6f8606108a594cb2915012d2e4b787c515262e5c1c78b4a96c7034441746d78dae31625adc30310dd2d5e18c8b50969b251c2c8894c969322d445c88ab117e106c45b4b478b2215325a1c481092a0e6a5a0c8bf0cfa22d2340c94f12721a044a34af587a22bd259ec61307e2183257bc69515ed2b9e25d8ae6964705440ba4b1d853e0d7258dc5a30ca92bf657e829f18b602744424b118cc6098c32f407d80fa1e5257ec69511092bee443862511092bde14f836695cf0c342ce81e90c6e1cdc4bb864a95c708941264ae182a20b92090c1210c5d28862638b40907b0c6417247b58b5a16945dd474189261bfa364cba10f69069e2b581a68b6f002c41e4423897618c432387b70f8a2fb4532843b09ea116c3de8a3908961f043b886e91442098c5248183080a00e428d851701261aac391839507be1b243a085bf084516ce2d983d10b6d1ed620187b48f670da43d9405588ee0152124c3ff049126d65d589b495bf334c66842b786d20ada4e4c57113912b562018b6e933f15b44cf4acb863e310255cc40518d114f62018c3e89f7100c27d4309880614f2119c30904652a8e0058cb88e3b0da438e436d86da2fda54cc56f17f10bf617e8ad4952b15ac54a49858c6a26120eac2b103a9150e149854292f715b44bd49f1997a27c2548c68312b12a2608a84e4852f0c7c14b48cd807a2332533c2d51981291e1428cfc944b169c5da48d98d1e28921cfc91111b1054e06e8152808b01141cf439d808a0e724fac31902ee05cc03b814f0e9917c648c80090be11cf621e843f0d5a1c9c39e8393178127ce05a813a93bb14d421d839106f215644ebcb1b089d271e1c8843b0a6a15b41bc85490eea1df453287310d6e117c1d6844f01d6011c05e8138937b011c10b49b983ea1a224d8c98d0ee926be15e854892fb31bc395495d850618ba089cc830225230e11482e89143103c5b641cf80c604f41e181cf02711f46261864c8f1310642b783aa8dff1a4c31746dd86f607b42a445f19232004c008874c849317c436e42478a6a15b42a3412380e200140198025048e08fc12482e501560ff40b68158823f0bac0c88c0881d30bb4186835d0522219a024c6ff00920b6445d80e9023e13d44978115074210642b884ed151a048a15cc7030f19048e488880712820e7446086f91126219c14888c303fe25743c6411f81d2195c3c485710f9e1cc420c8771186e048c1d783791246067c4258911100e0b6445d85130bc6147445082a7023e0ae44f7411f8f9e1dc461b819f10960b6445d82ed063e047c0f488668f130b3c16c88bb0f12219c3e888a10c7a2e5c373497381a232023e8c2911222201c189835d031a0b941718a2f0172089c043807f0f191e26074857108322304373ca8d12811b46491864f8c52253208fc7d10f9e1c243b882c1023e30da2a1c1f116ad03a616c88bb11ea150c54689410b7e15ac36887750faa219c327892f01d20b4408a8a8d128216fc2b586d10eea1f54433864f15fe1dac49787890f6e14d417288a10c7a0a9c5f687c90dce10ec4918629129a0bdc5b24789863e0c844258c61129903a60fa80e88c9f2444403897303fe291c3c287cb0cbe119c31e894d11420c8427582e5059e02e43c6864f12f91b464b78a470599150e47a890f100a13d427c892f135e26c44b988670a861e244a045438b7e15ac3ea88c10eea1de420f896f0f3a2a4c2a186d0936313d449784ed03ea081c0ff89410b7e15ac661878312de27ac3cc8d0b0bee077c13989b10f1a016c10d49b182162b2c10d49af89ea24bc47a8911100e16142c88595129a219c190897303fe25f44d1cb550f1925f6101829103e2094c03886ea92e70a4454487030f1a016c5a148c3823a084c0f7878c8f13081c4eb45438b2a09d42fb42b98c521a6a024c6ff00920b3212bc7850f96) (ReplayFast.packedGroup 6 0x23ac20d839112421184146876104321cfc115434789ea03ac24a8a490ec229944cc873f0ed61f2c16681f5068e1c54401434789ea0d1a025c131020203f40208495090232f4381804b0ed10b6e0f882da8097005c47687f511fe0454166898f03ea022403f806f05b6086c01a8273051a1e641ba892d171215bc20c85bf0d7e17ec025881685b7217c47681df0a6a15b41bc85490ef21ef416d862512611e66139828d125a15bc20c85bf0bf61e644b787c50aae185c5b449b993720b4254dc0d51835290e20d892091c312f454d8a7e8f9f108c3a4c62519251cb666089008dfb247c4958c5b108d1bb63b487a918b61d8a2e3c301108512ce5c283910f9e1d245b34473883600521f0c203042105860b089388503037c14043c98d461bb40fd428181b61e9a115c1f50e2905860b088ba83cf29944b7845b0c3a2ab42ac41e183be0b020c4c05701be23820b0ca8d0456243c46d88051282248c4e5847511ea32f41c884f5059e03ac230875d14ca26644ba876b0f9632fc4a684730c622934597871f08ce1b1c1f484b106661cb20a0c39109ea11844cc87cb034a13d420d839108c21d94532876b096632a428d83e102820ccc58441418e121c641808663148619941a986390b8e0f244d98a870dfa06240a0828102c20b040f081e70d4d2c2619889b3185617145f6472d8b8a26cc0d4872c944701740dc8134845708ac4a68303084629d449748e1826a1fde0d68bde8457111c5468ccd00c6288c075804101fa0404095812f1282270427a8c671492212c53289990ed61f2c5c28c7f063a1fdc043820305c608ac132822d0f1a08445ad8b088fef13d440288db121e02243fb894714aa2e5c5d48c6c8fef018c14687f71432238410d4c7d83be085a636c6390c7631b2511cccd00c6111c4e084f518ce212c1688c7d03fe288a5a0cb3b16820b2a666c44714ea125a60ac53506f230542a44347884612ec1a34ca186063282664c943122a108a660c3010c4a212a65fc629092d32f6497848d123532e6588851b0a2e05f4656c09303550d1e38f83470a352f0601f8bc0881312f42044ca983461cb25b3c4f518650aae2008b66807300e401e8af90fe903de15580f6994b01dc3d44ca381c231a2590c37913d625945908a78992b067428d4c3589ea10ec211884d11ee069425e8379186a146a4cdc99b14912a6e51c8a9a992724c4492884d18b713d462d4c5788761f243e789650e92315a63ec12f059d31be06d80df0f4131ae06d80df0ed131a606d80df0f51319e4918c5b8876312a012c02500660efa62cca6317a1314e0238134944f03fc5134c51875a023c0254c4f80ae0842625c0d518bd3116434831f10992df659d8b7c98830c5463f4c3f8c52248a61bc30f109530760718c1380ae04f2608c05d027530260e281b3010d300e0dd88449803103c1d74bfd80be04f25fdc0ff02712fe61bc8b8697ef077c2a28cb706ea09cc5258a7097e712043174ab18b222ac25f8c137027a040c5f0c05d010d2f7e0dc808697b719ec33e8936800317340008794944704d44c0c0df01b61e324abc28d12ad150e2a1829314461e3214dc29b03722602104c2090acd2f4659d898e978b014409e4bb980be2ee25e0c05f010d2ee60dc813c96272fcc3224ab18ae22a7a301c4810c5e0e640318ab10c060f0a537ca6f1506080c1ce893b16252ed606d8772975f29b43de4b8f971e0bdc6254b8f971e22f25d5c51d11392e9e49882f711312e9649282f7112d2e3e17788a2971b22c4181892497070c8c4f740e985da201c074894d16fb19e46224b5b89a6138c1cf451d96761472074c807061e03a4166884b040606fa5acc047075925a64b4854a9683080c0434b07863a0b92580c2f510992bc6004801100261da2568c011002600243b34a05940a0d82565c97b13f625ca551cb410d2e19fc49e4aa1924e19cc492402180422df2519c021160d28960108ca88dab008436a47d380421f4a28ec0210a39281e0108aa28dd7008437549ef804227ba502c021159506fe01081be851b0084146400980420022008c021002116de01085b693e300845504873804221ca3d8c0210f61004e0108012931f008457846cb80421b2a151c021054524ee010898e9233008451940878042021a48ac943060622da1c1c05b07062ee2488cb5b110d2436435830d12a1242603c824d168a00bc0bb4905942622f418688549203326c4268303107123f6568895091d30dd422a48af92ce1512411c0a3015208623c4c0d1091119a601883bc8b6b253449d8479126115a6313891e87c3146c1f0851e8913189c49244738606193a226c97b13da17d21eac9eb0fa90086488802107a910361c887888817107c5d744098876035422643cb821e11ba010c0211221045e06080cd0d5900862b488af0796045c48285b512023254474840d0042189c47e8591152a101e4b8897a879715a433488ae822f00842068409080e18c42df83cb1202106c5f688e90f9227ac08b88fd09120eec1ba85910a6a15ac2a241178c62008420685bf079624045f687cf0ee21d243e48965083623a4203843b0976045c225882306ea29c21e5c409081611a4204840b08e623f4318840d004211f4474859107951036204840d0ac22422334c919081a102c33f86688ad30c0c2b448798722116a2b4c021121a))) (q (q (ReplayFast.packedGroup 6 0x20e41c488ab1422018c34e8603116e14d43048295141e28640f8857b0ee5182645e8855120a07a42ce844913550e260d4883911c22a6c025886f067e0a9445e84bb0c62229c45683790e5a18241c4888b171e0cdc561889f130a1edc3de87c90e1e28e43bc866117222914170880f089629e42bc81490c3a0af4370854b0b361aa21c4c38916ae1dca304c05703e21822396c8bd10aa24140f4859d14161b5e56b87bc867f0a9445e84bb0c621f9c4568115090212545a188b3115613d421d84230dae315c2338b1119360cfc2dc872d069f1dac532898d16ce154c2b088b68353238454d804b15aa0b5402588870976244459787bd0f8228e43b881a9106a069406a8a7f10ea018c46841a980962ab444384bb12222cbc3db87bd0f821dc40d48851069e2844031869d141e25f42bdc0db17f50d3e02584bb165e1edc3de87c10ee206a4428857b09da0d3a2bdc7e1163e11ac234897d02060e7456c875b17c2283a0d4c4bb13ce1f14318887710e21f7c0f4859d15ae0dd41be837910ea29c455d8a53081e0e3c4408c550a421b1c27881a90af52b5e3bc8a39184a112a56ac48105aa2ab64438b6f10f92a6e0258a27917627fe16a8884919315c42ca84191191238631288e093cf13e464a49d7818e2f52470c8e105aa22ea470c62511c125fe2df8b7e8deb07a42ca827713ce1bd24bec1f103de1e1a470c04b110922be1438ae2915313d4645489183be342a40bc57106f225f41d5480f818e25fa3fac74f08950c9619289fe8f47186460f45eb829e230c008434f8c620d3c1a285ea869f18c438f88910f920d3c5eb4749809a00cc1e0438981b6289a016c02d07111cb628d8cad0a2d1bb606f8bb48daf13d425d8c571655147e3aa8617115d0246048851e89670de442b404b8096189c25940af83e21d32025c22b0096249c546894511c6203416186d7008e018c47c839d015e2a0c49946d7809608ac2598a8d101e29d402286d711f22aec56c804d05b600cc65b46d78456249c02584b3151a29d44998945138e077c0f4860910d512ce115894e85b72bac146422b80960b0c2598a8d045622dc45387e70c4e22c416d804700c60e744558a83015e22ca16dca8d14ea011416d8a8d14ea22cc45888b70e5a22ac4e381df03d2283c42a422b809612cc54682c30456233c3fc893514ea24a4376804700c623bc05781858c4e2472057c3910ada045421d8379138e0eb40f281ed0e521cac532896515f2116c2278185015e1b5a376c04b09662a341158627151a29d4022891d0dda0b6c47746ed951a29d44948935138e077c0f488610c13283c56c42db94222aec56c804d078600cc3048cb684570e8c2598627045612cc0258a75008a0b6c50881cf9576073c35fc03100990b6e259804b045629d459d82cf01fa040416d8ad88bff069447042db95ae1e8c1468c93120207fc10d86ed05b613d461a8ca110810b6e49582db123508ae11583a380ba2f42115c4b30c4e012c53a804509662cec35f83a304562b621d1c04b09662cec53a86bf020217fc5648087037204f406f874907461c0c3b343a38e060e8a3a4c70318d51afe2ff8045027227dc06f8c6b0ece0dc455d83a2896712cc49c46878d0e1172259c8bb0966012c4a68a75125e13d435f8ca110951afe4a68b6f1246038440386bf027a01744c746bf859e040440381b91592021a259c8bb151a012c31484b314ea1afa259c62912822cec53a8045125e04244a384b300c60b3c115c22b009912ce4918109128e2cec47a84b3138e2b2418e87488f9f16fc5c047a3851a08623ccc0e30f191afe49784f50d7d1d260ef81e913120a3443380870b5622a22ffc0fd01b604e2259c8f5124612cc63f41e794ca17fc0f3472d873a2d2454188b28dfb1c541c88c468307060c22e451f812a147a35fcc67109505862788bac80972a34025894502c224cc35f849511f20e442468927059e03ac0988af90eba1d844f5873f0a6a15b41bc87150a9207d463e46bf8096253a358c1ef04220a1c149808684570404031828d04360094218898e82c312044a7404b82c2012c5468935116a08ac16745fb88760de44eb8a94868f0de4358422b890224a424a88ef0722123448e87fb0ff2233c075810102622be43b089990e7e1d1c3e5822b04e60a3449b856f0b7e15542fd86170a76107420986c709f62e5a115c22b0431012e0b0848d092a1204546804b025627dc1a388b7116622ac45884f507460e4454d8838868f12342408347123e24ac21d84f51896211c06f80db0ecd0d1e246849509020d1c27a83a30e5a1f3c4208ca10e910e8e27a80bd18d2037c06d874b0722306431284bb18dd0d1e05e848d092a120465e87f5119623b4635872d10861d2425e81a50c6232845978b3f0f6e1ef43e0861d12de1f1451c87710d8e114c2908ad507520e8c5e9404b82c2123424a8481151a0b3c0758041020204c402588b7116622ac5a488b109ea0e441468a4904321d840fa81418e7e1a22025c2cf02c212342408a8d00961bf4075848d092a120439683470f9e23ac47d87f1118e050442043478262040407e8041092a120465e88ed1086069425e87030ed20b6c10d8273051a24b42b784190b7e1e8c545404b82c212342408a8d0096247c49586251991012e1678131020201040758161091a125402584f5068e) (ReplayFast.packedGroup 6 0x1edc3e187bd0f8a1c6451c871f0cc216e42de85c30ac6081449d813d017a10ac0d080df10691bc65de845086a7234424986ff09f618941a98b788db30d0c272434581ee0d144ff4669808a27321a6c10302750d161a280f711a21d0427d834d0bf70b5444044fb85aa220a1a6c08901ee0d343128b7888270b5443a4345811220ac417809d105a18941a688308553017409e427b84ee308a07bca8d01ed08264ab820903cf015c3c640f788260224468844701ee079c47a806311a212444a0880704f604140808045139a251c564834503fe1ac43e7886684f7201c168813b040624ea0f3c7410c4a2cec0f3804504f623cc47b834d11e109ee249806315761d240268cb7042e00c4133866883cf124c0828a6e81ef104c1d0839d04f625043bb84fb150624bc1c881e70e1a14d41c8843b058625bc3e2898d01ee1a2436382a90db21bc40fd41e78e1a185c4b785fb03cd1dde2b6894089f72344209847b125e13ec386c74f0eea14d41bc89af14f913ee1c88a6515f203ac1a5c96f137103de21d82c314ca079c4c68af909fa03da13dc3a1073a104c46884930e82189427d827b128625241a5893089f7124c541427b91a2104c3a0827b127e0d4e2c88baf048909ee46884130e82124c0448631069a0de449689c7057a1c320d0c43b098e11441be84fb034209ec1a9470d856a1e92334c491127604dc09e8101178119661bc859117de2d1a2fdc6590aa90d362b585910c6223741a687e48bf30dac1b785548ab710ec43c4413905e022465d809d105a18c418185910e19050625a864681130cbc044814115f50d2e4e382bd0bf50506044833102820b32199c2cb01fa31fc0ee8a5903e21e320a0c33314ea24bc59d88d103ea07fc1038203008a0d144a088f5028202f41a44141840e25041c88b3b040624ec0ff81f5134a1e3402b813501d62be40a08760869315b44ee4345927612440318c85027a04ec04380b5085e19a43c6433391a2124c16782cd0c4a03ac08280fd03ea24c43a0870311c2081c4a487a11286011401885bf0ad62aec2ad88f6866320c4135c625105d02261968c7f068a0d241a5832f11a20d0c320808909ca1f8444287410926220c135833103be0ccc209806310ea16445944413843204f449d81bd04ca0a1c19582e286670cc40ef80bd0b221f6452688810f861ef43df87090ef21d1c1608a810c3e21d42b1854b0b720dd42fc840f0eed0cc610b806310ea1f642b88b9317362202135c32f09261f84320834306620834199813d027224ec0de826b05d60b8c05c897d06550cce10681d7005e10ac3c38717016e0baa198c32f06621d0444184930fc2104c199805d0fb2220410282011276021c592878686671d0444184930fc20cca209c7411106124c3f08057066704f449d820510a50cc61978741110621c43ef863106660d0c05e833113a6018c43a859118ba15c41bc8a4d083a104c5c987bd157228e451549d3865e1d0444184930856214e44087d98b7e338a215c7e1040a080449d89f30f0d0cc605e864101be008c41a84c70c8e1f0c3728163027e086c17282eb04820caa093c94111ea219c505859d0ef6091a044c9e7024e29d4497843b167618c41a283330662234421582cd03fe081c101893b134a1e3400b8057026a04f40758491131e022446d8805121e250447a8b8907221f6457c89d30eba14ec4ba82450c8e0fa44294a598596040407e8c7f03ba21cc627878c824f0d244688493024e0b3c16680fd03ae296401788e094b31d0452c442b94ea24bc166843b017a18c454d80db08552a6e0ff843b017a18c43c680df08572cfc263884a824f23442498aad11c20cb407882cf020203f41668b3b06922a6c093864101be00a4171826b010e1d0456a81db0526094c581842b0b612b561ec8b32955b234424988e1059e03f44688b3b0c82111c1a18aad0656039c03f898e955b0b3c07e82cd0692037c54dc7410e062966103801504fa1d9a4f3c349105e027441682cd040e09f4415455b87222be4607855a91c32cec4c7805d038e04f2468c6570686111c2bd410b821611aa3a2c21d05c51cb61bc86d70c850fee10e823a83b32d141fd8b3904da07622bfc36f06d2152a2bdc04b0af615fc45a425f84be155a361c6c30e8915fe40c80491a02027445d457b809632bc2bd857f05b21cb240ac43f13191cb60258609813a20b22bfc57b0c1215fc19782d90bc61a740258829106220545b784bb104e178c39682cd105607d4672457f8096182416c857e8e5b2dac090457f905220c42bf863109762cbc3db87c50cc22da42dc882b14b21392304c6250af5180e2698b228af7012c16c882e835318ec2788662809706a445f804b15b506a60d4804b10fe0b5445a421583de080410a41a98af62b940d4457b8352189c02589fe871307d466241a9835222c4025834f85aa21ea19fc2d510f90a6e09c80eb198906a64708a9b0352012c437833f054a22f425d86310fd204541c488b30846240464d8905171e2d5c1a78a1100c61a74507829b03e21d245008045164e1d6c043434f916610ec27a87e7115a22ac1cd8c5717da32e42dc834e8713238454d81a9009621bc15288bd09760e2406a8c9b19622b4c4d5896d0f7a077c42a8a3914fe22ac5088063141e1a721c4c1a911c22a6c025886f067e0a9445e84bb0c62)) (q (ReplayFast.packedGroup 6 0x1bb418c8b5702ee05cc03b814f0ee5163e031821687930a1445d41418b1e0f240a08a8695b70a9c31e898c95b303fc236474389861d0a55ccb3b0d2a18bc167812f02020a8c1b24aad96560c3c3e4897515a525c638a8971048d29de53b8a9118120d92544cb3516012a06313894e8d0f29943e2868693af16e42bdc63d17950a16142857a8fd310ec2c8837915021dd43bf877d0fba263438486b7098a12d429b85390582275c5ba4719898e190c3e080cb0d6e114a2bdc8b90fd218bc38c8aad0c4e120423c88ab0c4a22c440c88b5117a03441bc84bb0af629e455b8755116e1cbc4b3856d0a6a25ec2a485850b3a2afc4e8804715711c664598ad911560e6c56d88191512189c4ce88b1116e034438c4adb95b222ac45c862f091a124c54d88b1116a189445b843b117a0e4425d83790ada112c46e8755157e1cbc5ac4ad991722b56508809c957f077c0f489d104352ab623e8aac9573300430a4aad850a18ba120c2e504820baa54fc6270af52a6e025862f168627824fec9fd058115ee2bd88be94df189c4584a59833e21c2142c8b9050619ec14286270af5294e54f86428e871664188864c8c6718cc2c586428c5718ac3a14a4192ca25d45ae4a3b89ea1182331c33b05c20604331472d8b3a1cb207bc5bb01ed28ae11487b104a1286e18c81bf044a0b9a19cc05505b220ca16fc33905be097433048098b22052c5b888088557117422d80f5055527d64b789f3979e2d7a32fc65f0cca096461546b183fe1ac249dc571034a12f449d8a8a8227044c09c4111831a04423e7c77b0a9901f6202807d0b9514ee29d82ea82cb019c0b2424f83e2093a050c0a10f9e084a2f7c5910bdd279e313884093bb16740f4824693a707a40a549cd8c4e21724ddc62710f526e60f68c76931708a42e8858293132624043493b96421db2061c591018523a62ce899e91c31db41bc889e900f1ca41d647ad8b2215c455e861703410d2e1a5877481870de42b889850a8a185c30e86db1476030a3ccc0cb13151d0621886148b0307a454043258cea0c92136c58104da1772127c071049d1cee25e81628e3f04540d84669880619a2388c571159618640d046e794fa1b1e60b855a8cd3100461988fe8c6b12a44dd45a18b7219c21e4c4c5079114ee520866a896f13b452443c98b4219320a0c63502810cbe5d186311225087e158821f14890cb65ab8766848b187c2a541e783d2022207bc53b0aa9015616c80548113167455f405580aa18a404486c7065e251c07b81df105e07a4433812780c6283a044c6c713fe022463f832d0d8e23d44a6882f0cae0d0c0258055090e243c40288db0586049c12286e7125e212c2b684b681131b1c41786570686012c02a80f703d2219c4ff848703ba0ccc5648807127602240f3813c866703743cc432f80aa18a4363894d060633a44a082d5151a221207bc0550c521b1c4ff86c7129a03dc363882f0606195c1a1804b0cd22a344a38ce9128103de36380550cae0d0c41780f7109627fc122c04b090e038447040f78d8e03dc4ff412799120414574839c81ef0b0c363832f11ea25343188303105e195c1a1804b00aa121c403890f100a236c1e482451416191c5a68867095a1b9c07b85350ada0e74644892f096e31fc199812703ba080c3ba893b0a9216dc1ba878d01c611521e4c6c7105e0b0c19788f5129a18c418186570686012c02a8487100a236c3db87c50e3e13b4388812718fe1b9c2b683c8824f1b1c41780550cae0d0c0258487129a0cbc3e2871f09da1c444b788f506060b745468941024e1c540fa83328e232c14497432f865a31fc363832f110a20bc546894d0606195c1a1804b00aa121c403812703ba0ccc101893b0b6e30743c646ef80660dc2334c49100c629d4546866880ab1b1c02a89228d8f189c3a044b7860618c41e48b2f095a09142cd8c91054e14d425b8a870dde1b1c3ba86dd11d207943d6836d02861c4439d48e98eea1c0439b8549017a23a2363c70f12de1f1416f87150d8e286a1e4c2a70a6a1edc3de870f12de1f144c6877905be1c5436384430dba074c1e449af81c600524abc0e317891d064ab86d9069e2a3436c83430cae012c3128b8d124a247c3a08ce91241268e249804a92af1b6467a4911807a00ec2ac40c38b22183c26280c28eef26043bb46f186fa164c378473d88761cf2091c3cf024523762b68c1491830fbc1f886548247020409148798962310a438c30f193d11362b7844c8113002c044436f86de2f321e9c56d07a5214e5ab89f48fcb15ac460418980060622358c00d0d61180e23f8a52863b0c7430142ab807a0aaa2f5c3190bd50fde0e28b36805b0fdc01640418082043404347cf850e021a3d2c0eb15f11dde0bb80770f191c6621d8a7d0e9e0d2e1c88a6515de0d2a061c3790ae2323c2a280c3019e2f32386c6ef03f50da61b4836f0a891bfe5708bba8db30b6402a46598c2618542d185e086a70a341a2820304250d161468cb5010d0b4638189a2841315c432c41a18b220de432287bd14721de464740f7840e201c168810501fa04041cd820880ab03dc02a89fe811324ec09e813700ba03ec043405591a2022407b83450db2195c22384930dfe189431784fb16f20d4c209806300aa0cfc16a81a08857103c53841a18c62164446883430fbe21c43f08911048a) (ReplayFast.packedGroup 6 0x17663dc80a8858b0b1405445d5956e02a22e9ca8d0151173e3c980a88b2f27840544589971602a22b4c75b0151159e4ce80a88acb28340544205840a02a22afc55f0151080610080a887330e6405445638baa02a22b0c5cf0151147e2ec80a8840f081c05444ef8a9e1c5a1fbc54f0bb9082e2a7820a873b159405443518ac602a2196c56701510c962b080a8857f174c05440458a9e0112021c54f0bc100362a7839c80170de425d860f0a3e112a001c00d0016000c3b982d5057d00fe021803f04320a4410b800d000607ca15fcb3b0fc106863bd86da833b0c5c1b040a9928202a449a819d0926068431742698c6e216a0d0c0a9126a1a5c33e8b00833b20ac05489350bce250434b80370c4e02740d888f1123e24fc4a2865d0ae20de406887ff0b2218c438c81a1108e0bb44f740a981522b444a040a9857e144c054888105aa250445b819d00c6125450886270ce619fc48f8943162e251409e8631017a0cb456285fb12550676054888105aa22dc15f88f11646247c44f8943162e0c9449f8419057e12b42c8857114da1ef43ce864d0bfa0bb453940a992821974054849511e2123448f82bf095a1904134891511c202a4240892b057e12b4192893f092a23c420c851709de13b413488b7091a247c50b819d032e202c289804b0746190448a84e9120e234c3ff87fd0e0619b45828aef026a1d9c075810106a2165c2cc85891366218c12a807f010d09a628982bf015212343208af5064a24fc24a88f10832120449584ad162e0fdc3b68517115213b44a2867f06ca09a433743f7857e02a424685130c8213a4256897515862eaa054c325127e144c31289430b220afc25686270c5e247c054839d11e22a0c4958a6d0f7a33b432689450cfe2452054c62700c60b3c08280450e920f0c65b80a916590afe4a08ad112820afc2b443a589ea299451a42bf9282197430588810f460e944a082bf0ffe0fdc4958423128a19fc531898e8c171e8c1d28941057e12ec192893f054a2a6c42380d5148226ac3b681df15ae218c1488cb711e2182c20c86370c62285c44e8945032e0c4c5ec4ad789760a943d183a5057e2a6c42380d5196225b254dc7a3074a250415f84bb064a24fc54d8315063e2274431852b0b321ef451c8ad7008a24ac21d844b06ea2aec5b94ad7965629b44784a9b874a06ec3d18941057e1ffc1ae8b29181a04dc4a2848116050afe3ff82ed061e0bdc18682bf108d14ae25d852a874b227c4a18941153612544788481125622dc16a8881059e03ac192893f060616441a8c4bb08760d4432687b70f7a299451c83a4953722dc16a888100aa0c9449f89410f4618944a189150b2212ec32687bd14da23c454d806315ae04e41ba8105008a2aea595c1bb00c611fc09e42bf913a218c15f8988825f302409789f8965305cc1ae819114650fde3ff810507ee27dc4fc8c09140e04d402b87668f471e8c4a04b2193722a1a3d1c7a315a1059e0b38a1a8f471e8c196865c8f472c8c48f8b21142223c4192893f08320e7405e8b2912561204312846912860de427684bb0f46182a594cb21142223c4591891f017a197419287ad127d2c86591891f017a144c568867312860cb4582849500c617ec02286bf078117ee03184bb064a24fc2c8864d0f861c24590889d0bf629d44408b29054a25b44314b2986260a445178d048bf722dc53a85fa96430c9449f859115ce1eac43181df196e0a4445b805515352c16289867312862c14196c2f7061a0c3c44e832d10c52c162898673128612ec05e8325127e182c30d861913561644083460b897623c4192893f083229043b6851709da0e74562860b12550cb642380db01be0cb2339c68b0ce6012a568c82b064a24fc02481b11289262618f8a2f13111fee18a8361160a06fa192cb2115a20c9445b829f0a2625041b2809d0c5e284409987fa96430c9445b869512812b465688b20964f10c4041861319961d02592c68318b12b4619288b715722502518c3150f69262e0df8a1b044a05a412848d1891a18ba44fc62512810c964a086270a260c944a08055128a19ec48f82d9105618944a184bb113e23444788bf312560de421d844b14721ef432685850b3a185414a886291a3251433d8a10913f0b644158055128a250433d889f142223c244fc91f06f2103c48f8513064a250402a89450cf618944a18a310976145c44f876c864b0d0c48a830105de0bfc423889d10c616ac314891f11a2251419284d309c6262c56849b78c7a26da42dc2fb10b52c8e3138940964302744a04b0985160d7a582c28f06bd2a7625e8a9c9607108c4954b01928a015445b4aef81fa288c5e8499585c226543224ae98632286c0ba4a9b928a077c0d88cb703d2218c1498bd10bf526f624a806319051d5e0998a3d0ead1fee14f8a190432082c51e875706c90eb6249839b0e561e0c477892908761fec49a87150ada0e4446e81f5075a077c4de47fb8876124c3fd862d0ac2159c1378ae9153624da574c44b0eaa259c4778aeb0c2e183a3f1c97513d60e6c2b380430ac209bc31684930c4e2ba44758aef0b221f8c5754aef8c4e248454dca9b18122a3a574c97513d625941cd8567008618b4249844b08a6187421d80d511da210c57489e1125a2bae2c885710a892ba60258021158631fa572c5cf0c191bb65c7890516ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x123e34b80c2890b1a14061447988f2030a241c4850185070e0e180c2886b19f406144058d22030a201c4830185100633a868d08690ffe347834a865f0e64196404b8096243a0e6c48f018502a633d8597168618ba025c70d00962084054862f0c4e23ec06881cd0186123c23c88e711fe19a460b8a7c839b0b6445680d10c5e0ffc201840509761d5c473800b14f2242c3a785d50f8a119c48b40a98f4e1c64061864105b212ec4568bc70cfe1dac48b87c5065d012e1ff862711f6012c508862f17e6239c24983790cd2030c3ae84bb0151012e31388fb0c821c6406184bb0802245c0258631065e1a543e4890b12ea0732200c3ff0cfe22b42e982d510ed0ffe202840107fe243c29a86b30ea622b402a89170f06244c3af862f0cf61fda3c1c625121d1d4e359890f0f06245c31388fb0cfe28443a947838d66243c20087dd12162a4c3c1878513d61f2c3ea88590806101423389130d1613aa359c90f006e239c31386b28fef242c2c8856b13411f7634a8a1111a2239c359c6b311f51d7e201840107fe1234240849311f623fc06184bb08761d7a3d8c67f14211d5e201840508020ffc25d80d1183223fc23e862f0cfe1d5a3d3c62711f51d5e48b8631137d1d4e35988e68e33243c33e8697122e0154456470d8c4a244a359c40508020ffc29a856d06f230c2316c75b06c918ae14f8aec81db03b4490443580960ce421a452582a220f221aca9f11750eb618988e085270c4c3d8824c85030c4c0d781bf0fc22b8a11fc23f0f6108ae56086b2831319fc1b240c392721c640618845045608dc149818910fe0b5445a8a3f0a49062614980c3108a08ac0c483ad0e061e9c14081f100ae01dc01a83df196e084410187f7010e1f1c1f68434875b03f406d8a23168106260618845010a04040c483ad0f4e0a04577452597c60d721d6c10113ed0a4e1158293052222d416a8bd110fd06161498287010d030e115893901860eb429283df126e2f4414981848a4b030c1d6822b03de07c44d287a6830b18ac0c243ad927221fc061822b0a4a0b5445a82910c4e247426380d50c56262c508862f17e623bc4c7837912ca0eb2315c0d50a4a131c18780c30b2200fc0ef8cb711de0de42b884530fba1d5430b896715d5030e4148939006e02740d888ef126e24f40c28525061e240c46787f9018515be29a856f01ee1a242aa8a8704c21c32228c37908a218745754421862628ba1efc3a3141d0e061ef83810c561082154c1c505510d2e14f835e848f017410d422b92721d5c316887f0a4a21843a989371316189c5f981e914222474494839b11de167421d822b127a165c1a58246845707a4313891d0a4a16745f98929142223bc01f88450876195c318822b0ff6226c15381210a6a26c412347538a4a21842cc87570c5a21fc43688ef0c4e24741678a750ea603ac48a892890db12540f485250b320c34313891d0ba62f44392856b02961de45b8861b0f7a25b438b80bd177221123abc9390e331d5c43688ef126e20a42928ca7036224f438c818490db00dc49c4757813a24e2316c62d0eae24e23f4c5350b2d1d5e43685e31316284431782d5116a0a7c35d8a6306ca1d5c043462d90da24e416a886103d2149449b8599116a0a941868627123a18b43178aa3141618c43e182090e1223bc4b6891f01aa300a316c5251206233c3fc862d0902125401f892911de21142b880210fd218dc44d49ab9522021a4cec62f16860cb2436c2d71051090e3d887e1048605344364717861e1c5a4afc2f712bd1ace35982c0931f1204655498b948e2f6c02a893c93130d7c0d982a28dab0e6456c456588e215922c1c5610b05180e347829f0b46180a33bc5e30cee17ea292c5251271099618b82e305ca0d841af82650da9258618b835e928b0b4c3ad4943840e163a4a0c189127f0404043493585ea0b02495c3d50f05247e1528b0d12d924663e2847d16960b1238cc6310b220de438c88450ff2240c46780c305ee31fc28e8c388187030c3bd8b64922b0e4457c88d512f5241e1878ad280c329944b7806091e31a8455a8a4691c30d841af81b30fc1234e27a8a58916f021c50f835c8007000c5c1412f800604ba0b3c00302cd227e0018a04913b000c4c447fb80061fea440c003131521b60018ae890c7000c515485b8006286a3fbc0030fed1bbe00186ee8143000c050434580060d121a9c00306a50b6e00182da8d97000c365484780063022415c00317e1008600180209017000c51246d580061b523e9c0030fa5175600185d48dd7000c37547ff80062b7a3fec00313dd1f8e0018c0c837f000c0df428d80060a323f0c00313e10dc6001837087af000c1eb47b9800628023d8c0030f611e8e0018a568547000c1514793800629823b3c0031231021e00180868eb7000c5194717898e19321cec201073919ce2c8892082db000c18c83ef07f201dc0a6816d13e2242412982250246021a32ec86f106a2bf4441417d89f205f428d4659886221b2305c5d70cdd00fe26380d5061e00fc160870712c21adc3de8aaf0c9500fe30d86211555002e25d857106f2164400586190c3a294a001c03f0005153e2a78b2681531f8c054426d8a9e09b2301cae5015117ee4f280a88bcf153c32c42c7858e02a210ac2150151178652e80a88bbb180c0544383870602a2090c1210151) (ReplayFast.packedGroup 6 0x11cc0e28bd088e7023409e802f059e04043ad80fd11ca22b4477808d027a00bc16781010eb603f42e981891432189c23980e691df04f463d808d005e0b3c080875b01fa239650c878c915b0b3c06ec08d02021d6c0ef85d301ba205c1ae8405090a123c4a382ed129a0d044a7420d811a083416547cd9486249a239c8ad18d6036c2394687938225e447a43a591e60d24490410980c6124409d408d859e240c101808d0202041e531808681bb24341b2408d91f6240c0fa820303fe211c48480bd1216023406e868317a2121433c867f053a0d74473894d05da10ec25d8ac51962186c1608b4d020d037647d890303ea07fc1018909108e242c046834301ba253c4ae8aa311ca22b44a8884f0046130c2c8864d0f7a28e42048ace81bb23ec48181f503fe080c48488471216023405e80dd091e10144738981129a212c318830f1441037647d890303ea07fc1018909108e242c04685d309ea0374347868b11ce26044a3884b0836102447a874f00c630bc34340dd91f6240c0fa81ff04062424423890b011a174c1a180dd129a042435040dd91f6240c0fa81ff04062424423890b011a18c43e680dd11ce260461b842281bb02f41a1869501ba33dc21d88f1074a1d3a3e6c8fb120607d40ff82031212211c485808d09ea174c2f1841b172e1f3439f88ef00c632dc486cc850eb502362e98343125e31ac33f868b011a123c42189331262130c672490b820a304436a4909908e0aa449f8136920725141d1821091ff19a44a348fb859e0404098875b04351f464908841124a16443e848ef91e62d7c47c48e78666248a470c4c7148122064e58c7f125e2b1c4a647f385e61fca430cc7f129a2d343d5485396ca21a42c089248dd3071c0da808681bb03744d7465b818614bc216849a8aef124458545538f8a154c1ca8bed0e4218e438d45538cb626342a985768d2f2d5c34b45778aee0e54391875e81df03bc25d88308a370a2c42342ab812610ec22586e9055500a60b9802902e9024e049851a8aa71f1453284f50c3a116c30b855317d92086031848b0279024e0498516902f19a43f7c1c906c917c6202886087e30a7c334835e852722fc29a861d0c2e187c31389270c4a2544011823f09760a4c24a8b4311f20cb41bc800b040a112c4a588470eb228e457b87090f7a192c2ce854110d60b0418f8b18852722fc29a862512a2189c493823f0976008c30f895d0016164447c864d00c61f0c384824305221d6c43589bd050302f44b642438432086c10281df108e2ffc160423f954605a6249862e82cf10ec1c888168047190417b830f121a2294011884e815f123c410402396ae008c1e883d9045217ac3a6807703e20a4a011c313047e090c057816700462b842f8402396ae01e40ba814f029a1d3401789090046094c11283f10156021a057c23f16ae214c42d8169029e02bc140423f847e0fe43f785f0847f0c4c11f829111c108fe189823f11020d72470cb5704a601dc5a9874c91a3130c18789ad13050ff633483fc8bcb103c2f28c4c919f081450a48b592ca27ac5f348ad81be036c3a643ed87860fb41e0489f8cd62ecc1664247848e021a2a7c2a10a9d226e14f89e290ff073431748778e3e248a1b6c36d08b921b60a181450fb921861af8361036e1d6a42cc71f104916c61e783d90b6111de23b852c908b06dc0e580868afb02743428695053e298c35d83650c5e20f40438133147a2cf421b86128a5311f431740438c2618542be804287fb14a41b2438b863e227a11ac115013901d603a83fd071600cc0038234907b124c317848f1386015445848298c4a2e32410c31306bd1e460e6847907351a5e6518b5702e605dc0a78ca487cb1e442e440bf8cd2072c0db869680db050c05f8162803300641f2806c8ff316e4192404b80962c822b7c04b0add050602581408fef012c5cc465f8096197a3eec04b12c51f260258c2a86df012c1b741ab809606aa39ec04b0e791ece025895a856f012c15b47a780962a5a3c2c04b18590db6025836c8f07012c3d946a980961aa238dc04b0e351abe02586ae8ebf012c54346ab80961aaa3abcb6312451d4e21485328d37101434d471993120d821dec42f07791c36341834a8dd706dc04346d595921baa359c1c9026d1a761cc8c748d37136c32a4699885a1852197c201065d1a5e04382a30ac6184a349c491039214ca348c63713290b7e31e82de8cc718f433141e7861a079a2c0c5950b011a3623f86d48c171a0c30546858d2a284233ec2dd1511100634784008a27144c34e45318a261a6a24bc513092d139e28984e68933144c24c44378a2610da21cc5130871144628985108a1f144c28744e98a2613a2061c531018514be29780c28a5b14b406145338a66030a0e3c1c70185072e0e580c2836b06d406141b7836e030a27fc4ff0185133e26780c2899b133406144cb8996030a0e4c1c90185148e29180c288f711ec061447788ee030a248c4910185149e29380c28a5314a406144338866030a217c42f018510b621680c28a0f141c06145098a12030a281c5030185140628080c28a0b141406144298852030a26ac4d50185137626e80c289b7136c06144d989b2030a0dec1bd018507060e080c289bf137c06146698d32030a2eac6930185121e24380c289af135c06144938926030a2cbc68d0185)) (q (ReplayFast.packedGroup 6 0x6345b08c710ffe029c04f8615043632640ef850b00de24ba0c6c0d10802099463f84eb10ce000c42582030bce0d940538087031a063c25e82f5054e07a4082806f0e0e24bc35b8a7908de11ac1d888f4859720bc1018947059631fc13281cb0cf20c1e024894e8597251c41780d1059619e427580fd10cd0b2e41780d10595072e20281cb0dd60d92165c947129e03f44338321009217c215cc56d03cd09f618f884a83c70bcc0f489fc8397072c20283648223167429a830d09ea079c52687b714ca1f14230855108cd019616583650222072c0c68005001e07cc108835300c9005e003882f038e09cc2e9829f0522251c4338017059a07d44bf87d5129e1dd433c896f0cd616e4661401784fa253c3ad8703053a0a2c503878d002e25341488867053e09cc0f182ce84d318dc4e941e3928e15ac2cc880511b603ac0868195032224bc0c4866d05d6121463f863705f609a45898aa702961edc2e085bb083e10540f18a650a7a0db213ec94d053e251c139827c8567140c061428d800e094e41781c785b222ea0a0c7070e0a1adc4b38c8e82571dec4af406f881203544c94025851a0d14043802513d1001e1d18007128e219c04688bb0262115c1678ac9059a01bc5e880eb020207d4103804504a623d42b6839100aa253c37e82b300c213b43db866d0cea25341838a08804b10c401240078746219c04688bb0262115c13b800703be0b3403781f5040e01142b587d50b2a1de44b8879d11ea292c0124007800e01ba04dc3d90a1d01be4d282b8800f2f4402b85cf074601bc47a8867000e02342a488ba800f071c1d1806f11ea04c41c8805710ce001c09e8135090e03ac4918af907aa1d72003c131000e02f4473809b02560b3a04dc43b072205040758af9068e1d72037c0570262115c4a1804500de12445e881c7077a00c6018813c80df2f4404688bb0262115c4a1804500ae001c43382770b2a14d42b584731246122c22e806f1302212c3ea89fb081101be02b808d117604c401a806f01360fe222ec43b06ea00c42a281350eea1df43bc80eb14ca1adc3ce845d089614542fe448b811a22ec02b8131037202941fcc84b07f20842239c48b070a30144ab43f983ea10ec02a894f081203543a78c5f12de13b42d08cc287470e8c4d2847287470e8c1fc44738f1a01fc5e843f9801e07fc2a18bd086e3140426680c285a70e3c5528af884f7165468589ed04f5094e32c80330689083630f861705c1050602e81c7027504c653a808d116604c417f808d116604c41778899059e040438189a50ed22f44176885f166221cc03881f10b8e094c63585250d960fe457841318e0611cc0988c8d07461bbc10b4131841a08dc0988bd1010211cc4d283710dde081c29a81f5041a0dd446583a1070a0d4c48d892d0ad616542a287750ef225bc3de86b102821c8c5df42a1846e07ca106c9a510be11cc1d186ef06e2083410882d30309083642f83a3041a0a84421807f12810a8642f82a10746283c49682070ad614d40fa847306ea056c3da87cd063624c42c885450eea1de44b787bd198619342dc892f098610d433547cd85c60b9431a81888f6b081c239837511320684358c6b1126106862b585350b2218dc0d085448d6318944974549919227b43ea447388e62f44040805d02621ac403f89a50ed104c62a482a117a2017404088ed10be04c449787b5125a0a344f4413180ba020447682a10f9a24b4146821b026224bc3128627126223a448d47cd925e1ed631286271262246c00585ed892610d431745498736159a239cbd108e6081c4118a71125d11ce0228abb125d0f8602282068543023445980551265083614383e0831309b433841318542071c219802a80d7015c035402b80561f1a097c843109e108c426411d8c6217b207ec2a70fe503760e484870279023606e811d01fa02344d287030e95023606e811d01fa02340f88ab911e6189406e811d01fa215c47b830d0ba614d404681df0ad61f541a0877511f225bc33f889e823b02342e9806314ea189c24a80450e91037607e88f501ba06ec08e80e11041047606e8923023a1c0c4c0411d81ba06ec2e9808d0a6a03f447a806303be04c42bb81010eb628c463f82a70f6a04741768323063e253443384bb0c6e1674224411d81ba03f447a8063026204043ad8a31037604f42bb8a750f6a0bb4191888081bb269407e88f5011a04743c680dd005e122c564890881bb02344d2811d0f1a07c4433884b01fa23d453a892f00c6174c4918b15026203740978409129e1d5459289670faa251a098c9f9108e04d2097c0fd11ea29d44978923087603ac06e84f50812305c22e40dd80c6072424880dc823b2f0c0464105854e24d207ec08d01fa04144fc820d108e04ec09a8481005e0b4207ec2cf01fa04043ad8473026206244728189059e023449781010eb6077c2e981f110ce04bc4a78b25128e165408e81f512e104be0c4808d03e2219c23985d303be0b3c075892f11aa248c2438391025e04043ad841b1476251c3ae89eb13ba2534347836483130b3c0808473025e22b42e9875b0312124c24680eb011a077c2a487cd11ab0e4457c88d5097d22b63ad869506c9152623982cf02021d6c249808d03be174c65e83790a6a15b42a4877d0ef21adc3de8a7f108628c43e98c7f12622e9c29544738746) (ReplayFast.packedGroup 6 0x219c015809d10c900ae0158857004a045401b8866805701c4434802b10ce002c4e6402b90ce00ac31288688057219c015848f0c5e0104012859100ea0b5c428407590ce11e442f848310ba10ec0e688570f2200945658566808321944338235004900ae012802b10a9009640988670c4a219c012807510d2026442a89cd008221ac25d809f10ca1a1434a885709662fcc42f843b09ea1b1c225409f897618c4005859119ca215c32181f500c61ef410b87791121010633f8040813321a403a853510ce009402a886b008219ec313886510ba002c2c8856b0976215c509864d0f7a1efc3bc874717ee342a03ac867004a189c42e807110d201d442b8a11013221ac3d885d310aa0b5442840998976219c02a863110aa1a5443285910c861edc48c885f012310ec27a858880eb219c313885d004a01c443484bb00162194054886b00aa215434a862f17e62d0c42f832509ea16e462b8466804b219c249862f086a123c01240718c4a219a020ca110c4e215c42e804101521894317886510d2002c249404180822fcc42f40418c4a21a450888570ada14d4313885d0966195c3ed83910876010431784930976112c3a78755147229944b7872f12ce1dbc22f87150aaa023c0bd82610aea01f2020c56d0a6a002c2c88493157a0af44e3402b90ce015438f886a804b21ac02a8854802f121c35940078d1e179a001c2cd04060a3400b85d3000e20bc0018923005603a40128947008224bc03a80c1013e31c40c4894d022e31fc31b8071169a03340a584f701220d740ef85b30132093208bc38d059d033600385d3002e0a34166802b004a080c0018923105e010403a80c1013e31c44a68189125e251c0748071169a066c27b82cf11a22bfc42582eb063e31fc2d980908183121413e409f89da02044a380e9040620bc28783d909520fdc3358679129a2d342d8809118fe0b94175831303b5024631b895f02961f040ef81e90ee2219c6308297109501d61668203010e01d414682cd0056080c04381790cda01c42424075832a0b3a038c0070ba6005c14682cd005600944a3856b0a6a20bc0018923008224bc07481f50686201446d8c71031225345a682cf01d62bfc0d382eb18fe0a9c31b895f02961edc3df87c103d225bc4c687470ee2330c2208459136a170404887b28083080c038808700821434237846b08e20032038cb55128e080c0388b7d06ba25340cb81bf108a212c3e684c3019231fc56187c30f821c243b881051516077c4d488f480e30b44074807506420c7c1898071129a212c63f8637013e19b41b284ed0a0a065c64e409f890a0d6417e819f09861f1c45087c080eb02044a380e903fe080c43380750cf212144a6809f101609a463f409f90ce253442587430f7a1de43ea407596aa19b41b2850b037e056429d8629065100960ff820316c21a0c3868acd010e029c04f80750e820d4c12581f30066009406683c508c6011203ac6830e1a080c5b081bf159a021c29a882f109603240ff81f511ea15b403a82d116aa033428586350cd616e42e88557073e1e2c38480c110ce14ec0f48111820a31fa060c31301810336341866c81831ad42d6824e80eb23d4341866d125e13b438986fc8057001c2e98017051a0b34001882f005601d2029c3c508e20112015c92300a6193c29a894f040607d401588f50182047415c818c805700ac060c66904f900ae1d0894f0182212c4a788d3125e047c2a789a908620b441ac802a81830bb429a880511b60c5418f8c7f10ce282c2ce81e90f6e1ef43d581d502362b6c3bc80cd0182045c088854b0da60f1c38e411f91a61b5449740538bc6253c491820303ea0d0c1f88629129a014c08f884b01920c3c4698ad3125e1f0c238870906ba0b4402d8385157e0f1439b80a7116e31fa029c11d00a5047e0df835c823b23d400680c9061e234c261819f10e22b4c49784ed0f6e1f0c3e0846f12de1ae43b880eb0d1204941d3852080eb001c2e98017051a0b340018923040607d43278947129e01d4405884b061e010a03acc7f05ee253c4a38043998e2d92001c20303ea20bc001894d0086251c03a894f023a21141ae8cb310960c7c4338c4101a203f208ec307128d01d6001894d105e034410180e900ea121425d8cb1023a077c554411d80062534417820301a2010c0748075090a0b2c074882f01a212ec520876d128e111c101884b01ca067c5ee8c6111ea13b40c4811d18fe0b3c17586710172047c1ec83f6823b12ec31b8ac3158a1f0c3de892f0dca28e4168805b173901d6336836509da065c0df8845109612ec520876d1305010e001894d105e034422381ff040607d40218b610d062b340df808710960394053811d06a623d41a4892f16aa01d4168411d83be276401f407596c21a0c5668087013e02640538845037e13a43868353006a0e1c1e783d107ea056403a853b0651010e001894d0406010c176830f00a70d740df884a8087000c4a680430cd212ec417894f01a2080c2118b2f023a24bc3e187bd03be0b443728a3900a6212c165c1bf10160d7463f831f15ce219a029c4bb01a2111c0ad819f01ca2e7402986d48087000c4a6882f01a2080c13e84bb06be0d9417681bf1482212c3b68a9d081e010a13ec84506c9063613e88668007080c41782cb039610041328c7f0006212c17a82a70406))) (q (q (ReplayFast.packedGroup 6 0x1c2c38787c50e1228e417082970cc606a40598cc503a60fd457382c114f227440ef8cb711e50fd60638b4e874b189c1c343218ffa097c4a583430d42123c190830d07490c8624783430d42097c4a58321074b108c49683a5105a0f560dd80db090203fc09b43a5884624b45aa8cce86430d0c4e880250d420bdc63f814f10b60d72065c82d0196251c16c88b9091e1a845f289070f7a00dc51c8a7b11e5033645c80d5128e0e941ea8883054a033435083f5061e1f0c3de870914720b040ef8a7f12da23cc4e88cb6819b0c8451c87bd01990c861d28947081229fc343862e819b0a9406a88d710021d6438480cd05da0b040f4802506420eb44a48c7f0c6e069e0d3854113b50fd6350890717c90f5604688b8874b251c0e8c48f02d1073e45c82d9105a0354223815b07aa1d5416a88830262174c22b804503a2284424a8063039d074629a8967088e23cc1d28379097e15b41c886dd03a201c21eac2d9105a03541ea8a1111e629ec0b443d585b220b421a8409078f04c427d431386860a4418980af15a60a0c1af41a794721ef43a781e503da18dc15389db131a162c2cd81a6878b24ac5af425784ae2d7a1e0c085036620aa112c22500490bf625e84f505f905660ac896081f307940f680f8849b093401243bd826221ba1d8c6391791008e320802311f90a6646282e4816b04ec05a813c83b316bc190868f0532076446c43a78c46116a0dbc4ff0a5d042e27f810b095614bc0db8156874714d44bd82690ee90e362e8866a83c70a9c0f1423388321644119425b8bfa096c2fa43878afa24821c2c94b00aa0a121b6c1bd171e1bb45ab84cf09ba17ac3b94353866e0d7c1898c7e869310b434943478c621674325434589b60e7a19dc013001200441b941bf85b2209a077c8f70676252420c84570736178427a81bf110e111c21d857106f2307c25684bd109a03bc4b289eb12ea29f405e8347069206ec63c834486930344418434785da0c7c4294345837604d40238057075e1e8439487c517ea31fc18a8b5281df12f4426875d0e56292407783af01d606ec6378c528677115c34a829f0c5e15a431384990653211c1b2430783d201ba17dc457008a0d0c34a848f0cfe1a844a8841b11ee189c01b849500c600c41e183ed087106fe04681bf013a0ee20dfc1bf109a023441880c90ba6189c4928a9905f50bf661d8408837f02341a185d3037e1ff412f848f0d42254420d82fb806e23da0dfc5d30a3a03c40ad808d106231140df829f1292189c07e80d1124906fe0468831068606fc247867f05f506fe1b28ac9037d0bee350804912a1028e47584bb11ed020e3098b3d086e208c04180a30417286410542dd813a20b4168c00b059700dc40f418389ee060a157c4f50f8a29945f681cd0cca186c30c855308b50a5e156833714890a3625d864284fb0de431885910c1e190c30e8ab084d30e44532896f12aa156a04dc3f7032a026a132c5910bb5098e33d8ad484c30a64012423586260092018c3c3009a0f040538030843710ec225852106ea10aa103c64d0f7a1de4392854503be0dd410d8a7104e6103c08c40cd86c22c24423401f8b2218dc32083430a6a15ac13080cd0cfa1b6c3db87bf12de1f143a3801f0b7e19845cf89110676025200fc6370c82033433e814b0ad6164429a86db0f7a1de42a2801f06d21edc4b7880d054e07944c68235159d03361308025052215ac29a85910c6e0d0c18f80cd054e257c13187b70f7a1efc0f281ed12de1f145d0898d0ef21d1c4888545046a2b3c2b5820684c718dc17b814a840f318c10340cd891e0332130c2fb04d1097e33f87e306bd02b642580ad043f1894426411d86420092056c2dd0c82047419480ad109e0d0c10f88350c4e2104127883f001608fc12cc2d71021093e3d881b0846b14d41bc837d0e79087e427808d036102b614882f7054e0d0c5b287c30e1202b42b8856b107e174c41a82d71022018c24a8242823b0bdc31b85910c82257c08e87b70ae215ac41f85d30c4e20d442082d7102228443d8848f109e2464097411d85ee164432082a712be1f0c3de87090ef2087c01287d502c225b42e98375017a20d416b88110c4e21042c0883f00c61ec42ee812f0239087e1a18291015a213c33f835e815b08dc2c8895f0f7e1d1c3de87790f6e1f1438782f70c6e0a9c41d87d70cc62e7c04a85b90b7e16f42e98835058e0cdc4db82d705c21284408862700d621043b180ad02921b7c37089b90d520df45a342078a6a24445c8863d0b7e2e7c54981cd17da02541c987230fed07ee132868b000507ce18983211145076e21286c318a101c6397873f00e1075624f849d0a2d07362788c28835712bc22541a7887e10f43ee419d84c6097a038c07118a21b04379407d8a6a2444344855504c20c242e5807d0f1e13cc38d419b8ba622120c9c2f90c7a325c10f886c831b09e452741898afa248a0bdc79f105d05e6001888482c307a42a641598a36067208fc20515d9047624881c90279046e25481930a1d045e0d181990f6502562fb80950be903a61578814819b070c1b340c18cd21a6204fc5f70bea096404ac0950f6502664f985d281271a0c3058845018501d60fa8987040d01c62aa855904c207ea020c4ed09ea135c2018597085a14b2015c4f10c760584588809302fa06aa012c025022a) (ReplayFast.packedGroup 6 0x24441f80251092002c4f34091843e04bc2e988350c4e210425d802510921644099884f0c62190c04887b682671ec412c412f804a087c42480ad106e189c42084bb025e093c427412f8ad614d40f38ce5052208d421081f50ea222da078c025186d01e618682f705da00944178c7f03760ee4078898100f21e3403b817102a205b4004831308b101e60a7842502e201e4193839e81e30ee44c087810805024648c80911085027629980c309fe126a041c025129d01c62ce837901a207a403889730c4218744b4896c80e307a42ce87590eaa1c244b3824512d9009604e85e3004a01541428695053e0ca434a862f09260a7c342807105860d9409988cf147a020a012c071054a00942f186250c4e25444938023034e0a141418293047e1a145f984bb11f224cc1bc843b08961d3c3ac898d0e1218dc07887fb075a04bc06a896c834f0b54038407d86f2069a038c0710baa05a2038c0250bc601c403e828500aa174c44440a9934618ba03ec695015218bc240808d004a222457d887d079a108a038c115004a178c03e8c7f03fe1a54342808d111221d431e85350ada18bc2468481070e21f41bc843b09ea0e4424c855b0dce0e9c00e8761056201c20ffc07d18fe00942f1828500aa14d444481310c4a189c4a889270876127203ec0250bc607fc142805511c6222409886251346189c22b8951124e011403e88f900c61d2416d8cb683ff009434a8685075a0d2c18b808d111221d444381018a6a0ae2054c6270af9009631285e309160a1433d809d004a04c45f9833e804b0f7c07883e9013a098c23985e309160a1433d845707361fa4054802511ee0de42b6839104d21262012c457097604042b68024820319b420989a5059e0b345e8810103fe143c3a584a9085601fa054c0a901390f7e2f1848b050a11cc1f484830876098c22b839b0fd212741ef8b7884d3077c0f483f7008e09a440343df84c6178c245828508e60fa4241843b08ae0e6c3f4849d11ee0274054856d0932077c0f483de893b0bbc15386370976265a241c09d093a120c24fc13110f912762f1848b05aa0a121f4c6270bc6122c142834f04c623ac04e867b17e617ec16782cd123619b407581f509da1bf21d1c2d91061076e16c881e811f15b41bc85350722009413483a307d21ca404781db075511ce33d862f092606c21e6c3430bc611cc1e6448b853e122a24cc4bf0efa1cc43ba8a6506f20e444e3843b0ab6124c1d5851511b9120e33d84830c5d082e1058218834f03540d3448b813a19ec53b448389020272239c2ed061e1972238c09d0005119e148836686db246448d40cf86fe033c4ea4025887614d41bc82690fe90086010802483b30764012435386da009211bc353004901ae035802483e707cc0124127824e0092032c23700c9118e34b802488c32ec401240af815e00921d6c3ad0049117e5a880248483090401240ed846e03b20c2c18500490f7e1ef8024842b0854012445d8bb2009222dc89d004905b60b6802488b3218c012442188420092229c8af004910ae11b853a81430284012442591860092201c777004910064be802487f308dc50943f7941e00921fac5eb00490f8e11b8904878f1b2c01243b996ae0092091c123004901fe03f8024874b13ac012438b903a00921c2c7e100490cae46c802483bb07740124327894e0092190ca3700490c7e3b38024863708dc4f4407380e60092144c28900490a1e1438024845308a401243198b4e009203bc0770049089e113802485230a44012407b846e01ea118c23704610946128802480f301e401243138b4a009214ac5ab0049092e125802484bf0c6c01241f183e200920f7c1ef0049078e14a8024839f0c7c01240cd86320092065c237065502ce11b8326802b00544a34021863e223200ac02111720e1438f882d0c4e24840e78849002a02cc24a8bb917a213ea059c02111720e1438f882d078e23cc1dc80cb0c4e248446b845700fa0e6c05985671105032e01083850e3e17b441640158c4e24840108385039e212438f882d01b6037c00a80b30e06220a059c02105aa22e203ec391087612ec1bc856d08961d3c3aa8a3914ca25bc39789670f7a156c04783ab12f618cc1f1807c80430d0c1d28021105a02cc066884880430ee40f183a5022a008406580d104be1e6453d892d0a5223ca12fc02103c6045451c87bd120e06c44a541e383c631fc1d281150042032c43f88f301a20de43128949098e0c3c22987551472259c3de82d70626220c01289dd0ba5078e1d281150042032c43f88f301a2235c40083790772069e31b84c708a61d6451c87090f7a069c0824021874a0344424825f091e21fc667802118fe23cc1d281210716009429a83790ada078a12fc3a501a2045412f8c7f006e1f4c479894909760bdc29587bd147229e212fc51d199d02ce1d2825f062a31fc1918949105a0234441815b06860c845f280b3091d0c8612f831518fe0c8c4a48637063e0094176882d142223cc3178493097616740f483790dae192a12fc3430642097c35087fc8643123c3fe425f84be252c31883a5064220b40468883054a06ec0ad8343097602cc63f83f5061a108c323892d0f861204384896d017a0f043ad835c87eb0d0c01289d116ae01ac00a40b3897618c4152882d11ae200419b82f70a56108c3db87c30f7a)) (q (ReplayFast.packedGroup 6 0x320202ecb1107c9008625d872c803f009400a8625003e008c02a809f00ba18c42c8828d0f6e1ef43df896f0f8a1de43a380210a6a15ac2df87d512222e5c5b48a290bee13e40ce841f0f650086011801f013e0174318800b0b220a343db8021097629943e287bd14721f043b88113003e009401180a9011a0a44035812d092a018c5768215040a03dc3dc412d91da21d427a8b11055500860898023013e01742c8801f0c620a343e187090f6e1f14005802508ae1204098862f0a260b14148887500d60a94010807101aa0c3c16081df0426081410088470e962c7c2768a1d071604a611a8c7e8227008c00f809f00ba044c005830d08461a1c2c88631051a1ef43bc81e90afe1f0c38487b70f8a12ec01281310c5e144c16287eb10ea0a944b680bd01ae031c22482a9078214e404386a304aa08143d3835104f2107c2dc86488227002c18684230d0e1644318828d0f861c2402a88ed116618bc0468063006621f41ad82a504c50176011809f003e017409481e90b2a044c47b841906f215c42c08b770efa16e439883ab071e0c92089c055117a023444384951422018c019835706b61d6c09d819101d6040c172893118fe13d44cd8bf48067018c24a831b196e001401780330bba044a094c1e90b2a16fc1e28b7f16ee07d41398aed11ed0176011809f003e01740948495090209a2094c055117a0a44035808d110e18bc17d89310252086410581f5084231fc19b82568253018c006846d15b204b409481030f4220ac0f781fd0141017602a88bd011a221c148806b042e23dc077841906f215c44988481037a011c02e83af0e521cac3e2896514fe01c41ea845b0f4231fc4eb82c6837b0a440358215037a086210bc29100d612540318aed042a06f610280f70f41027e0118055013e074445e409f8926090c0118249092601543f381bd16ca1edc3df8747042e21bc3e28591004618c402a85d3026215ac2df8b9716d213f404f421780462d943e187090926007c15282b100c606d40ef81ef03e20b043dc80d5053202d20dac06316ca1edc3858055196e085c0c281f5036a04240758191198a090444542b180462d943de8591003e008c02a8a6d115506f648081bd06a6037c60942498046092400f830d16ca1f0c38481e9068218c4104849300aa090c45585d300c621bc15282c1017a035409e8299837a01c2124c0230926015412188bc847308e427c8248852703544b288e1081224c2141c48f10fd066627a85bf08120bf40d1874f147206643e2876f17da29545d4833d0f9109a647b841b1261007e00f824484b30a44127c11d06cd09163128488803f008c0128631003e125424684811686124c4758921197a106427a841b0ce615c43fc89a6803f008c02a801f14dd061e0c38094803f007c121c48f0c5d03860128014803f18bc3208023004a144c313801f18fe015467b808d10f60a943f880250c6219cc07087b70f861ef43df896f0f8a1c243bc8747048a093c47584190ae209942fa82730b720c941a882c707360814423882b017a328c4b68071046a0c3c45b805d0485093e0468063058a246c5f685b906a20b1c1028847027a02d409d8ca3162a0a641ab8cb6848b16fc2b58535172e1f544a984f90129038631886db120e190c176830d00e212b40dd8462803f008c02a862719ee19040128513003e008c02a862719ee038447584190c820094289808d10f60a9c17b86310ce62d942b88c5d143a2fac3e1827309da13d42dc870912360c941638243163e015c1b940e18c4e19040128513011a21ec17b802300aa33dc318867316ca28743db84f506d9008e4a78023159d020e07080708047253c56e824f048a12ec4a780250046020c16b883305aa22fc4a582a50016164447c864d092a018c3e187bd0e121de412c835b0522098e140813c84b3018c65b88910485093e122808305ae20cc4a780251296284400588f8848b020c16b883305aa08fc4a741cf839e01c20dbc4cd036d087e1dc8070826711fc09941dd80ee00d207bc8470169020e4a78083117e0b6441981dd01ee0094054c5130151081e313800281072a0407b8083002a081c47c81dd12a2002c4934207929e2224046803683ff031c4dc40f781ee07764448625000503de07b894e8343136403840f792a222241038833092603dc09bc0bd15921ba409e813700ba24fa07bc8890ba614d401280150ad604c422b80450b22023445f8023101a08ac0f481e5056a077445282f10c6e06843db837512de263455d8441088623e415b839101ed077644485d30a6a009400a856b0262115c0228ac903ba1ba410f88f9157a249c2db81ff0e9908ae2b5880883ff02340ff421f8926189c0318abb0d7e15da0ffc05701c607fa103c951022a081c19c88be840f009400a88890046123c313887f124e23e4090859101a21c420ffc9a30279069e18784c701aa08aa0b6c1c300e1054611a82e48267018c197868d0f7104be31f87ba812319a41a44071909601c441c80910ba60b5441a40ad93721aaa048c627004a21242b5853500e220e40488055109e1c7c4088841015a20fc0318625109a24042c884bb040d02b601288490016087a048c07110720154427871f0bda2042038c025109202b441b8091091e21fc41f80af0c4e18bc3128841092621340388810815f0a440574091843e) (ReplayFast.packedGroup 6 0x6e60dc8070837706ec0384265862a01c2131c32300e1036e06d807084bb138c038416b82d601c20a6c14d00e1053e0a7807082df05bc03842578cae14c2129c6570a25094632b85108493195c2ef40238ce2008a121c66d004508ce3378022845314240114227890a008a111c435004508562eb802284070afc01141fb8d06008a0f8c6790045077633f802283b317a42f241cb8ada126207cc3531201017e0f480f88063017c01841c78ad609ea0e1c6ed120106de2b88264835710f40d541b187a207620c4c0370f3d05d60c4801a81830a7c060408b846a0d8200cc08b0031007e3d8801e826f168c2c1412d870e006e00d88b082470974111411191ea00944794081900a009440040738c1220ba028c8db004a235a01ac03500a20b641354051806a0c0403882ef05fe0bb4028808100e631fc088822906320614128411185fe0bbc1808071006a014463f81b900e60c7408884e30c4a0e7a088c2ff05de0c04038803500a231fc23081b907720bb4312840280a30bbc63f830100e20bfc1768051029a043c0434051860201c45838035860201c418182ff05da0d0c5c78111025a0ee463784610f4201dc18f83c705c6014437f83ef02460fcc01a412d86862e3c180807106060bfc1dc82ed07a20f64114842507ea05343d080770259044618183a2821b211c23a8333105503b622b83a100c61a1c65b875b03660d32066c0cd00e1006e4918025124204442b5810d0b2a0d0c07688c7105207a43ea877f0ef21bdc3de879d047a04dc5bf85fd0b760f9c1158c730e86006c3994137821a248c012892102220b5443d81e9068620a40ba84930c4a249409b822a82eb248c02a885900450506090887a821f0894171410d9246009449081410222248c0868825021e23ac0318495069e29d45e880450061043e491824502ea16e44918343105204344128641021d05d60ba805502ef19ac01141759246009402a810d154219cc412892300aa008c0128921154210d420c82d510f604c438182330ba601c429a839119462e1c57783750f52015c03b81f1006905062b581118ba60d3a087c83d124600944908571124a19cc20c85f517d61e6c30b863713d625d463f8a6b0a8a1f4423083b903be0dd43d48ca300ae0772086c05510ee008a085c637054e2e82078cc070c89033e2048a7f0d0d030e5708070817f089c17440a982ee01c203cc11500f203c2029c053077d02762698070811f0094014c5e30cd203dc340401d82821c1c38286b712ce02a42a54007800e0fc40674007800e00740148629019e023c2668597004a0a8c1aa85030cb501ee2b1860c80cb2b24422401d800e00a40478597099a033c195801d108a0194014826b004a1e7a00ec59706ca033a003c02904d600943cf80cf03f6007406780070c0e023c266807b0b2e0ff40854007800e00a403d808f09fe13342558597019e195418b809d001a0a7c2b481ca813b11bc086810e803b033c0128597000e023c26686290052027442284ff095602fc00688930795001e04784cd0b2e10b400384ff08ed001e014826b004a1e7c2168029011e165c26680cf0656007414f85d3000e0196101806480f7023c2cb84cd019e0c8c0e1807b085a030c28182a306c501ee2cb808f099a033c19181c30caa00a43148025013a181c1b14029819e0724014832302e900a6014847b0b2e023c26680cf06920094314832b00e224bc47a892303d2035453e875900f61c240884175819e023c26685970caa0d9c1518607056501ee0e380ce805300942cb808f099a033c195862903920d240db852f0a060a8c1e78533086612a40148071125e23d449181e901aa29f43ac83670e120c5c0884029864605d4014807a82af00940d8410d88de1be40868156820f157c10c40cf803a008c01280f6811f0074011802501ee165c012808f19320a7c083861511ea10a41cf856d0c05023e0478215019e01c210bc47b0a0e297a10ac59709be0c8c58d41fd86fa0dfc3c140cf819e31fc0e3c31707e1033e01282f5019e06f6001817a820f0a7c34c40cf8c5207242cb80cf023a09841b340cf854e009449180d503d2027c47a842d0922226c1a4408f8b2e009464c839f09b61a6c40d832b05da0c5c0388c7f03d20a9c04781c906921d4c47a84871246035404f408f804a165c26d869b062e31fc153832b03d2206c03882ed07ba201446d801d004609ac06482c10e021c1c382870f0d6e259c04786291246033c0838192836311c43cf4107866e05e2047c5370b1a151a00ec025003a06f42808c98803b07f400e81c7039206c42cb8371042a023a049c025073d023e2cb801d011e071c0498509020d071e00e86290b2e07f40478845042e024c0e385090546030210bc1fd0b2e0074047884506e206c410ac025068907f600e84330b2e19b428489aa838f009404985330a0a126a047c28f0c2100762cb8025003a023c26d875312b21ba40e3826a811f06c4012839f0b2e1404336401d803a09ac16c81fc803b19dc0de8505004a24bc01285970c52248c0de8491022a13b42f188f50dce156c3ae89eb011e007425f42138a6a15b45fc41fd804a22ea0dec5970cd906c62cb838c833b1b6401181b104a504b60c281f10499044e0f8845281ef015445d406187220182054c61d0a7e113a04fc379058227f4383861d0d6e)))) (q (q (q (ReplayFast.packedGroup 6 0x115c21d8a85101e00e424e812f03fa14d439a838f0acd043e0bc859118921ef43bc800b10ea018c24a810f030a06b44de813b017a040c562849e821f05e443a849500c6039410c81df0802342c06d80b5040a26f408940cd8036002c2f182d502f20194061c03703b501960668065018629d408f85d280cb087c43a849500ca037c06d878681cb32dc43a406581ca2ff4087406180c2019411382428127000c3cf406580c208a43ad81bf00ca024a0dfc1bf00c208a43ad822706ca148c3cf82270c5d06fe0308229044e18b40e485230c5e20ba0dcc07d11e906c631381788343189c417406180c2066e3138174832300c40c5c62502d3000c4ff4061806201840b482d9105e088c23c862e82d300c403084570262289c111816880c3018411181758006289a030c01b02ea06fc27282d90662000c039859110fe076c090857112f601843ba417582ea05a4001410f819a043a0bac169144d05c60418820808318a40204155900623d2018c0311175043e087826b010d04de53186bb02b6021a030c2cf059a03ac0fa8060823f033407d826b0a1d041e24a8063015103960dc81ad010e033408740138342121c041801281770b940a68086815b0d7c1b08289108902a609e81b917a101a62088068814f00542b888f4813b080c0fd81768127089c1b2407b823e211a020c627129900b615285d3110d00a6132835c8027046c01680a88023004c3008011004a05ec40b8a26803b253447a83470ef62772009c025005200940bb80130c0e149c1b280f680270094309829f01ed0046012800280131a3c004820302ed003e1798c7e80131a3c1ff80090ca22712004c01d0082181400483b3020d002634780410ac6007421880870c0a00240c783648013004c2b1801d008210c404384270ac2003c004868f0c0a12ac0c58364801f004c0208563003a10c40438605084e15841ff8263023a18a4007807b002205542558195017501ee00e85610082109c04985e107ad003e07280e7001e0a8465b4041808219441ff40418d1e1ce2009c3ff0d1e194c02080130e710106147807a8027103c003801d014e134404e84e107fe12b408e8317002608c409b888f15e20cec31e80410ff226fa009c0a709a213843018012814f0ffc131801d000e178c0538399015a11fc0c840ad894a2c3c0b840a7804a24bc1ff8263023a0c5c1768007004a248c63f82a7060d009e1dd8027078502762b280ad0d390076314801c80d3167c260806906ee0faa00ec17503620f3c012868f000e248c0cd829f054a007439c809d086e0704053824e803b0a9414f8007004a248c1bc868f052a0704131801d030e1d5a00ec29503d2161400e81b5854a0b0417981b4838307a406a8a7b0616264a04ec263013a19520d8c5e30221061e0dd836682eb180c2f1811102ea00941cf868f0b52061c0d8825f04c2230430a4187800e1a3c2d4818714fe1d6438480d503d204140dac68f18fe0c5c1a5419182ae01ca0c3c26304ba19520a7c5b90b7e05da08dc0830342115207dc02304da0b8a07cc5bf0f6e1efc4b787c50e8e254c5cb818716d103d608d82e481e711b4056c19504a100c601880998c4e006a02cc05901be04f203bc4ed048500c601888ab050a03e401888ab06f202b403b84790a6a0a14312862f117a2a8c575863116961dd203bc0ad013200c445582850c4a22f400584790c5e2a8c3188a67117a002c10b80a104120f8c03b818500d502860ef81e9014206141028246815b026401888ab050a009445387e711660e6c16b88190c4a22f40058591015608fc19683250c6209f410284ad098a12d412486e90ae6070c3af87ad03fe0822055c1cb072224541e9821301e603d40fc841d0159026601888ab050a21bc04c8819077a115c1cd8a030b22159c48a8bb707a5026601888ab050a034404c88b307362a642b34099815600c445582850c4a22f42c885d3080e0262055c03111560a1405580f98016280a055c479154618ba02dc2cf08ca090a018c4470156016c01b886f077a00c422b80450ba5016e1428625117a164402d84bb0156111c152803700c61254018838f01f207a41f1864d0f6e1f0c3de8a650e121de44b68d0b017a0e6409c87a5116503e601b849500c6016c31288bd01f606144de80bd029e040c07c88b311162e3c563414f830a0a1c45e813b0f2606b407c846b1936222c56388b281f700dc05584470062125403182a5050a189445e8591196e2864035821903be1dcc05a80fb027202f413d8c9b15e61c5a07dc0fb01fe0114102803f022706e404340f9830a09040c8818b027502ae501805b004a19041298a11006d016e1428625117a1644055886f10fe2a8c07c87b712be1c5c526888b05da0f8c02d82e481f325bc04c40ab850a189445e8591054a00dc11f80ab01aa326c38b87c30e1225b416081df036902ae03188bd053215dc05e80df04f62864139807716ca1f643e182010e1207842c7407787c603e202dc0cd029a053c0c2845f0ee6016c03b8113010e070421780aa84f7037c06d87728063018c012849514220fb41e18aa3006210e2135c0cd029a0b920adc21502ed032e0ad80ca82e3056c27340e782b6039a072c15b01c901c60b8807082e705cc03841c1838201c2134c4df00e106b60d68070835f06bc038407780ee01c206fc0df00e1) (ReplayFast.packedGroup 6 0xfc1d68c7f05ea0a9c25e80d50522284447b85711392027c0238990819b000400d81f1074902ee0e78291030d02661b785468107006c000807500ef073c148835e80eb07740f8894c807f253401289488067018c041813c805b2084423828b00f500a614e80ba804f023443d40238162128a000c027006600a400d8061000201d40ee80e10c5e16543138023048a20940cf807711a1008e18581e9007e00b4011806f08fa24c203ac033004e06f4000c02900360184046800103ba038431380990c5e16540548b43054a0c942dc8023048a23ac3a1857108322fa2011c1e9038200fc47b4001861607a4014801b00c2236c402894d02f2167415280751246027400a87430f861ef43df87090ef21d1c16080bd01a6031405288f5014e008c20c8b950a8e09d42fa85390001029603189cb1042020e641875b00f5009e01980290036018401381dd01c203343138c7f01060294412803701b3048461e40a5814a034457385d30fd9029616888308107006c0ee80290c4e01840dd8a11133a08041b282430c5a083c0ca813501be036c3a587a100161ea2013c033037a2534186859d02f200a400d806103760294491808302e2009c47a80a7002a106406c8c7f04ca0d74139875b02320534256817281b30a9418681e90b3a2dc41608115100a236c31b895f18ba2fac3db87bd04ea09e4387877902c22e542a3837b0b9a14e43cb80d90d5e051c19a820c814b006c0dd894d061a16740f480610976029463f826506ba1934139875b0f86053437b83fb05cd02964a68061097605e4152830d0b3a201446d81e9005218dc573864b017a031c06b87b70f7a28e401380150016112447a861d0a6e14e4031844b0d5a04f40fe872713820e5443c4027804e006a019c625037a006c0f8803302b231fa019c033054e189403a8c3e800b001407187ae80eb0c2c0f480290036018422381c100de23d4497868700c60e643a480ec805300a400d8061014a03940de81dd01c215ac3ea87750ef225bc3de87430fda0b340a7807481cb06f40ee80e10b2a1f543bc87bd019a31fc4af80fd0f1220c2066c26502ee090c1b0835f031e1e8a052c029014902ce534881e814b18940de403983d212f40e0862111b900a6052806101661f543be87790d6e1ef40148743007223dc4a68a7f091100e600d81f1016600a40ac8c7f01fa035401c40cb937605e201cc625187d00a63ea87790f3a1ef42ca80a5003601840dd8033011a02a401c81dd11ea25340db895f04e600a463f40a982f221d44438627001621ea01cc1bb0faa1de43ce80390152189c4758925036e09cc1b240a98faa1de43ce88f5129a02a413981b6815723d40db894c80730a940dd856b0a6a1f543ba896f12221de43de877d0e6216540f4803911ee253446f841906f202ac1d78931008e120409e813b017a040c4fe875b05da061a019c033003502ce00d801503f604da054c033030e2534132859d13ba04ac63f40a581520054030801b011a026444280a503d20c2c3ea82a50efe1de438487bd05821d0c06a86d08153006c031808d053e082c00d81fb02b5029601981bb004e005404c894d0b2a07a43ea830d0ef208ac3de80bd00722084491409983ba284201cc30d189100ce0dd81f104c60d82013c29f03f60d9200dc01b0061008e2f180a711ea253420c889480370b6400d882f033a026200dc023019a006a011c02700c2008c0c58039019607a4182844701aa24ec16a8179014a01842f18023004e032c18280f518fe174c01940a58bc607a411580fd110e02a463f40238322008a02cc6190305008e018803901ca05e4313802701ca05e40f4803107f2006c0ce80a50166016409882cf0ba603ac3ea81c70eea16e453284b700450166013801b033a018437a81e904ee16544438875189212ec03184950f861ef43e086f714721de43b8823b0faa087402c8197027a05bc1754059892a086c43e82eb026605ac02c40a580c2009c07281790062006c0ce86f507f203ec63f80330262174c21d853501fa127405e810711ed00ce0f48595110e21d460587ab00c612540a580bd006626f409e80a5010e1e8c133835081f7009c00d819d00c2178c07ac0a9003607a413b8595110e31243e186f70e8a08ea054ca750152174a013c191004d039616a80308187037c06d878c815303d407d407f919a1c8c3fb825a806b0df445a402780620b640138041004e20c44a6803105aa221c0988457006a0184070801b00fe069425e85ff052623dc3ae876d00c61254290840f07860f84169407f8036009c418894d00620b54443813108ae038446f80610ba6011403f837908320e440e58167081a079425784b90e5225bc2b7407f91ee018c24a8abb0d7e02a2013c031004e00e60708168804f030c2b88027059620ba013c0c30ad615c401880350b22178c03082d502f2189c00d8c490f7a28e401c8409019e04c424f887502660e641c1807f0872009a01cc1790bc600e2032c1df01c900e6032803918fd030e01880610186033616a81b0818700d42c8801b0976002c62487c30f7a1efc3728a390ef21d1c1b48a51019a069406a81a708120b5439d86f103be07b40f28179027e030c09887df01ca25ac1208c7e819b006c00580cd18fe0b540bc80c3007318dc15380350b2231243de8a390f6e299425d810f0262)) (q (ReplayFast.packedGroup 6 0xc0168447000218c4002800706221b6c3e1870900aa00c40bd82a505020292016c0070042248c000863102f2006e152801a8043193c491800302f22534003800100aa00c40f4830b054a035416087010e160084202817b0392124403181590aee042405a8c7f01ce03ac1c48c6480430014003830b02f20a940f4892301aa0b0438289670faa0004037892f009200b2003c00100aa00c4010828300020154018802102da00140038631061a1b6c3e1870902f206f415282810aed0086010803380020154018801f006d0086010800100aa00c40148032806b00043df87470f7a1de43db87c512de001431885950b7e14d42b58725172e254c2fb85f5039a08e2010c0050b2a0004003863112460a343de87790faa0c34211892f073200840de40078002015401880070506000402a8031129a001c202826302da0d8401840078082001a019c82f005706ec0b84007800e00a600280490001001e19883a1000201540188035007200b40f48005011a007c0dd8063100a25344918179125e098c21d82a509ea00cc00382c10052003a003c00109ea07a40028595017a031c06b813501d6231452481730eba29944cc84ad13d6001c3b587cb0056026201cc1e9000200142ca87e50b7e14d4685897f083e10543ba827514ca25bc3e28a93122217e40e6878500720e4c27a8bed00b2197a01cc7210e4e1c6c357863909f22e5a01ac0050ad600b419880050ad607a400083a100aa00c42ca808d003e06ec031894d124605e44978263054a13d421d8033006a003c15d8029805204d407588c5149205cc3ae84ad184100a60008055006206ec51680df00520c6a01ac2c1017a04d407588c5149205cc038876514ca12b403386f70ed6145c2f9823c806713d446d8055006206ec380870714ca1dc45b38a4917520e3c07582af026a16e4017c39d018500b61cc83310043115c00080550062270407680630e91007626483770f9e192a008c0910022030200cc2f9055a0cdc14b857b0af2064a003c4b90b3e00d2002c0e1000605ec0028019000e00040bc82a500aa0f244a3829f102e000402a83c90c62006c491859d061607a40408051120e130c3db87c30f7a1efc3e087c50e121de43b8896d017a034c062802d022201a400e808901e2152c1d48c5502fa075429084f5032e068c49784450d5611d412a882a803b1f1400085370a720dbc36486a700ba0732002c019000e00040bc8003128e01541e481bd053e205c29a80010c620a9400d8923053e1674320830b03d2241c26187b70f861ef43e0801d0e1625bc38487790ee2272c031862b041625b42a5831b03ea021405e837514b6001409c8053071e065c075840f0aba0edc164401b8b3a03544ed897712d9001e070803f187e00fc0708947000e006400080550792002401c88f501aa0c2c0f4817900060a940da806f0e0224bc385801b031201ca00dc29f0d1e00040ac868700c618ac0768c7f063607d4017829a8033000402a83c9003205b400a808f151d006600c803f061a000431880e102f20a9402a83c9002a000c0f48a0b02f61edc3e187bd03761c3c3e287090ef225b400d892302e204444ee802118fe099458e4021866e0a5c331857b05be0b840d482210b9202c40a486e30f29006e05e80010c62167425d80210892108c47a85350d0e00ca00cc0e1000201541e48015053e000c3478263030e05ea000c07700b6000400d806100fa0324187819f0986045404985910bde19343e186e505ae058c0bc813f013602ac00c815118fd0066261830f0b2219343e187090192067c37289df0f6e042c39b806d03da079400c40ab806e1faa00cc4c30b2219343e186b9033e1a7c36282cf01d60ed400c8124813704540c48874812704540ab801480fb000400d8077039e0e2c0d7838506be0774049407780ee01f404d81a11049026e03e801b0002018404d801b0002018402d830f0986164432687c10ee21efc3a386410686036c0ee88051246033407188f50156106412d81170a41038e4918291061e130c2c8864d0f7a1de43e186e500c6038c0cb835900f60234148830f0e4a077c10884ef049a0af40b240e38522208419981ef196d036e02d801b00020a4403084c30b2219343e087710f7e1d1c06d8627142223ac2b880e281b7016c00d80010522018426185910c9a1f043b887bf0e8e1ef43bc87b712de248c06680db11ea038e20c85f50b720d9411981970a31036e14880631396036c0cb884700f614d439281df042207d413785590aae08cc1c781d90a31036e1488364819b006c00082910bc615ac0538cb7005a07bc199409b802a07ec13087190136071442382150c1a184c59e824b024e10da04dc1fb04c20d9203ec05b00c201f416e882e80fb035402d830f00c2130c3208001003601f463f8235075a07740fd8b4d071619340cb88470f86089437282e7027e1cea03ec05b00c2000400d807d002a164406a87ab03be002c148809b03ba027665b88f4813703542c887ab03be002c1878637158a1a1c65b862f11e901f62f1802503f6098438c80510102000c03e88f500c632dc04e824b0416085430640778002006c0e7807703ba20bc041c29100eb06ec1ae405b8082000400d80610106033449280db00c2006c4a6802500ea18bc3f681770486174c56482cf00b6026a06dc075129a) (ReplayFast.packedGroup 6 0x236c402817911ea25341528631061e2d943db87bd0e1e1f143bc801b18fe0cdc14b8b9f0d220ec40a1814500be218400e854701a60dba00dc005039208d41c54017880a0962009c2070c4e05ea007c005039e0a64009400b801603840ba400b800a00540f186690fde03840de400981e611a2003c00b000e000400480e10052006c000400b8012000407080070c4a01244184009837a001e00080070c62190400280550062023400480e10b22003c00f80a900161fc447585710832005c187890709862fac62e87c10b86045c5b64021839e0e2a005c005054a007c2c88291000218c4005828d0f6e1f0c3de87c50e1228e400c830f01aa102406782c111da02840d9810308d613b44db812906b9003e003800901c2164400080550062001431885350ad6003c3f8802701f2241c00b400f8ad614d42c88031011a001414880010c6212ec005828d19ca1ef401d877901f2019439240098002001c00280550062248c25d80090016005403c8b2f0f7a28e453f80168013003c0bc8031000a0a44320800111ea00242f1806b04ae04cc05d8237155a24ba007c179054a12ec40288db000218c40188535001e0054004807906f2267c5978997130a162c2cd87bd087e1de402584be801f14d40008631000a16442b580f90519002647a8063000a05e415284bb00620a4400080150c5601e465b81d708462cbc0358abf0f1a1a1c3e180b50e1200d40dd40078042001c000805500620014148800f0742002407084190c4a01ac07789310902006406a84bd14fe272451c80470ede00bc29087a1032e02d2004c00f06f2001c1d0800100aa00c446d894d001200540538419004612f453f875514721cbc3a3876f0756102c4548c870a42145c1cb817f00fd008e000805500620014011402f84020c82003c021001e0e842b6853500020154018808d06f2001c07084190b7e113461885930b0e00f41b586250152006425e8a7f0e9e28e44b7876f12a6102c1848516800f003c1bc856d0a6a000402a8031000a0a444a68007002a008c06a84bd14fe27243aa804712ce309a011c11d0105001e002800100aa001c018400f82aa0014010800f000201540188291003e01ec4a6811d06b900861f38922801f0554000805500620014148800f004212544e088db100a05e44a68199023a01d2010c0630002015401880050522008406a8cb700d601340ef8045000201540188021000a003c031800100aa00c40468005052201ac576804d143207d4277837316be03fc3c581390e1202dc0828c7f03e60b9a010c0310033001400bc1cf0105003e00a803f000f098408e868f06bd00160078007000201540188005002e18c400c8627091e07a4186814b004600b40108140805b048443a402385860b5c011802103a22092011c1d1016500660078627002e00140008631001e001c02a80310032008c010802700530124412402391d621d4046801b80920b7200cc0050b2a07a4000830d149a1ef43bc857f0c6200a400c857100421fc40114019800a1654000830d149a1f0c38482a512da02f431881e90296015401887bd0ef215fc3df87470f6e1f1432080070fd623ac051881f0846006c06380d708921a1c0dd88ed0a7220ac3518255040a1e9c1a88279083e2aca00bc00f0c4e001400080550062001c007801703d216540198019091e00b449288f7110e160404681210eea0cc4565896f01a21884017830b013d00ce007800100aa00c400c8032806b0354160403383a20b5c198402f80020154018816d001e123c0038005001a2a542da893108d2141c316402d8c4a003a00cc00f00321894002800108321f9402a8031000e003c00b81e90b2a237c49280ef06f216045bb877d0ef2170c2de87310d6e1dc43ce83ab035606340174019800e200c00740178ae2200a007c033005a05e400180050002003c00388f50bc6029c40288db00aa00c42ca817b03d20c3408082a50392121c5b88a4d12da1edc3de80bd0e1e1f143bc80dd002e0aa42a6805706ea0ddc1bd811b08aa006426584d518fe0e7c01a882b010e23140a982eb045e1e3201ac28b040a08b428f8270806700b40bc8005000e23d42f180a7100a236c011c00508320004318859503d20c340f382a5149a2dc462e861d0a6e14e43db87bd12da09d413c87c50ef21e9c2a6837706f60c2438d86a30962008a016c041001f003c002800711ea248c0008631004307a41868208801f2534010800100aa00c4202800302f2248c00388f5000a07a42c082a50eea1dfc387870902f607240ac8c7f001e18f419b82c105c202f406a813f04c609a40b940219246001c47a8005083200040bc802106f2178c05388db00aa00c42ca802903d21604152882f16ee1df43bc81c1037616e42e185bd0e621adc3b8879d07560ebc0d5818d071e011c016849708ae00be1cb88cd0e4213e45d4871a805b00bc09e4021929a001400089230b2a001c47a897b0eea25bc5af817903ee000c02a80310ef21e7463184050f8a1c3c29a85bf100a236c152817b02b231fc007863d01fa0cdc56d82e101d2035406b8667087a06043524007806600b42238021000e0c441d08035006e000431880050db61ef43bc85950b7e14d42b5814b0fb22fac2a281eb04f20e0201ac179004200043188005000e0c4436d880511b600d401bc02102f2))) (q (q (ReplayFast.packedGroup 4 0x6c00880030016189c00340118022005416b800b000e00640d04017900a189c3f840158c4e2212009c4470023001c005c00b0022248c12280110016004c41280051246000402a8031091e04b401287f10c8219cc14180af11d6225c5d28571054e257c3db87bf0e1e1f143a382df0cc602542df80d88027002c008801312450046000805500620014008848f002a005c19880d101c20a0c010801f0242047447b862f153216d2010c33105ae2bea00bc015000a004400080550062123c31880e10b22005c06a84c713b61edc3de8a390ef21144141881f05ae026c4fa802c802f123c0e7816d08cd00560088013800201540e88030802306f40008055006200140e48011002e2532008c80511b6000402a803102f2008406a801318fe008c00a80110371008e0008337061e0a942c88b650d221edc3e1870f0f8a1c2414b82df0762003a009c00500420c3c26380d500020154018829102f20a9431881c90116004c36d87c30f7a1c2451c8779058211440ef809c80430014000805500620724010401f891e02b200ec59b0039004e24788fe801f04140a1805e8017002c00780130c4e000407b80630c4e001400081c9005615dc0208333061e00bc19081f50085006e02a8030801f066c00585e30026189c0538005000207240078017169a) (ReplayFast.packedGroup 3 0x1f0415284c30c62004429a830f132e201402a8013000a0e8400b8c7f066e0b7c14b8b7b0af62da417081a90b8a050c36686cf001e1af437d87a70d52034c0ae815f009e09fc20b8096802f018c000801b000a0a44005823506be095c315806b143213bc3c682e70172273a008c0110026032a008c041054a0004001801300160014320863109860c3c48387b70f861f04385870f0f8a1c243b882d7002e189c417801118fe0cdc16f829717ea15ec4db82e10af224bc2768143001e11d423580d301d6048c0e982c88023000400d80050522002c11a83ad08ba095c008801587b624ba008c001003615a408640038002)) (q (ReplayFast.packedGroup 2 0x241c3db87bd0f821c3c3e287790ee20b5c417800f11ea00342b686dd000a31fc19b82df052e15ec4db82e10b8a050c02f801d0d910016001800b129a130c000801b000a0a4411a80150002006c0028235001611d421084690012043425480be801f000c4a6800b0002241c3e1870905ae20bc3db87c50e1e) (ReplayFast.packedGroup 1 0x130002231c31388da8003002c00382070016001c00980cb0c4e18a440282a5002214d400080030026002c4a68631061e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296213 : (runProg 6 (evenMask 217) (s2296213,get4 s2296213 0) p2296213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h28 h44 h50 h58 h59 h60 h64 h84 h95 h116 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296213 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3931,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z947 84),(R u37 (R u7 Z1971 7) 37),Z2889⟩,⟨⟨(R u71 Z320 71),Z4045,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1205 u20 20),Z2259,Z3298⟩,⟨⟨Z525,Z4117,Z525,Z525⟩,(R u26 Z1512 26),Z2411,Z3563⟩,⟨(R u7 Z720 7),Z1734,(R u101 Z2742 101),Z3784⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3949,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1032,Z2033,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z366 71),(R Z4062 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1227 84),(R u37 Z2291 37),Z3318⟩,⟨⟨(R u28 Z560 28),Z4136,(R u28 Z560 28),(R u28 Z560 28)⟩,Z1541,(R (R Z2461 u44 44) u64 64),Z3644⟩,⟨Z772,Z1818,Z2773,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3971,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1104,(R u57 Z2076 57),Z3158⟩,⟨⟨(R u26 Z443 26),Z4079,(R u26 Z443 26),(R u26 Z443 26)⟩,(R (R u26 Z1313 26) u58 58),Z2344,Z3357⟩,⟨⟨Z600,(R Z4159 u60 60),Z600,Z600⟩,Z1574,(R u50 Z2548 50),Z3689⟩,⟨Z799,(R Z1868 u116 116),Z2813,Z3878⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4010,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u7 Z1148 7),(R (R Z2195 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z479,Z4100,Z479,Z479⟩,Z1470,Z2372,Z3446⟩,⟨Z659,(R (R Z1655 u92 92) u95 95),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3721⟩,⟨(R u26 Z869 26),(R u37 Z1907 37),Z2858,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3935,(R u65 Z23 65),(R u65 Z23 65)⟩,Z958,(R u101 (R u71 Z1997 71) 101),Z2905⟩,⟨⟨Z334,Z4049,Z334,Z334⟩,Z1210,Z2263,Z3302⟩,⟨⟨Z532,Z4123,Z532,Z532⟩,Z1516,Z2418,Z3570⟩,⟨Z728,(R Z1761 u114 114),Z2755,Z3791⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3953,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1058,Z2051,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u71 Z370 71),Z4066,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 (R u26 Z1244 26) 57),(R u101 Z2317 101),Z3324⟩,⟨⟨Z574,Z4140,Z574,Z574⟩,(R Z1551 u90 90),Z2479,Z3652⟩,⟨Z778,Z1830,Z2793,Z3837⟩⟩,⟨⟨⟨Z156,Z3976,Z156,Z156⟩,Z1109,Z2126,(R Z3182 u64 64)⟩,⟨⟨(R u26 Z452 26),Z4086,(R u26 Z452 26),(R u26 Z452 26)⟩,(R Z1367 u59 59),Z2349,Z3382⟩,⟨⟨(R Z621 u5 5),Z4163,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u28 Z1611 28),(R (R u50 Z2565 50) u58 58),Z3701⟩,⟨Z803,(R u37 (R Z1888 u5 5) 37),Z2829,Z3882⟩⟩,⟨⟨⟨Z267,Z4015,Z267,Z267⟩,(R u71 Z1165 71),(R (R Z2217 u105 105) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z492 u90 90),Z4104,(R Z492 u90 90),(R Z492 u90 90)⟩,(R (R Z1498 u89 89) u125 125),Z2378,Z3469⟩,⟨Z680,(R u37 (R u1 Z1666 1) 37),(R (R Z2645 u116 116) u123 123),Z3756⟩,⟨(R u50 (R u26 Z882 26) 50),(R u37 Z1913 37),Z2865,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3939,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R u84 Z1017 84) u92 92),Z2022,Z2909⟩,⟨⟨(R u7 Z342 7),Z4053,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1219 84),Z2267,Z3306⟩,⟨⟨Z541,(R Z4127 u60 60),Z541,Z541⟩,Z1520,Z2432,Z3596⟩,⟨(R u71 Z742 71),Z1773,(R u50 Z2764 50),Z3821⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3958,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1070 u69 69),Z2056,(R u57 Z3106 57)⟩,⟨⟨(R u1 Z392 1),Z4070,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1253 57),Z2332,Z3331⟩,⟨⟨Z581,Z4145,Z581,Z581⟩,Z1562,Z2485,Z3658⟩,⟨Z788,Z1849,(R Z2800 u114 114),Z3861⟩⟩,⟨⟨⟨Z178,Z4000,Z178,Z178⟩,Z1126,(R Z2142 u58 58),(R u122 Z3202 122)⟩,⟨⟨(R u26 Z456 26),Z4090,(R u26 Z456 26),(R u26 Z456 26)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2361,Z3390⟩,⟨⟨Z635,Z4167,Z635,Z635⟩,(R u28 Z1623 28),Z2600,Z3708⟩,⟨(R u1 Z814 1),(R u101 Z1892 101),Z2834,Z3886⟩⟩,⟨⟨⟨Z285,Z4036,Z285,Z285⟩,(R Z1177 u95 95),Z2251,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨⟨Z506,Z4109,Z506,Z506⟩,Z1504,Z2385,Z3503⟩,⟨Z699,(R u101 (R u65 Z1692 65) 101),(R u50 Z2659 50),Z3762⟩,⟨(R u84 Z902 84),(R u101 Z1934 101),Z2875,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3945,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R u84 Z1021 84) u92 92) u116 116),Z2028,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z362 71),Z4057,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1223,Z2271,Z3310⟩,⟨⟨Z548,Z4131,Z548,Z548⟩,Z1534,(R Z2457 u44 44),Z3619⟩,⟨Z762,Z1799,Z2768,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3965,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1077,Z2061,(R u57 Z3116 57)⟩,⟨⟨(R u65 Z424 65),Z4075,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u28 (R u26 Z1299 26) 28),Z2340,Z3339⟩,⟨⟨(R Z596 u92 92),(R Z4150 u60 60),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1568,(R u57 (R u50 Z2497 50) 57),Z3666⟩,⟨Z795,Z1862,Z2806,Z3874⟩⟩,⟨⟨⟨Z182,Z4006,Z182,Z182⟩,(R u7 Z1137 7),Z2181,Z3225⟩,⟨⟨Z462,Z4096,Z462,Z462⟩,(R u28 (R u26 Z1406 26) 28),Z2368,Z3427⟩,⟨(R Z647 u69 69),Z1648,(R Z2618 u59 59),Z3715⟩,⟨(R u65 Z843 65),(R u101 Z1901 101),Z2845,Z3898⟩⟩,⟨⟨⟨Z293,Z4040,Z293,Z293⟩,Z1198,Z2255,Z3294⟩,⟨⟨Z515,Z4113,Z515,Z515⟩,Z1508,Z2392,Z3545⟩,⟨Z705,(R u50 Z1726 50),(R u37 Z2716 37),Z3778⟩,⟨Z935,(R u101 Z1939 101),(R Z2883 u64 64),Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3932,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z948 84),(R u37 (R u7 Z1973 7) 37),Z2893⟩,⟨⟨(R u71 Z321 71),Z4046,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1207 u20 20),Z2260,Z3299⟩,⟨⟨Z526,Z4118,Z526,Z526⟩,(R u26 Z1513 26),Z2412,Z3566⟩,⟨(R u7 Z722 7),Z1751,(R (R Z2748 u113 113) u125 125),Z3786⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3950,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1046 u5 5),Z2034,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z367 71),Z4063,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1228,Z2299,Z3319⟩,⟨⟨(R u28 Z563 28),(R Z4137 u60 60),(R u28 Z563 28),(R u28 Z563 28)⟩,Z1542,Z2468,Z3645⟩,⟨Z773,Z1819,Z2781,Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3972,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1105,(R u57 Z2080 57),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z444,Z4080,Z444,Z444⟩,Z1341,Z2345,Z3359⟩,⟨⟨Z605,Z4160,Z605,Z605⟩,Z1606,(R u50 Z2560 50),Z3691⟩,⟨Z800,(R Z1869 u116 116),Z2815,Z3879⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4012,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u7 Z1149 7),Z2201,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z481,Z4101,Z481,Z481⟩,(R (R (R Z1495 u89 89) u95 95) u125 125),Z2375,Z3447⟩,⟨Z675,(R Z1656 u95 95),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3722⟩,⟨(R u50 Z871 50),(R u37 Z1908 37),Z2859,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3936,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,(R u101 (R u71 Z1999 71) 101),(R Z2906 u116 116)⟩,⟨⟨(R u7 Z335 7),Z4050,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u84 Z1213 84),Z2264,Z3303⟩,⟨⟨Z535,Z4124,Z535,Z535⟩,(R u26 Z1517 26),Z2420,Z3572⟩,⟨(R u71 Z733 71),(R Z1762 u114 114),(R u50 Z2758 50),Z3792⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3955,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1060,Z2052,(R u122 (R (R Z2998 u90 90) u114 114) 122)⟩,⟨⟨Z386,Z4067,Z386,Z386⟩,(R u57 (R u26 Z1245 26) 57),(R (R Z2325 u105 105) u125 125),Z3325⟩,⟨⟨Z576,Z4142,Z576,Z576⟩,(R Z1552 u90 90),Z2481,Z3653⟩,⟨Z779,(R Z1839 u44 44),Z2794,Z3840⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3977 u60 60),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1120,(R (R Z2138 u44 44) u58 58),(R Z3183 u58 58)⟩,⟨⟨Z453,Z4087,Z453,Z453⟩,(R (R (R Z1388 u89 89) u92 92) u95 95),Z2356,Z3384⟩,⟨⟨(R Z625 u5 5),Z4164,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u28 Z1612 28),(R (R u50 Z2566 50) u58 58),Z3703⟩,⟨Z804,(R u101 Z1889 101),Z2830,Z3883⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4016,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1167 71),(R (R Z2219 u105 105) u123 123),(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨⟨Z493,Z4105,Z493,Z493⟩,(R (R (R Z1499 u89 89) u95 95) u125 125),Z2381,Z3477⟩,⟨Z681,(R u37 (R u1 Z1672 1) 37),(R u50 Z2648 50),Z3758⟩,⟨(R u50 Z883 50),Z1931,Z2866,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3941,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R u84 Z1018 84) u92 92) u116 116),Z2023,(R Z2910 u116 116)⟩,⟨⟨(R u7 Z343 7),Z4054,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u84 Z1220 84),Z2268,Z3307⟩,⟨⟨Z545,Z4128,Z545,Z545⟩,Z1528,Z2435,Z3606⟩,⟨(R u71 Z746 71),Z1787,(R u50 Z2765 50),Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3959,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1072 u69 69),Z2057,(R u57 Z3110 57)⟩,⟨⟨(R u1 Z398 1),Z4071,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u28 (R u26 Z1289 26) 28),Z2333,Z3333⟩,⟨⟨Z590,Z4146,Z590,Z590⟩,Z1563,Z2487,Z3661⟩,⟨Z790,Z1851,(R Z2801 u114 114),Z3866⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4001,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1128,(R (R Z2143 u44 44) u58 58),Z3204⟩,⟨⟨(R u26 Z457 26),Z4093,(R u26 Z457 26),(R u26 Z457 26)⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2365,Z3397⟩,⟨Z637,(R Z1630 u64 64),Z2606,Z3710⟩,⟨(R u1 Z823 1),(R u101 Z1895 101),Z2837,Z3895⟩⟩,⟨⟨⟨Z287,Z4037,Z287,Z287⟩,Z1182,Z2252,Z3291⟩,⟨⟨Z509,Z4110,Z509,Z509⟩,(R u26 Z1505 26),Z2386,Z3505⟩,⟨Z701,(R u101 (R u65 Z1698 65) 101),Z2700,Z3763⟩,⟨(R (R Z915 u90 90) u114 114),(R u101 Z1936 101),Z2878,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3946,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R u84 Z1022 84) u92 92) u116 116),Z2029,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z363 71),Z4058,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1224,Z2273,Z3311⟩,⟨⟨(R u28 Z549 28),Z4132,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1535,(R (R Z2458 u44 44) u64 64),Z3620⟩,⟨Z765,Z1813,(R u50 Z2770 50),Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3966,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1098,(R u57 Z2067 57),(R u57 Z3117 57)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4076 u60 60),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u28 (R u26 Z1300 26) 28),Z2341,Z3351⟩,⟨⟨(R Z597 u92 92),Z4151,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1569,(R u57 Z2499 57),Z3668⟩,⟨Z796,(R Z1865 u116 116),Z2807,Z3875⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4007,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u7 Z1139 7),(R (R Z2191 u44 44) u59 59),Z3226⟩,⟨⟨Z467,(R Z4097 u60 60),Z467,Z467⟩,(R (R u28 (R Z1419 u20 20) 28) u60 60),Z2369,Z3439⟩,⟨Z652,Z1652,(R Z2619 u59 59),Z3716⟩,⟨(R u65 Z849 65),(R u101 (R Z1904 u69 69) 101),Z2850,Z3901⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4041,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1202,Z2256,Z3295⟩,⟨⟨Z520,Z4114,Z520,Z520⟩,Z1509,Z2394,Z3546⟩,⟨(R u7 Z710 7),(R u50 Z1728 50),Z2722,Z3780⟩,⟨(R Z938 u20 20),(R u101 Z1940 101),(R Z2884 u64 64),Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3933 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z950 84),(R u37 (R u7 Z1974 7) 37),Z2895⟩,⟨⟨(R u71 Z330 71),(R Z4047 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1208 u20 20),Z2261,Z3300⟩,⟨⟨Z529,Z4119,Z529,Z529⟩,Z1514,Z2414,Z3568⟩,⟨(R u7 Z723 7),Z1753,Z2753,Z3787⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3951,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1051,Z2035,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u71 Z368 71),Z4064,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 (R u26 Z1239 26) 57),(R u101 Z2304 101),Z3321⟩,⟨⟨(R Z568 u44 44),Z4138,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1546,Z2469,Z3647⟩,⟨Z774,Z1821,Z2783,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3973,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1106,Z2086,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u26 Z446 26),Z4084,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u28 Z1347 28),Z2346,Z3372⟩,⟨⟨Z609,Z4161,Z609,Z609⟩,(R u28 Z1607 28),(R (R u50 Z2562 50) u58 58),Z3696⟩,⟨Z801,(R Z1870 u116 116),Z2817,Z3880⟩⟩,⟨⟨⟨Z189,Z4013,Z189,Z189⟩,(R u71 Z1158 71),Z2203,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z489 u90 90),Z4102,(R Z489 u90 90),(R Z489 u90 90)⟩,(R (R (R Z1496 u89 89) u95 95) u125 125),Z2376,Z3458⟩,⟨Z678,(R (R Z1657 u92 92) u95 95),(R (R Z2643 u113 113) u116 116),Z3724⟩,⟨(R u50 (R u26 Z873 26) 50),(R u37 Z1909 37),Z2862,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3937,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z999 84),(R u101 (R u71 Z2000 71) 101),(R Z2907 u116 116)⟩,⟨⟨(R u7 Z340 7),Z4051,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1215 84),Z2265,Z3304⟩,⟨⟨Z538,Z4125,Z538,Z538⟩,(R u26 Z1518 26),Z2427,Z3585⟩,⟨(R u71 Z736 71),(R Z1763 u114 114),(R u50 Z2760 50),Z3801⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3956,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1064,Z2054,(R u122 Z3090 122)⟩,⟨⟨Z387,Z4068,Z387,Z387⟩,(R u57 Z1248 57),Z2329,Z3327⟩,⟨⟨Z577,Z4143,Z577,Z577⟩,Z1557,Z2482,Z3654⟩,⟨Z785,(R Z1842 u44 44),Z2795,Z3841⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3978,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1123,(R (R Z2140 u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u26 Z454 26),Z4088,(R u26 Z454 26),(R u26 Z454 26)⟩,(R (R (R (R Z1389 u89 89) u92 92) u95 95) u123 123),Z2358,Z3385⟩,⟨⟨Z628,(R Z4165 u60 60),Z628,Z628⟩,(R u28 Z1617 28),(R (R u50 Z2567 50) u58 58),Z3706⟩,⟨Z806,(R u101 Z1890 101),Z2832,Z3884⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4034,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1171 71),(R (R Z2220 u105 105) u123 123),(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨⟨Z497,Z4106,Z497,Z497⟩,Z1500,Z2382,Z3500⟩,⟨Z682,(R u37 (R u1 Z1677 1) 37),(R u50 Z2650 50),Z3759⟩,⟨(R u50 (R u26 Z884 26) 50),(R u101 Z1932 101),Z2869,Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3943,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R u84 Z1019 84) u116 116),Z2025,(R Z2911 u116 116)⟩,⟨⟨(R u7 Z344 7),Z4055,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1221 84),Z2269,Z3308⟩,⟨⟨Z546,Z4129,Z546,Z546⟩,Z1529,Z2437,Z3611⟩,⟨(R u71 Z749 71),Z1788,(R u50 Z2766 50),Z3824⟩⟩,⟨⟨⟨Z87,Z3963,Z87,Z87⟩,(R Z1075 u69 69),Z2058,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z415 65),Z4072,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u28 (R u26 Z1290 26) 28),Z2335,Z3335⟩,⟨⟨(R Z593 u92 92),Z4148,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1565,(R u57 (R u50 Z2490 50) 57),Z3663⟩,⟨Z791,Z1853,(R Z2804 u114 114),Z3868⟩⟩,⟨⟨⟨Z180,Z4002,Z180,Z180⟩,Z1129,(R Z2165 u105 105),(R Z3208 u125 125)⟩,⟨⟨(R u26 Z459 26),Z4094,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u28 (R u26 Z1395 26) 28),Z2366,Z3412⟩,⟨Z638,Z1646,(R Z2615 u59 59),Z3712⟩,⟨Z833,(R u101 Z1896 101),Z2839,Z3896⟩⟩,⟨⟨⟨Z289,Z4038,Z289,Z289⟩,Z1186,Z2253,Z3292⟩,⟨⟨Z512,(R Z4111 u60 60),Z512,Z512⟩,(R u26 Z1506 26),Z2388,Z3524⟩,⟨Z702,Z1712,(R u37 Z2703 37),Z3775⟩,⟨Z917,(R u101 Z1937 101),(R Z2880 u64 64),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3947,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1023,Z2030,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z364 71),Z4060,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u84 Z1225 84),(R u37 Z2281 37),Z3314⟩,⟨⟨(R u28 Z552 28),Z4133,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1536,(R Z2459 u64 64),Z3632⟩,⟨Z768,Z1814,(R u50 Z2771 50),Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3967,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1102,(R u57 Z2070 57),(R u57 Z3118 57)⟩,⟨⟨Z440,Z4077,Z440,Z440⟩,(R u28 (R u26 Z1302 26) 28),Z2342,Z3352⟩,⟨⟨(R Z598 u92 92),Z4152,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1571,(R u57 Z2503 57),Z3670⟩,⟨Z797,Z1866,Z2808,Z3876⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4008,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u7 Z1145 7),(R (R Z2193 u44 44) u59 59),Z3231⟩,⟨⟨Z470,(R Z4098 u60 60),Z470,Z470⟩,Z1447,Z2370,Z3443⟩,⟨Z653,(R (R Z1653 u92 92) u95 95),(R Z2620 u59 59),Z3718⟩,⟨(R (R Z859 u89 89) u113 113),Z1905,Z2855,Z3902⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4042,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1203 u20 20),Z2257,Z3296⟩,⟨⟨Z522,Z4115,Z522,Z522⟩,Z1510,Z2401,Z3550⟩,⟨(R u7 Z713 7),(R u50 Z1729 50),(R u101 Z2729 101),Z3782⟩,⟨(R u84 Z944 84),Z1957,(R Z2885 u64 64),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3934 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z952 84),(R u101 (R u71 Z1988 71) 101),Z2901⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4048,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1209 84),Z2262,Z3301⟩,⟨⟨Z531,Z4122,Z531,Z531⟩,Z1515,Z2415,Z3569⟩,⟨(R u7 Z725 7),(R Z1759 u114 114),(R u50 Z2754 50),Z3789⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3952,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1054,Z2049,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u71 Z369 71),Z4065,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 (R u26 Z1242 26) 57),(R u101 Z2311 101),Z3322⟩,⟨⟨Z573,Z4139,Z573,Z573⟩,(R Z1548 u90 90),Z2476,Z3651⟩,⟨Z776,Z1825,Z2788,Z3835⟩⟩,⟨⟨⟨Z141,Z3975,Z141,Z141⟩,Z1107,Z2117,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u26 Z450 26),Z4085,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u28 Z1349 28),Z2348,Z3375⟩,⟨⟨Z611,(R Z4162 u60 60),Z611,Z611⟩,Z1609,(R (R u50 Z2563 50) u58 58),Z3699⟩,⟨Z802,(R u37 Z1875 37),Z2824,Z3881⟩⟩,⟨⟨⟨Z247,(R Z4014 u60 60),Z247,Z247⟩,(R u71 Z1161 71),Z2205,(R Z3237 u59 59)⟩,⟨⟨(R Z491 u90 90),Z4103,(R Z491 u90 90),(R Z491 u90 90)⟩,(R (R Z1497 u95 95) u125 125),Z2377,Z3467⟩,⟨Z679,(R Z1658 u92 92),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3733⟩,⟨(R u26 Z881 26),(R u37 Z1910 37),Z2863,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3938,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z1002 84),Z2011,(R Z2908 u116 116)⟩,⟨⟨(R u7 Z341 7),Z4052,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1217,Z2266,Z3305⟩,⟨⟨Z540,(R Z4126 u60 60),Z540,Z540⟩,(R u26 Z1519 26),Z2430,Z3589⟩,⟨(R u71 Z740 71),Z1765,Z2762,Z3820⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3957 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1067,Z2055,(R (R (R Z3103 u92 92) u116 116) u123 123)⟩,⟨⟨(R u1 Z389 1),Z4069,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1251 57),Z2330,Z3328⟩,⟨⟨Z579,(R Z4144 u60 60),Z579,Z579⟩,Z1560,Z2484,Z3656⟩,⟨Z787,(R Z1844 u44 44),Z2799,Z3854⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3979,(R Z165 u20 20),(R Z165 u20 20)⟩,Z1125,(R (R Z2141 u44 44) u58 58),(R u122 Z3195 122)⟩,⟨⟨Z455,Z4089,Z455,Z455⟩,(R (R (R (R Z1390 u89 89) u92 92) u95 95) u123 123),Z2359,Z3388⟩,⟨⟨Z631,(R Z4166 u60 60),Z631,Z631⟩,(R u28 Z1618 28),Z2594,Z3707⟩,⟨Z808,(R u101 Z1891 101),Z2833,Z3885⟩⟩,⟨⟨⟨Z284,Z4035,Z284,Z284⟩,(R u71 Z1174 71),(R (R Z2222 u105 105) u123 123),(R (R Z3262 u95 95) u123 123)⟩,⟨⟨Z503,Z4107,Z503,Z503⟩,(R u26 Z1501 26),Z2383,Z3501⟩,⟨Z684,(R u37 (R u1 Z1678 1) 37),Z2653,Z3760⟩,⟨(R u84 Z891 84),(R u101 Z1933 101),Z2871,Z3920⟩⟩⟩,⟨⟨⟨⟨Z35,Z3944,Z35,Z35⟩,(R (R (R u84 Z1020 84) u92 92) u116 116),Z2026,(R u57 Z2923 57)⟩,⟨⟨Z360,Z4056,Z360,Z360⟩,Z1222,Z2270,Z3309⟩,⟨⟨Z547,Z4130,Z547,Z547⟩,Z1530,(R (R Z2456 u44 44) u64 64),Z3613⟩,⟨Z758,Z1791,Z2767,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3964,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1076,Z2059,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z418 65),Z4074,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u28 (R u26 Z1291 26) 28),Z2339,Z3337⟩,⟨⟨(R Z595 u92 92),Z4149,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1566,(R u57 (R u50 Z2493 50) 57),Z3665⟩,⟨Z794,Z1855,(R Z2805 u114 114),Z3873⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4005,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u7 Z1135 7),Z2170,Z3211⟩,⟨⟨(R u26 Z460 26),Z4095,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u28 (R u26 Z1397 26) 28),Z2367,Z3424⟩,⟨(R Z646 u69 69),Z1647,(R Z2616 u59 59),Z3713⟩,⟨(R u65 Z840 65),(R u101 Z1898 101),Z2841,Z3897⟩⟩,⟨⟨⟨Z290,Z4039,Z290,Z290⟩,Z1197,Z2254,Z3293⟩,⟨⟨Z514,Z4112,Z514,Z514⟩,(R u26 Z1507 26),Z2389,Z3534⟩,⟨Z704,(R u50 Z1724 50),(R u37 Z2712 37),Z3776⟩,⟨Z932,(R u101 Z1938 101),(R Z2881 u64 64),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3948,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1028,Z2031,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z365 71),Z4061,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1226 84),(R u37 Z2287 37),Z3317⟩,⟨⟨(R u28 Z558 28),Z4135,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1540,(R (R Z2460 u44 44) u64 64),Z3635⟩,⟨Z771,Z1817,(R u50 Z2772 50),Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3968,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1103,(R u57 Z2074 57),(R u57 Z3123 57)⟩,⟨⟨Z441,Z4078,Z441,Z441⟩,(R u26 Z1305 26),Z2343,Z3353⟩,⟨⟨Z599,Z4158,Z599,Z599⟩,Z1572,(R u50 Z2544 50),Z3675⟩,⟨Z798,(R Z1867 u116 116),Z2811,Z3877⟩⟩,⟨⟨⟨Z185,Z4009,Z185,Z185⟩,(R u7 Z1146 7),(R (R Z2194 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z477,Z4099,Z477,Z477⟩,Z1469,Z2371,Z3445⟩,⟨Z657,(R (R Z1654 u92 92) u95 95),Z2639,Z3719⟩,⟨Z864,(R u37 Z1906 37),Z2856,Z3905⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4043,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1204 u20 20),Z2258,Z3297⟩,⟨⟨Z523,Z4116,Z523,Z523⟩,(R u26 Z1511 26),Z2409,Z3551⟩,⟨(R u7 Z714 7),(R u50 Z1732 50),(R u101 Z2736 101),Z3783⟩,⟨(R u84 Z945 84),(R u37 (R u7 Z1962 7) 37),Z2888,Z3930⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296213 ok2296213)
