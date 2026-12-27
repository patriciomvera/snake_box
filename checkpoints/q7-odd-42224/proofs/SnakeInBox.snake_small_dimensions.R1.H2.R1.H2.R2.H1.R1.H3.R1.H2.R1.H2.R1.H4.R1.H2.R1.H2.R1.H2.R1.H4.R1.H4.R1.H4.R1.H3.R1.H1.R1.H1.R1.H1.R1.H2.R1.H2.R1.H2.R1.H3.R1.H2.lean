import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2455604 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506557) (lf 286725) (lf 286725)) (lf 130303739076749) (lf 9076798002144061571222) (lf 2023651)) (node (node (lf 1140957193) (lf 138550008840236) (lf 1140957193) (lf 1140957193)) (lf 138001260044443) (lf 1826911) (lf 17114833137)) (node (node (lf 10404368998033204142098) (lf 15033172047) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 117111478853765) (lf 130307766132933) (lf 3178789)) (node (lf 2886000675) (lf 663631) (lf 62129722662957) (lf 3424597))) (node (node (node (lf 4630618117) (lf 13422362631) (lf 4630618117) (lf 4630618117)) (lf 11745452199) (lf 1794139) (lf 2040055)) (node (node (lf 1812111379) (lf 12885450816) (lf 1812111379) (lf 1812111379)) (lf 139100905906333) (lf 9371954918370892693662) (lf 16712081601)) (node (node (lf 121506572181645) (lf 125358553464916) (lf 121506572181645) (lf 121506572181645)) (lf 8486430125394151096454) (lf 131407143526599) (lf 3506485)) (node (lf 6778298373) (lf 101553901283135817486237712) (lf 132507057823917) (lf 3318163))) (node (node (node (lf 1122439) (lf 16912539772) (lf 1122439) (lf 1122439)) (lf 11216124826914795126800) (lf 53332555816989) (lf 17114816747)) (node (node (lf 5704425491) (lf 1695939) (lf 5704425491) (lf 5704425491)) (lf 175926222913568) (lf 15101272273) (lf 3416479)) (node (node (lf 12819112095) (lf 16644833376) (lf 12819112095) (lf 12819112095)) (lf 8560262138234951729288) (lf 16175145191) (lf 3440961)) (node (lf 15503515811) (lf 14698602707) (lf 62129856897071) (lf 3539301))) (node (node (node (lf 112711552868493) (lf 131951865233436) (lf 112711552868493) (lf 112711552868493)) (lf 2523156) (lf 123709890978005) (lf 16980484317)) (node (node (lf 253975) (lf 17046683715) (lf 253975) (lf 253975)) (lf 1859779) (lf 8634112179769926238370) (lf 3490065)) (node (node (lf 53328528777233) (lf 17047683198) (lf 53328528777233) (lf 53328528777233)) (lf 6241755205) (lf 109412288176133265261609002) (lf 3162443)) (node (lf 10994736881380318601250) (lf 121510599237829) (lf 62129856913489) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (lf 8707709976289488486540) (lf 123709622509781) (lf 2056403)) (node (node (lf 5436088337) (lf 13087752250) (lf 5436088337) (lf 5436088337)) (lf 9224227824150619963546) (lf 53332690001951) (lf 17114800353)) (node (node (lf 102814874558611) (lf 15435874383) (lf 102814874558611) (lf 102814874558611)) (lf 125908377182341) (lf 8707908163813707907236) (lf 3195179)) (node (lf 15235063971) (lf 1712335) (lf 68726792429645) (lf 3359063))) (node (node (node (lf 13221568645) (lf 14228185172) (lf 13221568645) (lf 13221568645)) (lf 16040452263) (lf 6376087635) (lf 2056315)) (node (node (lf 10134659219) (lf 13893107776) (lf 10134659219) (lf 10134659219)) (lf 1135012671898615964) (lf 53332689952801) (lf 1144052859925168320)) (node (node (lf 8117414157133615939732) (lf 138552693194836) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 44535120453641) (lf 9076843046387410583718) (lf 3424567)) (node (lf 125905692565667) (lf 8855446076609906966672) (lf 139104127590605) (lf 3440993))) (node (node (node (lf 1122313) (lf 102265050841116) (lf 1122313) (lf 1122313)) (lf 12953460909) (lf 68725987057749) (lf 16846119099)) (node (node (lf 5704425477) (lf 14362894422) (lf 5704425477) (lf 5704425477)) (lf 1581247) (lf 1859683) (lf 3547567)) (node (node (lf 14966579355) (lf 131956697071716) (lf 14966579355) (lf 14966579355)) (lf 1695949) (lf 136905372803301) (lf 3547567)) (node (lf 1450151) (lf 1744981) (lf 132507192090855) (lf 3457383))) (node (node (node (lf 918828891648401540) (lf 102266124582956) (lf 918828891648401540) (lf 918828891648401540)) (lf 2539558) (lf 139103053766813) (lf 2089087)) (node (node (lf 117658348609670) (lf 116561655005256) (lf 117658348609670) (lf 117658348609670)) (lf 55531042054213) (lf 59930162520133) (lf 3408153)) (node (lf 6510092321) (lf 100344827939109294114897932) (lf 15906726059) (lf 3293515)) (node (lf 129205167038635) (lf 990910679573217476) (lf 13577312605488510992464) (lf 3391859)))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 136904298930391) (lf 1728691)) (node (node (lf 10805715085) (lf 117660227125306) (lf 10805715085) (lf 10805715085)) (lf 106115557187741) (lf 105784551419033653416149022) (lf 17114603713)) (node (node (lf 120409073901723) (lf 2031695) (lf 120409073901723) (lf 120409073901723)) (lf 8412670172895966150788) (lf 1892455) (lf 3457327)) (node (lf 12013887651) (lf 1712209) (lf 132507057873125) (lf 3539287))) (node (node (node (lf 11074183301) (lf 15033491552) (lf 11074183301) (lf 11074183301)) (lf 35737416622125) (lf 16846135515) (lf 8389615675)) (node (node (lf 10403111059) (lf 125357211287616) (lf 10403111059) (lf 10403111059)) (lf 140200686117039) (lf 1585320401457250336) (lf 3195139)) (node (node (lf 2214846487) (lf 126458199326806) (lf 2214846487) (lf 2214846487)) (lf 12101424440460528091144) (lf 62129454243941) (lf 3359035)) (node (lf 125905692565637) (lf 5704933395) (lf 9298240007368016167116) (lf 3539297))) (node (node (node (lf 9731907717) (lf 109961632350236) (lf 9731907717) (lf 9731907717)) (lf 132504104607917) (lf 68725987057693) (lf 208915598884972)) (node (node (lf 117108525670547) (lf 15302418532) (lf 117108525670547) (lf 117108525670547)) (lf 12953460897) (lf 7181492323) (lf 3326217)) (node (node (lf 2214846493) (lf 131956831289446) (lf 2214846493) (lf 2214846493)) (lf 1794243) (lf 15638241481) (lf 3227975)) (node (lf 1044931881714614408) (lf 1531274456545771540) (lf 131407411994799) (lf 3457387))) (node (node (node (lf 1433745) (lf 13892943916) (lf 1433745) (lf 1433745)) (lf 2040001) (lf 123709890863261) (lf 210015244730462)) (node (node (lf 1261025489326342152) (lf 126457259802696) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 55531042021381) (lf 59930430971941) (lf 3522841)) (node (lf 106113677893777) (lf 14832738501) (lf 1941613) (lf 3178833)) (node (lf 1053937981860438178) (lf 990910679573102740) (lf 13577312604388730732592) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 12483354682) (lf 873787397950718084) (lf 873787397950718084)) (lf 11142328842871013457958) (lf 136903762026697) (lf 16712130775)) (node (node (lf 14027071633) (lf 131953878499386) (lf 14027071633) (lf 14027071633)) (lf 139100906021021) (lf 140202699612375) (lf 16980517089)) (node (node (lf 1286173) (lf 17046683727) (lf 1286173) (lf 1286173)) (lf 98531217785703672605851654) (lf 13208364209916567371846) (lf 3375413)) (node (lf 3020202019) (lf 62128917192777) (lf 130307900350637) (lf 3277149))) (node (node (node (lf 73735) (lf 16107233392) (lf 73735) (lf 73735)) (lf 62126769446957) (lf 9224371956933029675162) (lf 17114833147)) (node (node (lf 172051) (lf 138551351017536) (lf 172051) (lf 172051)) (lf 1144019871287591070) (lf 15101321425) (lf 3285391)) (node (node (lf 6375596055) (lf 139652339056726) (lf 6375596055) (lf 6375596055)) (lf 110514274869385) (lf 132506789404901) (lf 3522875)) (node (lf 6912532515) (lf 102157552558725185994768402) (lf 62129856929895) (lf 3391845))) (node (node (node (lf 42334217707533) (lf 117658213859356) (lf 42334217707533) (lf 42334217707533)) (lf 12550824083) (lf 105180088500219139439820828) (lf 16980599021)) (node (node (lf 1237015) (lf 2031683) (lf 1237015) (lf 1237015)) (lf 811075) (lf 15369789603) (lf 3244303)) (node (node (lf 53330676293663) (lf 16644964464) (lf 53330676293663) (lf 53330676293663)) (lf 1679437) (lf 1925227) (lf 3408201)) (node (lf 58826892337187) (lf 119311307530437) (lf 9372026984762097385646) (lf 3375473))) (node (node (node (lf 1695903) (lf 125355869110316) (lf 1695903) (lf 1695903)) (lf 172631513325594) (lf 139103053717661) (lf 17114718431)) (node (node (lf 153933775536136) (lf 14227767375) (lf 153933775536136) (lf 153933775536136)) (lf 117111747322053) (lf 13134568226422340206628) (lf 3326235)) (node (lf 1335331) (lf 14832738445) (lf 68726792478821) (lf 3277139)) (node (lf 26941055082509) (lf 1540278906820018198) (lf 1007699) (lf 3391869))))) (node (node (node (node (node (lf 286739) (lf 3539325) (lf 286739) (lf 286739)) (lf 6936768500368374268044) (lf 9076770979996205891734) (lf 2023635)) (node (node (lf 3288473609) (lf 139649520484396) (lf 3288473609) (lf 3288473609)) (lf 7010609527555859234970) (lf 53332690034775) (lf 17114833121)) (node (node (lf 10404369013426501156891) (lf 15034081376) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 125907571875973) (lf 130307497435301) (lf 3211559)) (node (lf 6644097059) (lf 647239) (lf 68727060930637) (lf 3473749))) (node (node (node (lf 2483200005) (lf 1695751) (lf 2483200005) (lf 2483200005)) (lf 12819226795) (lf 6376104027) (lf 16712016089)) (node (node (lf 1812127763) (lf 13087801408) (lf 1812127763) (lf 1812127763)) (lf 864795044787617948) (lf 1843297) (lf 16711950529)) (node (node (lf 121508719730837) (lf 126458065109076) (lf 121508719730837) (lf 121508719730837)) (lf 8486466157489704943750) (lf 9076870068535266394310) (lf 3522869)) (node (lf 10773348923200854310916) (lf 123709085556937) (lf 139104396091597) (lf 3342687))) (node (node (node (lf 1237127) (lf 17046683655) (lf 1237127) (lf 1237127)) (lf 11879702701) (lf 68725718605909) (lf 17114816731)) (node (node (lf 237589) (lf 14227767363) (lf 237589) (lf 237589)) (lf 175926222913568) (lf 15101272225) (lf 3449251)) (node (node (lf 14966595743) (lf 138553498501216) (lf 14966595743) (lf 14966595743)) (lf 8560262142083443769480) (lf 136904835915977) (lf 3473729)) (node (lf 15503581351) (lf 14430134419) (lf 69826572574767) (lf 3359079))) (node (node (node (lf 95118293049477) (lf 16644276252) (lf 95118293049477) (lf 95118293049477)) (lf 20669825044) (lf 123709890977949) (lf 16980484285)) (node (node (lf 5838725143) (lf 17047249022) (lf 5838725143) (lf 5838725143)) (lf 1613893) (lf 1876069) (lf 3358995)) (node (node (lf 53330676293661) (lf 139654889193596) (lf 53330676293661) (lf 53330676293661)) (lf 7315497029) (lf 16040960235) (lf 3195211)) (node (lf 102816082665643) (lf 121510599237781) (lf 62129856913457) (lf 3506545)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (lf 8707709974640019669132) (lf 119311441764553) (lf 2056371)) (node (node (lf 5436219409) (lf 109963645616186) (lf 5436219409) (lf 5436219409)) (lf 9224218816401005428890) (lf 69825498701855) (lf 17114800321)) (node (node (lf 120407060603027) (lf 15436734566) (lf 120407060603027) (lf 120407060603027)) (lf 7822338331541218279556) (lf 1044961022799544484) (lf 3309867)) (node (lf 11476983971) (lf 1695943) (lf 68726792429613) (lf 3408215))) (node (node (node (lf 10000375941) (lf 14362001415) (lf 10000375941) (lf 10000375941)) (lf 16040583343) (lf 6376087579) (lf 8523849851)) (node (node (lf 10403094675) (lf 116561118134336) (lf 10403094675) (lf 10403094675)) (lf 106115691405487) (lf 1585320401457348688) (lf 1144050660901912768)) (node (node (lf 8117414157133615939724) (lf 139652204838996) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 44535120437257) (lf 9076870068535266164902) (lf 3473719)) (node (lf 11611185285) (lf 1728595) (lf 139104127590573) (lf 3473761))) (node (node (node (lf 4899020805) (lf 105563585773596) (lf 4899020805) (lf 4899020805)) (lf 11879686289) (lf 53332555767837) (lf 2072701)) (node (node (lf 696341) (lf 15033172035) (lf 696341) (lf 696341)) (lf 12953575585) (lf 6913040483) (lf 3383707)) (node (node (lf 14966579351) (lf 16644866148) (lf 14966579351) (lf 14966579351)) (lf 1679555) (lf 16175145189) (lf 3178821)) (node (lf 1368201) (lf 51132995625029) (lf 140203907735783) (lf 3506535))) (node (node (node (lf 9961593105864873607174) (lf 105564659515436) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 2539542) (lf 123709890928845) (lf 69827243663455)) (node (node (lf 2214780949) (lf 117661166649416) (lf 2214780949) (lf 2214780949)) (lf 46734143692805) (lf 59930162520101) (lf 3424537)) (node (lf 53330676293649) (lf 14027432133) (lf 16040943787) (lf 3342667)) (node (lf 102816082649251) (lf 990910679573217428) (lf 13577312605488510992432) (lf 3424627)))) (node (node (node (node (lf 1335443) (lf 10469212167) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 136903762043081) (lf 1126035161941164210)) (node (node (lf 11879456909) (lf 123157785346106) (lf 11879456909) (lf 11879456909)) (lf 139101174472891) (lf 105785658223678075989245982) (lf 16980582641)) (node (node (lf 120409073868947) (lf 2031823) (lf 120409073868947) (lf 120409073868947)) (lf 1630279) (lf 61029942616103) (lf 3178801)) (node (lf 15235113123) (lf 53331750395977) (lf 139104396091627) (lf 3178845))) (node (node (node (lf 13221666949) (lf 15301640199) (lf 13221666949) (lf 13221666949)) (lf 62125695688749) (lf 14832853147) (lf 8523833451)) (node (node (lf 12013723795) (lf 126456722931776) (lf 12013723795) (lf 12013723795)) (lf 140200686117023) (lf 1585320401323032608) (lf 3227907)) (node (node (lf 6375612447) (lf 131955757547606) (lf 6375612447) (lf 6375612447)) (lf 12101532526851584983048) (lf 57731273498697) (lf 3391803)) (node (lf 1026915284114751620) (lf 6107619411) (lf 8855504637150434525356) (lf 3309923))) (node (node (node (lf 13490004101) (lf 10469629980) (lf 13490004101) (lf 13490004101)) (lf 12953460881) (lf 68725718556749) (lf 208915598884956)) (node (node (lf 117108525670533) (lf 15435874371) (lf 117108525670533) (lf 117108525670533)) (lf 565315) (lf 106993846205060452603936802) (lf 3195149)) (node (node (lf 35736342749213) (lf 16644882534) (lf 35736342749213) (lf 35736342749213)) (lf 1925315) (lf 136905372803273) (lf 3293511)) (node (lf 1400875) (lf 1531270608053633044) (lf 140203773452463) (lf 3309933))) (node (node (node (lf 1695889) (lf 116559775957036) (lf 1695889) (lf 1695889)) (lf 2031808) (lf 139103322218653) (lf 210015244632158)) (node (node (lf 153933775552532) (lf 16644636744) (lf 153933775552532) (lf 153933775552532)) (lf 97926090784102505085681668) (lf 57731139018789) (lf 3195163)) (node (lf 123705863938193) (lf 15906480325) (lf 62129722712165) (lf 3342673)) (node (lf 1053944579064422562) (lf 1761367) (lf 16175194349) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 12885426183) (lf 1089541) (lf 1089541)) (lf 11879702699) (lf 136904298930377) (lf 17114783975)) (node (node (lf 7674638256168252833928) (lf 16644522042) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106115557073053) (lf 122610245099679) (lf 16980517057)) (node (node (lf 10478164982626875768844) (lf 17047347326) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 98531217821735768159698950) (lf 13208364209916567371814) (lf 3391797)) (node (lf 6778298403) (lf 53331750363153) (lf 139104127639725) (lf 3211615))) (node (node (node (lf 188423) (lf 2031623) (lf 188423) (lf 188423)) (lf 62125695672337) (lf 1810525) (lf 16980599019)) (node (node (lf 5704425491) (lf 139650862661696) (lf 5704425491) (lf 5704425491)) (lf 1581121) (lf 15101321377) (lf 3293443)) (node (node (lf 10551960966121102983190) (lf 125359358771296) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 119310502125705) (lf 136904835916005) (lf 3350935)) (node (lf 6912598055) (lf 14430150867) (lf 69826572574827) (lf 3424613))) (node (node (node (lf 9887652997286160605188) (lf 123155772080156) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 102266595197074) (lf 105181121531399715726983196) (lf 16980599005)) (node (node (lf 2080563219) (lf 2031811) (lf 2080563219) (lf 2080563219)) (lf 1614019) (lf 15772475619) (lf 3260687)) (node (node (lf 2214830097) (lf 138554572243056) (lf 2214830097) (lf 2214830097)) (lf 5436448837) (lf 7449976939) (lf 3424585)) (node (lf 58827831877675) (lf 121510330785989) (lf 1974385) (lf 3408241))) (node (node (node (lf 1695919) (lf 126455380754476) (lf 1695919) (lf 1695919)) (lf 1414197357163397146) (lf 139103053652125) (lf 17114587327)) (node (node (lf 1269787) (lf 14228774996) (lf 1269787) (lf 1269787)) (lf 125907840344261) (lf 13134550210374361710628) (lf 3490077)) (node (lf 2617548835) (lf 15906480269) (lf 68726792478765) (lf 3342675)) (node (lf 11068532857727317475340) (lf 1540282755446259734) (lf 811091) (lf 3416479))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359103) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709976289488486564) (lf 9076798002144061472918) (lf 2023603)) (node (node (lf 5435957257) (lf 105565599039546) (lf 5435957257) (lf 5435957257)) (lf 9224227824150620029098) (lf 69825498701915) (lf 17114833089)) (node (node (lf 102815008792731) (lf 15301640271) (lf 102815008792731) (lf 102815008792731)) (lf 125908377247941) (lf 1062977070778040516) (lf 3227943)) (node (lf 11476967587) (lf 778319) (lf 68727060930605) (lf 3490133))) (node (node (node (lf 4630814725) (lf 1695879) (lf 4630814725) (lf 4630814725)) (lf 16040452267) (lf 6241869907) (lf 2040041)) (node (node (lf 5570224147) (lf 109964048269376) (lf 5570224147) (lf 5570224147)) (lf 1135012671898730668) (lf 53332690051153) (lf 16175079617)) (node (node (lf 6936696433977169445004) (lf 131955623329876) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1646665) (lf 9076870068535266394278) (lf 3359031)) (node (lf 11611185315) (lf 123709085524113) (lf 139104396091565) (lf 3375457))) (node (node (node (lf 1368199) (lf 17046757502) (lf 1368199) (lf 1368199)) (lf 106114751783085) (lf 68725718605853) (lf 17114816699)) (node (node (lf 5704491029) (lf 14228676692) (lf 5704491029) (lf 5704491029)) (lf 175926222913568) (lf 15101206689) (lf 3482023)) (node (node (lf 10671579287) (lf 139653010145376) (lf 10671579287) (lf 10671579287)) (lf 8560262142083443753096) (lf 16712016103) (lf 3506497)) (node (lf 1035923583015338118) (lf 14698569875) (lf 69826438324271) (lf 3408231))) (node (node (node (lf 112711552966797) (lf 138548935098396) (lf 112711552966797) (lf 112711552966797)) (lf 20669825044) (lf 139103053766869) (lf 16980353213)) (node (node (lf 712727) (lf 13422420040) (lf 712727) (lf 712727)) (lf 46734412161093) (lf 57731139264581) (lf 3490067)) (node (lf 4362346513) (lf 7315628109) (lf 15906726115) (lf 3244363)) (node (lf 102815948431523) (lf 119311307415701) (lf 62129856716849) (lf 3539313)))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (lf 8707709976289488437388) (lf 136903762043093) (lf 1859795)) (node (node (lf 82209907429036952849055752) (lf 12482895930) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 9224227823600260169882) (lf 69825364451415) (lf 17114734817)) (node (node (lf 120409073885339) (lf 16107044943) (lf 120409073885339) (lf 120409073885339)) (lf 8412634141899923931268) (lf 1062975421309026468) (lf 3326251)) (node (lf 12013854883) (lf 1827023) (lf 68726792233005) (lf 3424599))) (node (node (node (lf 11074117765) (lf 14362402902) (lf 11074117765) (lf 11074117765)) (lf 8781505959783715651750) (lf 14967087323) (lf 8389615723)) (node (node (lf 12013707411) (lf 117660629778496) (lf 12013707411) (lf 12013707411)) (lf 106115691405471) (lf 1585320401457348640) (lf 3162371)) (node (node (lf 8117414155484147122316) (lf 123159664394326) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 57729796874249) (lf 9076870067985174806694) (lf 3506487)) (node (lf 15369347237) (lf 5839167571) (lf 130307497500845) (lf 3490145))) (node (node (node (lf 4899086345) (lf 10469531676) (lf 4899086345) (lf 4899086345)) (lf 16174686381) (lf 68725987057741) (lf 68727732019293)) (node (node (lf 5704491029) (lf 15033983072) (lf 5704491029) (lf 5704491029)) (lf 1581233) (lf 7181475939) (lf 3178761)) (node (node (lf 14966841503) (lf 138553766936676) (lf 14966841503) (lf 14966841503)) (lf 1794253) (lf 136904835899593) (lf 3227973)) (node (lf 1351817) (lf 51132995510293) (lf 132507192058031) (lf 3539303))) (node (node (node (lf 1187975) (lf 11543273516) (lf 1187975) (lf 1187975)) (lf 20804059158) (lf 139103322218709) (lf 1720444884832075870)) (node (node (lf 1543675913) (lf 123158724870216) (lf 1543675913) (lf 1543675913)) (lf 55530236715013) (lf 55531981545509) (lf 3473689)) (node (lf 106113677910173) (lf 14832771277) (lf 15772442795) (lf 3440973)) (node (lf 129205167055019) (lf 972894631594852500) (lf 13577312605488510795824) (lf 3539315)))) (node (node (node (node (lf 1597587) (lf 10470088732) (lf 1597587) (lf 1597587)) (lf 7449468971) (lf 123709622493385) (lf 17114800375)) (node (node (lf 10805715081) (lf 125356808634426) (lf 10805715081) (lf 10805715081)) (lf 103916399599773) (lf 123710025195735) (lf 16980582625)) (node (node (lf 981871590655615122) (lf 16912449615) (lf 981871590655615122) (lf 981871590655615122)) (lf 56630687899719) (lf 61029808365607) (lf 3211569)) (node (lf 8338730055520019054755) (lf 62127843418185) (lf 132507057873069) (lf 3195229))) (node (node (node (lf 13221798021) (lf 15301927012) (lf 13221798021) (lf 13221798021)) (lf 62126769446959) (lf 14967070931) (lf 8523833435)) (node (node (lf 7748434236364146507923) (lf 131954281152576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 140200551866543) (lf 15101321437) (lf 3252619)) (node (node (lf 2080595991) (lf 16644751446) (lf 2080595991) (lf 2080595991)) (lf 12101532530700077023240) (lf 62129454243913) (lf 3440955)) (node (lf 1368103) (lf 5839151123) (lf 9298240007368015970476) (lf 3342691))) (node (node (node (lf 13490069641) (lf 13892812828) (lf 13490069641) (lf 13490069641)) (lf 16174817457) (lf 68725718556701) (lf 1711436586065690716)) (node (node (lf 85771907383428) (lf 16107044931) (lf 85771907383428) (lf 85771907383428)) (lf 581699) (lf 15504023779) (lf 3162383)) (node (node (lf 4362346527) (lf 138553901154406) (lf 4362346527) (lf 4362346527)) (lf 1925339) (lf 16712081641) (lf 3342663)) (node (lf 32438747504683) (lf 12544200348022960848916) (lf 8855513644349823500462) (lf 3211631))) (node (node (node (lf 1302663) (lf 117659287601196) (lf 1302663) (lf 1302663)) (lf 1531963) (lf 139103053717709) (lf 17114816751)) (node (node (lf 153933104447496) (lf 138551887888456) (lf 153933104447496) (lf 153933104447496)) (lf 97926681079912863791333380) (lf 59930162274341) (lf 3244315)) (node (lf 123708011454621) (lf 13758931085) (lf 68727060930667) (lf 3195219)) (node (lf 1417261) (lf 1540282755446358086) (lf 16175177937) (lf 3219847)))) (node (node (node (node (lf 2483101701) (lf 12886007872) (lf 2483101701) (lf 2483101701)) (lf 12819243183) (lf 1117015867454570696) (lf 17114783959)) (node (node (lf 1204243) (lf 138550948364346) (lf 1204243) (lf 1204243)) (lf 139101174472877) (lf 140202699579551) (lf 16980385985)) (node (node (lf 88521223397517) (lf 117661971955796) (lf 88521223397517) (lf 88521223397517)) (lf 127008023060679) (lf 13208337187768711561254) (lf 3424565)) (node (lf 3020201989) (lf 62128917192721) (lf 139104396091621) (lf 3244383))) (node (node (node (lf 319495) (lf 2031751) (lf 319495) (lf 319495)) (lf 62126769446929) (lf 53332555817045) (lf 16980599003)) (node (node (lf 1946329107) (lf 13422362691) (lf 1946329107) (lf 1946329107)) (lf 21475369008) (lf 15101305049) (lf 3326211)) (node (node (lf 10805829787) (lf 126458870415456) (lf 10805829787) (lf 10805829787)) (lf 8560262142083443769540) (lf 128108608659657) (lf 3375425)) (node (lf 10847144907794593103878) (lf 14698586323) (lf 62129856929839) (lf 3457381))) (node (node (node (lf 95117487743109) (lf 125354795368476) (lf 95117487743109) (lf 95117487743109)) (lf 20669825044) (lf 105181121531399715726917660) (lf 16980598973)) (node (node (lf 188435) (lf 16912449603) (lf 188435) (lf 188435)) (lf 1630403) (lf 15504007331) (lf 3293455)) (node (node (lf 4362346525) (lf 139654083887216) (lf 4362346525) (lf 4362346525)) (lf 6241787981) (lf 7315742763) (lf 3457353)) (node (lf 58827831894059) (lf 121510330785941) (lf 62129856946257) (lf 3441009))) (node (node (node (lf 927837191354318982) (lf 131952938975276) (lf 927837191354318982) (lf 927837191354318982)) (lf 1414197357163397146) (lf 9298167940976811344076) (lf 9408965512754617893054)) (node (node (lf 50029859659795) (lf 14362001487) (lf 50029859659795) (lf 50029859659795)) (lf 112713432342661) (lf 13134568224772871192612) (lf 3359007)) (node (lf 2885984291) (lf 8707854109071898083468) (lf 68727060930661) (lf 3375445)) (node (lf 11068532859376786243596) (lf 9076798002144061571270) (lf 203417839222866) (lf 3441021))))) (node (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (lf 8707655931444491223180) (lf 9076798001593970114710) (lf 2056419)) (node (node (lf 3288604689) (lf 12482797626) (lf 3288604689) (lf 3288604689)) (lf 9224227824150620029082) (lf 69825498701911) (lf 17114800369)) (node (node (lf 120407194837147) (lf 15302516836) (lf 120407194837147) (lf 120407194837147)) (lf 117111747289221) (lf 1062977070778040484) (lf 3260711)) (node (lf 12013838499) (lf 909391) (lf 62129722466349) (lf 3539285))) (node (node (node (lf 10000343173) (lf 14227767303) (lf 10000343173) (lf 10000343173)) (lf 12819226791) (lf 6241869851) (lf 2040025)) (node (node (lf 10109185061857406386195) (lf 12885549120) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 1135012671898730652) (lf 53332690051105) (lf 1144052860462170336)) (node (node (lf 8117288054694580748428) (lf 16644735060) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 40136939708425) (lf 8781695141208057757862) (lf 3408183)) (node (lf 15369281699) (lf 8855446076609906966728) (lf 132507057627309) (lf 3408225))) (node (node (node (lf 1630343) (lf 94568469331996) (lf 1630343) (lf 1630343)) (lf 12953460911) (lf 53332555767885) (lf 16846250171)) (node (node (lf 172037) (lf 14362001475) (lf 172037) (lf 172037)) (lf 12953575585) (lf 8302034753247350751392) (lf 3514795)) (node (node (lf 12819095707) (lf 126459138850916) (lf 12819095707) (lf 12819095707)) (lf 12175328519692063703106) (lf 15638257865) (lf 3522881)) (node (lf 1368229) (lf 8043744303020015894674) (lf 110620845065368920025317422) (lf 3424615))) (node (node (node (lf 918820095555379332) (lf 139648446742556) (lf 918820095555379332) (lf 918820095555379332)) (lf 20669825044) (lf 121510733455517) (lf 1139548160517701820)) (node (node (lf 86871553228934) (lf 13893173320) (lf 86871553228934) (lf 86871553228934)) (lf 55530505183301) (lf 57731139264549) (lf 3375385)) (node (lf 6509830161) (lf 6241755149) (lf 16846266603) (lf 3260747)) (node (lf 129204227498147) (lf 121510330671253) (lf 62129454063665) (lf 3359091)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 123709622509769) (lf 1859763)) (node (node (lf 9731940489) (lf 116560715481146) (lf 9731940489) (lf 9731940489)) (lf 106115557187757) (lf 69825364418591) (lf 17114734785)) (node (node (lf 102815008776339) (lf 16107823216) (lf 102815008776339) (lf 102815008776339)) (lf 8412670170696942895236) (lf 1062977070777794724) (lf 3457325)) (node (lf 15235080355) (lf 1958095) (lf 110016382146554406048989228) (lf 3490135))) (node (node (node (lf 13221601413) (lf 15033171975) (lf 13221601413) (lf 13221601413)) (lf 1450033) (lf 14832853203) (lf 8389615707)) (node (node (lf 14161191059) (lf 123158187999296) (lf 14161191059) (lf 14161191059)) (lf 140200686117051) (lf 12986944728738600452128) (lf 3187075)) (node (node (lf 8117414157133615890572) (lf 125358687682646) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12101532530700077023300) (lf 1908841) (lf 3522871)) (node (lf 15369281669) (lf 6107603027) (lf 139104127393965) (lf 3514795))) (node (node (node (lf 9740205138888510980100) (lf 13087506460) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 106114751766673) (lf 53332555702301) (lf 1711436586065690716)) (node (node (lf 5704425477) (lf 15301640259) (lf 5704425477) (lf 5704425477)) (lf 1581217) (lf 6778806307) (lf 3211529)) (node (node (lf 1318945) (lf 139653278580836) (lf 1318945) (lf 1318945)) (lf 1925325) (lf 16712016101) (lf 3211591)) (node (lf 1908901) (lf 1531274456545771588) (lf 140203773485287) (lf 3441003))) (node (node (node (lf 1302673) (lf 109962706092076) (lf 1302673) (lf 1302673)) (lf 20804059158) (lf 123709890928797) (lf 210015244730478)) (node (node (lf 2214780937) (lf 125357748158536) (lf 2214780937) (lf 2214780937)) (lf 55531042086981) (lf 59930430971973) (lf 3490073)) (node (lf 123705863954589) (lf 15906513101) (lf 9224444023324234498218) (lf 3490125)) (node (lf 129205167022243) (lf 990909030104334484) (lf 13577312605488242360368) (lf 3252619)))) (node (node (node (node (lf 1597603) (lf 12482723847) (lf 1597603) (lf 1597603)) (lf 7449468967) (lf 136904298930389) (lf 16712130791)) (node (node (lf 11879587985) (lf 126456320278586) (lf 11879587985) (lf 11879587985)) (lf 139100906021037) (lf 140202833862871) (lf 16980582593)) (node (node (lf 981886983952621714) (lf 16913129596) (lf 981886983952621714) (lf 981886983952621714)) (lf 98530627489893313900199942) (lf 61029808136231) (lf 3244337)) (node (lf 1351717) (lf 62128917192781) (lf 139104127639781) (lf 3244381))) (node (node (node (lf 7231862348606289805445) (lf 16107044871) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35737416605713) (lf 14967070875) (lf 8523833403)) (node (node (lf 1220629) (lf 16644571200) (lf 1220629) (lf 1220629)) (lf 140200551866527) (lf 15101321433) (lf 3260675)) (node (node (lf 6375596059) (lf 138552827412566) (lf 6375596059) (lf 6375596059)) (lf 12101532530700077006856) (lf 62129454227529) (lf 3506491)) (node (lf 3154436131) (lf 6107586579) (lf 1957999) (lf 3375461))) (node (node (node (lf 900799099506311300) (lf 116558702215196) (lf 900799099506311300) (lf 900799099506311300)) (lf 12550824099) (lf 68725718491165) (lf 208915598770268)) (node (node (lf 116558232961156) (lf 16107724912) (lf 116558232961156) (lf 116558232961156)) (lf 680003) (lf 15772459235) (lf 3211535)) (node (node (lf 6509830175) (lf 139653412798566) (lf 6509830175) (lf 6509830175)) (lf 1053962173398220994) (lf 16712016073) (lf 3375433)) (node (lf 32438613270563) (lf 1531274456545656852) (lf 9372026984762365821102) (lf 3285391))) (node (node (node (lf 1433759) (lf 123156845821996) (lf 1433759) (lf 1433759)) (lf 172631513325610) (lf 121510330736797) (lf 17114816735)) (node (node (lf 153933775552520) (lf 139651399532616) (lf 153933775552520) (lf 153933775552520)) (lf 97926681115943859833552900) (lf 13134568226422340206660) (lf 3277083)) (node (lf 1008911880453079184) (lf 15906611405) (lf 62129722712109) (lf 3227987)) (node (lf 59926672416811) (lf 1540282755446358038) (lf 1007715) (lf 3375485)))) (node (node (node (node (lf 4630585349) (lf 1597575) (lf 4630585349) (lf 4630585349)) (lf 16040468655) (lf 1117015867454554312) (lf 16577781975)) (node (node (lf 1543675923) (lf 139650460008506) (lf 1543675923) (lf 1543675923)) (lf 139101174472861) (lf 9371954918371161129118) (lf 16712081633)) (node (node (lf 121506572230797) (lf 123159530176596) (lf 121506572230797) (lf 121506572230797)) (lf 7896134315035445444742) (lf 13208364209916567142438) (lf 3473717)) (node (lf 6778363941) (lf 101553310987325458780586000) (lf 132507057823949) (lf 3277151))) (node (node (node (lf 581639) (lf 16912449543) (lf 581639) (lf 581639)) (lf 11215908654132681342992) (lf 68725987057755) (lf 16980598971)) (node (node (lf 46731190509587) (lf 1695811) (lf 46731190509587) (lf 46731190509587)) (lf 21475368992) (lf 15101305041) (lf 3350935)) (node (node (lf 10805829783) (lf 131956428636256) (lf 10805829783) (lf 10805829783)) (lf 8560226109437932765320) (lf 15638257893) (lf 3408193)) (node (lf 11745419427) (lf 14295916691) (lf 69826572574823) (lf 3506533))) (node (node (node (lf 95118293082253) (lf 126454307012636) (lf 95118293082253) (lf 95118293082253)) (lf 2523172) (lf 105181121517887267174711324) (lf 139105067180253)) (node (node (lf 5838659603) (lf 16913031292) (lf 5838659603) (lf 5838659603)) (lf 1728707) (lf 15772442787) (lf 3326223)) (node (node (lf 6509830173) (lf 16913465468) (lf 6509830173) (lf 6509830173)) (lf 7315529805) (lf 7449960491) (lf 3490121)) (node (lf 10994736874783114616866) (lf 117112149942421) (lf 62129856946225) (lf 3457393))) (node (node (node (lf 1187857) (lf 16644407340) (lf 1187857) (lf 1187857)) (lf 102816351084699) (lf 9298167940976811278492) (lf 17114833145)) (node (node (lf 50031738707987) (lf 14362992726) (lf 50031738707987) (lf 50031738707987)) (lf 125908377215173) (lf 13134568226422339960868) (lf 3522847)) (node (lf 6644080675) (lf 1695823) (lf 62129722662989) (lf 3391829)) (node (lf 130303739125901) (lf 8191327264458147414166) (lf 2056439) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p2455604 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x82403288668d8b18e436288f70cb618fc44f88e31236296c314871b0e66097c1308197158e02dc0668883157e219a362c63912c21a544a2865b15a222ec31f889f11c6246c52d896d129e18a436386250d8902c60588ab48d8f29dc38e8995033e220c0cb87190e421b2c36387310f0a2b2443380cd15951b1631c89610d2a2514349895d073225b44a7853705d2097c38d871f0d821b143ac87bd157a13ec265895695ab098439086c70f0a1c7c36287bd05d227da0fbc1f704ed2b4e07280f293ef27dc27d4ad18c722b3613889609597112c4f6c2e907ad25b631c89610d26257434b88bb0cba27b44338acd04be1c6c360873f11c6246c2a7896d12ca220a4f6c63912c227b434b88ba93db18e4566825f0e361b0439f89610c0e1a4c565895d047227b44414acf835a141a566c63912c2181c0cb89ea95971a54162816312892b163038ac495930a84032820b041a074c117827b058a03ec0a7812a958f065c303819f129e2b162a88506957b18e448d863b0c0e17fc55e832f062614a429182290bad2af630382e305d22af255fc2a1157d2b0e05b812e9583032c1e94abf80ca04b410580fb03a609ea55ec505129d2aee2d485068ecf1e6435cc3470d721d9a55cc06504192ade30482f908160fa255ac145022d2ace3d786ee95630c0c2854aaf932a1baa556c29703d2082a548c4d50a7e2a42555c4d50c3e0c7429e852894fb185c2a18a7c955308e42c28aa894b329643284aa98c621944553c9a505792a9601d803d04d92a8e27c85f70ca12a762328a9c9543032c1334789900e1e2254cc60915312a7e18283e8953b0ef41f74a9b89aa0bfc29e850a95330fa431d863d060a0d5a54bc1af0612142a54ac49507820ff24dfc9bf0e612a4e4d58a829523069c2834805900a201c38c4a8f932e1fda546c5911517135c282476189ba070429446af8d5e1d841a34a898b7e121c3394a87847a2a161ce85f0950718ac3284a819356194253fc7f10ff908962b185d7045608941424a7d863a290c306852894f7052421b849e94f30ccc042832e94ef032c1304a758c6e09da539c7fd0f031fc43c04a7185fe1412537c5bf0bd125b60d6896c94db0c742034a6b89b2141a534c763068d1bee36386fa94cf0ad415b807c92db16ac283860709ae25b43334a658d961cc413c4a6383ca0a2a530c47914bf0eec1f54a33855628ca528c4870ce104f609e8141850e0a2c0a08a5094bb090c03e4a5b8c7618f41ab44af8856109c2574a598ce2295e4f487f69423112425947c394221f0a52ac9bd07a5294e4de826494a3088c03e4a4f89aa1412526c5ab0a0d292e26a850a949316742834a4784ce27d64fa871a948b28bc1a0834305f60ea2521c31d0c3e100a4fac6c113e92906315858b0ca128de318865286d728dc1b54a3f8c02141a51ec5ff050d28ee3f087fe94730bfc2854a3786860d0417c83a8946b0b6c16e83409323098c4c884fa94670ab403e4a31843a050403e4a2f87120e2c1a1470f8fc21c3a516c24700f928ae3ed87b98ff61ee2514c7b90d821f6c2f84a278d821e9c2594a25877a0faa1b5c34306820dac18846c38d861ea2511c3ad07a5125e24b8a218c3a10024fbc5fb07a51dfe25989f70efd21f643e8249049a22d243ec86b04aa21f212ec25d143f25d439f4a1d8c1a142a462c8c50031286e41488fb00f928661df80b48f771fc43dd48899112206400c4a178d861e041eb45138a2619ba50ac91f12561a2449345158a2a19ba383c7d70e0d284e4f487a49423201c3ec4a0f84d603cc39288070dcd283603583470dae1fd43b14a0b86aa11fa504c60d07b2142a503c2bf140b26641354a03882e280623783ea93ff11b41f549fd934a0b124cdc99b057927ee25689f98e8a1eb63d787ac93ef1fec3d349f58e7e0b124f9c3bb080527c64d187da93df27a43ec49cb939620123e3c7f10f8d1cbe364872e93db06b44f5c54f0a0d27a6403880493cf1fc440549e58c7e184a4f1c4d50a7e14924f0c1450162039a4efc4870959277636089db8e3609724ecc4810cd9273e303863b0c7a273a4ebc3bb0801275623c866693a7202c394c7f10e51273e32c89cf06ad274640587f10f19273e1828504939b0ef430949cb900e1cf24e4c6c90e45271e1dd83fc938b03d438d89c38ff61ba24e0c5710ca126fe40387f6937b07cc39047e78d960eac36ac7e70bf91b36035804f0daa1fcc36646df80be083235fc06b0d7e1b7a4ddc451095926e60cf825e936f062c0e249b38a9226ca4dac2e307a526ce2d08506936305a415f49af8caa26b613089ab92fe1ff20f9c6c70f0906161068209030a07ca4d3c169134d26a64d282be934f0afc32989a58e7e268e3fd87f893430f14309499f8f6e267640387c2933709a44ccc73d132f201c39249958fe21d024c9c00500d61ac43fa86d68d6b0014359c6b50d65264638f898f8fc21ef24c6c4f90f7a1b1438f825e8e8f1b243a3498b88ca11d41ab498981b209aa4c3c7fb0efd261600283470d661fbc3b249838e82260612f897f8d861c724bec0050d7e1af24bdc6310ca125e6086828a92ef1c9413549758ff61c6a4b9c06b04821c4e36a87f30e2525c60b9816f00f90d4e1a9801892df03941fc496d88d211ec1ab496b8376170428d4969872e113c259496785fe0fa24b2c2390579) (q (ReplayFast.packedGroup 6 0x29141b5407580ea04f200cc83900311f2641887c88f6721043d947af907a1eba3d0c81d0f411f3e41488c48f2b20b43ca478f902a1e3a3bdc8350ef51de642287788e7718f45564357904a0d5a16ec04705b9011602289b686470e2c191431f87160c7a190c38b06410e0e412873a86370e0c18d431987060c6218bc383062d0c6e16a831a86330b5418c431785aa0c5a1abc81f06ad005e00b8356801b00341ab4015802a0d5a00cc8d700311f2646680188f67237c00c47af91b600623d0c8a300311e5646480188f1f213c00c477b91a200623bcc8e300311cee460801886a30d4400c42dd85ba006216fc2df00310d2e1a5801885b70b6c00c42e185c20062386c73b0e191be639d86f88da31cec36843478f420d1a035c7a100d500163d080048ea71e843a946b78fae1ada1dcc7ef07711c163f787048ea31fbc3a846e38fea1b8a3bbc7f514d11ac63fa86b08e931fd43ca46d38fea1b4a09dc74902751da63f887688eb71fc43ad47118ff61c42399c7fb0e651b863d786e08db31ebc36c408d8f5e02323bac7af0f1d1d7e3d7875e8dff1f8437f42198fc208623b7c7e10fbd1db63f087c88ebb1f843ae46dd900e1b72053c807014d17f63f685fc8ed31fac2fe47118fd217f22b0c7cf0ac11bfe3e8856089a71ecc26943b98eee0ee237ec77b07711b963bc83b88dc71dd41dc43698eda0da2370c76f06d10d1e3b4834684331c4410c413b8dfe04ea36ec6fd0275029e37180a68db31b94053408d8dc20232035c6dd00d51aee36c806a800b1aec00246b78d6e00121b5ca3506d52b8e01d8ae28b8f0e1c2e34225871e089209ec07902791b3601c86cc8a1314fc2844af18c322c1a556c3bd15e129f62098a7c837b166c556403d807a06f21dcc2d70771134e16c84d287430e041d042f585a60bd2249c385092512461c2849085ef0b4c17b42f385a60bca027c039009d0c6e01f831a863300fc18c4317807e0c5a1cfc381073d0a261c4828886170b6c18540578082015a1d4c38907510e9e1c483a681cf010c07340e9808603a24dbc221136d17561c785d4838b01140e2449f871a127a1e3c2df078d0c3616d830c861f0b6c18745d7871e175a2ecc38f0bb1138617084e089430e34250432385ba0c8a18fc2dd063d0c8616e832094f70e3453d49e18086278252ec38d071229725abc61f063a148a5aac3ad16a703941fb436d86da01aa202c4550809292e29f8a4a96a313542834b4f838608b25a6c0e511211ac63588004965f20141304a5d898e240a39cc7490e711cc640387309463025c51847f384962972356c00503461ab43f9870095cf11245978ae68dab201c36a4b4b820209ea3dac1b504d91af600284d30d7a1cec3da4b4983ca0a123eac6470509079e0f381948ec7092c03e46b38202001435986f48b8f0d1c2e387630fea1f52384c4010c1a1492379c48107f9000e3fa86f30e12040400181de968f194c5a2c9ab04cd2d0e32381e905092d06452831d11652cfe2d0850e967b123c2468a0c9677187c4f14b398b422c6e0d6850e880b033458d43ff87fe180c20246db836a09a2305c61f063a10121b6c7d70db50a261b683a885070a243058282966f224c44f848711212cd63158b1a86230b6c1884b33863a0ff2391c7490e46097a598c62b0ca52cbe2fc864e965b06b45254509835a13542844b2b875a0f4238ec62b0e392ca6217842d07f92c9e1b8836d067927662db89d8945b094c5164b258a962c8e2c88b2189ae141a58fc6530bf20f3a58ec4d50a452c6e38e826094ff0364200471d8e3a29fc3294b1981b2120420049e789021c744f3866c962f06bc2834b15834a07941014b1383ca0652588c3b309060fd2587c62b0ce12c363f986ad00091d363f7874c961708442f54b098c361374309478d8a6a0c5419783f50f121d5a361c6c30f19289e06180f08ff3289c3fc4b0788221002582c261160726f41e84b018e8e0afa57fc4510ca51dae3b5834695fb032c4edc0f91387270c4ed4afb8ae2199a57cc0cb15ef1bbc07c40f181e21bbe37787af0e42098219dc3bb06752bd6061826095e70eec20583ea95e3119421c4aef88de10541f84aed87360cd219dc4010676101a575c57d0cad2ba61ce80830be12b9e22483d09333266451d4ae58bf20f42571c0e101ba264a4cac2e913292a66240840694b727c42f84a3b81ca09aa389c197033e253c127c54f0a150916127824500f908fe11f871300d5273e38d84f693170e643dec15f09651c6e51d87bc8dd71bac3f887a915791b2e2be86508d8f1fc437546c18c72258431c869312ba1a544a28697117618fc44f88e31236296c05b865d0cb2098438c871b0d961b04398873f0d8d1bc631389608c4718e448d863b11c61b14495898b139e2a6431189608d931b2437846d78dae01aa570c0e5140d1c9639286cb15bf1cf415f4add862a2b6e265851895b302dc1304ad78292045a4bbc6cb01ca25da568c06504152b2e3a0896495930dd42864ac78a72141a55fc69512892af61cc84b28ecb1d941a34ab582ba0afa3bfc77f13d9265626584f68d8b1964362496d87a20fdc25380f28f0b0ba429b84fe8d8b18e431f889f11c6246c52d896115a222ec32e86930d2a25744a286c50d821cfc06582610e321b2c39886c7857a18a41178239110609dc15f81d302c6) (ReplayFast.packedGroup 6 0x12c2644c7a50f6227a43a386730bc60b0a643c23d058932062d58c8098f318cc63c4c85875a0fd2641c32f0a3226743ab4c81835a2e0a63fc23505852ec62b98bb098fb0eec1f44c7b8b7e2de4339863316e931e631a8a0c98ef03641ff4c758bf61462639c46507d531c631a866c96c70e745b14c6f845e17ba30ac6191122224c30a889f166e31b60728c6b93621cf43c489e914a30fdc2fc8a5098d300d41854c678186283a632ca050585318e4fc82c298c325d41304a1f943e09823e1c7c30a31306628c87cb0f8e1dd440583f50bf230623bfc399018a057c225877e98bf032c4b68a7698bb23041364c5b833e099a62cc6d50e31315e0728c55819623125c5c3f7171603ca629c15f01e531462a78504989f13542944c4d81b2120441c4c4b8c220faa524c54b14913126146828505220452623c7690ff905660ac82be988b26f413042c1858217c4621c76f0e85310650f8a76987f186420689c6946b1ac43a783168443031c52382c5003a28d20c5c221031530be0638c2f01f21ba44ba898704c600945604c3d8342098a617c01d003e30ba5a4c257169130ee12c8109050d30e60b480dd0d621b3c61c82c30e821d1436387ad01f212c40428399009d30e6108823d15c5303651d8c0d16a930de06688c48317062c0f84c3593962e02619c97514ed30c63b68742985f29541314c2d8e422acc3d680f3163212b2615c76d0e5530a61f48c2787d600cc1864c2583de0652611c0e301be264a610c2ff0a16307e30683ec93fb27f432b4c1d93de17a24f8ca8313e217aa60dc6c70f513066243866c982f19444f885e8982b1944609c9ab04bd30461eb8ba305ca2832607c2790146040613b82790aba040437c876a981b1dd43964a178892285c3274c0b8eba1e0a604c39d02ce2842603cb85180b274c51d49a78892269a50bca170ff92fee4808bfa980712045874c0187621c425ffc0e104d51f4e3b284cf0d69163e2c783470fa52ff642188e114192fee41788cb14192fe60b282c497ef055c07080f68ecf16ec33744598ece11625fac13504f12fce22985830c9d022604485f097e30e041c284aa8ee30b5c16983ce873f1dc41cf4bef97322f345064a6d8c3e29b25f6c5b90a312fae080827897d3059435d4be789b20b825f2c4d90a19077e2af81de976f2e945db857f0eed2f8e2bf857309ea1dac4be8be1876202ec1e9445d8f2611725efc917002e003400a87b297bb120433847df91f61f7a5edc63b0c7a2daa3bdcbdb0ef5168e5b585a311692f6e2ce85a90033243c00b800d002a00623bdc949120e168c00b800d0ef505860b084b297a7058c15f4bc5978a0f445ea8bd286b70d741ad83d697b30b7c170861297af0e041c284b097ab0f441b083d297a71ae43cc845c8e071ac43814bd1978a12425e7c3af0da92f3616b82d307a52f2e0aa82be979316ac3334bc782aa04e40794bc5875e108c1e84bc3826619c25e0c387070a19b25dfc2d705b21b525dec6371777122c3384bb98c6e170c3374bb7974a13fc1778776976b16dc29247078c6e0afc39e89970e6227a4135826914ea09e45c086710cde03740708217030210ac080803d0e0e1bda5d9c0cb17252ec62bf87648fc7057c22583990fc52ebe00580d6975b1dbc38f4bab89022ea62df866c974f12c42f28672974b15cc26684f897470ebc21e83d0974303ec2408438973f012407c4b9d8c76165c33347df801a1f7a5cdc39d09612dae4548b6a97272e4c130478f801a1e3a5ccc03b007203d24fac9f504c12e5e1308b9582d22e4e50f82be97231d4418b82630a321db438f4b8f8f721d625c6c16902ba216a5c5c7890dcd2e2651585ea8fc71f8c2f74b87818a112c1e84b858c6e29425c1c4d50a76141a5c0c63716f108a629185290452175a5bfc66d13a20fd25bec43d088e1daa5bdc39b07262dd23f1c7e30f5a12ca5bcc5bf0cdd25b607283ad0e321c843c48ab303e625b25bbc5430a492d0e0068b4296eb12142458a0c96e70ec406e80a68ef700543bd4b7187620f425b7c69716db19fc45d4b6b802e005400687a096d3274c3374b678b021e12376c75d0dd92d9606e80f296c70e5c5064b618abe0016002870b03bd2d7e18e85230c1a0ff25aeca3b04d209ac4db889096b715c42f8478f802e00543c747df802e1f7a5acc79f09212d0e00b80150f5d2c1e34b8695115d2abe07288ac85d70bac1eb4aad8e5a1dd41fc4a69847217c2522c6170c3224c251ec50b0a0e0dcc1854a35955e03e24dbc0d9036a29f2471c29500be080a46fc60907d5236e49d819b11962404417899291af08d42ba8a0c8dbf0a5436f48d18d7e1e8a466c309006a16c410647d583ca1f5400b48c984b22d0c00a48c584d60984460c9750e4d228e3248438909f19240898495087120e61ff84010c3e0c8241ac4d70c2520b612c825706a120a61bb837307dd209632487e9050d207e028809a902b181451e4807890a121c3b586b90dca25f426786d48ff7096450c47f5820a0a0a3f5c7eb0fe3095c14547ef8c120fb23f6c61107dd1fae32483510fd2096414545278a4e180429547e982260d423f0c8fb03ca07a400687df802a1f3a3ebc61104ae1f4616d83ee8707078c0f2838300f91c06017806683472c3435a87010eca16240d1436b915207a400688a903ca07a400a87a0827b))) (q (ReplayFast.packedGroup 6 0x17945cb4817877610341f545e58bca04ca30ac62d0af619422f2c0ed04d50d7e344889282b305a41624133826609c44428159111e29dc4bf835e82b3056425183c9193d0d7e3a082bc82b309c44428133112605a416287410d8e05642f2889d04e2221444981690c2a04cc443888d07e60d7c447840d1032223444385e5113a04cc138888511260fcc1af888f081a0eec0b482c50e8a1eb43a086c70e7e268c4ba826104be327405b81970c5618b431783eb113e10ec34389fd1132160c53586b911122fdc40b435f82d20b143a287ad0e821b1c39f89a3089232e45fb84b313fa194c1af862b0c5a18bc35c88178f3e124a0accb4d01ed04ce0ac81330bca227440b8887111a29dc38c897f13d21ff466788930d3e09c43448899110a227c669862b0bbe19ba669c23d0cae114c2218c0a99a315f45414ccf82b2179444e8ccd88922c0a4e2c0e50196271453b4159911e05644498c9f8d12224444f4af18fee2a0a448c88f1126105c2f2889d110e223452f88910776327c462826101b21c645788ccb93d2300a52fc62b01ca28ec46287270e52030c4d1880b1506194c587866f08460d942ad8458944f175c46bc07100ad0566138888502d2056420688d682b309c4442816902b2235e44880e501ee25dc3734159894609c444285e5113a185409983bb11ae0364200848102b22264343889f14072c3c4e5c9cb136105662f2889d04e2221440b8887111a08f411a8a03144e32b40ac4a03900620044e487ad1405289e32886570aea18bc2268a0c940709c44428169110e223412f826100462b8c0bc888891af09c44428169026603c405b83eb0876235c37480f691af179444e8817110e22344ba89a3193a195c315862f113e1a1c44c8849847a05662c188d682670384099889304e222145028158903315142aa8819113104ce099889110920554664484981c210440788a27016e032c424888f08de297a099c0e112ee1b9c51d872d0eea03d407b80b702ae05440998893109230341fb888f0756280a664c2711109331e0a580e6993b098464e8652998b0b8c02483409987036418984029983039465fc315197e0fe42fd826d1856147265fc7910e5e09b2535c5710afa29ac44a4cbd90d212d41f54cbb82d232e622484ac996f1b244084a138ce2284c2564cb58776103430c8c3f13e621a40a583eb196710b424f49d38cde274c1374cb181ea02ec06486b0995f110c5064b698a52148c0da85b716d209a25c7c4f7171e0cba651c62f1622328c3294cad887e32ae317865299531134653c5830cad3296329865106ca10fc3b24ca393461e2a241c48909062832650c76d0f05327e05b80c31402212264ec0b708760faa64dc6d70d62326605c826094b7296c32b4c978b0a195a581c0cb135a032c3298a770bf22c0a445c3b3091a16fc18a8b7e8aeb15d44454c0b846a235c506888b8c5a1942444c5e5113a12b4645888b083210ec228884918160fc41f58301077e222264ac5c30b762832649c57113f932461cc8c8f8a6a29ba605c0d101a622224ddc15f137528462a2852a912f302c19b4819912e14bc2f2889d1032155c2a7888b064222542be84cb1422223c4e383bb0902322c3d387b9134613dc32b82e308760fa2508c57d0732265450887ad0f7d322629a831506692b6e29885bf15b52b762df8adc98db098405b83ea8e371c6c32b4ba793522a0a5aec4490cad2cde18585a906e2199c30385068bcb09c44428695112617945cb486988060ff40a585e78152039a2f2c69504e2221433f8693113217942f38627016e032c061888f14c221222f3c8930732224459b816901ca12c4135872f0f61179633f889f0d26226413888850d2a224c2f2816910d2224459b80e5191212c42f38c6490d319fc44f8271110a1a5444981690bca222c31086270d2622644468869112a14c444b8b5d063a1c9c39689970e52324c4ba8ab30f5a1cf4405888f058631fc065823d174e30f407c848b0d9921a633f889f04e2221434a889302d2222c31286931132205c443888d18da225c6488239047a08d443485ab035a143c17182ff111e032c647878710220f5c2238c7a99231a4c44c867f113e16fc13888850d2a224c0b486210c4e189440b8887111a319416180d901c21cf43a1899713d21dbc1348b790ce606ec319863509022d8c20085ed0c1a0f0c2b88507162e069c4444c6d91161a4c44c8271110a32045558869036a30e611c899a8bcb31b444586270cfe227c349889904e2221434a8893102e221c4468169192a223c06585e50e7a1cfc3a08997133a27a44ba86c704d209ac648826301f203640bd801d07fe120461c45e582d20b0c63f823d0bc9325633f889f04e2221434a889302d21884313869311320eec6498c9516032c044084c95863a225c2df8c910f9a1cbc3398b1904d5324e1dd8403187e052c24f80e708ca02a41f54c9186260c7444b85bf191b2de42fb85188bcb205c443888d191e1ec43f28811174e120424584850bca12cc64885bf0b76225c5ba831d088e3232648c66f0bd218cc1b28b748bcb17945b186330cdd323e443888d13921b24397826904d62d7444b81b915c6031c131801d01f131b633f889f11221a5459b8271110a31b44494a518e5a1ca43ba880b14a127e64fc84b0991b30fc4474c69970631a42824c8b8732) (q (ReplayFast.packedGroup 6 0x185c5bb4265819611241324d8b932e26226c4c37702551bce4ce89e915b62ea418986f29b0f191c32285d68fab265c4f4826b163219c210fc21f0bad0e7e357839e840300440058a63052a019410087d496270704589476383ca00440058a63052a1d8c3ea828300ca361608287f380221fcc58a4d838412080c2b8819709f136064a589590afa257a6bfc3df07b604ba6bec39911ed1d8e00882011afa28c410e8d7f028e1d8a6bfc1e50022002c531829502561fc423b80169af716646bd420183ca00440058a63052a095c032805f002e28cc53384df0fe2191c0a382b9044e08ac100856e9afb0794008800b14c60a5412b81a5162a238c032801709be1fc4113814700f935ee2d680169af30c0406983ec9aef030c0ae8a469aeb260c15e4d73917635c634488ae9adf25844a0868d12b135b6094812d012201a2505c34f141535ae15085ab0c7a199a531c295021a19244168a629ad310644b34b0d819630f4586826296e3032c1e840bb81762dc22eec635090a19b42ee84aa9acf0aac1414d6584ce29064bf8a409ac704340954d6188920f5a549ca9304cd357e031820c9abb191c6adc2ab03da0a12532c0fb14c9327e4c389a3193d1fc632387f084cb09944d586549ab3078c1014d578c9204341434d558b12113432b4d5392ea097a6a8c59f0b222f7a589c25709ba06945894d0d87d634346854d4f8776271c434814b1a1600240734d4b812a0742698c72f0f812ed60da8bb49a3f043409645c983d216542e4856e9a2304344514cdb8c1a14125e6cc1f0a09201e5df8806978b2f345e24c698c2e31a2466c307119932560268d4a96e702ec5b94825801e20924ffc3bb13fd309626f8c2498d70e2c1c78526900f0e144034c0b847a302a608ccdb1821276630f89d8978b0e145e24c23890e31aa466c02f11992dee1698d10912f14dc44b4b37870a2dea187cb37061d0e1e1c38c9496c70e045b14483870a120a5bac03b18452cf61c28b3c945f0e145ba413d945e04f240cc60d1a3d14e629c8818913b0b4c44e488b8c6a222a5fec91917f91f5612b87d490ab14fc42a4add8a622b72446c5a711191f5e12c87d6904b192441249958a662652563c4d5158d284630b8a10984b095c612484f8786213a03ac06f00e933766768cdc9687244c5a14cc98c8e3322380c3750e010c8e02383228643011c1904bed923600346984755875e0ec44be87550ed60c5c5f64d4d947617f639785fc938b01244e24d4b8736059c19a86ed01ed352638c82609a8f07a41454d4585fe0fb26a1c8d703a11bbe3778d4181ca314a69fc3990a6a0cba69ec72504d134ee13888ba9a7326ac32b4d3788c211ac00b4d35818605745074d338a6a3302698c91b002e00543bc4d2f91de2dfc4974d2d924e0eec49a4c49899614cc27c4145851a05146244435829a10d424f4ce7890e3032412c11304b2004c0048355104a339c1454d2b8a6a0c5463ac789133a31d41fc4d298b560832693c0d30f5d22660658898983b30743394d2585fe2a2e2a88a8a989f14fc62749b5899217ec4da850a961b066c5864d238b02346c5158a6e98d313542918229069e158c634431f808e0c7a690c2990ccd347e1f483eb006602a41704d1d8c220ff268dc19f0b0233825bfc5350b7e2dfa37fc6ff1019346626e81c10a4905ae1cd816b0965345e14a810902591b0e36183fa9a2b2fdc6524d1387360cda688c2e705da2612687ca7b080d267e4cf8518912f0ba41cc889713d90b060b4839905811f0e3e185e8963f261c4d18b1e9a0f2a5c1848d0709ae343623b846700191c6e1f683eb05c610ec38d84f69a170fb41f5837106190d7e1cc815f08a20d7a684c1ad10d5341e54b80d30c1a0fba4bcc1f112f134162c28a829a070b8c1c88049067d276618e8b5713b20ff2680c36f075133fe3d4896899fb250c349893e86230dcc1884cfb92521a4c4924cf9915a08e443a4cf799ea08e45b788b899eb220433f888299e722ac11c887299e322cc11c887a90f322c411c887899df33bc350869712b533be45a86931171337e66f88bb0d0e22d2676c69f0d4622d2675c31d068133a64558697125129063fe8a4099cf088c0f84ce58afa3382671cbbb0dad3386265853109f1337e34586a112b9337645786a1127d336e16b82d307a93366063804b01f1335e3b281dd0d7527fe20489fe951f2a3c3294c1980520c4257fc62b15fd215626a81af034e0b74294478f90aa1e3a3e5c7c710161f2c3ba83f50bf219b25bfc315090e30642fb85fb16fd33561dd840908da30a2669c9130b2e16a45a1452b8c3e151c18e852a999f0eac2fc8bdd0871332631f864917bd089e111822703292b261bd8ac899730f1405584389957005400680d4993f2b943274bf78c5a15e43284b4d87a617ec27b4b0d89ea2f8c1d783d2959f110424284ac8dcb1d9437286330da929ae1cc84aa8fa713343e94445888a32aa4c8c441090a12aa44ecb0d0e960bca44dc3eb07d202dc17189908a37084c108851a91330ba41e940bd8336068435880bd04c122460cd86b4911305c4444488f8b92136c292488d849a2ae2444c16d00f9206626a85a1159d020e04180850be11fe6099889a86bf1fe432b413382660d7c13888850bca31541358891132e1cf44d845e581da03bc5c9435f913e33241af81690e4a) (ReplayFast.packedGroup 6 0x2d562cd8bec9613191412b8b089587034c18383f094e7066c0d14a5d890219ca528c4d5060a184c3238649168528ae4de889894531c8455989eb8f5a27460798b19191526961f4803307d5264e23284751685245e019802f02591c7638e825e8b93136c32385c89227102c4b3490b8c7618f45a14907892a118c481c3c11a2101e605b80cb00f123ee4af8943082224da473c41911530bfc1f8438f924e218c23c895e86bb12b41ae84b0871724a4432847708ce2f7a1c4c47908ca11d43c7418f92be21fc4ac863f0b4a199a03cc937102e24a2024c913031e245c02486951205012603c80e5120e0124485838b071e28440da807904d20dee2438a50809301e413888a9120e0dec1c5838916fe239c2ab8169132623ec20c83430092039407b8cb71511264e1bd890700f2121c5aa89d1151123fe4ca83d9945617a203cc07911fd0e361ec82c280f30e2c1c68c3f11f609c44548079128e240a03cc61907160e342088078928f032c5cb491b852e199a487c31501ca31d2483c18f1b32245a45fc3151a7d05861ce816086ff02e4063897c831f244c1bf818e90f70724101487988323082411c42710910dfe411891b0c560dec1bf8b0116f2242c5d38d3d0afa06d443c890686ff208c1bf48798a7e31aa1bfc14f123618ac0b4891306fe194c21d862714b90dfe315837b0fee200c4cb89e90e8e2724134866f057a097c1308217047a0dfa411c87910f6244a1bfc023117e208c1bf82bf04d609a404f813111df05ec4c9487b8d120afc0b4890290f31cf439f899712ea268c12f826100460dec2ba88bf10460dfc1358269013e05ec35a89130d12240c652862f19521d9222bc58308ae195a438c17d000921be2c286508fe317e45d446a18c7e199a2ecc3bf05bd01e603c83fc874f0ba42be83cf14e6193a03cc38b00f20e341d343d9988617ba1e3c97d0afe1daa1d3c3ff0786039a1bdc90f12261a844548693122e1a1c48d869f12060e2c1c68ccd11f630fc47f8349890e280a188c1ab1abd089e0d5802b0419083e26a8b6883df0af44d28a8280f7037413640739b0a30e4039807b031f09c4454407b84e22db413888b30b7e18fc14c8695115e2284453881b040221ac310807b1b2e0d6423d86670b5222c468d8b890f6e08ec11989e918f501ee45985bf0cd22284453881b053218fc12b85db09be07bc3f88285020a063c15c856f041e089c2b88597032e22c4670853117121edc691823b13d2361a039cc391b0a364431086690c7e0a6412b85db00e6199c23d809900f6365c26f81ef0ade063c142407b8cd20aec03c807b1216241c15c8d95169221c204cc4d913d501ce34a80990cc218fc14c8695120601ec03c8073069219a415d800b05722d24034817715862e5a160c1a7034a16ca0c7c22b0bb1026612b863f0532176c15d818f1b2e07bc14287f1020a137c3098355040219a400580130ae2165c04c83c706220b0415c8071044e34040cb837b10de155c20986611b350dee15d88791ae90b0633482bb00160b0204cc2bb031e365c2cb81ef05321fc408282570c7e0a1426f861306aa0804334800b08f20264160c06900e20ae204cc3bb064615c42ed82c11a020e9c02a80990aae10646bf834085830eec19182010576002c6ce830d1afe0f642ab834300aa05da0c7c201053218fc12b834d08f61a5433385710b520dec1b9836f1b3a184c0c7818903260a1414581050582189c1f442c1857621ec4378879128e24ec4778535058121ee008800b0026155c06b812f02ee28c46a5486f857621ec29885bf145208e4679886f132a1eec3ee8877073229ba514c5310bd61f6c3dc8b8910e62654437487b90f633c4491893d11e2067c3c28537073228a26cec669057618943138d9b07760fc419180b7067a34bc6cf8d9d047233e443b8b7f10dd367e5cb893c9b3b14c42df85eb0fb2265c2df8b89147621d2697c9471a5e24ea6cdc2570016004c06b83c7025e04b403a817714f6278404a83ff068a0c826cbc201053218fc12b800b0026005c0868469051635b40c989cd01ad364661c82990c7e095c00580130c4236641008d970cfe253c26c81a70a9e184c28385a90b2e005c4e680d71b21366633f891a9b2f30e46c28d970cfe255a6cbcc390cfe3654441499b836a266a5c4c581171130e648b8201110236144aa8c3909b236544a64c39922e080444085db1b2e25340d3854f0a0e142c1b985b5184a06d41388c391171365e6c28955122e08044408d959a361f046c9c9c913712e2668d8531171127ae0d389ea9b0f0e5c63d4d858bb6137458986170382151463585250a5209c46c28881117208e46c382571b26184a6c3c2570bb6361c6ba81eb032e06526c9c31304ae176c6c989430d1235d40cb8195184a07ac2eb4d93875605a4162873d0e7e1e244ba896f14ee24dc1dd89289b0b185c26e82570c7e184c33f82990c7e095c6c24d91869a04342178d6c9b0b08946c24d898836104418f4d8589ba095c3048667085e11ec00b81ef0fe215bc2e88285020a0ae25abc54316ad298e06589208fe72494666893e8403298c14a801103ca08046c28b15146206943f9820b020a36226c2c29503ca08046c2828294c70a54008800b14c6079410080171b0a1fc26c7c9870f722d32551c71f12fe263c3fe8aa29b1b106c2a1834496ef)))) (q (q (ReplayFast.packedGroup 6 0x1663f58873123e35ec39f897519e638d41308d7b0e7a265c13580ed02d2088407080dd1476247469e87450f5a1cfc4ba89e911f2230c413825f0332067c35a86b714c61e5c44988e9136e248c5bc81bb0bee18cc31a8ae30dca2d8c02c808c912718fc08c864b19162af424084850876117c5ce83590fbe04346d247eb9c6a192c4a387eb19fa224c1508c2e912720c443b47eb928e192c71a8cfd128e032c41788cb120238d461787eb112629dc5d986370e321c844bf816502aa1cc44f481f30e8209e45c08bb90ce22594215893d0d7e21dc6fc8c810f4624ec24882ef144530be42d8b8d1be11fae08c883110ee30cc3f54831988225923f5c73f0e4e202442d863f1c7220c413580dd01c230bc0a78e4308d204346b187eb0ccd30be31f80cb105e232c4808c7f058608f4721842108d204346678df917922f5461788db14a5390e31f8049106236846fa8e4303560d4a6f1cde31019390e31f8049106236846fa81bd00c60d4a720c59b03d208123f5c06303fe1faa6b1c4691ac538fe17783d69c7b122c1c34e3b98c21e9a4c1c98312c938e623d85af0ccd38de666895e8d9f1ac4367804e9c6b25044a389269c6717e43198bc49c631d1c4d845c59c56117c3cc86b90c6619c4337848b0b8a0db2717c17b15c538b623d84690fbe1f842cd82089c5718d424286709c530b5c1698ac111852f9e2ad866e86071534287850706062f9a6f6c9b90b1634e25f0c6090c92191c6f648ef804609ac04f88ee818303045f047618a8a1d82477c2bd057e09a4043821111dd14564cb89e90daa14541344513932e27a42898268817b0af415f8b89010e054c05e4c8d8b7e26744f48c8c9c4f06940e081d09b63135c6d84a41948226e2639c3bd18e538964be86fc9c47166c14b81e9037a081412580669c431c643fb8c9c9c3f050c24f4c278b36368a53dcc2718f902f636b80bd04bd29a60a382b8886b14dc2c0839914d10c3e31f840307fe184453d84351b5106c62a785ab035a06c4187850e9c3b135c2cb85069c3716fc3394a55819e0bc452a8e1297c331145f04e19875617e43ea47e78fce1f5270bc0cf05e2384c4de83d69c2b065c12f4e13819e30f2708c23918c7318c55e4dd9853237626acc2431ab1383e0cc825e9967186440b83ed05fe0c8461f8403029632ca706c2590c25382e2438a6a9c13137c6fe4c4d989a19c2703c7f70ca51d8e3b182950c2218241de83bf05be0a1456181e90019381646e862b177d045614281150515380e1b985b29c0313746fe4dff8a9a29c26fec25713c937ee4cb89e904d6313458749899312290a384c727101209ac134866f01b206d42db870886f70dec1354df9870e31e43374df78ce619c431a8386936f09ac4db8268822b051c08a49a184b226826fac2590212351c00a41b18c7e0a645e4846908f6018c0d881bd001931de1898c769be708441344df1819a2e4a53fc6050c2229fc1354def810a12ca68ec6051a3937b66cd83ee9bd700bc1864de98a46149c26481b509ee34c41344dcf84b2373a6ecc10d1bb137860438de09a1f0f0c68780b49b9f0f0c6e747f19892177c28c43f78fe20fda6f3c2ff0aa20d0258bcb17061614124c6c5f7131937961de8c289bc71db456d4d7588ca35d26f0c08b0961377e180803699930d743b24141999205026eec983057d34be69789488fa30b7c3e84b018ff22c045c24ddb8cce16743554dd988d204a26ebc4d51161375614b8bc8990b121c6424dd380c61f3a2d2c6670b4a1aaa634c53b18d137461de8d10981f18ac2024bf597ea303a6e7c1090169373621d84ac9b97190c24c867c9b930c240d8850c8b4f21fc2d38595168516462cf8591168536ce6d988629b8f06bc0d387ae949b06b45264dc58b5a16645a149cf8afa273a6e1c6870d1224fa6e0c4671b3536fe2358b42939f14dc4e74dbd8a8a155c1904dbb82c62e4a6dcc3bb19e136de05b80c314022192655c4611955349e0688d269b6b166c5a14db388d211ec5a14db18b2e14326d7c86907d90e2e1e48389071536b66cd850a9b5712246454091825204b409f809102ed36a614c8286995711ac2048cab001a005416e89c69b4f10246cd8c7c9b4b0f0421c4da3801a005400b87949b43005400680170f91367e16d850a9b3b0e842554d9b86120c141ab8d99802a005c16d4d97860a16b42874d9188ce11dc5a14ac388ee2b0a551caa304bd168e18080d307e1164e45a85930b45361e0218047080536160e583429aff004c0734d738d621e6c24946a39ae61a8c3458944957f35fc55f89629aff19fc34489429af708e40ac4d7588ea2daa6afc0b71abd27e60b489f9057d353e1dd8d4f080534262b885851a122e0a6afc43b102d331e66383fc9a971d6c1974d378966108c2494d0d84b21eca683c60d0ae2141a66dc2ff19b635a2678c2a108f2199c4d283e90b5e0c32362c6c50d82196c46f892a922711bc100c3bb12250126024820099d701246864a2d809228b265bc0491af532ae0248d368ec701243b14c6b809232aa621c0491a0d22260248888801b0124006401580920052464c049119109160248244802f012400b4a31809228c2533c04914cd0506024814094670124519407d809201f24b8c04912e130e63fe89c0971308d415e42fd80a60bf4675487b8b9e136c0f4887b0a49) (q (ReplayFast.packedGroup 6 0x26da22eccc315b502f63b980bd12b6252431580cb08ba254430b854518ae0984499871912ea1044665870888bb032c31587730996315c13089330e32186420887e6817b02f44a68833119e24141eac0cb04c225fc3a087fd13110f1e065839f8c562cbc5bc40bd8ee62d8c41f88dd122a02f44aa86170a8a0e7c2fb85f90c6618d41e388f508360f5422e8c0d0ce624dc408872f136d11763b984a309022df449b860b01b231521eac5b70cd6303449b831d16be14ac25c8d84878f032c1748537113229543be87870f06265c4e4898f04d6098c27b80dd03360f1a1cfc5450c2e1dcc1cf88f508360f54408872f147626dc49b43d581961dcc251866f0ce216dc2dd848116be24dc1d680e5147630dc393898717890e7e30b80cb122a237441f832505d214dc5b3866f0ce216dc240839f07aa11743938709147624da22ec975130e2c321eac6170946362447d8523075a13246a6439f8c2e37a46c4831f1b1e1c2205ec0cb122a237441f87730b7e14c457e80bd181a19cc408880d16ce2724397876d04c630f41358adb0336037451a40bd8c6a18cc2fc84cb0a6216fc28880cb122a237441f8773094612045be88fb126e2e6c1928bb50e321cf43be87b70fb2098c1cf80bd0afe13d4357845d07a90e7e27b85eb0bd20bbc11e839e976b265c6468c7704d52e6e47a832111320ffc6c5877c96fb032c0728a3b186e1c9c4c38e3295fb132c298891511ba20fc5bc8811101220345b3872f0e221db447a826b14760eac56d841b01b224dc1898afc96cf0ba40658811101227244c387b9161a2d323f5c1550fd52d8e2be8b5b93a62a0a599c5bf0afa18ac54187f713d219ba595ca1f12c92bf630c84028f1f18ec31e878e8f2f1e5c3c34ae98faa1c6253ec9770fed298e0aa8be892f304244bc812893a71e5c40149898c562fcc15e8b89057e194c2ba823d02aa32ba4bcc46308e2245e6fa86470029240e5c087f891d3110c329489380ee07c23f5c1650dad1e162ca8da0878b265c4f48269176a19ba05ac1090122345c05a80650c120f146fa47738cd20aec1e480588e971eb45eb430b805e0c2a23dc2110426274a099c47b02651b46109897289370b6416984fd119d0e862a785ab16350216234890280b3016445788ab010a0d6e66688b885eb032c22489dd0f4e059c6f78afc83631afc51787731b3905de2d78b6a826716a433340858c9601640998cef0935013e1eb84b301f202141ad832b0742013c36887728267016445782f51156032c24d8133088e10f40d8888514ee1c64390899713d22acc0bb41b18266112c425843b032e192c065863f053201cc3338571036222c40cd81a1033e21ac71c859b16d61d2c62287848e971d2c4088797939229da3c2c19f10d606840cd844b10960a64065881b1142229c2fc863304c22b0444c8b7d0e3e13cc368897d0ede02743d080631ac6053c57b8ae9009d04ce0658c610f4e202462281328e97032c40d88a1114e19bc33885bb094e2df450780dd12f906c631f854f0b2e2f242d48b6b021a20943d081b10c1e245c28541b18b2e16a45b5810d0c7e2f2414581b1044636a22e2c54f1c39126e02c88b685eb016445588b70c9633bc45780cb116e2a8439087ad0e3227a40f981330896212c223843b17461c7c4c78ab3132e192c45088a702ee221431f82990d4201cc24d857110d6315462f826901b2038445681b505e905de5c288ad0db605da24dc8af019622dc55087210f5a1c644f481f30266112c42582a108761c7c4c789970c7e1a8471c8bc90ae2166c458878519c22dac45288b30936317c456449b8782104c4c442f5893622c45ce85a916d604341e08ccf08722b0424082f50ce21d2c31986ae89372d9c67088a514fa22ca17ac63f103622844588b9d0b522dac0868825078210e43d08481003637dc17a8167191505de40d88a10c6e2e04338866f02ee22cc25385b70a5603e402688a482672e8c40d88a1114e0f4459585f9115a19c433786190916170c2dd813316c622942598167182106c631f8b9d0b5225e45b541778cde38f4338413387a22cac1d585f9115a19c45bc841309022ccc4594059826638d402c891f125218ac47c88c3104e26c4501873d0e7e12144f48975134619bc5418b310ab60d943b5825f032e05dc24d8199033a06c44be449b8b1e066c0d082c3834606c605c8b9682ef15c43158b790afa248c5c18920826701644a3894301960984315871912fe27a43a087fd0cde0afc15e8a831662084c0b2815506ca156c2218bfa81db0ec436a40599c6a192c3f58cfb0fd6247c71a805902ee04cc076891f02d204643834177853203b202cc7eb00b2247c076c857011b030c6dd405982321fac48f81691c6a023408c87eb123e05a447c88c3104e192c4d887450f5a016448e8487173603b202cc7eb123e26c439f89751c6a016431f8e39036208bc16186670b361f7c08683c11146126c56c8176861f03941bd4177821a3764096805f02ed0b0e024863f08d238b46fa8dd28363186448f81690586319439e87430e8a03644cb899d13d21dbc3d681b111d2155c4db841312460c3c2df83130ce62b6c24089210802183452641b18c7e05a41928399157a06c421d89210cce14dc5ad40ed8e8a1eb439e89e906ba171425640598fd6247c08c81691c6a0164046c7070265) (ReplayFast.packedGroup 6 0x297c42c4137882e0eec30c8cbd187d0406315873d0e7e1cc44f48975134609e45878261150628dc09b842b01720402483c3bb0c26191c4b884b5195518d61dd8a95106a369a023c669057601640f78669094618d43fc80bd11f2230c2a78a5f123a104434f892515520e7c4398923035a13546348b83136e011c2b883c11bf62bc231ac4a3017a23e4461854f14be2fec48e88570d3e24942898873035a0e7c49184d5120e26da1cfc62b16f20e7c40887470e5e18d20f7c70903de30144a181690cd20aec5fd8865061e24dc20683bb0c32298c1908dbd0d5234f45cb81b5016e223c6754c0583de25343848bf30342066c60287f911ba24545fd886508de1a7c4ad8707184705540b2883f0e32265c4f4826b17722b8a41fc83f11ba24541308c9b00f226645c44c0583de25343848bf3033e220420b8adf90822fec432846f00920a545d983bf07761ecc49b80d300c628ec0978997029e2b7a5f9c41717e61fe431b825f0e32265c51d8937077618643ea4bf3882e210412e886504be1c644cb8a3b126e1a7c1dd895b00e62ed25d9cbb307d52396069812e83df1c240f782c3881a1faa0f7c1ef119e24145f8892e83df07bc315874b05862fcc5f842c38586308a0f7c4a303de239445e8a5f11d507be31581ef17e61c8c6028bc097e70b5c16c8d4c8e47128c52f41ef8e4606840cd831f0c5623f4463882b0d3e24cc2be8b3303de2a0c49886b50fee03741374723894618ac5f9872314be097c5df871897e72fcc34f89328587066c0d0819f118e20ac49689b114061cfc24289a315062fdc161474b8c562f04480880f02d21d2a611c92d1823354c601c73f13611c8e5e0872310212fee0ae803f81862e4a01cc03f00720cd25f9c57d0a6e2a8a5f8c34914bd2fa606880d30f9109760ae80c304ba0afa5ebc9e9132e18dc626826a978b1f1c1f84bb588de28045d9c3e9134a034416d4b9b81ca308a531c40d0c32353a384c6690576016405e84a3104e23e4461892912422e6c491854514be2474208870904c2097c05c80c703361ad45cc81ef8afa07bc5d3823514c51c26315871912ea27a46018708973702f433482bb00b22ccc5ccc69f12492df62308dbe96cf0c7c5b4491b8c7e246a5b1c5af0b3637945a14b5f8c7e37525a8c69912b12cb62df85350a3129465288320965700d416d45c78c56000c12f871d0e3225fc2218453132e27a43a087fd04d219bc15e8bf70422171a51ac563170525c630486470c92245e6cd83e8906318ac38c87f704be327454181971a0d1fae30c862b07761fac3ea843b1c0d1fae31583bb102e1f9e05b87e688e702d423b83d588ce245a080c3650201000e05e83d50ff220ec4888a77176618dc418871902ba055439889e914ea09e45dc866f0ce210ac3f585bb00050f5659683d50cd20aec3b980bd10c6032c2398b2b10fd11ce2398299107a18fc0248b510f5e018c51a824b048601f44b8810502552d4641e8259021230ec145822303d225c415c812b12f205340328cb9168528d614c883d0356018c4da8203041a078c2d78971146a2d0a596c0c5143e2ad2443c8870c6e2efa57ec56d03261382574c00d002e2f621eac5db07a904c6098826a826b265c09a826a94bb06f40158a5c8cd714fc335475585320a5c42346c5875a1d5231cc6390d8906c65f881b08e13187c3844a5f98ae297a553c43f194523fe29a88fe94bb0d3c71147d385b21f4a52ac5311a4525e614a897885fb151c17e4a3d854238e251ac2991ac526d614b8e40922f0a5448b49898a9a336a4a8c53f165920662348d6a8087010c40c47618c2e1d8247dc61d1b951f2e2ce8d508f8f0dd46f5466b89aa293231ac2bf01d609aa1eac3d5017a257a1eac0bd12b202f446c883b12220f52305c53f16a117960b28c868a2f1fdc40189e90e8e19bc2f182bc8a2708e45538d04878f018c3d740bd8ee61a7c3b986950a2619a43b980bd078e255430b895b0196153c25183c90c16098462b8c69063e1c64390897f11f638640f98741158225941718b2d1101144e06583c7017a18ac13088c518ae1c644bf803b148a265c4f48e050e821ff41348bc10cde26240da85b713c62542247c2bf0cde05540b28386878f1dcc34f83c68667032c3158b0304c2315438c87210bca265c4f485150a261d7c134866f0796145c19943c78ee61a543b980cb078e1864208848f12b618ac3f382610756145438c448f8ee6104430c80cb0b7e0e7c06587730946098438c872112fe27a470c851503e61d0433982bf02ba38ca1e3c48f017a153c3b983c718ae24ca1e3c5110646032c2518a3d078e106c1cf8a350c6a2de21e3c3c711e9123e3b980cb091e256c3158c5704c224cc3358718891f144419283210ee616fc24784110196315413080d90e320ffc4f48a5c891f032c05e854f079216fc29a8a3d075a0c544458c8d0dce1cf43be87d9173225945608e2917aa0b8c1e38915110206b428789b50ae214642f587c70f9608f411a880b091e37e251ec3c7126d28d640886c901ca28d466280f4946b20244c38a22936f141c51e85ad0b32003205ec7730d2a02f24a4c19f10e920ce39e89648cd7145430c841107561f5205ec66b01791f9e574826084df265c4f4826f0cde06d42db8a108cd71a7c3b9463596fa3032305c0cb04c2315c38c8937132e))) (q (q (ReplayFast.packedGroup 6 0x37a194c19f1bb903fe4ed8940814f244441d8297053221fc431819f01bd016e0a1894b126a23cc488883b11b2011c32584a3071a1fe431b869912b20f1c02d873d0e7e1cc44f4897504ee2ee4337826104be16ec05c80c70336001202dc3c717f6130c31b85e517960af411a86d70d7e1b4c3a486e30342066c64d8b750d62016c38c872112fe02e41da80a701fe1e244f48ab301ea1b541fc848f08b613ac276832906d11b8e29b863704be1c6438f89e9131e19bc3388ba50bbe12343b582e709fd130e1d68a2b14ed0f1e0cf8982871b050c4a58935008e18fc1c6892708da1b8c34c866712b22fec51d8863132e1cf44b2887f16c601242618d27078d1b8e0238143052e0a6443f8863033e0574061826709231c845598ad2871b050c02381ef80062d420a1c0470c9619a44e581430c3210341dd8695196a0c846de81ef09aa19ac54b832d0ff218dc248861919fa21dc3ea8832865b380419641ef808e272c0a18695081a19a465a83210d2618641dd81ef0ff218dc1c6849193621f5439e438d877609bc3f38a6083df07bc5c6826f077638040f7863f17f62184021c04310a109be5fd885a80870e641dd8d87057e27e439e87450902265c3d6883914fe2af4309843b0085050e4e580470286280413787f90d260c7c3718a51071a124451d89970e521cf44058965170221dc640893c871b24b41c681691a7a185c0da8c4e871b24b44988c35136109be349826f14b209bc2a7831f0cd20e3430b84d50cd608a42e2830f032e260c43b438d84de0e3418780e510ee34d40d68b5f0b8a0e22137c31f057624cc475826f19f2185c4cd8c4e91d70e840d68b5f060a17142328da2871b259439e874513d21eb41c68169090e2a2464588f0871b23b449e83150a6a3232137c2bb11d624b4499893119f205a41cc85350b7e0e320a1c9cb008e28040a187f90d260c7c3718a511422046413781690e0d09be31b892d1276039438388c5146a09bc0aa81650172031c38c873d04be2e2446d41438d26050a508c75501ca0c3c69a885a8eab2fec42c4143863e1d545288af10ec2151430b8a11092218fc334897717f61cf442d896508f20a645f488770cce28f42cd82291b4218346888dd902861282508c6690a8a185c31f88c7105624bc4968169011a216423c82990cce15c45088563044a183c1144a11873214dc2a286171422148c0da84c904d21c9c395872d132e1ee43b787ad0e7a13dc2f48a87191631fc17385bb145d1d566978a510eaa2bc64998a59861e24fa528c8eb061e23b23aac75501ca0c3c51ac93d04d630ac56e47558a6e18fc4968931073236542df808d10ea1d5442c8a3d08f2199c2b8859b183a368c2408dd094031a5402349db873227e24e5c047057625e634a85c6922f15a4145483197ae1cf2403c9e917ba20e23a5c4d506411b8e49985f3127d1b46304863b0c7a245a2f9c9cb1709171e334805889230e6424389f886db02f448f432d93ca096416e432b8472067c6bb40df890e030c4ed826700961c8438f8ab30f5a263c079835d159e12c406f87d3065a0cac27d41ef8776361c31f84791b720a645d9866718fa37f426f8e02808f011c46c883b122220f44af862b0be60fcc0f78bfb0b8e218c4938d2d06da25040b489b1140612145cb8c11174e34f439e80b9018e05ec4f48be703450db62048a011bf602dc6a441ef8be60fcc023895f03de20f4488883b11b20db44938d2d0a2625642a58491081225040b48a03090a2e5c6088ba70172031c0cc897d0af512466fd883086db257c488883b11b22c0c53b844312fe1d0431589a7057e0af40aa816504620db435f879f0af6124452c45f3808e257c48888d917e224d22e3c62b000630cc39f8809057e0af4337815502ca1b422c6c43f0af50f1e0248295025e25e41e3457b8b1a15ec3b5447b877611ec5be85158c8e20d223dc409077631f4528851483df011c4af883b129607bc4a08773066705a431582bf18222e9c5018b970e7a06842c485790172201a0f7c4a3008e257c4a5862b11e620f4488883b11b2297c49a81ef124e34b42048dfb0e321cf412f8261057e0af40d0819b01d605540b2847b193507be52f82e90666315406585c71866030407081a1033620243588797161e1e6c5e8404783de011c371854f128605a433482bb0e96186405e8929196a0c8435484d51a7a0afc0da873f0a4a25d42f98e1517051d2e4a18b9b126d1b8e023884103de19a405e8929082e153c3a583bb0c321a7c09b895b0642135454b86e30ff22f5c39e8ab512ca0af44328881045e2ed404c8d191c4e1664513474b808e07bc05e8929082e19a447a831f126e03944b88955062a25dc38c826b0e5a1dd41fc83ab0e9525c62a7861709aa1a7c62782290a46071c51a474b9b6e098231ac69f12b514564b88634808f011c28a82c30e962a542adc1690c560d244d888c710561cf439f8c11174e34f44f489a3172e008c0bd866f01721ad42ad8ca4952b1d2c4658a5f1259298e2cf850482032fec315873d177e0402483c6491b35134626885188a2b011c0f784170a2a1fac48349b79a86175a483c54f09aa185c3158b668dc70c7c483825904ae0b7228ac1ef008e0c8409b84170a9e128c1e4862b1062265c4f4826b14762c3c07080dd1262145421484910dc61e6a215c84d10a6) (ReplayFast.packedGroup 6 0xbfc3498de7067a01541448d0113110a9e0c78693054e0c3c49982a702d2063c0238085083201ac498892f0eaa365423c887505520fac161c0b717250aa623c8609077a28f46138666854f02140c78695125a24f4072826b0e52202c152c04700d61a5449d864b083233f41378b8116f2365423c87f90c5221dc3508073147a166c5f48c731b41063e0c7820f05470a8c18789368547156c1c28a02841f2a544a1418f808e021420c83230aae063c17f8de7067a0bfc2ab84bf039a28746b4418f8946063c34f81ef92b624cc46a890d14bd063e2518085031e24244aa893111a6297a0c7c0470832128c0c781df920a07bc4a6418f808e1064599893701ca09ac6ca87291102202c56f8902810b02f448e80e5010a1a541bd836c814f25d457a4085817a247404280a717360db2053c0bd123a230c47c872280d7011c33482bb00d6029c0ef86630cca171c4c48817196a02dc189831d172e192c67e893b127a063c2988c8d0e31077e053806b008e050c07f81df173624bc3aa8c11054225220efc92d127603940c788c104d5063e12f8261033e030c43b82a110b503fe33186651311029e0358047014e250c042816908322e6c4d889370e7a1cfc3a286190776265c4ba87ad04d60364130840100f212046e640a7831e0b0c023818f00d6029c07f8a951c62200a053c18f079201ac54a80a7173620ac199418f80d6050e15d85c682032bfc0618b44814f0d244974085817a24a2035c695008e0aec042806b014e050c08086348287155c15282a7035a11bc51c860d1ad1040605382bb008e021403588410836040456f82a882030bfc2ab846f18862bbc0398d6901a20b7a053c06b008e021420d84a30c5603fc3fb89e91782029c5fd818f12261a7c49988d514bd029e3158047010a01ac07f87f713d22f0440189c90aae106c2518513028606b456c8c2080d701ac31a806b129a02145f9819f1102066c0d0804711ba245420d82bb15be2fec3fc82a70e0e11bc611406b810a01ac05380470836128c34f88d514be1fac49940a78d3e2432035c62b008e021420d84a30576016c0ef87f9054a04045e581f5057a179411a81ef0d96029c3fb870b132e2a9403541ef8fd624bc4678a5e814f18ac2be86cb0fee145c39889e9014e2a8a0efc05b0a26077a02dc62b1782241402d880883bf050c14a8bfb031f1fac215414390da297c3f5887481ff2a0c598857108762622053ca750cde066c0ef4085817a24a45cc862b017a230c47c84a3008e0214490854d14be0e7c48e8a450147248c18e820e810b18ac365857d0fee200c4cb89c904d62e9c075826080b7268c36540478286236441d891111e602143fc8637008e25040b489b10e7a1cfc3a087450e6227a44ba86c70f5a09e453a8bbd0cde19c466c80a30abe08542428b370966016c0be825e80b71acc35a844f0ec9011e02380a701fe016c0a1846d0812063c43f81ef0da22f220f7c143008e029c07f805b13fe02dc1dd846d08120fa404287f90c6e1f1c5fd82611726218c38c814f14ca04aa0c7c143008e029c34c895900b610240c780858cd2050c15d804700b603fc053808503de21fc31f85a51326166c355864b07920e3c0f4824d054608120f7c143008e016c07f80a7010a18fc1e4864b0cd20aec0f78ddb13260e3c26b86ab14920a8e0cb825c83df050c023805b01fe029c04289411296067c60840858c7e0eec236840913fe199c1f489a506e633546698495109e021406a40ff828623cc41d88d9008e0aec07f87f90c6e07bc4a0816913621cf43a0873113d21b1c13c8a75177a19bc3388cd90abe085424280a3054621fc00282a102fa097443142a383ea075c15181190d65028e05c80a301e507be07f87f90c6e016c05383bb008e050c41e846d081227fc4d281ef10fe0a8443180d5156a02a4403873c83df050c02380a700b6102434c895901fe063e3fc83bb107a20c44b240ff808e029c0a1805b107a19a431f829910c6057406180ff031e25044d8825d0e82065c36380f301b207bc4ac854b0b3a292451f850f158e183c26c830906422f644f983e51a1d07be0a1818f0cd20aec2ed86aa831f03fc0a180470532218c0ae829710fe016c05383bb107a11b420489ff0d32269406a80a912b2096441c823908f61204162861f0e7a254c4f48e1a81ff050c023829910c60a5c43f894b033e0cac4ac869918222502053c143008e19a415d818f00b1016e0a188f312222364023893500b6029c3fc85f3128207bc34c8959000603fc493832910fe11b443185ab10322e745e48b431b361b4403284c106f907be0a180a70ff2011c49a88f3122223640f7887f0542218c194c0c302ba18dc12e8ab50e7a1d0439889e90d8e09dc3378cd901f203cc10a817d009a2dd20f7c143008e2d4407fc14301fd063e0f7892681ff24d406fc23913320af2053c05b028624d433480470c960aec31f80a712821dcc0b4848701be376c21d838f095a1ec43a38bd2814f050c023863f00b6037c34c89590006249c2368b5f0cce21fc66983bd014e2594431873f1a2225d425b8ad918e5037e0a180470532218c053c14302ba2b8449a405b828624d402d894102d22c040a1893500b6250424381690cd21dcc15d8059129623cc488883b008e192c05380ff12b20ca443f818f049a264c1c789b5032e)) (q (ReplayFast.packedGroup 6 0x35dc1958d41032e252c49a815d010a23ca0aecd7b0e821b1c6a087450f5a1d0c0ae8abd12d211040db408584020bfc04241b7991608e407c80f3178e0da402580dd09261e743cd86b50eee06dc0ec85bd04310e160ae82a5070a319a06fc05b00d6116c06f8bfb10ca21344098853092e211a06fc47b02ba037a23dc68910b5116e0358dc3011a016c34388608857039463343c7923e103449640e98eca18bc652405b81d219fc074887f0d0625041e389b900b6252a1e3c683128225fc3a08d7b06bb1a044ac405b82320a94325838f0cd21a044ac842b13060374070819900b608e40b482a5124e236441d83f3040223cc70889db0442108c6b9433384c202e405e40e988f618841e38169054a03a44398881057e281c39f80d901ca25d44d18875081a0eec19c8401193a1934199433992ea268c1308d5f0cad03a61e3847b09460d74074894d033e097c4bf8741067103a6152892902d203a41c5cae1126d03a62a78621023210341dd868712b610ac69e80d9036a100c51086770cf219ec07489e30642080417f838b07da135c41a80d11472061c12d40e98c42153c621845b01d201cc12b809909b2256c4e687ca81d31ecc1df80d104b2042450c8515051a224c074445b8a9e310c4208621023210341dd8687091e256c1c580731a1a20d21aec169057e1cf439f899712ea116c260835d147626e4497435d8e7e268c30a873d132e2a943a287ad12ea10341dd826b04be26e464e80d901ba06640ce88cf120a18bc510898509020d72260c169057e1cfc4d186210a2610341dd84c11b0e1fe431886510ca6145e2b8843b01322eca289c169057e1cf44cb8aa50d0e28ec47e88c71266125e11c8496898305a415f873d132e188420683bb1b0e123c21d826b096f03641998a2088b705a415f873d132e2a9439f8975054a23e4461826b04be125c0708199046e08c422d448f8402123a23dc3c702d220ec48888d910fe257c24b823704621c9413582bf01c21cfc4ba847a892f05a4248c1590e7e25d44d1825f04c218540cc819d01721ad44be8ca50c5e15ec4c2844d13f9123e30e83bb07d62ecc4348b0906410f1e1e3806b091e1a2443b448f9b8610ac4b280eb143d11ee12f819908b7097c0ce8c9a885728144b243c780d60f1c06fc42b0d12250c43b8585047227f4162843b0e7e25d413080b7102e037c496442b854a0f36344891e878f370c035439f833e2a8a1c6c49104c10e1649380d901ca24d46968409092d0e060d088908547111c21e83cd0545060e0c1817b09f10df612588e286f70f0424c8400861701440d58036854b01e4152830b128e2512185c2a500f225841bd830b0d2a258a185ca7712fe1d0462a80e1054a01e44ae88e11232210c185437b80f20a944b08079054a29dc4bf87410d3e26c44a243399362250a199c48113f60afa152c2a50cfe1a0c4a389408553111c71f42a5854a0ce44a38942826f18c409b42a5854a0f2434386890fe60aa44658901105e315453b8c3301c225fc39f830b97120c2a154c36f05510a96199868d14ee31544bf80e10e8223644ac8a77171225fc15242a985520e041c289f886eb26a4328436f82d22b82154c07902d211244d382bf0c5e1cf439f8745132e0aa43d6826b0f3e32ec070849286db03945c5436999160134468849286c728f41a4c357002a2ba219cc68912bd0a9e1b7881e854b1ff4152883b12221d043fe82a6866733344a0430b8e821ff418543299b8a21fa185c2a5054f15d41538a0d18162fe2154c9a3054a261c3298657163e1dc431683630d710a9e2298ca6854b18bc47442a38fa613ea0ebc1d714e906fe0df81948513085c33741df8c8e245a0c7c6471a8d0506096812900ca017c0a0414386ea0c2a09bcc5904c102f670786b4814709a413581bb03722b8a042cdb1132501e6023806b857609ca02dc0e51269011e023866900b6104c03583bb00f21a5465a831d010a0804659847508ca11e43308d2518d50216023805b082601ac33480790d2a32d418e83130d2602144d88b970e7a02dc061899d14c2218442e8adb10bd0216023805b00d601e434a8669196a0c4c18e864b127624f467e8de3054901e6023855700b601ac1dd841300f20bfc10083ed016e1fac0428b971285021617f846108d612fc5ef83451a4a15940e68a3880f3016c023841300d61fac4a68079128605a433482bb0aae1aa465a83bb18222e5c69e8197033e02dc0da888107da093419c81d080f3011c02d806b08260fcc25181370d3e077c189831d0fd62fec4ad895510ca14c42378c8d00f23522035c2bb12f2016c30c80470aae050c05e89290c561c2434f8925073e028a02dc0470aae063c30b808500b601ac17f8a9b149e071c3308855077e35a2035c047010a016c035869508320a24187892f0eaa11e46088b97033e02dc43a82a907d50a263258cfd125a083e07281ef84d6265c39e85e50e4e25d415f88c504be2e240aa80b9018e236a02dc18f008e021433482a3041e016c17f8971153606bc0d381cd05ba36341df84bf1ad1016e023808508320a8c107869f03de077c5fd805b126e2fcc4328a3b033606842378727132e25d439e85e5179620fa02dc62b0afa1b2c02d8ba70fee200c28b8155132e38143a389c915462a944778260831f011c2ab8323010a10640c78695054e) (ReplayFast.packedGroup 6 0x22e21b4c0b704ce1c7c4c789c9099614c4672889b051b22e4236813916d9062645b8189051a22e41aec0b7032e099c4bf87fd006206b40d3886b0f4216140688a830cae212c45d84511ae10a360c48031016e065c0d387a1015202bc068884b04ce1c8455987ad06ba2c1a0c4c8b10a6e0c9401880b7032e073c0e382630e3e263c0c4828d109506262ed8031032e03443d081a50312061c43585811a3613fc45982e30ec2185c292831f0776103463e861308f211bc33a86a8851b02dc13187210f5a2acc29b811901aa02a4057835d160e0a321aec325103a057c6a08c8b115a1204206883886672dfc456430b815602b40c7413988f20f9c09c884a851b22e42be8aa2841f0d341aa85b28417103463e41ef890e0fcc3d88791114a0c7c7058b7f191622cc0ab816716a6185c40887c1103622842fc85fb084a19b42db838706c20d940f784f71162151458e41ef8a5e14dc6eb85228347034c0bfc0d10f4104e6457815f0f6210ec4ef88ad087604643d888af02be2af4452861907ba0f8c21d87cd0f6222bc25984ad0722120461f840106260c7405488b315b622c42a68345004e0352073c615194901b6068806c816b22ec2ed8cdd00eb2bfc035c80300b7272457a40518c7e18f408b4043827209aa020c333033a097a01dc1ad0b8900de035867f0053016c0fa804300521fe401b80e700a218c401d804102aa05940b480c7017203ac4658901105e24b449f826b02fe1c9c4cb827712ea268c39e825f0aea2e24438405192860dbc49b403b940e00ec07288fd118e068a020c8c5007603940708937126623f44638368805300a4021806b0d122e340208b9701862b8442c404190b6030c5c6838d125900de344806a80531914021805100d6016c15d8049052a00a420b8037008201b40f780070356018c6ac80b500ea00340f482030496299c3fa807c80eb0a540d580631ab2001c183847706161fb4097807500f907be0b48432827b06ac0318311111a02d42ca800c81cf1a1c035406d852a09642394041882e0a5415282bb078e0394020806d00c602d407381ef127d039e0d5824d111a1e1418840b588ce347a036c2950092039c3e4847704b202d2020c1ad0a9e365c62180e6806f0a345f4402980a2010c02d804900d61a1c1e68689041e0a340b4849d006e00a41c54037806e06ac031835c806f012402083bf05be0b7401b404180920fb41f5837107aa0b7416d8037808201b409e402980a2010c02d804900d61a1c1e68689041e0a340b486210926191400381ab158600a430883bd0ec60d2453381e906f900a6031829507da0fac6758029087607a401b820b045e324a24ec62500d5124e0b48d0b077e10ce5708794806f0a540318037119a07a4101428d81a60a32107c92d041e24fa1e6c0490c8a188415d81ad0a9e365c621826f0d12039c146837b0c220ef41a4437b87da37041f5428d82d202dc068838d0f29039e14a804917d21f2412c83d50169010e03580510cd2016c0fa86870d12010c3fc80e702d20eec2068b97016e205c21d84b7140d09be2cc8b2081cf2afc4658901105e24fc31881a302aa0da405b80eb102e09ac21d8a8e808701ac02886890d0e016c1e6826f0086039c2498645077618842068d87102e0fb45058371060211fc24c837b086620b44e68c3f051a0c7415b8d7f09c1124e05b8b9681cf155c1e68689081a1a1c1dd8621035a365c6b48a39184211fc505860f10d20dec21980a9051a0adc073404380d6014420686870d12016c1e6826f171a191431080430a9e1272021c3bb1a9e0c84589804312b6219447a80c314520982021c3bb09262e5c0618042893b0f3432286890776103431081ad1b2e1304434849d16260c82260c645077618842068d87102e0fb423f8309093220b44e6874b187d0a36322828d11f512766c388690642254426a80330c26096416d449390c2030c2288c2d04c10f361dd8621081a361c0248bb308ee0f541e68d7905b60b746d743cd877618842068d8700922ecc23b83d508ce0a5431283cd1a9e0b7419081ab001a018c43d43cd835a310c1708d9e851b184c146852103c61752028c0510cd20a941e6816914290f361528ae11239014615284931252230c41388f900d6016c0fa80510ff2068c0b483cc80a30a94344805102d2247a028c2a5016e030c42b80c7118623e40248689123e127415a82b71362281c69e8a1b0e7a1cfc06c81b500fe092c4cb89751b9e028c12f87cf1246065c028854503a1127614a80490c8a188461d87cf00c61304313849c89832784073813f024912760248645052a30ec3e781ab00c635641bd84c1143612740828a210c220a1a260c0630356092c36f830b11c60dcc3f0449380d60a94130897f0e8226c41e6448f809204343fd835088f706b46d8445b8b5e36d21c2c1a30ff105fe1b480c70c621cd4398897f0e7a1fdc12f82bd0ca208d44248c9b076605fc3b443698c6209840ae871912fe1cc43a087fd04f20af44118650834718c415f873d0e7e1cc44ba89a304ee09e4130825f146e19440be855d0142109c06381a286bb014c6ef432b8afa0d7a10ccd9b14c506de54c8c8a82bb26b451b40df81e62c644dd405b81be19fc02d408581861bba02dc0df00b619a4152883b12222364493887f10c60d7411c8385128235ec3a086c70186))))) (q (q (q (ReplayFast.packedGroup 6 0x165c26b8dfe903b00c406a481984e222d403c803712b907ae0268aec837f095c0f581be9027004c0f280490229201e1dd86170c250a26144826881232dec27b4007800e02421eac00707a9028600380a0894b001c25247fb800e2f5a3fac00716551fce0038ae88fdb001c5d94763800e1d8a181c00706051f4600387d08fd7001c44447e9800e2f623f3c0070fd11f86003882c848b001c1224383800e0e0a3ebc0070fad0b6e00382da85c3001c1704351800e0d421a9c00706a50b7e00382de8697001c1a547cf800e20e23e5c00714611f260038a3280fb001c03e47b3800e28b23cfc8b504e225622d2c5710b491e76191853b0a15149e0e085268f370b3c09745e5853217923cac48b178612b23c8c41907d91e1620583fc8ee7030c629477197ee32644dc86530cae097c336862f14e5156e663840281cf18ac07345118a222bf21eac3d50ab5182e305855a8ec32cec2ad43c5878a156a3accd190ab519ae335855a8eab292c2ad474b9c4e156a3a4c7610ab51c96684855a8e4725442ad42fd85fa156a385cb570ab51c265bb855a8b9317242ad470794da156a377cb130ab51b8e4ec855a8a5714ac2ad46df989e156a29cc5390ab51b4e5b4855a845308a42ad46d1949e156a35fc88f0ab51aae563855a8d1b2e0c2ad467f969e156a284c5090ab519ee548855a8cef2a6c2ad465b9556156a30fca430ab5070e0e1855a838307042ad431d863a156a2e6c5cd0ab5174e2e9855a8b9f173c2ad45d18ba2156a26ec4dd0ab514ee29d855a8c37186c2ad46178c3e156a2eac6170ab515062a0855a8a7f14fc2ad45458a8a156a2a3c5470ab5150e2a1855a8a7b14f42ad40458a2201122e5c5110ba9071628881c48a5b14b42ad45278a4e156a292c5250ab514a6294855a8a47148c2ad44db8b96156a26ac4db0ab50c8e26a855a8643144419140118a220c82007c079006e1de2003c007108a01e432d881c800f0044003800f0cb600dc3d0466d818e30f2331c1670965196e138883c8c9b18c443746358c6e027a011c6370045189615089d486c70a841b1859b13a9176635d85d9141917ce14e8bc88bcb04346b645d987022e922e3c3810ec916f62be85a5935a195a2cec9ad15fd156e2ad88b304e2254a073c04101cd156e03c855a8b1b18bc21f864e8af718dc338415181c20544079456588961ef22afc279137e19422aec06311c9123e5ce8309153a0032048c467021a0a54048848e8ab700dc4ab45218a9a21e228bccb717c91456329858d0ca1144e1c0825e89c315f429b84f689a314dc260c0b5116d12de21b8ad6828325dc3be40a1821a04b40a080631059008e0c4802314ea09e4337855f02fa0284002409f8312008c135826914ea19bc04f817b16c1129618082f91b3112760bb886a88db0394462435786ae005c006801505b60b7c1f443f78f1227a41fb432d8bd617c42df83990d4503be2a7832d0cfe03bc34a84b6865b0cb430684d71aea35a2196c2ff14e228e42cb80af1aea0fc2077c67f016a176c40e84d5160e1a5423680ef07aa198453840ef89aa185c45280b5073222ec2ed881d152e1304189831f07761274309832d110a2f5c3738757094a1ca41358a7f090212ac645843b01de31f417183308983135430b8c4f0452071c2e244b7914a22ec45780b511660c845bf8cb51159127630c8669094632d419080b50bb610343548dbd114a0eec45388a10f4a1ec44f489c90d921274425815f018603cc66c80f9009a0364200848113d2265c33982690b8638bc13144a5816a10341dd86190f52202c24e884b02be030c4e8449d8c9602d440e8479176601cc68c88850b6e124e31b866e88e716b42cc8b6a88db1aa432d86d088671a5433f805887c7034c18483f086f718c436a40f7809a059c07b433581863502175c78b0eb20fd4252833482ef166c0bb40c981920baa0bfc17f1095016602c88ba827b152459f40b599be33b445a8687016a0162055c0ab050d02d666f8cef0c56337409e8419016a221460388ad0c320f8a09eccef19ba337c2198885016b0dec0fa8ced116a1a1c677887d016a04f442544338c56207460388ad081a0eec6fd8e20827b012414a806d071604f43d043e789b226ca1bdc86b19da22d43438cdf19de18ac66e881d00b229044588549061e22b420683bb016a212c1bd897f0ffa194c28b8a8286f7098412f80b7032e2c8c1bd43e387761f5471043dd8c8e241a1eac4d51536259c54b81a70bb10f3623c8d20878f16e42684153888a0af415f815318150e2e024806d01a61e821bec54f16350da630386090c762f6c6ba85a907de02bc286435d80f20a94495428d8196030c4558479109506ce3108612831309dc10a866e815f22dc05788b5031202bc0d988b119be065c14680d110960404677428d99be00c405b81970f4206944358d6519dd06ce05788b5006202dc0cb81a70f420344425826712fe1ff445b8cdf0d2622e457f81898d3e22ba057c1b3034e06cc0c488a5006202dc0cb87a1015e099c4e488b71ad20d7414641b380620df43d081b301a20da4425437d832e22c40c488a5016e069443588b704c61c6438f8997131e346c4598761063a28ec4564369916206244528031016e065c0d282670f421c844bf80a9015e2acc3fe88b708320da44598a43115a350458386a319a2) (q (ReplayFast.packedGroup 6 0x15c43128bfb10cd00fe47b84190c72192c0b483c910860b1439f874312ea1ee43b78d1b193233d401f85710c4a2bd4433403f8a62132c2f884f719c20e5c012819b113900ee20c80ff103e00ec33085a91ad20ef41ab403b903e0bfc2a6841913122f344ea847508ca31aa007c831005a01e40b4835d07922584470884312320c94008800f12c61a4c4ae83990a6a00ec11c8d7b18c6088439f87410e861d143dc875b0ede1eb468d85f10bde322c2c385770b8212042118765187e1d3449c82f7062a29e4241403b80f225844b1869312ba14d4418839906ba05a41e488e1123233d401d8c63058a1d0c3a2876f0f5a17c42f78c8b06ca16e421186b90f3227d4061845e80770c94008883100f205a44b0835d047a08d401f894f0a9e188c2d58a4d00760e8431284c905c6366c433842100b2030c29a8399062a283c69f8c8301c61d6c2dc8cff17f900fe11a823d0a6a20c41cc8325002205a447088431232132c01f819b034232d449c831516ea01b402087a50f621e9c3c48c7513921ee458885df19320242036c4cb0ae616e43e1403f8a6a0e6401f8573174a16e41ec403f899608d411e853502d22384421825d10ce11e401f80b7102e24e418a80410f4a1e9c4ce87b90fe101061cc8c8b157a120c1b08365171d00fe5ca8266801f00b403c896106ba192c3548041110600fc007894e807f00b403c896106ba06b401f400f80da00b403c835d12c20104299802d00f22a8c418816911c2210c48c835d011a219c007838480db01b4038802d00f20d744b0864b0d52010444185db11c2210c48c8831032e00fc4a785330996066c0d0809700e61ec43d389c913461dc4226800680e705a447088431232019c039824112e61c5c38a86b50eee326406d80b901fa0edc36c8720812f146c61889b080e705a40338325002223844218919009a37840b58481087e30fc4c2893919320ed418a897505d500fe41881690a922c8c01f406d805a01e41ae89610c961aa40208883106205a42ac8073032e025c4a7803f80da00fc43340978c5a05a42bc837480e718b42ac802d00f20d744b0864b0d5201044418831012e219c039894f0a6615e4551409788a2030c5a34073805a01e44b0835d035a01b609e8dc100d901c6016807906ba258432586a90082220c418816902b21cfc3a2897513461eb403380070ab22fdc316894f0ca610ec2288867035a01b64d983e7027a181c306860f0612366c3f68779081a0f9408584391432052c2504007805a01e464c88830bb60d744b088e11086246441880e904be144c0cb8261129e155459c80b701862c8c1848d9b10ce1084003858f12f61fe2033c393089a12ca020c83102d22384421891909220c9400888e110862464418804100b332d449c4041846e08c40b48315154e2e5402086bb01c612241fd878b0f12268c3d286151991003e2b8858b0afa220c4ae8049052a01b41268311001d00b645b80b50bb600b4354405186662292016c8bb116e02d402c802d0c0e17fc314805100ce22c44dc87190e3e263c68d85450789019e31e863b1b360da2028c831116e0164016863f0ff201c431e886b05420142016c831117622dc02c802d0ff201c404b840d14c202dc03340719176212c06180b1018622ec033c2610e3201c431b8c07115a0eec3ea402d906222dc02c88bb00ce184412c82570f4201cc42580c3016204544d2886b1aea166c01640b1816a106420688ad03de1b246a0407388f2189c3f640678c9622dc05a80590162019c23c862700e61fb2033c1390162016445b884b027e21ac24e829708ca189c63989a5049603543f38cb9050e0a2c1118066827f030c41888b7016a016445d81150832103445288ad16fe07bc2ea89c913ca099c19185c6827302c402c88b7005a21ac1e6884b0c4e0456418815f018622dc05a805901de22c40cf8581010a099c45687210e3e186455987ad131e27446708b41196900b602c82970c4a00b2058c831117601641d583bb115a02c442580c302be121c1b640b1906222ec02c83bb115a121c1df86030756183432588b7016a176c23c82990d42189c112807303461e841f8830105c6229418f83990f1a02862a2852280e3186404b405180b222dc43580710ff211e441888bb093a189430485ff17b6189c03283eb07d202bc06882f915722b4410d8051014204ac05884b70f9e025a050c8311176387c09f8401012f301c456405180a201f404b812a80e311e4325838b0d4202840bb4067829a0ae2016c63f00b2246c23a84651aea0dac08a89b5041200b4033807100de04e412c82570f4104e615c8284822b22dc02c88311176189c48d846508ea35d421d884b02be030c05a811504c61c844e487ad02722af44ef88a5115a0eec30c83ed1c120c0416d82591192063c10e8a68822b0dac31f8197037a024c380806714ba00241f686110229171e0cf88b08b1f171c2c7424b8026002c06a42438496090c03e48458c2e0c74434409f8c6228dc0ae871d0fee265c39889e9013d21062db852c907f154455846e38a8e1b8a41ec4d905c120c641e8831115d20f6138894090730bfc6108a0907dd20ce1918612906301e401b8944905f102c30f482d8b2e3492415c5c3104f2c2c134415b81f203d40ad8ae28e0709a4135803d01ba1c0a3e2c7c515b5208e3e48286903f) (ReplayFast.packedGroup 6 0x220c28d8b6f10ce058c31086270d262574061806d04c20eec5144435886a364c3f2451b8c7201c41de8cf08a2b0d745b744c784b2208c087807c898b11dc2338bec84cb1124065826514a62b9225fc34b19620e8225ec55114710fee0a6886687eb037423143b387ea0fec1d980e3070d12ee09f807c80ff01fc05144b994de27bc5c0445f869a0d542d843b788be0edc3c944b78c6226ba25ac05503a1128e21b824a89432c8c6d6449f877a08d44b3449782ea08d45f643d582ae0f5224ac003173a04cc00a43698c2e0eec1b442f385e61d341c94491808e124401b849507f201e4001884311c2220c2c38577015200ec0b4815911ee00443a087430e8a1d6c3b787ad070a12c42408c3f127232240268482892b01e424a82a500f2127a248c047054a01e42488497093f00dc495449780f2125601b8003015200ec6be4491808e0fe42f887e50e8e056405443f980f208e41dac0371105012e18a83990ebe1dd464483f907f6012c1da84890d6a0e2a0e7c3c903ed03a64bb8718808f07dc00cc62701dd000e31180190006011c0fb4003839e000c45b400f801e03a20adc00f02b511fe007851481cf003c073447d801e1762238c00f1761054e00781528547003c151446f801e2612051c00f014511ae0078c7888c7003c3e94461801e1b1222cc00f161908fe007823e8867003c66b4421801e345220fc00f0dc910760078b7a8837003c6714417801e31ea20ac00f193510460078bf4881f003c5ba4409801e2f8a1f3c00f14190f96007845887b3003c5db43d5801e2fba1a3c00f068d0ede00786ae8753003c35c43a5801e1dda1d1c00f0ed50e8600786d68727003c3b2438b801e1aea1c4c00f10910d2e0078ae28583003c36641cf80f2188a018c0cb124d000e1608003006218f431d8607002a005c3fa81cf0a090b0601881cf0032000c04886230c5217fc30486070a0a0bec4938a7718be0b0c38c87d51269000e31e863b0b52005400680170c46138c3bd80190fbe000c3d0827119a507de34b84328063188c31e8607149200c41388cd3121625642838ac50c162b2429781f6819b03341cc8e3b0ac907de479863f0ff218a432e8091073216fc2498811101a1ce43b785ef192208bc10681f710fd00c631180790c7a18ec30388b716d6153c55d40198c7618f46cd86230c12181c01885050a162a5c2d4865f002a0fbc03c8019015d035608c80d4806318ec31e8d9b0c46182430381cf0a1a16a432f8015002e00341f780790f42006606a81190c7618f46cd860700321e3c2d485050a9e218a00cc63b0c7a366c30380190bb618241c483ef0062141428585a9058209c469340318c7618f46cd860907120fbc303854f0062334c2864031834e349a00cc63b0c7a366c304838907de181c271877b0a1a1414018854b034e218400c80d106950e162e082330bdd0dd61dd8a7a86df304c64b436d8a7a0c8c5384369863a1e121b1c4dd0382016206fc15f01bd0d5e318855e865b14d419641898c6e06221a2c34d0bc90cee39280b4867314fc1ea43118a962ce2003c69b000d0bde25186a885d7128c35342c38946107a15fc4a308fd0ae6251847c84bb128c20e424d89460ea2125c4a3093d0906263883082df05bc418423d892a20c211bc463106108d62308830846310244184225881e20c2110c4bf1061086e262883084330e9441841ef897620c20dec4b9106105de25a883082eb11ac418417388e220c20b5c3a3106105362378830827f05cc418413d8d4a20c209cc4bd1061045634f883081ff1a0c41840fd8d2220c2078c4111061036e20b8830816305d441840a98d2a20c204bc6891061024634e8830811b105441840078d021a6400340598c2e0c74294403f835a182a016c41b1061009607283fa801f244413888a700f200dc48c4007906200b403c896102d2188400780070a8a024435f81b51a79001e418802d00f2258400780910bb60d740128059011a253c003803e8123009432586a8811b2fb44708843123214ec1918d9b04321b444ae85ad092e220a02cc831005a01e402c802d06ba01e44b08831172e009e05b80c3102e119c4334025805a01e44b1800f06ba20c40138867018601b41dd802480e70eec05680b30c3e342a036c07902d224e42158866804f00b4007835d1062009c03640718c4a28f45aa406d80f20d744b0896308f2205c02cc36f1271009e03c896312c21a4c4ae862102d202dc36080d301a21de426e80250c220ef41ef8363110633dc3898a46804b01e44b0869312ba18840b48ae1140e24e415f80d9081a187c3a0874511ee1b1c4f5400f805a01e44b0862106ba20c40b4800f11ee1064012895d0aa601644a782ff151a01b42cf85f517da0cf41a283bd064235a43c88467085a009c06a80a9067501b617f841905862f3202cc02d00f22584012895d0d26258c02c80078af216242c5802d00f225744188c0312ea268c0034059805a01e44b0802512ba1a4c01f8962808301243b187ec807f20c4016807912c20d7401f80e512720ce4601403f805a20c40b48a06804b00b403c896106ba003c47b8419106205a447088431232176c354864b0c7200ec4a7803f19ee08f411a8041004a097c336819b15c6281a012c53109961c7c4bf898f0e8213dc6708bcb004a066c36b86cd0d622b8c05c80f08083))) (q (ReplayFast.packedGroup 6 0xe4a05fc3b1017e0f42212c8a50d2e23d2193c2f108490a8e5d284ff13ee13ec2bf82a3099e0c9a111c0e507ed0876111821d040507d61b9837707d100660fa8018876b15541da43f983ea0fe2248c1f509211a966e483b48d43204c1da407180e20ed2121c243076900fe01f83b48d3f1c8c1da45098a120ed234ec74b07691a6637783b48b9317241da455d8aba0ed21bec37d07690c2e18583b488e711cc1da41e783ce0ed234acd590769116e22d83b488f711ec1da426f84de0ed2188c3110769063e0c783b48d23246c1da466b8cd60ed2344c9b507691a0e6cb83b48d0329341da45398a720ed2024c0490769089e11383b48cc3360c1da465f96920ed232ec1f51049062e0fa818a86d70dac1da465991920ed2122c24507690e0e1c183b48c6b2c541da405f80be0ed202ec05d076907fe0ff83b483d307a41da45b583ea16d22cdc59b076916662cc83b480c7018c1da41e583ca0ed2150c2a10769092612483b483e307d40f84185830a0ed2103c2070769082610483b480cb01941da406180c20ed22d6c5ad076916be2d783b4840b08141da420d841a0ed22cac59507690a5e14b83b4835706ac1da41a5834a0ed214dc29b07690a5614a83b48c6720644ac44df932e09b203fc07f0f91079e26f81e683c7078c1da4217842e09a2101c20307691896319876680830ed40a680408a2f145c1da46239a6e12c21e7c3cf0635187e4cb89e904d219bc0da88408be717cc1da45f5811a259a2eccbc9076916862d083b4855b17fc30286010baa201c49a42138be2084c2f44111855a044228dc1010a3516ce4a780791161164e1d680e5155a28ea28dc25f013e10fc208c97f0ffa1c6439889970c5628dc4bd826b089a1042281c585182914061de8966835306a41da44bb9a8a22a430883bf077a0ddc3f942dd802e003400a82dc8937104c18e85430c3e146c2944495866a030c4e141ad835a0ed2242c2e30909123e2b18522890b186420683bb1b5d10a60af80c50aca306c07943a78892193a0f5c2e90c5615f41d3864f0bf6273a0ddc6c31915012e18a875f03d6330407281b90376012a128c25107690a3e14783b4853b0a741da442589960ba41778460884725fc3fe897a859b0eec16643cf8ea211c21a2c34509650f36214842509550f162428c70868b108c2584339887a0f3a193c3cf07620b461d7846e859b08c43fd420f85fe02346f3814d18fa0c8419c416f82de12ea0a4cb851159045e1dd88ac81eb08ec54240d7834e15da049c40b064d00ae01580d6803300644938271115501a626885810b2500661da8019053e11e445b8069008e22c2034c0b5064a13440cf85811b2a26e42ea87190e3e265c4c7854509fe13e417184c9041622b418f80e50f6a14a200cc0190bca11e419280f500d22754304800307de1f1c3cd406988f20c9434b8149022e123c6b68b9d041e366c08587d1068a140c280869b059e04bc0348093011e15c434281d103821e7c1cc85350ff212e44b0420f88f2123c5ce8a9d07de125400b82de829311e41b981491051045e192869b041e1a5c23c85b3022e068e1f781498bb20fc208bc5630ad20c9432c86970d0a11e43e3830d025e04b4004816d0fd60b2c1688149022e356c30286111896278412e8407002219fa07ac01904e2034406987af003217941da80f503460b344ea87f904ae252c66982c91aad0b3631f80031129068e069868508f2001c4a589610346256400184d9073227542b8830f097224d40e086170c6e14fc3b083c50b6e1f642f441a38a5e0c94003894b12c225645ce85350382069c18782cd126a0744513876081eb05e434280f50ff2068c29b800712b1068e4dc871f131e1c644f48731132e067c27181a30936164c62482ed107625840c4870283471604099c69b12b103d60cf84e302f202dc31f8007079a095c3cf8571073214dc62d87190e421c7c3c48ab3131e1dbc24d8593189217c42f482e705da1374403823b046620ec4b080f5126900662f283b5026622dc0d180191162134405a8b6f0732160452a85d50a8a1d642db89b9175a17a200cc019116d04ce2f284790c4604cc2fa83ea8b27067c27f413385c611e4192864b076a18241dd83bd13aa04cc45685710b2622c43e3839909a2067c27f812f0f7e1eec0a787ad0fba322c2f8848719ee22da311c47907e217d631388b6826704cc5ce8b6a8bd718dc1e245e5812202a445b45df974611ba2ecc3bb04b9171e15582868277055c09d45b98c6e09e45d0857a8b6311443de4327877621146398617064d16ae1dd86170fa9128e1dd823107d5127e046849e8277038409a848b027505260a484a28b5301341a5459f8e0a0e2a2c7c4d904ae184a2afc9e10f9d103e31a825e811718b43178392811317ac04585e8810f021c04443b3800620ca193c3bb0816157a045c08b047d03d62dd8b3d07660c9c20780f486c7151c1b1457789b212f22afc31d0c3e271c0a5824a877314ec36843b590fe09c443580790769029605280e50771155614e8d288aa71c8438f81f3131e2d322a4c57707cd008e12f802304c114f62a888388a670efc16f451b836a0364136411182220a0a0bdc17b04d902ae05680aa8a2b06bc41f44358646141a1cfc3a916b101b64b1806d157d058e2c5839e80db0c942718b6f0d26257428a8627086a) (q (ReplayFast.packedGroup 6 0x19603281a888ef11dc0d4410d821a06a208fc11f0351041e08381a8820b04140d4411d823a06a2085c10b0351042608481a885d719a417542f78cd20bda125c6690495171633485d6804f19f401340fd81fa009a04bc097004d16ae2e78026856b0ad401342b7856e009a159c2b3004d0ac615880268933126401345a98ba6009a157c2af004d136e26d80268b4f19e401345a38d1e009a2ccc675004d164634280268aef1a2c013455f8c36009a2aec643004d149e320802689cb187401344b78c8a009a24dc40b13ad11862fd8460875f186424d407385b21af2004c00900e501be225806e85e70b4c1794339875e0ce2251c6491341125e12b86a0851b00dc14642bd89ae0af2248c0070b4d11b6003859088d3000c2f94467806e33a2213c271084700dc45543d392ea268c12f8657032e0f4a10ac21516c1105641d8007106d0d961b28a36881f236400388d481ff03fc01343f9941e16a457b43e5924e00c422484b682371a145c08026804727a4398802280df03140af811a80bb01bc121805d0356083214ac29503510f8e2cf803c87a715c421a403780f200dc01343898c622efa1b3cc470ca10d964bd836507c9006606180cb003206a2097c12f03510d762c28a9285cb108c13042c59b2206a20c3c1871a4e02b440e42bd8b321a9213cc9c10d5508f623481a88473119c0d442358c06183431b861e8453103c130421f847a157c21c421d84c21fec38c420f82ea2a7a0e6c0b7018615fc2514029826222dc0148026829b07a40a6416f818e02f20b4c2351449059600385db027a04c46b741598eb2149c30b831e82ab0b942374153865a22920a6c2430356080a0a4c1ab0d2904c603c88b6822b1f2414140df8776102c6a2409385fe127c08a40718bf613941e9406d808604c464540498c6e27a42d58148808315c42c281ad147d00ee0038632804f009c30a892a804f01044b0800712ba01b447b8537129e009c0cb81ad04be25fc5658d3a804f01044b0800712ba01b447b8537129e14bc29a8323152e01c43bc85330076258c310868d0f3a009c2cc8567106a096444f8271155222ea013c07112c20104003895d00da23dc29a8537129e14bc1918a970076258c31088e1108608a46cd831f004e1034138826111760bdc4bf8049092e024c0d4407180822584003895d00da23dc29b894f0a5e14d41918a970c4202640d381c10eb2158c10f89b680db258401d80410a5e001c4ae841904e222ec17b8bfb03520534036894f0a62168c03880938a661fb2038c961000e2574470884302f20d8c0aa893880db0534621820f12ce07342bb8532807725843258abf12c2189c01d40678e9214ca01dc9610082001c4ae803b0a6e253c13888bb06ba14d433583f902d2318c21d82c50e7e25d4130825f016e065c639807107e100ee02088f7159a22ec0338961159a22ec325800712ba0d7401d81690832253c298806c80cf2584003895d0472019c4a789b912fe1d040ac406791ee00ee001896100760d72020c6f1008217640b4861512562584003895d00ce258c0a9806d1af61cfc4ba826104be26e405b8197129e31cc3aa80718b8a366a036c96112c601c4335894f00da23dc04980de82a7019c4b185d90576258430a892b000e25740b2894f0922054a0b2c61512562584003895d00ce258c6ca815380e217645cb804080e318e405b80c318e601c40d440678082176415d8961000e192c17b404192c21a8c0208bfb035101263a087fd08ae054a020c9610d461854495867f01b6001c4ae88e102320534024889f008208e40b18367129e065c1f1854f159625fc13080b700ce0fac51288171072366c299893911ee0c7c612874901ca06d465f40498c2a24ac0a689610d4619fc06d800712ba23844218631009205941f580b702ba0984462871912fe038439887410ffa09e415e897b084e0e220b2c61512562584351800712ba238442183bb0a6624e40bc8155947611b45708727132e031c0b2815512ea1cf45c48414809319fc318814d12c2036c003895d134a0f8c1dd894f127229f43654041829a012414a80410fda14cc06980630aba0fc40b78035043919fe55f896085370a6c0d44615854a176669d896082b70544089815b01060b022e6c167010603e22d9c0030bb1029e2d880a70f4d15fe0a681a88aab17e428bca8104c10d9e2c2825f0a061c7c4bf862f0c5a1c3c3fe81fd0cae0d9c1f242178c62140a0f3c1b503cd02c605881a88227085c413410f905608fc2f8406184b20a1414381e30226043c03e86590486018410643b187020ec2289c5a10d5513161dd882e884317340f1867e835306a443143fb84b206ca0d4c271109600dc03c886682f71bac07c41158352145a06fc38d1271019e05b80c307f60fc2003c6870bb609c405a8079000e219c57a87210f5a2acc061811502d218841ae838d12720eec206869301be258a003c68704e210842d981150bb602d403c800712c605a41ae88e11086144c39e873f132e25d464c825f04c2065c05b80c7164a148426288f7102e24e403380e502f61ab2289c1150bb609c44d880b4884304542ed8271016a1a1c03c800712c623844218c0312ea32644ba89a30a260ec21e8c0cb08aa1e5c1eb43b18842355404540678e7e1d043a2897513461b1c3d68c99195a185466c8067017a) (ReplayFast.packedGroup 6 0x22b41dd813f110a016c0088d4e827f16fc2498811101a1cbc3b6845d04d5016e3108049115a011c016842301de2dbc05480b50b7e04fc02d860f0a220a14145814713c2126c21b824a827f00b421183bb0c4203bc45880470152045c0cf84790d22205c4d2849d01a21f8408687a1139a064c145404996de0c3c05440478152175402388b116de00b421180b5027e22146038049115a1d5c3d2840d029222946a784d107320c4c19782e303de082a09fcb6f035205ac38c863f027e00b4211804716de10340a488a5039e06f4333416b805a108c5b7899702d60c3c45683bb02960ebc26a8d7482d705ac31f813f005a108c5b78047114a072c0e7c0b50732011c45884d10c7e00b4211843b08f211d42328d75051a057c4dc84d504c62af41b5849d032e1eac2b786890ede16dc637416b805a108c05a87210f5a05ac45281cf03df10ec4c58478839f00b4211872102d6011c31f813f16de072e3338627061e22b40dec3bb03ea0dd20b5cab3132e00b42118b6f02d6052c0d4c30f1159052e20c814a82d700b421184791aea0cd426a88ad07760eba09fc04711622dbc05a813f0e32012444281a9114a19940b5404993d22dbc016842300922e1420688ac83530e64268813f0e3e263c39087ad1566206c14b8299033e160403489910ee613e417382ed07e905ae02388b1005a108c09f872115661c645b784190092221414c8335115a052e1dd8845102d05261dd84c506d221140a58c73049504fe57a813e822f02d46ca84cb016a14c408b8b6f005a108c05a8149115a121c0728c0707ee221437387b70c7e0cd4670847915f505261dd814904c602dc14683ea8293132c29887190e3e26744c78adb09f60c4c2424117805a108c15086651136125408b413f93720a8202dc0f11162132c05a8531005a108c20c805b0c4204fc5b788b90afa021445683bb04162bcc171886909ee0c4c4cf413f80b6188400382f7029204fc4564149805a108c20c83bb04162bcc4d282f917b6184c05680d4827f02d4093c48701ca0fdc373833480b700b4211841900b603c445884cb016a14c428c8313164e057c310812702322ca421588ac824f10ec310802d084611945b78127115a0eec61f84030296092a093c0b5090e277c11187a480b7016c3e640f1805a108c20c80ef05fe153402080f11bfe28e405783f107da10bc1bb811881e300b4211841901de22e402084510a9a0bfc60f80b7015e169428740418a9a00b421182ff0832127c020833d0642080406f8175015e2dac26b850a808300b4211849f0a9a0bfc20c816b16d6135c51c80af04420fc2016c0b5008222c41e4802d0afa0522016c02d114a010445884c3115a049c310813f0f6e1efc0f98899075617e407887d50d4504fe02088b1019600b445284d105d2154c131819b1c26206c26180b50c4222845a6877d0f06265c3ae876f027e044c53c8195869609aa0a4c1f7117104fe18982e9132a13dc2a2831b09921d3c29486b1036a01ea09bc581033e154c131402d805a049e0e7835a81371fdc40189c9004500b62ab80411162032c0938137035200b4084809b034a06ac3d0409b820a090c0868109052a06540de84970f42018c0a4807d027e086404d41bd821a0a54323828116d60194101419580a601540e587a10706125c12b8607032906a61e481f70d46303c45c4137816a067c05488b906ba1a8a093c0cb110a049c26484cb0baa1a8c13085eb0e31049e44280cb079202d40fb88b90afa155409b402d805a155c09388ad075a050456082e303520c844e283408353049c45683ad005a05045b8843b15820b8c14a85570baa02a434c88b90d4618ac0f781a906820cf4029816b043606f43d0812911460c2c5b541ef8c1a1b4c0d4c3130b25049e14a802d0aae010445883c9016a18640fb86a3117206a434c81270c220f0c1e082df031e0bf45b54127863a211409383fc835315f43158531099616fc0d486f30f6e1f643fb84f70bd2193c171839107960cf438883130f8906a61d5871110122de2093c17703de04a2020c37313a606a405a85cf0b7e032c10f854f0c562cc4541843b08aa15c42c280410a1e141c13784c90c0e1834093830305f62dac085826113ce10e2093c2e30826032c0d483c9016a229400881430ba622b4078840307fa21a44f081ef024d174e18a8a2319422cb22e7c4130d4510d6032820c8827011c1ad4373808e22e210fc1ad016a011c45c8585032e032c10f41a9816a011c45c833b019606a40cb81ad043f0d74550897f0ffa2d7435141a9864606a428a85d50a9e001c21a879d06e6087c18e84130cb60d8c38581c30f42158c1e18b6b0b8a12641fe421f85c6032c4568141144506a602388b9016a032c0d48197035a0d741ad86a28353153c02388b9067610d43ce82e3043e06a4239421f9172032c130872112fe07cc3fe83d71ac22b045118a8308760eac456855d01e2087a15fca83117106a645c80b50b0a0d6c5ad86a282b7030c0ad411982320afa092c125035104ae09581a8824f049c0d4412d825a06a2094c12903510a8615081a8827f04fc0d4417382e606a211bc237035105b60b681a880bf017c0d44121824206a2031c0630351034e06981a88247048c0d4417182e206a223cc47903510a6614c81a885230a440d4429f853e06a2068c0d10351)))) (q (q (ReplayFast.packedGroup 6 0x10602388b90026012401684230d1a065c057871d0876237a009c0a90082004c4588049005a108c02d83f107da307c1de8b6b06ee314202dc04101c6004c4588049005a108c05a88a110360b8c17f8d9b114a0044512814702d214d421d842d073230fc4568315117e1d5c3ad805b133a1ea41e38161090612aa054c0131162135c0208047117200b421180b51142153c04c80a90fee200c3ff899713921dbc130825f018e065c290826f114a0cb411d80a2815302d40168423008e22e400988b109ae153c04c8049152e010432b897b0876221440b83eb11ce22b429988a5034e02a461240998ae216140d6850680831884016842301e2012400988b1016e098438c80b50082229429a801101320ef443486a3115a16fc48740f1805a108c04c83bd016e012405a88a1103603c445280110c4214d44348261115a012c39040f1802622c4024802d084603c411c8500813300b421180af016e004c458812109ae054c06880d30f42093c1ef86210246004c4588047117202642b8851682a7004c458812109ae00b421180af02a60c241ef80131162135c0168423015e0354056854f0a0e159c0d941538026093c4584121805a108c00988b116d6366c090847306f904860a9816b114a00b421180af024105ae00980f11161048602388b9016a161400988b1009200b4211835f0242083a0a9c02d084602bc00988b101a2034c3d084d9049d051e11c8a2481c705fc1ac801311620124016842301c6153c0b581ad04de2dac51280c30471038e05a802d0846004c458817f01c606a402388b90b06051c40187ff100227243b7825f02a6065c3708521089a229464786a282a700b42118013116205fc02388b9016a160c12f819703f214840a941a9802622c405a8395072e0104452417f816e05ae02388b9016a26b40a3c58319522a0c3514123808e22e431486310b1e2212071c361008e22e405a85831a72038a090c60d049d038e1b082e3008e22e405a8583009200b42118ad907da0eec456808b94fa195a009c047117201240168423016a001c29884cb0afa004c2ab816301c61a8c04588030ffa1ffc4e487bb0ede2bd467284f7032e0b8c0a38359072e01542f88321045e0eec63e83ed047204840918b6b0cc215a41064147816a011c45c857d099614c404587fd0f7613dc672819b002600b440189c90cda0c9440d8c991139022e0718013005a1a8c05a804711720c942be84cb0a62228440d858d02d618b40a38997133a05fc045851d037206a467284f703420bca0d4c7c1139219b4237819381ba09aa0bfc0b5008e22e40718ca90d45051e02388b902d618b40168423016a004c2ab857d12f6221407180490d4616342988163064a132c00387190f6e1f640a38af519ca13dc1ac8397052a065c17185f1045e015419083bb18fa0fb411c812106d6080a02ac341067a0154126408b81161d4451d831682d702d402386cb1171051e38c87b70cda0bcc27b40e3816a011c45c857d0c56038c09fc7f713d22de2071c047057d01460bf83ea8027229405a8047117215f42658531009200b421188a11036004c07180d30e360eac1dd8367115a18ac316862f062a1a8c1cc87c3171e1704173805101ca32541f340e3816a011c45c857d099614c4024802d0846038c38d83ab028e0d9a071c0471172038c05a4013914a02d402388b90afa132c2718049005a108c009853301de342c071c0b701c6036e1af86a28027036c05a8047117215f426584e3009200b42118013027e05ac1b383ab01aa342a0b5c0db027e229405a80471172051e315832b0d4504fe05a8047117215f4265853109c601240168423027e0d9c3148631110a058c08bc295022d04fe1d58d0b016e155208bc1e5092e043414540ef809200b421187a10a66034468540db8c22229405a8047117215f42658531009200b4211871b016e02b407186a301b618c444282570f420cac06940db808e22e405a84cb0afa18440168423009214c438d80b701b5038e31580db8aaa0d9a054c1b51a6501260168423081a22b407280b5005a108c06d8419114a0e6402388b9081a22b440d80e301de0124458857d02c628ec395872d0ede2acc3d685f101ee08fc0ab8daa809300b4211840d08320c7c024853b0baa0c8c29481b50a4616dc07780b501b622941cc80a90bd2137c3ec40ef809217540168423081a106418f88a509a222c436f81b501de1ca413640ef809200b4211840d08320c7c3a488a509a222c4191852f152e1e8429980a9008e22e43fe897b110a2a0c25b83fa81c709ac02480a90a8a175405a802d0846036c20c88a50732103418f87270e56268c3b7821309a222c419180e30a4616dc11985ec81c701240168423081a106418f87490a8a0c8c54b87a10152175402388b9007e11cc4bd84a3110902a602388b9016a15f419d88b080a3038c028405b8b821d5c3ad899d0fba147c10885ee80a3055c24481ba809300b421180db081a22b405a8419114a14d4450881b01ca012c396826a808f00b421180b516de011c054804908321034028404996de02d40548047005a108c07788b1022e067c3108147009222b40b583bb00b604fc14b888482d7182431f813f1109051e3108047005a108c0778b6f015202d46de8557114a353c199405b8c42011c016842301de2dbc45880b50092) (q (ReplayFast.packedGroup 6 0x25fc2c581f30e1e263c3fe81850792058c328897b1aaa2fdc2c685f7074613f42d1870d0c6614dc1798001004207f40fd823303c102fe22580c5017e177a0c2c03115ce249a0bfc59102ad05d6018826282d70b0425f4169896e0424309828705160ad42b681f082bb139449a4107820e10e20abc0370081033e17487870f820ce4238838115aa033c151415580c61eba07fc32707ad005649a8015124d036e138895e805303f401440978a4e2d0a014c0ff012e00a2057c29501b602bc03e4153896e045a0a6c295024a0a1c1bc80630fc20ae20a4c39d02ce09ec25786b28283055c2458a1281e303c401b88b0822f095c08b41238b5e10d2016c10d005a04ac3e4812183fe0a0a088c1711045032606587d90fb627a44c389dd078a02ec1eb80c903320552078c271129503be23b8065025d03a6411810500f9038e0b8807c81b712dc15b80da815f12dc15a80ae81b70a540828286816b18cc4a5853711e502be0f18284815b0f0c28a82de815309640848286814315fc11880b1178a04ba045c6670c760612024c1090251005e5938048802b0eb40a08b70801b003416e8017002a0b84296406b85660ac403e40698abe181c2ae852705ba148a033c40b0291016e5cf833e80a30d5403b81f10221012619e8c190685011e1aa810d0cba208c145817103e22ebc0944041801222da01ac697008d00b602f812a8027120406c8706801300d40048049005a108c020843b18fa0c7c45683e90c1a014405b80130baa151429480e504c206d462e40418012004c01684230082014601a800900260124016842307da0eec18f8067006a00b4211800900920fb41dd831f077a307c1f880130baa0144034817516d6016c05a802d0846011c45c8049001201441f8843b00d62baa034c02d0846002402483ed077a0fc401a88a50026011c45c80b502320ddc1dc832b1161016e458853b091e0ee2028c02d0846002402483ed07760ef41f88c1f006a229402388b9016a15fc23b839916d6016c15e8051116222142be84d10c62305c2db80a880a3016c0168423001201241f683bd07e211dc5b58611052a01440c7405b805a108c004804907da0ef41f8847716d6011c45c857f006a0eec18f88ad0876307c45280130baa02d42c2865710021eb470585ab01410146004802d084601241f8811f020a0fb41de8477029a2daa01ac02d0846004c00485d5009201443f78c1f006a22c41b6879d0976158c0e38708806b00b42118009009201441f683bb115a00d421d8047117202d42be808a80a300d421d802d0846004c0048041808e22e405a80b7015e1e742de88b0806b00b4211800900920fc463e80b7008100be0698532801300b42118009005e12940248035144a02dc009814b0083098407488ac806b02d402388b9005a108c01782ff116215f400484a508760102017c009008e22e40168423016a00bc458857d006a10ec1b88b6b008308e40358656806b0024024802d084600d40198307144a2daa01ac8a5005e22c405a8047117215f4009803500821374077806b19a2036a020c8a51162134400985d5008e22e40168423016a010444281630d3214cc077861300d6334425b4041914a22c426880b5008e22e42be80130baa206c2a2816312f61fdc3ff806b132e1dbc0778bff02261d642db8088806b00bc45880b5008e22e42be8049005a108c62580ad016e1e8412b82e5110900be00480130baa011c45c8049005a108c19183091b3600d4512802f016e15c4130897f0ffa2a0c4bd855d110a1f844e64035801200b42118d9b002617541918309008e22e421d8431047227343f0888501860572004c02d08460104004830905fe00d41ed843b002614ec02388b907a601442d585630e3a065c34640518f4e1c9c21d88a50026012429d84d50baa02d42918525063e06d413680d9080212045358176806b004c29d84d50baa00b4211802f0ac6148c292831f100e205c056818d0f4100be0098049005a108c34680af07d619ec2994009802613541a782e3008e22e4024802d084602d4458857d001210ec01788a5061a0dd43e384d1006a02a42db85ab0ad6158c4f88cd1045e1ff410387bb00d100be004843b1162004c2ea8049008e22e40168423016a150c180814b115a039401787fd19a216ac351875908a20142017c97f0e5226e412f8c6d04da065c30881e70a65002605a8047117222c42be8041002613542ea802d084600bc44280090c62184c40386550fee016c2d580a90a860c043ac85328153004c2ea831f014100be01788b105c601041a78049008e22e40168423016a038c4528aeb0ffa01ac3dd806903d20a5405440e3805e02d402388b9116215f40208049005a108c18086571006272457a8c6d1bda184408b853280a314cc02840a9861a30a43e380d3006a184409782030f960a12017c02d0846004c26a85d500820f6c30980b5008e22e445880070012095c12c87f50f420c0401788a501520bdc668806b0afd02a600985ab09aa175402388b9016a15143518525065637b40e481e9052a080a004c0b5008e22e4458857d0026135444286310caa1fdc4cb805b0b56004c2ea8049005a108c2a287590a4a096c0da8009155e09b202dc0130baa016a020c01309aa175402388b9016a18a432385670a4e221402088b10d961fdc02dc5450bd5) (ReplayFast.packedGroup 6 0x1c9c37487a7101203b409d8781009e0e040b3828907150306000862b01e209944ee857909d21c9c4048289089203c470b80010c560bbc060819b09ea0e9c3fb86d501da0b42060c4490c560bd44ee87a710122eec0d840bf817e285c6b084f114a502fe27984ef04c9004e0008079008209c40094059809a059c05f4013800201e40208007049203c446c883b124e257c060869b0c66004c17485370efe032c02c843d088e02a406287f902d6065c56a40c587322ef4249857b070e129c02680bf81f21bb419b40a98196204440489c9130e1ee422c8b4c80b30004078830f01960e6429b82e9000e27b444b877d0f0e1e0c3c0804d132e27a409d875d0ede1ea4087832f0bba0f3a009c8f30a8e000403c80410d3618cc493883b11b203c4065830f126a0c74009844b018a385c02c819b019e0aa405485bb017d033e0af87870f021b243d4877301f2058406e86ce815300044f4844b01962b9433740598896057c065826313ba1c8437487a703e61dcc256818d170d004e000807900821a6c319830f126a151c00980590ff1004e493883b000203c446c830f126a0c7430b80cb0c6e004c36986e70e321df43ec84c902ea0aa45d18459033602a470980cf0af618942538b6508dd033e31b881110121cbc39c8c0117fe1c0c359846f03ba09f2054c0f10336032c15480010c6e385c0a080bb07ae0e04279846f0b9a16ec31284330dfd01661b1869b000e0a7412480010c7e05ac0d581c70f5e016405440c1924e257c41d88d9000203c408386330a6216fc07f82e9073223fc06582610182272406740ff8002257c083863300f2010407f892682ff01f40adc1e3050503fe00085bf01e214c441d88d9000e0924065817f032e06840cd80ff0ff205ac0af844b030a2e1c1eb8ba308120c9c3e6899d0d921cbc3ec815a830b14c4265877d0f0e1e0c3c0899d0d921dbc3d4896b031d03fe00085bf01e214c42658637092603fc404880d088e1c443b6846082d70a7409186891b662d0c3488149859e00b207fc0010b7e03c429884cb0c6e124c404880d130e1c443b680fe820f000403c869b008103d613888f281d7109447940598a8e016429584d504561712036c26917720f8a02dc547044a0c741b186e306820f0c02982de800f01c4003403d848e070c0f685d10459001e075895f000201e4020809100b623cc00385db016a20ec46c80f1000e0e640008a55033e160412f8981131a1c64390871f0f521f7440589971566263c07a821300da13fc27c841b05da133c01e86b080e301c4000405b800201c4075805b12be000403c80410122041c078819f0002052424a815780ce24d20a4c0071b2a03c2092c3ad000203c451d8c0d0b263534393848d063213344c3874f17aa0e92062c15f08960314373877d0f4a03e41eb8d030ac9016e4af800100f20104048892700b60492083c0eb020d04de04880da820f000403c804104e2000403c804112be02440008079008209c408383c9071e0f24000800701e236541878097926a025c57941078002041c0a4807180f201c2092c0cb01e2067c00080070b02098c09b87190e421c7c169899713d22acc0f9898f0ede2a940924149924e00c441d88d9000e0004078819f0b0205d438c87210e3e265c4f48ab303e6263c3b78125974613e42e6811307b217dc20d4107800201e402d807184e2010202dc0f1000e14c42978001033e0c942c088d91076249c0188175061e1c64390871f12fe24d44cb89e9156607cc3d6898f0ede0c74154807109fa0b8c1788107024a05242f683910952016a083c10702ae17843394157974617b425885c30b76059c1ea41498b6e1b6c2954125891608cc11d85e3145e05ac23581d90ac1041e2f1867282070c74009c9e9132e15ec1358235002501ee1d4846f0dee040c5b9403d80f6037401e80f70b3d038e2138926800f038c00380eb8002290407840e3800201e426080af8d3618ca04bc927126a34b4205884480d708e421b81288053157404b4001830a00040ab802901e2030c22885bd01d501a62d1895880bb0474141402581a61eba000c00102ae03c40c281a90bb615f403580250ff20b3c0008153096e055c14d824904e201a414380af050a0424086805f03d21ebc5a182a700b901a60ab80010492054c14d81850c9609643d7806303560834101845f03d209fc0718b42804b055c167818501e215f44bd87f7132e2a940788185005215f44bd88031392326412f819b0cda1fdc1c486b104c202dc40087ad0ffe1dbc39889970c62055c000829b057609c41f28bff01de00940898089074208540a4402581e20614014857d02ae09c41f28001049225ec40189c91932097c0cd866d0fee0e24358874f032e1e244cb863100d6176c29785310a6e02d4273831906ce0eac01286db096900962af824d020e01a40138481004a24d4295840b063a3612083c5990b4e16a42d5807d168608e4083406b85360abc03582c70ff2017c4bd8357100603ec4e48ad9024906a60ab80eb8b4618ca06cc0d901d606da0c7c0f301ba0d2c35a85cd073a0d14238418d8756004a0c2c16302ad05fe29884cb04c61c8438f896d03e6263c1548ba3174a2e441c941638aee16444af40e386ee04aa003c95f000e256a010c16d01c500060bf80f1033e055c014827104be23644af87210e3e))) (q (q (ReplayFast.packedGroup 6 0x1e1928017000a057c07880070002026c09985310b7e092441d807907e600f438c871f133a27a43b78adb078a0c5c3a884710112122c07081350db900f620583bb0c7e001406180f1000e000404d829d026614c4265866d04c6065c34489930d222bcc1f489a50ae2035417180ab09ee34c403f403b8002001400b803580ea257a011c0710002005c04d802312be001401a87f902be030c6038261126a1c643908067132e1cc44f48ab301ea09a40c48a7519b206041fc403580e2000400b803500730c3c49a4035800a030c00b815f0002026c011895f02661a6c41d80f107e6019c07a80b5073200b437387190f4a1f6407980f902a233641318969159e0374026819b070e11bc2b985e8805b005c000809b000e04cc1cc80050186057c124883b00f2265c0168abd02f61ec43d5804d139204ec3b78263021e065c2b8868913261a42016c9e9132e005c00280c301e2001c21d844f08821a442b8802d0dd225d4336826303260412016c997002e0e6400280c302be0004078807900b6001c07980f902a2336406e804d08c6043c3f289c90076098a011c001000a01d400b40058002026c002800d91b2103c34b80f10002016c46182d905a60b5c16a88dd1c0a18ac2be87b70fee1c4432784f709c21e2c21d8531117a25bc0a588c6800b008c0438007005a02bc02e80350ae20034002827110750036000801701e22e0425c8811073a2724397866d014500160038023010e00b400080af002e301c02e80350b3616bc2b880f108f2192c15d805b055a022c07a8399000a1c643ab87a50f6e1f643368213001a2044397803c801b000400b83990bd216ec2f8821300b6001c5de8e2b007208fc1db808306c2344a002c0170732000431b800701e2265c39889e917fe09a41358bb90af6124c7158625036a037424085b7001a1cec07d827d03020014036841d018e0162045c271012d01ee081893480bb000400b80f10a6214dc07a8271180e055a01ac001002e008c0578007010e00b431b827508f21a6c325829b05761a5c33386090bfe18f44858c07049201940918935011608240d28ab700ee074c01280eb016a092c1f7812d07320b8c07d89e104fa101c39a83131a9500b623c829b05761fe431f80350d22045c22d8025005a04341658121025900f613481830e0500e600b80070966084c2f88167047e00e4410403b83360e0435b841e8047036c00b800101e2001c01e807b013e00ec31984150046094414d80a1004a02a40b6817100ba01f43e4849103c6043414140a984a20a6c05f80cb0b2a07a4104805f023e045204fc001166603c203dc007007a005c00080f1015200ec319841500f6008e3fc851b013e10fc208802319321fdc1d8407b84a20a6c2e48699004a01ec065c0bf01de08e45a140a984e2005c2ed82eb0001017614d816d02e209143e4807d03c6017410440878c96016c233892680f705b40b8807d0f92108202dc3c9007b004c00bc017007a038a00bc00100f2010413881070c9600f400080790082044c097813d1b02013c315807b010e005432787f713d204fc1128007000200f403c80410536092405080b10a8e0c7402d80bf0442005a043c0070226000401e807900820a6c058812f087602fc03d80cb020e192c09e8d81009e236431580f101521b9c38c877d0f6e1f640ba8e13010e13cc5118ac1126a0eac11285311089021e0cd80cb169a021c1e584ed0bf902a60038113000201e4020829b016204bc21d80bf020e013c31589e916f227a403d8325000e044c000807900820a6c09782490142032c08388d90c56016c092893480b7089418e861710d2183430886090786016c01987e880f7000401e80790082044c09780cb04ea041c325813d1b02013c41d88d90c5603c447980b505d202a40f585530886114c0ba8e1300f61df43db8b4c80f703c40cd807b099a03b4082407b88de01ec09a8b72825f041c325800100f2010409e8d810ff2032c17240bf825e04a40328063021204345a180bf0f5d044e0008c0f020f000403c804101b6000403c85e4810f044c0ca8083010e03e2082c0f103360004312846e8113001c00080f1099616fc4b5808881ff265c1668a3b126902fe3238496807b000401e809b80f2010201ec03d011a02fc003800101e209c446c883b019e15f407f857f016203143fc809b12f50316124828f0142009406240ff81e2000457a89ab19a1033e048895e818b04bc1f8812900c6042416d403d800201e401e8137008100f601e8040818302840128129025e04240aa402581a20092050c1170c6a19243238065168500f600380bf000203c466887f7100626744e480c104e20a3c479826115ea02dc2bf80b1025e03bc050812900be24d408681050f9201f456e803d168503064cb8aa513d21cc400080070ff2221c11440bf8076000405dc131009f04f4319401380e20004009862b01e2249c224804f0afa0e9c3fb880113d21eb43ca89270afa0e9c40087ad181211243fe878101761ffc3b787bb0fee265c41d88d900620aa45d180bf022611f2027c9271076236400980f100620304174804e8183004c493844901e2385c00080071076236404f862b080a00c450b8d610af216243be8787139204ec0ba819b09d62f3c03d404f889203c470b80010c56030427a84ed074e327c3fb88030ffa) (ReplayFast.packedGroup 6 0x9409740018002001413880018002249c01982a5116d00ce01f803301f900fe019803f012204c201fc04712be016c315895f0002249c01f858513a6194201fc18d007d011e4af805b024218ac098807300ea019c3fc8001124e045c53b8c570e32011c49a40758002249c0198405046d019e1aa834d0bb60484000895f022e019c2da80f480cf0004493828f00ce10140a4407392be18ac0988001124e00cc03a8405046e01cc3fc8a7718ae01ec38c407580b60004493895f0b0a2d6a039c001124e0a3c2028149007d016e01980ba808f185c2f540338066016c2c88272806700cc3fc8001124e045c6038a77126a1c6430b81210bd500ce03988f300f2000402d81310d36256449380cd024200cc6d980a900e900ce14980030002199c06e800b008e04340aa87e1020e00cc0a1812c80e701e40008927022e0c942a380730ff218dc03e89350c2e0c74369407d8c6e0eb45c288111012203c39c87110eea29d40eb8c8503b60c643a980da80e7016c03989350002339c4934073822e049430b8363015a01cc3d74079831e016a03ac001022e04541b880f480b7257c0008ccd124d005e00b805a80e709640a040678002067c1248067031101b60b8816d0f9205fa034c291008f011c08685c680cf050c1064039880602cc2ad402988f20a840b54001800209c40024023800611e414f8666800f020c06981a280032364000800702c609ca00ec25902d1001e00381310122001c03c818f0006045c01188f30032048400e819702aa099c38c830f126a0ab440385eb04b21fe200ec079003204c434d8959073220ec00181170242041c08f80b505c603742328039077a045c30b88070fc21fe431b85eb0da61c643ab831304ce0cc400e8199009a00a453a85b903aa2044397870280531cd4399872910122ffc036402380ce00e2000c8d90c960002004c0230c65001601b80088003000400380fd04e5000613980070002067c0cb855f022e05541df85a312b2085c28187f90c523832000c007022623cc0008121023e15c40148005012a0092014c35f00d1001608988f31076157c08b83c9024202d408f809f010e00a4039895900fa16d41cc81590a4615641a98533063e027406583f304b21fe410b86310c9a06640ce87fd100200144be87690f5a0f3437e4073822e048405a84db0326056404c4001822623cc0398959000202dc1cc83c904c21c64390897f132e1eb43fe85b1195a32a42ba8025068e003c0bc815301b61fe41bd80a504d500060398959022623cc2af8117024202d41248001030a01d41af8029077a0a6c04c86130d3a064402b808f04050266299855d0472051c1a8825d0216126421c409582b2136c03e4007800e026a03ec121022e047c04f8563010e16d203ac09f01f603ba003c00712bd01ae1de8291021a01ac4514007800e01f40cb809512b201d4080813c812b18ac2814075832e097c4bf87fd0a82045c541857100ea04f404181970e3a10ec4bf87fd0e3227a43158117195a104433887f9090e040c49a8807030e1f5a03ec00700fa2bd44bf87fd15fe04f4682895880fb001c08988f3107618ac08b83c900fa25642c28503150606640ce87f71006200409080b5023e27243d6809f1932021c2da85590ac600140ac86d505b6025407f87f90212096414881de812b0e6418783cd1c4901f608b8541013e020c09b8239077a044c12a80990382074402b8095011e01f4068c291021a04aa04cc1170a82027c041813704720ef416d800b00fb1fe42a0862b022e069c3fb873113d217ac2ff85b880170a4432e400792be067c0038af512fe1ff45418571007d001e089800700fa002c090824901f6026203ec113022e048405a807d0f5d026609081590d3a235c2e2407d81a2055c09080fb01de092408b80b5053608e4085812902da05c402b807d03860742000c099000106a641e8000815b02b400041a784f200020d2cb25000101ce2898000800b001403940df81be0002049c0930001068623d8000833f06b4000419b905a00020c9c46d0001063e3358000831b0ca400041898a12000201fc03f000106163418000830717d4000418188d200020b5c5b3000105866a2800082af1a7c00041559b8e00020a8c58f0001035e06b800082970ed4000414187660002001c003000104fe25e8000826f12840004135800a1ab2097c53d0001049628a800082472a3400041218a7e000208fc60b0001045e1918000822b1b4400041138cee0002087c8a90001041e3aa8000820b2f84000410387ba000207dc26f000103e6188800081eb2c5c00040f39bce0002078c681000103be6cd800081db080400040eb95160002071ca3900010376669800081b7001426940cb906a000205aca97000102a62cb8000813f142c0004097834e0002045c1af000102262d68000810f0c1400040838612000203ac505000101c6283800080bb1434000405b8a1e000201ec4d9000100ee26b8000805b168400040238a96000200bc2fb0001004e17f8000801b154400040078a720002002c4e30003000404d800d002e004c03880f10046000404d803b026614c42df8017107600140af80c3007a24d402d87f9000e23cc01686e70e321e943ec877319b2098c5678969192203740cd857308dd016e00280c3000201665978492807b000400b81270009)) (q (ReplayFast.packedGroup 6 0x33c46c8003009e00040a780b101860e340044001800200144798003009e16fc0038935062a0394695888b0e321fdc57a8d0504920a6c0058593124d002e46c83c90afe03043fc857506c9001e001804f11b20fcc0048007006200343fc800f0592002a007c9ad1a09002e000829100060014008800b02e608dc0bb81391686196468e83ff0c8e07a40a2400d965e00ba005c29b033e092405080bf00560634113820d0f5e019432c400791b2013c1f98009000a073411883bb000e08743fc4009800218ac57a871912fe265c4f487fd1752010c004400780020014479804f0a6a15fc00380c4801311142ba8457073d001e00085bf0c5616140068a8307221fdc12089e91755000e00185910026257c00288f30732029c000801312be0014479853511b220ec001800b001e012c49a84e5000e1fe432689ab0011003e4af88d9107620043908ca90aea098464c816f001d001e0008291096e257c66689270b0a001447983990a6a236441d87ad009634b40a8801d0f5e006c003843b06de195c52d801903321fdc11989970329002e000800511e6004c29a88d91076000c008819f04920a6c00587f9002e012c0ae8014802f257c31888d910761cb439b88010e422ffc6548575195a098464c825f07460dfc37c817d169500564af8631002a1c644bf87310ffa25ec2b8820503a609da00ac00112be333441d88d90a6a012c69689350f5a18c41308c9904be031c06c8135037205f413687270e6609da005c0010536000c0028011055e12dc00b800b031a04340a48815087608e4217814d058621a400a40178536197c124819f041a018403181a905b60172009c9590006168a004c0010c62236441d825f04c206740cc837f0f4611fc3fb88031002265c36487ad17fe028c1cd816701ee039431140038002001447980090042007c1e48031002e033429a85bf11b220ec001843b1b6615640648b2f0025000e000801f000a23cc0048021079200c400b80cd053e0b0c5bf893500060044333857101ba32441e087d90ff61fe403486050071005e000800511e60e6429a85bf10760f2415d81810876008c0af84290aca1f8c0bd87a5009a265c0708016804706040028db30492067c0d0814302950086099801f9c6e002200cc39b0cc5005e6f9823e802700042df8399192217bc1c285870476105a004c00100120014009883b11b223cc493815f015e2dfc6968017000214d41cc85bf02be030c1308a0f15ee1c64390871f01c201344f487ad0ede0f144b48a6f070a152200bc001000a23cc5bf8935030209240cf843b13262af434481a10f4a1fe41f087fa8027000400480030c96001415d829f015e23644798927071e14d41cc80290046001c00c857101ba29bc3ec87e5132e27a44e4802f04ce1fe40ce87e1021a009a004c9270012176c175400d8b0a305a005c19f0042019c08e8694801300d400486330016257c3158013002e007c3fc82910019007e46c883b004a104400f8260804b38ac52b8cac803f02e4063862b0822039c05e87f710061bd4398813b17d5005e21d847704721c745a181970349004e05b802504c200f404b897f187201c2006c005000e068c3eb8087001a2d0c0d28d5d02aa0084024400d820a0434088806a8017000412a8005053600b407c819f041a020c102805f008a015c0e8400584e2001404880050b22004c00f89270062002c000844b18c22c1440485f916f1002e0008005053e249c00b800d01ba002c3fc8a77100a046a006c00d0062249c0018667087636cc01d80eb00e20b8c0cb83d7137a05d2013c07f050d005e006800501e2060400b8601047a00fa00fc6330d360012009c00503361a6c3198013000224d409380468027066c006801301da102c232847505ba0152002c27112be007c002892708aa2c0c493401f804e007c07e40278002007c0198321000a18ac013843b0ca6023406b80f300a614cc0b080b71359009e0468183021e18341df80268067007c07e80ed0876037c05b8b34804f049406a401f84e2001400f80851269007e4af8001000a009c06188d9124e057c13083d118c22be43908727003e1bec03780810145009e06f80b7000a1144019863300a2009c4d68c96804f0004272800d01be03b4002819f002e04fc07d81190c0e126424d85e7059201dc2e5802680a3037c05b859d000900ce06f80b7000a16742d1402b80561924055400584e20012017cb8100010016002895f005e05944ac85850066249c53b897f0ffa2a0c07e40338afe00cc06b8024805f00bc0188001027a256407e805b0b7e01643fc402f802602342bf809307e200bc1f440059c6e0012005c00b00a2025c045835080a30004086800b06aa0034148806d00a20d443d9805303a207140c58d6680db04343248355001a0a4401e81bf04ae03a412984b503160a2a015c10d05220344015812880cf0a44036405b85220034124819f002e028407d8b430c92043402d82ab02b5016e000800d038a12d40e884c700a61eba002c005124d005e0cf800d0112005a01fc6070c1e00ec1a4400592be00140068013008e00fc09189588067035c0098032807f035c0128047007e00ec21d813f032e0dba023c0d7004a0b1401fc013025e0fbc1df8154806704bc1f7808b0a65001606b800d033e038c0c280fb0c02181c30783490472) (ReplayFast.packedGroup 0 0x37008209c400180fd0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2455604 : (runProg 6 (evenMask 217) (s2455604,get4 s2455604 0) p2455604).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  intro h12 h26 h27 h30 h31 h44 h58 h59 h60 h64 h84 h92 h122 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2455604 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1121,Z2219,(R u121 Z2936 121)⟩,⟨⟨(R u7 Z335 7),Z4015,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1493,Z2382,(R u128 Z3292 128)⟩,⟨⟨(R Z621 u5 5),Z4118,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1753,Z2579,Z3488⟩,⟨(R u1 Z823 1),(R u37 (R u7 Z1962 7) 37),Z2766,Z3710⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3915,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1167 71),Z2276,(R u128 (R u92 Z3085 92) 128)⟩,⟨⟨(R u1 Z392 1),Z4065,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1546,Z2433,(R u128 Z3308 128)⟩,⟨⟨Z696,Z4134,Z696,Z696⟩,Z1814,Z2632,Z3569⟩,⟨(R u26 Z884 26),Z2034,Z2792,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3936,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1205 u20 20),Z2333,(R u121 Z3142 121)⟩,⟨⟨(R u26 Z450 26),Z4084,(R u26 Z450 26),(R u26 Z450 26)⟩,(R (R (R Z1630 u30 30) u31 31) u64 64),(R u128 Z2478 128),Z3331⟩,⟨⟨(R u71 Z739 71),(R Z4150 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1868,(R u84 Z2680 84),Z3616⟩,⟨(R u84 Z947 84),(R u121 Z2102 121),Z2813,Z3783⟩⟩,⟨⟨⟨Z289,Z3976,Z289,Z289⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2356,(R u128 Z3198 128)⟩,⟨⟨(R u27 (R u12 Z499 12) 27),Z4101,(R u27 (R u12 Z499 12) 27),(R u27 (R u12 Z499 12) 27)⟩,(R u101 (R u65 Z1704 65) 101),Z2537,Z3397⟩,⟨⟨Z773,(R Z4166 u60 60),Z773,Z773⟩,(R u37 Z1910 37),Z2722,Z3661⟩,⟨(R Z1049 u5 5),Z2154,Z2865,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1126,Z2250,(R u121 Z2940 121)⟩,⟨⟨(R u7 Z343 7),Z4052,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1497,Z2389,(R u128 Z3296 128)⟩,⟨⟨Z631,Z4122,Z631,Z631⟩,Z1758,Z2590,Z3519⟩,⟨(R u65 Z847 65),(R u101 (R u71 Z1988 71) 101),Z2770,Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3922,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1174 71),(R u37 Z2287 37),Z3105⟩,⟨⟨(R u65 Z415 65),Z4069,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1552 u90 90),Z2444,(R u128 Z3314 128)⟩,⟨⟨Z701,Z4138,Z701,Z701⟩,Z1825,Z2644,Z3575⟩,⟨Z897,Z2061,Z2796,Z3760⟩⟩,⟨⟨⟨Z141,Z3964,Z141,Z141⟩,(R u84 Z1219 84),Z2341,(R u121 Z3150 121)⟩,⟨⟨(R u12 Z455 12),Z4088,(R u12 Z455 12),(R u12 Z455 12)⟩,(R u128 (R u92 Z1639 92) 128),Z2488,Z3339⟩,⟨⟨(R u71 Z746 71),Z4154,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u101 Z1889 101),Z2684,Z3620⟩,⟨(R u92 (R u84 Z1001 84) 92),Z2117,Z2833,Z3789⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4001,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u31 31) u59 59),Z2365,Z3211⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4105,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,Z1726,Z2547,Z3433⟩,⟨(R u12 Z777 12),Z1931,(R u101 Z2736 101),Z3668⟩,⟨Z1058,(R Z2164 u122 122),(R Z2880 u64 64),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1135 7),Z2255,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z362 71),Z4057,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1529,Z2404,(R u128 Z3300 128)⟩,⟨⟨Z641,(R Z4126 u60 60),Z641,Z641⟩,Z1763,Z2594,Z3540⟩,⟨(R u65 Z854 65),Z2011,Z2780,Z3724⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3926,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1184,(R u101 Z2310 101),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z424 65),Z4073,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1588,(R (R Z2460 u44 44) u64 64),Z3319⟩,⟨⟨(R u7 Z710 7),Z4142,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1840 u44 44),Z2648,Z3589⟩,⟨Z909,(R u57 Z2074 57),Z2800,Z3764⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3968,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1223,Z2345,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z473,Z4092,Z473,Z473⟩,(R u128 Z1652 128),(R u57 Z2499 57),Z3359⟩,⟨⟨(R u12 Z759 12),Z4158,(R u12 Z759 12),(R u12 Z759 12)⟩,(R u101 Z1898 101),(R u84 Z2689 84),Z3645⟩,⟨(R u84 Z1019 84),(R (R Z2140 u44 44) u58 58),Z2845,Z3806⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4007,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u92 (R u84 Z1438 84) 92),Z2370,(R (R (R Z3234 u31 31) u59 59) u64 64)⟩,⟨⟨(R (R u12 Z568 12) u44 44),Z4109,(R (R u12 Z568 12) u44 44),(R (R u12 Z568 12) u44 44)⟩,Z1732,Z2554,Z3439⟩,⟨Z798,(R u101 Z1936 101),Z2753,Z3689⟩,⟨(R Z1072 u69 69),(R Z2169 u122 122),(R Z2885 u64 64),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3908,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1151 u31 31),Z2263,(R u121 Z3028 121)⟩,⟨⟨(R u71 Z369 71),Z4061,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1536,Z2420,(R u128 Z3304 128)⟩,⟨⟨Z652,Z4130,Z652,Z652⟩,Z1788,(R Z2615 u59 59),Z3563⟩,⟨(R u26 Z869 26),Z2028,Z2786,Z3746⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3932,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1197,Z2325,(R u121 Z3132 121)⟩,⟨⟨(R u26 (R u12 Z443 12) 26),Z4077,(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,(R Z1604 u91 91),(R u128 Z2469 128),Z3324⟩,⟨⟨(R u7 Z723 7),Z4146,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1848,Z2674,Z3596⟩,⟨(R u27 Z932 27),Z2086,Z2807,Z3776⟩⟩,⟨⟨⟨Z263,Z3972,Z263,Z263⟩,(R u121 Z1280 121),Z2351,(R u128 Z3186 128)⟩,⟨⟨Z493,(R Z4097 u60 60),Z493,Z493⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2523 121),Z3385⟩,⟨⟨Z768,(R Z4162 u60 60),Z768,Z768⟩,Z1905,Z2700,Z3653⟩,⟨Z1030,Z2145,Z2857,Z3826⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4011,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R Z1470 u25 25) u30 30) u31 31),Z2374,(R u128 Z3245 128)⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z4114,(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,Z1749,(R Z2563 u58 58),Z3449⟩,⟨Z811,(R u101 Z1940 101),Z2758,Z3703⟩,⟨Z1088,(R (R Z2194 u44 44) u59 59),(R u57 Z2924 57),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1123,Z2220,(R u121 Z2937 121)⟩,⟨⟨(R u7 Z340 7),Z4016,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1494,Z2383,(R u128 Z3293 128)⟩,⟨⟨(R Z623 u5 5),Z4119,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1754,Z2586,Z3500⟩,⟨(R u1 Z827 1),(R u37 (R u7 Z1971 7) 37),Z2767,Z3712⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3918,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1169 71),(R u37 Z2278 37),(R u128 Z3095 128)⟩,⟨⟨(R u1 Z398 1),Z4066,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1547 u90 90),Z2435,(R u128 Z3309 128)⟩,⟨⟨Z697,Z4135,Z697,Z697⟩,Z1817,Z2641,Z3570⟩,⟨(R Z887 u20 20),Z2048,Z2793,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3937,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1209 84),Z2335,(R u121 Z3143 121)⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z4085,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),(R u128 Z2480 128),Z3333⟩,⟨⟨(R u71 Z740 71),Z4151,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1869,Z2681,Z3617⟩,⟨(R u84 Z950 84),(R u121 Z2106 121),Z2815,Z3784⟩⟩,⟨⟨⟨Z290,(R Z3977 u60 60),Z290,Z290⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2359,(R u128 Z3199 128)⟩,⟨⟨(R u12 Z500 12),Z4102,(R u12 Z500 12),(R u12 Z500 12)⟩,Z1712,Z2541,Z3401⟩,⟨⟨Z774,Z4167,Z774,Z774⟩,(R u37 Z1911 37),(R u101 Z2729 101),Z3663⟩,⟨Z1051,Z2156,Z2866,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1127,Z2251,(R u121 Z2941 121)⟩,⟨⟨(R u7 Z344 7),Z4053,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1498,Z2392,(R u128 Z3297 128)⟩,⟨⟨Z632,Z4123,Z632,Z632⟩,Z1760,(R Z2591 u122 122),Z3524⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z1997 71) 101),Z2771,Z3718⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3923,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1175 71),(R u37 Z2291 37),(R u57 Z3106 57)⟩,⟨⟨(R u65 Z418 65),Z4070,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1581,(R (R Z2456 u44 44) u64 64),(R u128 Z3315 128)⟩,⟨⟨Z702,Z4139,Z702,Z702⟩,Z1831,Z2645,Z3577⟩,⟨(R u84 Z902 84),Z2064,Z2797,Z3761⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3965,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u84 Z1220 84),Z2342,Z3158⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z4089,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,(R u128 Z1642 128),(R u57 Z2490 57),Z3341⟩,⟨⟨(R u71 Z749 71),(R Z4155 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u101 Z1890 101),(R u84 Z2686 84),Z3632⟩,⟨(R u92 (R u84 Z1004 84) 92),Z2122,Z2837,Z3791⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4002,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u31 31) u59 59),Z2366,Z3225⟩,⟨⟨(R u12 Z547 12),Z4106,(R u12 Z547 12),(R u12 Z547 12)⟩,Z1727,Z2548,Z3434⟩,⟨Z778,(R u101 Z1932 101),(R u101 Z2742 101),Z3670⟩,⟨Z1060,(R Z2166 u122 122),(R Z2881 u64 64),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3897,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1139 7),Z2257,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u71 Z363 71),Z4058,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1530,Z2408,(R u128 Z3301 128)⟩,⟨⟨Z644,(R Z4127 u60 60),Z644,Z644⟩,Z1765,Z2601,Z3545⟩,⟨(R u65 Z856 65),Z2022,Z2781,Z3742⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3927,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1186,(R u101 Z2311 101),(R u57 Z3116 57)⟩,⟨⟨(R u65 Z427 65),Z4074,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1589,(R (R Z2461 u44 44) u64 64),Z3321⟩,⟨⟨(R u7 Z714 7),Z4143,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1842 u44 44),Z2650,Z3591⟩,⟨(R Z915 u90 90),(R u57 Z2076 57),Z2802,Z3773⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3969,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u84 Z1225 84),Z2346,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z484,Z4093,Z484,Z484⟩,(R u37 (R u1 Z1666 1) 37),Z2511,Z3373⟩,⟨⟨Z761,(R Z4159 u60 60),Z761,Z761⟩,(R u101 Z1899 101),Z2690,Z3649⟩,⟨Z1023,(R (R Z2141 u44 44) u58 58),Z2850,Z3816⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4008,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u92 (R (R (R Z1443 u76 76) u90 90) u91 91) 92),Z2371,(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z4111 u60 60),(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,Z1734,Z2557,Z3443⟩,⟨Z799,(R u101 Z1937 101),Z2754,Z3696⟩,⟨(R Z1075 u69 69),Z2170,(R u128 Z2887 128),Z3866⟩⟩⟩,⟨⟨⟨⟨Z35,Z3909,Z35,Z35⟩,(R u71 Z1158 71),Z2266,(R u121 Z3036 121)⟩,⟨⟨Z386,(R Z4062 u60 60),Z386,Z386⟩,Z1540,Z2421,(R u128 Z3305 128)⟩,⟨⟨(R Z678 u30 30),Z4131,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1791,(R Z2616 u59 59),Z3564⟩,⟨(R u26 Z873 26),Z2029,Z2788,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3933 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1198,Z2329,(R u121 Z3136 121)⟩,⟨⟨(R u12 Z444 12),Z4078,(R u12 Z444 12),(R u12 Z444 12)⟩,Z1606,(R u128 Z2471 128),Z3325⟩,⟨⟨(R Z728 u31 31),Z4147,(R Z728 u31 31),(R Z728 u31 31)⟩,Z1853,Z2675,Z3613⟩,⟨(R u27 Z935 27),(R u121 Z2093 121),Z2808,Z3778⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3973,(R Z268 u5 5),(R Z268 u5 5)⟩,(R (R Z1282 u90 90) u91 91),Z2352,(R u128 Z3187 128)⟩,⟨⟨(R u12 Z494 12),(R Z4098 u60 60),(R u12 Z494 12),(R u12 Z494 12)⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2525 121),Z3386⟩,⟨⟨(R u12 Z769 12),Z4163,(R u12 Z769 12),(R u12 Z769 12)⟩,(R u37 Z1906 37),(R u37 Z2703 37),Z3654⟩,⟨Z1032,Z2148,Z2859,Z3827⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4012,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1472 u25 25) u30 30),Z2375,(R u128 Z3247 128)⟩,⟨⟨Z599,Z4115,Z599,Z599⟩,Z1750,(R Z2565 u58 58),Z3456⟩,⟨(R u1 Z814 1),(R u101 Z1941 101),Z2762,Z3706⟩,⟨(R Z1101 u30 30),(R (R Z2195 u44 44) u59 59),(R u57 Z2926 57),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3880,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1124,Z2221,(R u121 Z2938 121)⟩,⟨⟨(R u7 Z341 7),Z4050,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1495,Z2385,(R u128 Z3294 128)⟩,⟨⟨Z628,Z4120,Z628,Z628⟩,Z1755,(R Z2588 u122 122),Z3501⟩,⟨(R u65 Z843 65),(R u37 (R u7 Z1973 7) 37),Z2768,Z3713⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3920,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1171 71),(R u37 Z2281 37),(R u128 (R u92 Z3096 92) 128)⟩,⟨⟨(R u1 Z402 1),Z4067,(R u1 Z402 1),(R u1 Z402 1)⟩,(R Z1548 u90 90),Z2437,(R u128 Z3310 128)⟩,⟨⟨Z699,Z4136,Z699,Z699⟩,Z1818,Z2642,Z3572⟩,⟨(R u84 Z891 84),Z2055,Z2794,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3938,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1210,Z2339,(R u121 Z3144 121)⟩,⟨⟨(R u12 Z453 12),Z4086,(R u12 Z453 12),(R u12 Z453 12)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u128 Z2481 128),Z3335⟩,⟨⟨(R u71 Z742 71),Z4152,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1870,(R u84 Z2682 84),Z3618⟩,⟨(R Z969 u91 91),(R u121 Z2109 121),Z2821,Z3786⟩⟩,⟨⟨⟨Z293,Z3978,Z293,Z293⟩,(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58),Z2361,(R u128 Z3200 128)⟩,⟨⟨(R u27 (R u12 Z503 12) 27),Z4103,(R u27 (R u12 Z503 12) 27),(R u27 (R u12 Z503 12) 27)⟩,Z1723,Z2544,Z3408⟩,⟨(R u12 Z775 12),(R u37 Z1913 37),(R u101 Z2732 101),Z3665⟩,⟨Z1054,Z2158,Z2869,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1128,Z2252,(R u121 Z2942 121)⟩,⟨⟨Z360,Z4054,Z360,Z360⟩,Z1499,Z2394,(R u128 Z3298 128)⟩,⟨⟨Z635,Z4124,Z635,Z635⟩,Z1761,(R Z2592 u122 122),Z3525⟩,⟨(R u65 Z851 65),(R u101 (R u71 Z1999 71) 101),Z2773,Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3924,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1177,(R u101 Z2304 101),(R u57 Z3110 57)⟩,⟨⟨(R u65 Z421 65),Z4071,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1582,(R (R Z2458 u44 44) u64 64),Z3317⟩,⟨⟨Z703,Z4140,Z703,Z703⟩,Z1837,Z2646,Z3578⟩,⟨(R u84 Z903 84),(R u57 Z2067 57),Z2798,Z3762⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3966,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u84 Z1221 84),Z2343,Z3166⟩,⟨⟨(R u26 Z459 26),Z4090,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u128 (R u92 Z1650 92) 128),(R u57 Z2493 57),Z3351⟩,⟨⟨(R u71 Z751 71),Z4156,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u101 Z1891 101),Z2687,Z3635⟩,⟨(R u92 (R u84 Z1010 84) 92),Z2135,Z2839,Z3792⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4003,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z2367,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u12 Z548 12),Z4107,(R u12 Z548 12),(R u12 Z548 12)⟩,Z1728,Z2551,Z3436⟩,⟨Z787,(R u101 Z1933 101),(R u101 Z2745 101),Z3674⟩,⟨Z1064,(R Z2167 u122 122),(R Z2883 u64 64),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3898,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1145 7),Z2260,(R u121 Z3026 121)⟩,⟨⟨(R u71 Z365 71),Z4059,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1534,Z2409,(R u128 Z3302 128)⟩,⟨⟨(R Z647 u69 69),Z4128,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1773,Z2607,Z3546⟩,⟨Z859,Z2023,Z2783,Z3743⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3928,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1191,(R u101 Z2313 101),(R u57 Z3117 57)⟩,⟨⟨Z436,Z4075,Z436,Z436⟩,Z1594,(R u128 Z2464 128),Z3322⟩,⟨⟨(R u7 Z716 7),(R Z4144 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1843 u44 44),Z2653,Z3593⟩,⟨Z917,(R u57 Z2080 57),Z2803,Z3774⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3970,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1226 84),Z2348,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4095,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2516 121),Z3382⟩,⟨⟨(R u12 Z764 12),Z4160,(R u12 Z764 12),(R u12 Z764 12)⟩,(R u101 Z1901 101),(R u84 Z2691 84),Z3651⟩,⟨Z1025,(R Z2142 u58 58),Z2855,Z3820⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4009,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1447,Z2372,(R u128 Z3239 128)⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),Z4112,(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,Z1735,Z2560,Z3445⟩,⟨Z800,(R u101 Z1938 101),Z2755,Z3699⟩,⟨Z1076,(R (R Z2191 u44 44) u59 59),(R u128 Z2899 128),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3910,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1163 71),(R Z2274 u76 76),(R u121 Z3037 121)⟩,⟨⟨Z387,Z4063,Z387,Z387⟩,Z1541,Z2427,(R u128 Z3306 128)⟩,⟨⟨Z680,Z4132,Z680,Z680⟩,Z1799,(R Z2618 u59 59),Z3566⟩,⟨(R u26 Z881 26),Z2031,Z2790,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3934 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1202,Z2330,(R u121 Z3137 121)⟩,⟨⟨(R u26 Z446 26),Z4079,(R u26 Z446 26),(R u26 Z446 26)⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R u128 Z2473 128),Z3327⟩,⟨⟨(R u71 Z733 71),Z4148,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1865,Z2676,Z3614⟩,⟨(R Z940 u20 20),(R u121 Z2096 121),Z2810,Z3780⟩⟩,⟨⟨⟨Z285,Z3974,Z285,Z285⟩,(R (R (R u26 (R Z1309 u25 25) 26) u28 28) u30 30),Z2353,(R u128 Z3188 128)⟩,⟨⟨(R u27 (R u12 Z496 12) 27),Z4099,(R u27 (R u12 Z496 12) 27),(R u27 (R u12 Z496 12) 27)⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2529 121),Z3388⟩,⟨⟨(R u12 Z770 12),Z4164,(R u12 Z770 12),(R u12 Z770 12)⟩,(R u37 Z1907 37),(R u37 Z2710 37),Z3656⟩,⟨Z1038,Z2150,Z2862,Z3828⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4013,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R Z1473 u25 25) u31 31),Z2376,Z3263⟩,⟨⟨Z612,Z4116,Z612,Z612⟩,Z1751,(R Z2566 u58 58),Z3460⟩,⟨(R u1 Z817 1),Z1957,Z2764,Z3707⟩,⟨(R Z1102 u30 30),Z2217,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1125,Z2222,(R u121 Z2939 121)⟩,⟨⟨(R u7 Z342 7),Z4051,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1496,Z2388,(R u128 Z3295 128)⟩,⟨⟨Z629,Z4121,Z629,Z629⟩,Z1756,(R Z2589 u122 122),Z3503⟩,⟨(R u65 Z845 65),(R u37 (R u7 Z1974 7) 37),Z2769,Z3715⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3921,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1172 71),(R u37 Z2285 37),(R u128 (R u92 Z3097 92) 128)⟩,⟨⟨(R Z410 u25 25),Z4068,(R Z410 u25 25),(R Z410 u25 25)⟩,(R Z1549 u90 90),Z2439,(R u128 Z3311 128)⟩,⟨⟨Z700,(R Z4137 u60 60),Z700,Z700⟩,Z1822,Z2643,Z3574⟩,⟨(R u84 Z894 84),Z2058,Z2795,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3961,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1213 84),Z2340,(R u121 Z3149 121)⟩,⟨⟨(R u26 (R u12 Z454 12) 26),Z4087,(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,(R u92 Z1638 92),Z2483,Z3337⟩,⟨⟨(R u71 Z745 71),Z4153,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u37 (R Z1888 u5 5) 37),(R u84 Z2683 84),Z3619⟩,⟨(R u92 (R u84 Z998 84) 92),Z2112,Z2829,Z3787⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3979,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2362,(R Z3209 u122 122)⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4104,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,Z1724,Z2545,Z3432⟩,⟨(R u12 Z776 12),(R u37 Z1914 37),(R u101 Z2734 101),Z3666⟩,⟨Z1056,Z2161,Z2878,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,Z2254,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z361 71),Z4056,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1528,Z2401,(R u128 Z3299 128)⟩,⟨⟨Z637,Z4125,Z637,Z637⟩,Z1762,(R Z2593 u122 122),Z3531⟩,⟨(R u65 Z853 65),(R u101 (R u71 Z2000 71) 101),Z2776,Z3722⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3925,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1182,(R u101 Z2307 101),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z422 65),Z4072,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1583,(R Z2459 u64 64),Z3318⟩,⟨⟨Z704,Z4141,Z704,Z704⟩,(R Z1839 u44 44),Z2647,Z3579⟩,⟨(R u84 Z906 84),(R u57 Z2070 57),Z2799,Z3763⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3967,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1222,Z2344,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u26 Z460 26),Z4091,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u128 (R u92 Z1651 92) 128),(R u57 Z2497 57),Z3352⟩,⟨⟨Z758,Z4157,Z758,Z758⟩,(R u101 Z1892 101),(R u84 Z2688 84),Z3644⟩,⟨(R u92 (R u84 Z1011 84) 92),(R (R Z2138 u44 44) u58 58),Z2843,Z3805⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4005,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2368,(R (R (R Z3233 u31 31) u59 59) u64 64)⟩,⟨⟨(R u12 Z551 12),Z4108,(R u12 Z551 12),(R u12 Z551 12)⟩,Z1729,Z2553,Z3437⟩,⟨Z788,(R u101 Z1934 101),Z2748,Z3677⟩,⟨Z1067,(R Z2168 u122 122),(R Z2884 u64 64),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3907,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1148 7),Z2261,(R u121 Z3027 121)⟩,⟨⟨(R u71 Z368 71),Z4060,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1535,Z2414,(R u128 Z3303 128)⟩,⟨⟨(R Z651 u69 69),Z4129,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1787,Z2613,Z3547⟩,⟨Z864,Z2025,Z2784,Z3745⟩⟩,⟨⟨⟨Z87,Z3931,Z87,Z87⟩,Z1196,(R u101 Z2317 101),(R u57 Z3118 57)⟩,⟨⟨Z440,(R Z4076 u60 60),Z440,Z440⟩,Z1595,(R u128 Z2467 128),Z3323⟩,⟨⟨(R u7 Z720 7),Z4145,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1844 u44 44),Z2659,Z3595⟩,⟨(R u27 Z928 27),(R u57 Z2083 57),Z2806,Z3775⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3971,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u121 Z1279 121),Z2349,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4096,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2519 121),Z3384⟩,⟨⟨(R u12 Z765 12),Z4161,(R u12 Z765 12),(R u12 Z765 12)⟩,(R u101 (R Z1904 u69 69) 101),(R u84 Z2693 84),Z3652⟩,⟨Z1028,(R (R Z2143 u44 44) u58 58),Z2856,Z3823⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4010,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1469 u25 25) u30 30) u31 31),Z2373,(R u128 Z3240 128)⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z4113,(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,Z1737,(R Z2562 u58 58),Z3446⟩,⟨(R Z809 u76 76),(R u101 Z1939 101),Z2757,Z3701⟩,⟨Z1080,(R (R Z2193 u44 44) u59 59),(R u57 Z2923 57),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3914,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1165 71),(R Z2275 u76 76),(R u121 Z3039 121)⟩,⟨⟨(R u1 Z389 1),Z4064,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1542,Z2432,(R u128 Z3307 128)⟩,⟨⟨Z687,Z4133,Z687,Z687⟩,Z1813,(R Z2619 u59 59),Z3568⟩,⟨(R u26 Z882 26),Z2033,Z2791,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3935,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1203 u20 20),Z2332,(R u121 Z3138 121)⟩,⟨⟨Z447,Z4082,Z447,Z447⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R u128 Z2475 128),Z3328⟩,⟨⟨(R u71 Z736 71),Z4149,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1867,(R u84 Z2677 84),Z3615⟩,⟨(R u84 Z944 84),(R u121 Z2100 121),Z2811,Z3782⟩⟩,⟨⟨⟨Z287,Z3975,Z287,Z287⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2354,Z3192⟩,⟨⟨(R u12 Z497 12),Z4100,(R u12 Z497 12),(R u12 Z497 12)⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2532 121),Z3390⟩,⟨⟨(R u12 Z771 12),(R Z4165 u60 60),(R u12 Z771 12),(R u12 Z771 12)⟩,(R u37 Z1908 37),(R u37 Z2716 37),Z3658⟩,⟨(R Z1046 u5 5),Z2152,Z2863,Z3829⟩⟩,⟨⟨⟨Z334,(R Z4014 u60 60),Z334,Z334⟩,Z1490,Z2379,(R u128 Z3291 128)⟩,⟨⟨Z618,Z4117,Z618,Z618⟩,Z1752,(R Z2567 u58 58),Z3467⟩,⟨(R u1 Z821 1),Z1958,Z2765,Z3708⟩,⟨Z1112,Z2218,(R u121 Z2935 121),Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2455604 ok2455604)
