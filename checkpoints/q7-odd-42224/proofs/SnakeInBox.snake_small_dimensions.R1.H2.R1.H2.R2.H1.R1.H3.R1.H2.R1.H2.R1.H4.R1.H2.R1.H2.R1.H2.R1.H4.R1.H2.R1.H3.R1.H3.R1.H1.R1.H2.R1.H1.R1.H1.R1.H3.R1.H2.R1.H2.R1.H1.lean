import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2474648 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14362992726) (lf 286725) (lf 286725)) (lf 1044931881915957384) (lf 52232641470487) (lf 1859763)) (node (lf 1302663) (lf 12416516248) (lf 123709890928797) (lf 3211535)) (node (lf 2147688470) (lf 112713432342661) (lf 15369789603) (lf 3342687)) (node (lf 18143888220177) (lf 7315628109) (lf 1925227) (lf 12886278184))) (node (node (node (lf 565253) (lf 125358687682646) (lf 565253) (lf 565253)) (lf 130304007577771) (lf 119311441764505) (lf 8255135803)) (node (lf 10805715081) (lf 8389091357) (lf 105785658228184424664121374) (lf 3211559)) (node (lf 102815008792731) (lf 7896134315035445444742) (lf 129757943210180) (lf 10470088732)) (node (lf 123705863938193) (lf 909391) (lf 8389501035) (lf 14228488276))) (node (node (lf 40134926082057) (lf 11879702695) (lf 4501428942933745877018) (lf 69827176415294)) (node (lf 12013756563) (lf 140200686117023) (lf 1843297) (lf 3309887)) (node (lf 10805813403) (lf 128107668906181) (lf 8781695141208057757862) (lf 85772107743256)) (node (lf 827427) (lf 123709085556881) (lf 7449927727) (lf 126456320278586))) (node (node (lf 112710479126669) (lf 106114751783081) (lf 53332555767885) (lf 3162371)) (node (lf 47830433718291) (lf 1614019) (lf 141302345441441) (lf 3293515)) (node (lf 6375858207) (lf 1695949) (lf 7047258185) (lf 11544002588)) (node (lf 127004935774371) (lf 14698602707) (lf 495455339618631728) (lf 1695939)))) (node (node (node (node (lf 1204357) (lf 15435874383) (lf 1204357) (lf 1204357)) (lf 1342130966160039970) (lf 51682885648406) (lf 17114783959)) (node (lf 1695919) (lf 105015911211163) (lf 1008927827197329564) (lf 3326223)) (node (lf 10805780631) (lf 117111747289221) (lf 1876069) (lf 3309923)) (node (lf 10625473221738958618640) (lf 14027432077) (lf 7315742763) (lf 13892911144))) (node (node (node (lf 1613957) (lf 139653010145376) (lf 1613957) (lf 1613957)) (lf 129754184655018) (lf 123709622493385) (lf 16846250171)) (node (lf 14027202705) (lf 4228341807) (lf 123710025195679) (lf 3195179)) (node (lf 120409073885339) (lf 44535120453701) (lf 61029808365639) (lf 1572999)) (node (lf 123708011454617) (lf 1958095) (lf 8389501005) (lf 15436447846))) (node (node (lf 92918464454789) (lf 12819226795) (lf 14832853147) (lf 140204310257855)) (node (lf 10537345157) (lf 1144019321196232862) (lf 53332555735073) (lf 3195205)) (node (lf 121506572230797) (lf 8560262142083443769540) (lf 1908841) (lf 12886147096)) (node (lf 827397) (lf 1008921229322190992) (lf 69826438291503) (lf 13423345736))) (node (node (lf 918820095555379332) (lf 106114751733905) (lf 53332555702301) (lf 3227907)) (node (lf 2080563219) (lf 1613893) (lf 9445746397716005126304) (lf 3342673)) (node (lf 12819112095) (lf 1794255) (lf 57731139051561) (lf 109961632350236)) (node (lf 1035923583082487942) (lf 51132995625029) (lf 1007715) (lf 15302418532)))) (node (node (node (node (lf 1335431) (lf 17046683727) (lf 1335431) (lf 1335431)) (lf 102815948431523) (lf 9076798002144061571270) (lf 8523849851)) (node (lf 2214731785) (lf 138001260044443) (lf 53332690034775) (lf 3326231)) (node (lf 14563877001) (lf 8412634141899923931268) (lf 486445941139456068) (lf 3309933)) (node (lf 106113677910173) (lf 15906611405) (lf 4501501009324950700074) (lf 126455112319016))) (node (node (node (lf 1630343) (lf 15436054630) (lf 1630343) (lf 1630343)) (lf 1433647) (lf 977398781112287384) (lf 8389501021)) (node (lf 5570224147) (lf 69823216705567) (lf 140202699612375) (lf 3260721)) (node (lf 837756402579759250) (lf 44535120437257) (lf 495453140528414790) (lf 1695879)) (node (lf 319523) (lf 6510223437) (lf 130307497500845) (lf 13087752250))) (node (node (lf 110511187435657) (lf 16040583343) (lf 16846119067) (lf 9445881521099197104318)) (node (lf 85772108710020) (lf 141300197744817) (lf 53332488618016) (lf 3227975)) (node (lf 990879889489084556) (lf 8560262142083443769480) (lf 57731273498665) (lf 13892780056)) (node (lf 3154452519) (lf 5704933395) (lf 1076488969238724782) (lf 14362869846))) (node (node (lf 647185) (lf 102266595197074) (lf 68725718556701) (lf 3293443)) (node (lf 118207768879251) (lf 46734143692805) (lf 6913040483) (lf 3195229)) (node (lf 12819095703) (lf 1925339) (lf 7047028777) (lf 117658213859356)) (node (lf 2751782921) (lf 50583239802948) (lf 2056439) (lf 13422420040)))) (node (node (node (node (lf 873787397950718084) (lf 125358553464916) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167022243) (lf 9076798002144061472918) (lf 8523833451)) (node (lf 5436088337) (lf 1126004372998013082) (lf 69825498701855) (lf 3277089)) (node (lf 10404224882845128286226) (lf 1468220762757857351) (lf 129757943210210) (lf 3252619)) (node (lf 88521223381137) (lf 1695823) (lf 16040943787) (lf 1597612))) (node (node (lf 40134925950981) (lf 4228243495) (lf 6376104027) (lf 69827243532351)) (node (lf 1466515) (lf 106115691405487) (lf 8265145767599913156766) (lf 3326269)) (node (lf 6241361947) (lf 468418346611163144) (lf 135805726957799) (lf 15301927012)) (node (lf 11476983971) (lf 5436416017) (lf 7449960551) (lf 116560715481146))) (node (node (lf 7379454313395251101828) (lf 3288670225) (lf 68725987057755) (lf 17249059040)) (node (lf 116558702772356) (lf 1153027620231119024) (lf 141302345490593) (lf 3162443)) (node (lf 6375612447) (lf 745551) (lf 7047274569) (lf 126454038577176)) (node (lf 6912532515) (lf 12470404365078758055954) (lf 7449976881) (lf 1572988))) (node (node (lf 1187975) (lf 311318) (lf 123709890978005) (lf 3211529)) (node (lf 1253401) (lf 11953940561512800755716) (lf 6913024035) (lf 3211615)) (node (lf 1318945) (lf 6241787981) (lf 128108474212521) (lf 10469998620)) (node (lf 128105521225897) (lf 14564368581) (lf 2056419) (lf 13422788680))))) (node (node (node (node (node (lf 286739) (lf 15034081376) (lf 286739) (lf 286739)) (lf 1044936279962468488) (lf 47834326425623) (lf 1728691)) (node (lf 1433735) (lf 1531963) (lf 123709890863261) (lf 3244303)) (node (lf 1677901832) (lf 125908377215173) (lf 15772475619) (lf 3195235)) (node (lf 53328528777241) (lf 14027432133) (lf 7449976939) (lf 13087604776))) (node (node (node (lf 1122437) (lf 14362312790) (lf 1122437) (lf 1122437)) (lf 130303739125901) (lf 123709622509769) (lf 17114816747)) (node (lf 11879456905) (lf 1024029) (lf 105785658223678075989245982) (lf 3227943)) (node (lf 120407194837147) (lf 8486430125394151096454) (lf 1892455) (lf 11275395112)) (node (lf 123708011454621) (lf 1712335) (lf 68726792478821) (lf 14362706006))) (node (node (lf 9740061028098951421956) (lf 12819243183) (lf 14967087323) (lf 69826371108926)) (node (lf 10537345171) (lf 140200551866543) (lf 53332690051153) (lf 3326271)) (node (lf 88521223397517) (lf 128107668971721) (lf 9076843046387410583718) (lf 92369177608216)) (node (lf 335877) (lf 123709085524113) (lf 8523735087) (lf 12483264570))) (node (node (lf 112711552868493) (lf 106114751766697) (lf 68725987057749) (lf 3187075)) (node (lf 2080579607) (lf 1630403) (lf 9445746397716005191888) (lf 3342667)) (node (lf 3468267126628559306774) (lf 1679555) (lf 7047258153) (lf 102265050841116)) (node (lf 127005338443943) (lf 14430134419) (lf 60480387940400) (lf 14228676692)))) (node (node (node (node (lf 1335429) (lf 15436734566) (lf 1335429) (lf 1335429)) (lf 96218878664867) (lf 47834259308566) (lf 16577781975)) (node (lf 927837191354318982) (lf 138001528610987) (lf 995415378645057692) (lf 3211543)) (node (lf 12416393367) (lf 125907840311429) (lf 59930162520133) (lf 3342691)) (node (lf 10625756950164884652056) (lf 14832738501) (lf 7449960547) (lf 116559507521576))) (node (node (node (lf 1122439) (lf 126459138850916) (lf 1122439) (lf 1122439)) (lf 1062946280693907596) (lf 123709622493337) (lf 16846119099)) (node (lf 7674638256168252833928) (lf 4228341791) (lf 140202833862871) (lf 3309867)) (node (lf 102815008776339) (lf 40136939708425) (lf 61029808365607) (lf 1597575)) (node (lf 123708011454609) (lf 1712209) (lf 68726792429645) (lf 1409148))) (node (node (lf 92919001325701) (lf 16040452267) (lf 16846151899) (lf 9445881521099734106334)) (node (lf 14295474329) (lf 106115691389105) (lf 53332622934096) (lf 3227973)) (node (lf 10805813389) (lf 7969930299079227113608) (lf 7047274597) (lf 13087473688)) (node (lf 1315106069458206724) (lf 1728595) (lf 110621361574202983892762670) (lf 1572943))) (node (node (lf 918828891648401540) (lf 864788446912512144) (lf 68725987057693) (lf 3252619)) (node (lf 5838659603) (lf 46734412161093) (lf 9445746397715736690848) (lf 3227987)) (node (lf 10671579287) (lf 1925327) (lf 860233) (lf 10469629980)) (node (lf 1035923583015338118) (lf 50583239802948) (lf 1007699) (lf 15436636262)))) (node (node (node (node (lf 1335443) (lf 17047347326) (lf 1335443) (lf 1335443)) (lf 129204227498147) (lf 8191327264458147414166) (lf 8389615723)) (node (lf 3288473609) (lf 855786745484361882) (lf 69825498701915) (lf 3244315)) (node (lf 14564139161) (lf 8412670172895966150788) (lf 130307497681093) (lf 3342701)) (node (lf 123705863954589) (lf 14832738445) (lf 16040960235) (lf 11275305000))) (node (node (node (lf 1122313) (lf 139653412798566) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 1008925627905540248) (lf 68727664902236)) (node (lf 45081721749523) (lf 8523341871) (lf 122610245099679) (lf 3326257)) (node (lf 981871590655615122) (lf 468418346611163204) (lf 495453140528414758) (lf 14228185172)) (node (lf 811043) (lf 5436448785) (lf 130307833233612) (lf 109963645616186))) (node (node (lf 110512261177481) (lf 8781505959783715651750) (lf 9224371956933029675162) (lf 9445881518900173848766)) (node (lf 116558702772370) (lf 141300197744801) (lf 141302345490653) (lf 3260743)) (node (lf 1302559) (lf 8560262142083443753096) (lf 860263) (lf 116558433779736)) (node (lf 56628003282983) (lf 6107619411) (lf 1144045712696787118) (lf 15033958496))) (node (node (lf 647199) (lf 4228177943) (lf 105180088500219139439820828) (lf 3326211)) (node (lf 118208171548823) (lf 55531042086981) (lf 7181475939) (lf 3244381)) (node (lf 14966579351) (lf 1053962173398220994) (lf 128108608659657) (lf 123155772080156)) (node (lf 26940786663433) (lf 6174711876) (lf 2023651) (lf 13893173320)))) (node (node (node (node (lf 1089541) (lf 126458065109076) (lf 1089541) (lf 1089541)) (lf 1053937981860438178) (lf 9076798001593970114710) (lf 8523833435)) (node (lf 5436219409) (lf 1126002723126591642) (lf 69825364451415) (lf 3326241)) (node (lf 10404368998033204142098) (lf 1468229558850879559) (lf 1062977070778040516) (lf 3187075)) (node (lf 106113677893785) (lf 663631) (lf 9224444023324234498218) (lf 13423181896))) (node (node (lf 22541666230281) (lf 7449468967) (lf 6241869907) (lf 69826438225983)) (node (lf 1728659) (lf 106115691405471) (lf 9371954918371161129118) (lf 3211583)) (node (lf 6241394717) (lf 468418346611146760) (lf 131407277777095) (lf 15436144742)) (node (lf 1017911383730471075) (lf 6510223377) (lf 8523735147) (lf 117660227125306))) (node (node (lf 1207006483456303108) (lf 1369121227842846736) (lf 53332555816989) (lf 17249059008)) (node (lf 1237015) (lf 1153027620231119008) (lf 123709890961617) (lf 3195211)) (node (lf 2080595991) (lf 876623) (lf 7047274537) (lf 10201563160)) (node (lf 6912598055) (lf 14430150867) (lf 7315529777) (lf 17047224446))) (node (node (lf 1302673) (lf 4161060886) (lf 123709890977949) (lf 3326217)) (node (lf 18143619768329) (lf 11953940565911115702276) (lf 13060772241828668530722) (lf 3244383)) (node (lf 18144022470681) (lf 7315529805) (lf 128108541542600) (lf 139648446742556)) (node (lf 128105521160329) (lf 990910679573217476) (lf 2056403) (lf 14227767375))))) (node (node (node (node (node (lf 141839281831940) (lf 15301640271) (lf 141839281831940) (lf 141839281831940)) (lf 1044936280432255112) (lf 52232641372183) (lf 1126035161941164210)) (node (lf 1433759) (lf 4228341787) (lf 121510330736797) (lf 3260687)) (node (lf 17593863946248) (lf 125907571875973) (lf 15504007331) (lf 3228003)) (node (lf 53328528777233) (lf 14832771277) (lf 7315742819) (lf 109962437656616))) (node (node (node (lf 1155205) (lf 126458870415456) (lf 1155205) (lf 1155205)) (lf 130304007577741) (lf 123709622509721) (lf 17114816731)) (node (lf 11879587985) (lf 173731159162908) (lf 123710025195735) (lf 3309863)) (node (lf 102814874558611) (lf 8486466157489704943750) (lf 61029942616135) (lf 1409159)) (node (lf 106113677861009) (lf 1695943) (lf 8389501029) (lf 15033794656))) (node (node (lf 9740205143287027277828) (lf 16040468655) (lf 14832853203) (lf 141304358887647)) (node (lf 14295441555) (lf 140200551866527) (lf 53332690051105) (lf 3350935)) (node (lf 10537361549) (lf 119311039013001) (lf 9076870068535266164902) (lf 11543969816)) (node (lf 827433) (lf 1008921229322191048) (lf 69826438324327) (lf 139650460008506))) (node (node (lf 95118293049477) (lf 97318390276241) (lf 53332555767837) (lf 3195139)) (node (lf 47830836387863) (lf 1728707) (lf 8302034753247350751392) (lf 3178833)) (node (lf 10805829787) (lf 1794253) (lf 7047258185) (lf 12886179868)) (node (lf 127005338427555) (lf 14698569875) (lf 60480119504944) (lf 14362894422)))) (node (node (node (node (lf 1597573) (lf 1015887) (lf 1597573) (lf 1597573)) (lf 102816082665643) (lf 51682885550102) (lf 139654554501334)) (node (lf 1187857) (lf 138001528610971) (lf 1008927826794610844) (lf 3227927)) (node (lf 101715094462601) (lf 125908377182341) (lf 6778806341) (lf 3178861)) (node (lf 10625756950164884652048) (lf 15906480325) (lf 8255299691) (lf 117659019165736))) (node (node (node (lf 1237127) (lf 15301836900) (lf 1237127) (lf 1237127)) (lf 129753983303820) (lf 119311307448473) (lf 8389615725)) (node (lf 1204243) (lf 8523341883) (lf 123710025162911) (lf 3178801)) (node (lf 120409073901723) (lf 44535120453641) (lf 56631493189671) (lf 13422878792)) (node (lf 8264866511433774596240) (lf 53331750395977) (lf 13429788191944845590604) (lf 17047060606))) (node (node (lf 110512261111941) (lf 12819226791) (lf 14967070875) (lf 9445881521099734106302)) (node (lf 14295441541) (lf 106115691389089) (lf 53332622934048) (lf 3342661)) (node (lf 14832378013) (lf 8560226109437932765320) (lf 7047274597) (lf 109961363914776)) (node (lf 1368103) (lf 5839167571) (lf 140203773485287) (lf 1695936))) (node (node (lf 253969) (lf 12550824099) (lf 68725718556749) (lf 3260675)) (node (lf 5838725143) (lf 55530505183301) (lf 9445746396616225063072) (lf 3277139)) (node (lf 12819095707) (lf 1794243) (lf 860201) (lf 13892812828)) (node (lf 1384489) (lf 6174711890) (lf 811091) (lf 1597564)))) (node (node (node (node (lf 1597587) (lf 117661971955796) (lf 1597587) (lf 1597587)) (lf 129205167038635) (lf 9076798002144061571222) (lf 8389615707)) (node (lf 5435957257) (lf 1126004372998078634) (lf 69825498701911) (lf 3178785)) (node (lf 7969822190145161576584) (lf 1630279) (lf 130307766132933) (lf 3244399)) (node (lf 106113677910169) (lf 15906480269) (lf 15906726115) (lf 12483657786))) (node (node (node (lf 22541666164741) (lf 17046683772) (lf 22541666164741) (lf 22541666164741)) (lf 4228259887) (lf 1008925627771322520) (lf 2089087)) (node (lf 1237139) (lf 8523341855) (lf 140202699612319) (lf 3195197)) (node (lf 981886983952621714) (lf 360328107062231048) (lf 468430992672604198) (lf 14362402902)) (node (lf 2886000675) (lf 6510223433) (lf 130307833036972) (lf 12482895930))) (node (node (lf 110512261243017) (lf 1450033) (lf 1810525) (lf 9408965512754617893054)) (node (lf 116558434287748) (lf 141300197695665) (lf 123710025212065) (lf 3293511)) (node (lf 2214846487) (lf 647245) (lf 7047274569) (lf 117657945423896)) (node (lf 6912548903) (lf 5839151123) (lf 1144045712428351662) (lf 15302393956))) (node (node (lf 647215) (lf 507942) (lf 105181121531399715726917660) (lf 3350935)) (node (lf 711652314142883974) (lf 55531042021381) (lf 6778806307) (lf 3277149)) (node (lf 14966841503) (lf 1679437) (lf 128108608659625) (lf 125354795368476)) (node (lf 3288670217) (lf 14295916741) (lf 2023635) (lf 116561655005256)))) (node (node (node (node (lf 73733) (lf 14228095060) (lf 73733) (lf 73733)) (lf 1053944579064422562) (lf 123709622509781) (lf 8523833403)) (node (lf 2951695242168969035784) (lf 483357) (lf 69825364418591) (lf 3178789)) (node (lf 10404369013426501148690) (lf 1468229559387799623) (lf 127558718603460) (lf 3219847)) (node (lf 123705863938201) (lf 647239) (lf 1941613) (lf 1409103))) (node (node (lf 40133852274697) (lf 7449600047) (lf 6376087635) (lf 69827176546398)) (node (lf 10403111059) (lf 140200686117051) (lf 9371954918370892693662) (lf 3244351)) (node (lf 6241361933) (lf 110514274869385) (lf 9076870068535266394310) (lf 1106044)) (node (lf 335907) (lf 101553310987325458780586000) (lf 7449960495) (lf 123157785346106))) (node (node (lf 95117487743109) (lf 97318524526761) (lf 68725718605909) (lf 141304291655872)) (node (lf 17044108140563) (lf 1153027620231053472) (lf 141302345474257) (lf 3244363)) (node (lf 4228112407) (lf 876635) (lf 57731273269289) (lf 139648178307096)) (node (lf 10847144907794660253730) (lf 14698586323) (lf 60480388137040) (lf 13423370312))) (node (node (lf 1433745) (lf 106115288604825) (lf 121510733455517) (lf 3244301)) (node (lf 17593863946248) (lf 117111747322053) (lf 15504023779) (lf 3277151)) (node (lf 53328528793629) (lf 6241755205) (lf 128108541313192) (lf 11544100904)) (node (lf 828759099802173576) (lf 1761367) (lf 2056371) (lf 14228774996))))) (node (node (node (node (node (lf 1106053) (lf 15302516836) (lf 1106053) (lf 1106053)) (lf 1342104577880973346) (lf 51682885648454) (lf 17114783975)) (node (lf 1695903) (lf 549473243359428634) (lf 1008927827197329612) (lf 3293455)) (node (lf 2147688456) (lf 125908377247941) (lf 15772442787) (lf 3260771)) (node (lf 53328528744465) (lf 15906513101) (lf 8255283307) (lf 11274936360))) (node (node (node (lf 13221601413) (lf 15033401440) (lf 13221601413) (lf 13221601413)) (lf 96768634470540) (lf 119311441666201) (lf 17114816699)) (node (lf 14027071633) (lf 1564735) (lf 140202833862875) (lf 3326247)) (node (lf 120407060603027) (lf 1646665) (lf 61029942616103) (lf 12483354682)) (node (lf 123705863905425) (lf 1827023) (lf 7315693645) (lf 15302230116))) (node (node (lf 9740205152083120300036) (lf 11745452199) (lf 16846135515) (lf 140204578693311)) (node (lf 14295474323) (lf 1144019871287591070) (lf 53332689952801) (lf 3178821)) (node (lf 14832345243) (lf 128107132035209) (lf 9076870067985174806694) (lf 102264782405656)) (node (lf 6778331141) (lf 941365585509941392) (lf 69826438324271) (lf 1597632))) (node (node (lf 112711552966797) (lf 106114751766673) (lf 68725987057741) (lf 3219847)) (node (lf 5838675991) (lf 1859779) (lf 9445746397716005191840) (lf 3211601)) (node (lf 10805829783) (lf 1925325) (lf 7047258153) (lf 13087506460)) (node (lf 783718705347707014) (lf 1744981) (lf 59380607877168) (lf 15033983072)))) (node (node (node (node (lf 1204359) (lf 1695868) (lf 1204359) (lf 1204359)) (lf 129204361732267) (lf 135804653084887) (lf 2056315)) (node (lf 5435957261) (lf 102816351084699) (lf 1826911) (lf 3277079)) (node (lf 12416393353) (lf 7822338331541218279556) (lf 7315693637) (lf 3195245)) (node (lf 88521357631641) (lf 13758931085) (lf 7449960491) (lf 125355600674856))) (node (node (node (lf 1368199) (lf 139653278580836) (lf 1368199) (lf 1368199)) (lf 129754184654988) (lf 123709622395033) (lf 8389615709)) (node (lf 1812127763) (lf 69823216705583) (lf 140202833862815) (lf 3211569)) (node (lf 120409073868947) (lf 57729796874309) (lf 61029808136231) (lf 1105999)) (node (lf 1335331) (lf 5436448841) (lf 130307900350637) (lf 12886425658))) (node (node (lf 92919001391241) (lf 16040452263) (lf 14698569883) (lf 9445881521099733975230)) (node (lf 14295474309) (lf 141300197744825) (lf 53332622835744) (lf 3211591)) (node (lf 14832345229) (lf 8560262138234951729288) (lf 57731273498697) (lf 10201194520)) (node (lf 2751782947) (lf 6107603027) (lf 140203773452463) (lf 14228652116))) (node (node (lf 385041) (lf 12550824083) (lf 51132995575837) (lf 3285391)) (node (lf 10256777031044749778962) (lf 55531042054213) (lf 1859683) (lf 3342675)) (node (lf 14966579355) (lf 1925315) (lf 7047028777) (lf 116558702215196)) (node (lf 3288670247) (lf 5704925252) (lf 8188084306) (lf 17047249022)))) (node (node (node (node (lf 1597603) (lf 123159530176596) (lf 1597603) (lf 1597603)) (lf 102816082649251) (lf 9076770979996205891734) (lf 8389615675)) (node (lf 3288604689) (lf 1126004372998078618) (lf 53332690001951) (lf 3244321)) (node (lf 1269787) (lf 56630687899719) (lf 1062977070778040516) (lf 3285391)) (node (lf 123708011454623) (lf 8707854109071898083468) (lf 15906726059) (lf 1573036))) (node (node (lf 40133852209157) (lf 7449485359) (lf 1794139) (lf 69827243663423)) (node (lf 1269907) (lf 11732696719070832476190) (lf 140202699579551) (lf 3309885)) (node (lf 1286173) (lf 468414498119122952) (lf 495453140528185382) (lf 15033491552)) (node (lf 6644097059) (lf 53331750363153) (lf 1957999) (lf 13893058618))) (node (node (lf 7379382255801213173892) (lf 3288719401) (lf 53332555817045) (lf 141304358772929)) (node (lf 116558702723204) (lf 869299194036617376) (lf 141302345490641) (lf 3342663)) (node (lf 4228128799) (lf 876621) (lf 7047274537) (lf 125354526933016)) (node (lf 3154436131) (lf 6107586579) (lf 7449976913) (lf 15436611686))) (node (node (lf 1216014783430770704) (lf 507926) (lf 105181121517887267174711324) (lf 3178761)) (node (lf 963853893275631750) (lf 11953868503918762827780) (lf 7181492323) (lf 3162463)) (node (lf 8191210140627843104918) (lf 5436448837) (lf 128108608430249) (lf 126454307012636)) (node (lf 468400752277372936) (lf 14832836821) (lf 2023603) (lf 126457259802696)))) (node (node (node (node (lf 4630585349) (lf 139652204838996) (lf 4630585349) (lf 4630585349)) (lf 97318390292621) (lf 119311441764553) (lf 8255266875)) (node (lf 14026940557) (lf 1024059) (lf 105784551419033653416149022) (lf 3326245)) (node (lf 87421711769747) (lf 127008023060679) (lf 129757741859012) (lf 10201653272)) (node (lf 106113677893777) (lf 778319) (lf 7315742821) (lf 1695916))) (node (node (lf 40134926016521) (lf 11879702699) (lf 6376087579) (lf 69827176546366)) (node (lf 12013723795) (lf 140200686117039) (lf 9371950412022486253726) (lf 3277119)) (node (lf 414348759850500108) (lf 114912455614601) (lf 9076870068535266394278) (lf 17046757502)) (node (lf 6778331171) (lf 123709085556937) (lf 8523735143) (lf 125356808634426))) (node (node (lf 95118293082253) (lf 106114751783085) (lf 51133398294557) (lf 17248813248)) (node (lf 1677910035) (lf 1153027619828400288) (lf 141302345474209) (lf 3260747)) (node (lf 6375596055) (lf 1486246157188972620) (lf 860261) (lf 92369446043676)) (node (lf 96218610196643) (lf 14295916691) (lf 60480388137008) (lf 1597519))) (node (node (lf 1695889) (lf 12886417560) (lf 123709890928845) (lf 3162383)) (node (lf 17593863946248) (lf 125907840344261) (lf 15772459235) (lf 3318163)) (node (lf 53328528793625) (lf 7315497029) (lf 128108407095464) (lf 102265856147496)) (node (lf 1044936280432255142) (lf 52232641470535) (lf 1859795) (lf 14362001487))))))
set_option maxRecDepth 524288 in
private def p2474648 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd2e1f389c9079211544f28031125a1cd4213891f0695279622a829f07ce27241b18489011625743de892d0f7603cc0a383ed02ee17ac4b7848f096e132c3e285d70c7925760908293042225724f1c29f0f6a1dfc4e587c103aa09e40fb815d13c3095c12c86bf856e1afc03b46858e2e1a124efc8fd0f810f261c283c893bb0eec12c85e493b30f9c4ce845513ae275413182cb13b200b40158115084e276e496873493b30f9c4e48455113622cc15389cb053e270c13a89a7138e073447e87be93af099c4eac3e713a6122214cc28105ad0a4e14c85fd0525274e22a814f07da17ac11789d18b3a18ca4e7c1c50f4d273615382bd11ee1eb24e5c29f0efe23ec3e0499987da0fcc2f583cd05d218cc2ce850f133127261b08369090d271e3de87c5092a1eea4e2c72111361d8a4e1c2a712f21cfc44d87c4872702ac1c9805f0915270615382dc937f0af416e49bd8f6221943b149bb826e122a4dcc27d05bd230615e821510820a6412f8267118126de048885e936b22cc045825f05b9268e4d18781064e11544d9c9a7037a070c1f983ed0bd60f44319800506fe19cc17c86c50d9926be0e287d4934711544d18579134e1f524d1c9a308aa26ba4d8c62906e526be4d383f30faa26b61748520935701940a488ad053526a648f8520934f0fcc1f6850f0bd618ca4d2c59d11d5268e2ce845511d526862ce8520933f13f428e499d833606a424447f78aa615ac3fb499b888a110c208486b8c160c7c27e853d083216dc43549998a42208244ac2db05be05c444a4997854e23ea4cac5fb0c95264e3c188650ebd264639185710e59263e1d483a70ca52636134889493170c5c4c346538ca617c4328484786ce211a4c4c5eb07d5261e1e6840a86c70d8c1b68486930b0a7c3bf448d876a179a244c48d06ca12224c1c7270115260606d848f082925fe02f897d003201240558227078208541b9497d8422089a4bdc211037512461e98491080d25e6308864092ef1c6c33080048d971c6436549758466177a4b9c0e7020525c61da85e492df118c475435386960c941a9496d81be040a4b5c6070a0a18124b4c41708320f8425d487390e601da4b3c6e306bd25962fa83fa92c70edc19c49618bfe151a4afc107006607f24aec0c912b7030c00c495980aa0d3a4abc55505e2255429a853103b216e4425495589ee13e4425495388c60fb24a8c8e91295253e07180df109d249e1778926929b0ed419d494b87e618cc174859d0a3d2526314862b06e5251e0738276928b099c12f808a9287101419c46ad84b61ab403b49418306134249fc183127b039c080493b8d0201da49cc317126f13c42984935816e04d2499c16f026924c6033822c925f11941f6492d879a0fb2495c3b509a124a636e835e924f13c42884925898a0402491c2ef07e524860c1891c923f0ba41f9491d8082041a48dc5f90af2146248cc2ef0a21245e12a82d6922b0c1c28f46df8dea19be1af866f0dbd244e033822e922307441548274921f075429a490d8bf60bf420f83fa9217091c0dc821c921301040814907860a1472482c5e5066616dc18a8546920713f42ba8518920315bc47fc3b5067123f627e860b063e15cc2a148fb83aa09d247cc57503fd23de30888b891eb189c2fb8607052a0a5c10a816f0ba2194235fc6850e2e1afa479c30707f523c627e83030ae61472477c30d0a3923b617e83fa91d718cc474c5eb07d9239e17c86d90e361b1a331c6630db20d7a472c5ef07d21442192c3250aee0c82471c297089a1952470c2e105ce147a46fc16f089a12ea46ec3cd0811236e19b809506652366156827691af12dc04548d5841a2302469c3030a2d23462df85dc919f0c7c20d48cd8db60d7a465c4af0c9d0c4e3f08312919304840bb48c785860b1404548c58c4e1962461c4ab0c12193a45ec121028a22f404548c18242022a45fc46307e5225e108829a8627225c2bc8312917b097411348bb86be19d633a86e291370ae444d48b9892a190245bc25d011522d60cd819d0fa522ce15f82c1011522c623184d0915f0a5c456c26f04da0062455c609082d22a627e8516914f114c1b946d38e2e1b4a189c36107460e94189834a914b0c7c3058416914717c414b48a18606147244fc25d03be080244ec01905c20b8c1a74395844e08a41ca806891370aec0454899848605a4045489787460e941a8489584c2022a449c2bd052d220e28088829123182420a488f84c622362bc8200911711941f946a98e3a1aa2444c27d110f098c0fe47e38fc60062442c7330ffa022a441c0c5003122061e683ee90ff1ec4393801890fb10bc0d4811490f705bc0994879855a190243bc5c10b7221d603b835f10e71a04438c71d0db521be1ed841690db13f42ba853e817b05ac05e80f490d7123c31e486987b61052433c1d50a652196241847b06e5218e1ed841090c300cc082485f80ee011c33f871b0ced217622a863290b7017c11748598dae215e03b86750d1121560dc81ea90a70ba41f7485187ca1812427c00500ee199438e8680909b0014335c66b0cd1212e002835f0cd2212638c86dc908f0dc424546ad8cfe1c6c35648458c4618941b948438342064c045484183460b7241fc36f0031199e34086670cca073c002483d81ce102a41dc1db0b8214ca41cc3b108d2134241bc30307f5) (q (ReplayFast.packedGroup 6 0x1ecc3bf87bd134e1efc3da8727029a0f9c244813713920a9c4eb88b3139609dc13a87c51386057c0e68611092618fc4e386330b6e160c4398315125616a4480835f007e1b6419f8188879301440a683e713920d8c244845513aa098c1e48435139a0a04491802d00621cdc39683b5125a132c4ccc735091e104a491c3e7086a099c12f82630116064409082db13d6196446282970c0217dc301895107e615fc17789990eae1e3c25b841501b624221e4c26304aa11541e4802f00621cdc39689910e46269c1da87390996179424785b713b621cc39d88fb0b7e0a9c39f86270c121952439c4fd0c16151a1e4c3e704ce097c24489c906c621cc1e4490592260c3c290487387ce27244eb889a829b014422a87cb0f921f4c0a687491246254c1f987d50bd617b41e782e905d60bc4319859d0a4215244ea825510e61e040208909037a041c0fb818711cf07444a748738a921f2c2ba892b0b421f5c0bf818706be20ec439414d8fa6115414f87af0f960f9c244813713920d8c07c865f0ad60ed449589a7099605643ea848f13aa09542f385e50b4216a42db814d0f02239c32987db092612542df863b06be1f443eb82750dba182c27e81cd039e1c6448286690e0a0bc400284fb07a218442f748e78f021f2c153824304ea09ac0e8808d117701dc0c486958cfe0cfe38d8694829b16dc394825d04ca022c4ae82c5054e1f6c13a84950b7e07343e887d70c1621b2028c455064e268c0a68051067e1e743cc879f06a621942c083ed07e617ac1e780210c661694473433f88aa0cfc1a9c2a306a61dac3af83ed0bab070c0de85eb07a20f3c00286330ce616842d488ba86a70a8c1f683f30bd60ba4319859d0b4a22bc3ba433f88aa274c131825f05020cfc1a9802d0e5600bc018872310ca24b414f8735038a1c9c2118739042a18a420984ff0b5e23f42cd84ab0ba90d4e22a8263067e099c0d183e713b20d4c16d865708aa0a7c4d987b50efe1f142c088958c220fb41f98633004206f41e883cf0b52212a1a9c2a7112a108c1a9433f867e108c46549d984ce097c045889b02420a4c10a886513a3005400680d4938b08541f682290bd6274219fc789125a20040e2833f100d23d614f87c50c220fcc31982e90b3a16943df88af8af2148244ac2a7116609dc14f80db0e8e1f144a3861107da1eec31f83cb114a13762df87c086a70a7c3a3810d928e1eea028c051021a051e1518760821b1e7c392879907ce267422a8865021a0d4c3be829f0f2a18a40a381d50f52137430887ad0cae0af430385cd0c99137631985a50f4e276432843538f3e1c943cc842f08aa0984134827d00aa022c43e889501e6137448f8352821b0f9c4ce829f0f2a043430887ad06a3195c4df410d88aa0f9c4ce810d0efa0a7c3ca86330b4a1e9c1a88651925a1e8a1a8c79f0f322194314872513b2051e13a82a7115d043613e805510fa036c16b82a704ed01460a389e9028e11541f3899d085e014413188f504ce097c15187210ebe0434045856d068e0d44496877101e612b44e28412828f11541f3899d085e014413188f504ce097c12a8137021a051c21783e7133a115414f89bd0efe1c9c2b6808b13de1f1432b8623095e13ac32889f1875616dc2f249ef8ada0a7c217892d0f7603cc2568413062a0c7c20c87c091eb1e244f686571026184431985a5100e0cfc465c92d10010cfe1d283a70826036c13c81cd03aa23f4405414780a2098c12f8267026e043422a814701160cfc1a3c6570c4e23d446541478e56051a19fc08b12ba04843f782930c22088431985a502e323843f4410d885e0f9c4ce82a705a20b2c08689ed1136022c459817502e213ac43e833f068e0a7c4de89cb0f8a09d428186110c7e07342db854093db0e9c1d184ea821b00b4015887c80a301444e9810c93d30a8c269c29f0ec504361f3899d05ae0b7413e865709ba134c086435185461dea086c3e70726211c21784550546264c3bd856d0c2218cc2d28775125a1dc44e2841301b6043413c835103aa15cc3bb49c5862a0c7c3bb841983aa16fc29b414790ca051c10a82928827104c2fa841893670a7c15189bc8917182c18f841880a30f9c028829f0546274c4e2839386c20da4245434b867e1502028c42f133a0f0c02880ab0726017c02e844309d60b3c43e80b501ad05364d1832708aa0d2c0a6879d07da0fcc2f583cf004218cc28785a111cf16a4473835e829b0f9c244814d139a275c22a829f07ce12244e48363064e2754131825f05020b6c4f489eb13661dfa4f5c8c513cd27a64d9872293cf022c0908293052e088430088ad003600a428f83ed07e617ac1e786330a1e0dfc40282f90b42198c36349cd87ce272422a82a713ae279444d82bd0e5e1cdc38f873f04ea273413b49e5854e0a7c39387470f7a1ed4459827504ee1f144e6c3f30c2218fc01081b10c66175c2e188b1030e253a1a5c9a3069627324efc1470525273622a87a5053e1e544e683e709121c941b189a70f4e22bc2fc895093b307340ea88fd0f5122be0a380c9115d273615389cd057a09d43d187ad039a184431f86330b7e16943d488fd0f4d0d2e1f389a3133a27644eb89d504c6097c1a543c992ba022a1a5c25507ce27241b1848908aa0d2c019802b0116257414f877f038a15b40fb892d0f7e07340ea89df0f75) (ReplayFast.packedGroup 6 0x1f5c3ea857511fa2412358c1510512089a296c969054e14b44a181f88a5b04dc13a81cd03da03e40fe81ff006601542a487c9134e1f541da892b11f2132c19c81590fae14b441d852f0bca025c12d81890d621c5c34c496980a2118c14f87af1286255e45a87d3054e1ca43e687c71296123c0ba89790fb60b0c253808b018625fa4a5c11309cd250e02888b50fa60a9c39487cd04ea09dc0e681fd03fe00cc02780550a921f244918979118e1f6a491c48f09ce13a421283ab12861f42470c48f0821230630985a10c6521963db8982908f0e64409878906df0dbc28d4171838a05c2328c51b0fdd175631482150529146e3088632879316943194393853e1ed43bf838b8baa254a1b7c5a90b42248a0fcc29f0f5d053630886330b4a1f542d085a90b3a1ca43e5814d0f9207e4491878083f30974132891b13cd053612a87cb0ad60ed426585e5045a148424c84930b7e170c106835f0fae1b6c2ba871d04d61a04046807680a301440a380510f3e1e643cb814d08aa068c43281f90cae1eb430886330b4a1e9c27f894a86c715d4191841083f30a7c3ca86290b021e7c392879d06c61eb430886330b3a16942d487a709fe1a2416e82db0f3a0fcc49182e90efa07e428d4363853e1e5415e88c30ca10d1e15e865280a311541a38051029a0d8c1b7829f05461d043b483ed0bd618cc22a83f305d20bbc3ba859d0a42152417583ed079e0f442f680210ed60f9c1c988470b42248c1af89930dba1b6c2ba87190e3a1ddc33486bb1076255c002832b03b2041c08182750a6605542df82b686df0dbc422813708aa0a7c3db89bd07e60bbc3df84ff12a10dbe1f3838b0fe61cb43ee89d910ca0854314836e871711541c583a7074a1d441f683f3079617ac1e683d1079e0ba417786331002201c2ce85210792036c20d85f312a10f26177880705d60e6448481030f120cac2ba895710150e2e22a83e70716098c4ec87230e561cbc432858107e60bac491438b88aa0e2c39589c510c90e2e22a838b07da0fcc2f582ef0c661fa42ce88e0871721941e486290716195c4604845853e1eca1a3c363029a014422a82a3053e0d1c3f9872d0fba1ecc3b488650c52211412f82671136279a422c7f30fba2194314872d042a0dbe4d58226868f115414f82a306c60534028834713d21edc39389bd0f62120c2c0836f04aa098c12f82670efe022c2b589690f8a195c42288b3095e193c32986070b6e278c2f2833107e525a614f87b511290dbe1a389d313d10d1e22a82a3068e1cac398872110ca160410a836f04c61c8c4b4873f057a277a4b4c72f112924c62d4892286df0a8c4e98720868f0a8c1f3899d06de0e4c498877b0cae0af416e825f04ce0d1a498c45505461dac30886330b4216a44b48263126125a622a83e707260a8c3b586110c6616842d48689133a0b5c13e89318ebe248e1f681c3037a0f441e7884a9233127424d88748d131844153889b04ee18fc4bc808d0b86057c03b86890d8a1b8c1af882f879e0fb21b7c3e7133a274c12f826706de195c15e898f068f0af432b834713690dbe4e9826308aa0dbc1d483a7074a204c3c486110c661694403892d1002109420980db04f207340ea88731015199e333807686df099c12f826308aa0e2c045889b12ba0b841b7801705c61fbc2e981e70c2218cc2d2892d0fd21f9429088730af90f2643282150c5226ac115438b88aa167431985eb0c220fac3f782ef10ca16bc4174363829a014422a87c70f9a1ca43e482a30eca219414f87af042a18a44d5822d0b3a16bc31987d50bd215ac48c414d80a211541f38363139205343cb87a50f36269c3d3838b086a1d144a983f3079617ac1e682e90c661e8c2ce852107921824491877d0082242406d8417062a2402491c79b0e4a15d419183b50822123c26543c98f4a1d141f982e90f36269c3d389530bd618cc2ce8521079a1e8c1e783d10bda0f9c21a829f0f2a1eb41e4877d05020104484810701b619642be817905b6240430582bb062a25a21e4c54905d61e742ba87a912ae16fc299832b0c7e09cc081438b87ce12243cb87a508aa0a7c3ca879b0e4a1e744e4838b0c6a248c1e482550c4e0af41308269011615ac1da81210996179414b848f0b6e17dc32a492388aa0a7c3ca8797057a18d41f3899d0f3a0b5c13e83c98efa0ed449584cb02b224b44d1438b8f4a11543cd89a70f4e1e743d686110c660e2c3d183c904aa15ac1da892b0b52168426585e502b2124c2db85bf0c76170c1af87a904ea1b6c27e860b039a1c742a3853f0d020c542ba8077067200fc3be43c98f4a11543d686110c660f9c3cb899d01f2122414f87950f361c943ce81371392196416e83b5125616a42d0889b09960564046849303120d7c33a869a87170f341f984950db10cfe16b82df057a19620a6c3e70912053402889c908aa0a7c1e487b30f7a1c9c3da89d504c6097c133877f01160ed40a9819109960cfc4f2828105b624b44d186350cb10cfe4ea825508aa014414f83c90f6605342b587bd076a179c2ce84cb091e0f9c24489c90e4e099c12f808b0322098c4d387bf01f20cfc49180f302ee11242438367071624c410e89b38a02147a34ac69500ed268e1f681c3037a0f441e78005094619cc362870092470a7c49687ba8db3132c1948406867f1154028829f0792))) (q (q (ReplayFast.packedGroup 6 0x19408780c3021600641058213011619841b9410f823e257c045407b8b3a01ec087829f0f61194614f87c4821f167414f877f0f8a070c0de81c50c22146c3df845d08da14b41a5865102a2019411180c302160064330808b0462043c247863d0b6e16fc12981e50f81198625481768ca31134091810f0462022a1a5c2b504ee057c4bc410f8ada1ed444883ab09ca10bc21287b310fa1eea03dc07b00be043c0a880c3075604d421b829f0f6a1dfc3e2856d0a36177423685e70b8607bc44882b504e905c60b8859d0cc22524328846d08ba25243f787830c2215b44a487ef0fbe0db417182e50b3a070c0de88d504460a4c090808b04620d2c15a88910756235c272848f097e18f42db85bf04a61fac0e6860b04f2036c20b48d78fbe10bc21287dd0fca21f61e6887d110122462ee85e70b76096443a487d87720ca403b840b0d0603ac42646618b3a017c08781510226042c1d5838709ae04a443e87ef0cc2146a43ec9b112d11986236845d120a0b8c3ef87ef0f0606f40e2862f082615b43f285dd079a16fc2dd85ef06be13ec36e87190e091976054811105ae014432e866110fa1ac44a18463053e1ec406180c90226042c4a9892d00320f2c3dd82291122082c46b411f8246047c1b980191307084c114495f841e082c1b981270031257623189a68cc31984358495782b2132a4a1c07b00be05440618113021604d4227844d11220a7c3de814d0f7524c6231829f0a361f12087c05f021e02aa32ec0a902220b5c13e887d126205c632e81710f0524c631389690cc21f9a457c48f0ca92266231863290fb02a408886758cb20b721a5c2750c7e07342db8252822302a40288675053e0a2c45788b3022224c445e806500ce0a9c1f387c50efe184413a827711f6270c31f81cd01b61f0424785b70f6207143df84fd11320b3c4a1842f10fa15cc1a584e4928713f4187851e9263130408888af11660a2c153859d053e1f143da877f0c22146c22e846d04ea09dc4e1863f039e057c2dd835f0dba1b6c38c871d0cd21be424f80eb0386001233ac0510152044445788b305161ac41538463053e1f143da89310efd044614588af116609f416f86590cea0b2403382a71286022c0ba811104ea07344434943849208a233ac2c900ce16741538675011605d408881fd1247073413a411180aa04441e384e48ceb07b41538231053e1f143da82750c2218fc28d81b10b7616fc22e846d03ba0d7c33a86a6859305440b682c90492089a47cc4c10cb122f60a8822b02da092416448af851601f403d805f059205440618135089a08bc33086b10cae22664a582de8d630a7c3de46618b3a25ba145c8f9113502960528898847f14040dd419d833a0a2c11f4169804200140e586610e361a720a6c3cd12a502a605482a30ec902a60a6827f03f21ca43e687c700a20f9c0b486b1124602a405281790f8e1f343948923117a08b4106884304d61f4c231895309a20fcc2f583b505d20f243e488af0fa922f605287290f9a1f1c110829302ca04a4045852d04ba229e3ea81c50f0102a639487cd0f8e05440908129024a035401488a7045a083410a808b06e602a41cb48a782521ca43e687c7044214b43ea81c50f02099445e46b18e521f343e3805107ce06742ce828b044e08fc106884312de1f4a145c067128508fe46a8151044e04a4092859701aa0dcc0118387015506761148913045e084410a806500320dcc45681250c560a5a0b4c7290f9a1f1c028819d048605a20cec2a70e9206740bc8275020e07340f8895f0f0106763a482a70e521f343e587c700a2251c13a827701c6037c358806700be231c3ed86110c7e25e4247819d08c6063a0cec63307da16741e5822905120a2c10a88a6831f08ec0d8845d08da127c37d86f90e321c7433486a30db600141af81c30b8a07720a6c19d03f21f1c3e6872912ae248c0a688b5014a063c231808b047e23ac2ce822c9247019c10f8065124505363e6872912ae1f1c4ae805102a225a409486270c520a443ed865b06e6260c3e98463029a0e3411649838f9a08b41c384ed09d2109425f495792ae07e24bfc0db039a09e24abc7290f9a255c0cc818f011608341498143044d25a606180c9003222b44adc2110529255e39487cd0f8e01444a487290f8e24124a4c8d500ce197446a894380ca088c491c8ad05260a5409489b091ab054446a8226920b017c06180c912fa0062335c62905291976117822900ca08444ad419d833a01440fc82430e521f343e3816982d2022c02f80a504ca05443c081290512071411687d50a5b16c42d7837282d305a40b6815100ce087c03288ad12920a6a08dc11b000a19ac349419d83f214b439487cd120a06740cc88c70cb9241629687290f9a014447c88c70cb514b60fc8923054e1ca43e6852d02f2241445a452d924614b43c082a70e521f343e5805111f2231c3ed89318c2218fc31985831261248e0fc8463116a1f4c2968781054e1ca43e6805104ea09dc47c88c70fb625e424784e7085e1f242b881f1124523e602f86b08a5b014429688f90982255c0fc48f992d20a9c39487cd0fa60a7c3d788f902f224160cc84d1118e1f6c308863f0bae18ca47cc2a70fa609d40e68969053e1ebc39487cd0f8e01441f386b100be019446387db0c2225e431f84950c6616fc3e8859d0b4a) (ReplayFast.packedGroup 6 0xea42e944bf874e12fa25cc3a7097112f61d384bc86430b8c190432385c60c8a07bc02d01ed19461d388de817b00b405e436f874e0e8c32e40a9916602a20c7c56d053e1ed41b786110c62063c2ef40a98cae12bc32989f109d101ee03d80a913d10f262df839389e214ca1a9c41b10010d2e32b84ab09cd02a603d80a9033b0a8c3b640a980f60e4c05482a30ed61d041a9819d05021d7c16b81c3037a0a9c44d827504ee0234473419d854601ec3bd834b0c2202a41c987410ed6067428d83ed07e60f242ce85a90b420f341e782e90eea1a241af852105ba1b6c2ba86590e3a1ddc26086f90b7e127c31e419d83da0d2c30882a30ed6118c318877310fa0acc0ce85490aa615ac2af87770ed21dd4330877108461942330c0e7110204040818021136d067615981ed0c221dac44f88870eea16dc2dd85bf0c7606743bb86db0aea13f438e868100ee19843b483630ee21996305831f0a790d8e1e680e708110d4e151876707ce26fc15e865705ae1dcc140846312a60d4c1f983cb0bd60f3421a876905d20f2444c8771076a1dd42ce8609099614842478362872701ec05480510cca0e4a342c31f12b1199615186850ebe15b41a582a30ed60e2c3b9836f037a070c3b5861108ba11b431887b1056622441d58665000a1b8c0c7c5bb0b7e063a371c63d0bbe123c0f784e504f2109407587708ccb19cc33286c50e3a1b8c340819d00ee16ec12c85de8f63184431f88fb0b76063e0c7884903391a1613e82d7054e226c334c275009e07340fe465191fa25fc435452d8d0a01da1c9c07b072510c61518772872702a4151876b0ef626fc15e865705ae1dcc13e875f0717118c1c5419d88ba21ca0c7c7050cd2070c0de81c5000a13ec0b8c3d10bdd043e231839280f701ec0548051021e0e9c1d183990ea20a7c3db8171100613a432b88130c220d2c0ce8281108e0b5c153894704ea09dc4bc863f01be063a0cec10f00f61d44054805107320a7c3db817110060e9c1d184e90cae204c1a5861109ca0e943f083e703da21f415382b3033a0194456852d0446084400c8125052e02d405d85f10836200421883cd1102246c2f7850d100d14b63f088ad0ea20e941d38293052a049405e85f90bf617c400c841b037620040e682c981ce09e20cec1ed07320dac1b08151045e04942ce85b301aa008c014819d110e16fc405828b8aea267a0cec3a5074615242b5834d0fe505c61d287e1074e118c4a983f3079617ac1e682e9113220042ce850f045208bc403821100ca006405a841b024f17cc28f410f82e20674260807b0152043c14082df05ae195c1538651130a0a7c308863f0b7625e41cf834b04ee09d43a3894701be063c44a410f82e2067403d80a900a20a2c14f80a905ba195c328834b03da130403d805107ce1ed43a382c900ce017c032887d0566043c2db85bb0b7e1f04093852d0b4a18c43df83f30aea26b2296c7b50696184428d845d08da0d7c36d871d0d0201dc33087b30aee14b427e8518824f13040f6834b0f6a1d1c43e82b300ca017c30883e70b3a088c28d845d08da0d7c36d871d0d0201dc33087b3117a022c093852d8f7e157c44f41278aee1ec429684a9024d22f60f18252913f23942f688718a1a0fba330c56b077200f42f38097020d043e3da861103da13041f3863d091e043c44385a90b4218c41f6892d079e05de24f835f10e21be2087c7b10a9215ac2a9855f0f661f043df812706e614b4114810f041e084c0458019016a05da093c4fd0e8e049c06a80bb016a114c33085f1011614740f18201067a150a093c7b1024e048c00c808b113e078401988fd0206039c3dd487d8c2209d413b863f12f2251c0d880df047616fc0ee818f0d4213761f9871d00420d16332800485931ed40f68151045e089c05b859d0b2e03540058023043a08c40428247026a08041b285490b66221c2ba84dc85170f9c43e82a705160b3c164806700be09d432881cd12f2123c27384e9078e0d0c1a2820085170a9c26082c900be019414548ab853e1d1a145c651053e184431f83a1069625e413a81cd04ee1d1c4a380df031e23d402b81fc82e30f9c02880a900f60a2c0b848878bbe1774358c09b0d59067603d80a900a20f9c0ce86b105ba0b5c140829f0f621ef4231895307e60f2c2f583cd05d222643dd859d0a1e08bc3df80650a4215d42bc80d50cb210d419180b511551ac602880a900f6067435883e710fb22cc16082bf00be054405b813501aa0dc4005821d044d1ac6358859d117a017c14f87bd08c6279236ec04903f91ac649886b0833b0a2c1f3817193a2067203dc0a900a205c403d465d89ca200a0b8c171053e1eda0b8c3a3074e05c427484e50cae10bc21288131002197436e82a702260b5a36ec789079a18442f784ef074a0e641d4827511f625e431f81cd039e202c24d85bb0a8215fc28484fb0e0a1c6436e892d10e711b41af465d874e0e8c0b884e509d210bc3f9856b0cae204c3088425100209f416b82a704ea09dc4bc863f039a10142df81ff03fa202c2ba8033100e0cfe177833682e31f84401833f04fa1e244ae880702e20b74462896882e30e941d482a7057a09d447d8813039a202c4bc8873092a200208fc5bf0c7d0446027888680f702a4028811105ba0b5c13e865d0cae05c403d829f10b61ec411789130452)) (q (ReplayFast.packedGroup 6 0x1eac40684c11326237c4e98659036727fc28581b312ce198c33986c707a20be41f741b38a161fe44c9882d0b0216f40d985df0bca27dc2ce83ab05fe019c1cb49ff90ae1b8c30f896690b716f42ef41b393a6142c31a880d0c3e216c0d98779079a222c232818300420be426686c70dde128a42dc62504621cf4407880d0c3e16f40d985df07960f342ce88230962114c091894510b6022a4fec0e3055609da06ec0dd020127ee2d3859f0a1e259c33989f987a20fba4fbc80f002e003400a872a8f071ff43c149f585d2147a4f9c03b13e3060408349ef84aa0b724f5c28105bd279e15a82b3127527960bf89e382ba04024efc18509a124162f38905077624ea4edc43f07da11d634c847493b300740fb48938c3a271c44949d787360e842f246b785ca0b9c3024005800a1ada4eac39b073e133a4e9c3b108c2179c4e8c37f07e5142e12b8041076a07dc11d85e48367264c1f78699004217bc12b81b30a16162c2c285de8a17095c33189290d8e27442f285df076a142c17c49d18b82143437649cb87621184265469987da0df41f744758cde1bd423a41bf8076041c04c80970206237c34c856d0bce07dc2f28583037d1a861a286a0837f06c430e80df13961bdc0df834500420fcc1c085ac93971be44e549cd82760fb24e5c61d055a251c4e4c64112ef10fc24f49498c1615cc4a446e38ada264c49d8671055e0d14368804112120ed419d833907a20384175831d139217ba34cc61d02b21a54080443f879e10e41f6418d8c3a271c0c6891d02021a544de82ae815f10fc05746958c3a057c4bb42af8cfe24ec363834507a20fb41f7837d05f1063630e89c702b2063408d86970d320abc426863f07a217242e386e30bdd05660ab81590c81046e34a818c815f02bc08d49c989ee1c0a4e3c3a1073e18f24e2c61d093225da482c5e70bbe0ec448249bd8c3a0abc4dbc5c30c7d06fe0df81c7068a21c61e888710bdd26c62db853e935b169c49449ab801603524d1c48f133f16fc31e499d816e03524c9c3cf08ae0fb24c7c5bb0b3e177a4bbc2b10c811e0e0068782918b1f3446249698a8e202a497c3cd125d22560068894926324c43264961862a16dc29e495f8c3a047a4acc53d0a86093c2e94949863e13f447e853d049e174c2c98518848b09142e8494388ae11844b349318b6e177a48dc3b7075a238a482c5bb0e0523d618a833291cf19c4368831a9147003445148e58756179a471c493093221d246fc03b030e041a46bc9610835235608381010076253a454c00d115123361e883ec918b005c00a800d0e3922b60e882748ad30ec443a433f8ad20cfa355c48f062a104a104c0050d560822454c015002e1c1a449c2ad11262362451c017002a21fa44ac017002a1c5a449c87d04e9221e02089008f07005c3c1487d83a221f2441c6fd093d21f60e7894e90e70bc41f9486b873a216418e48558a3a14641c6830e9093181c2e6853c908f1b1442747ef84c609f416b47ed861a16cc117466b842219ac00b45d584de175400a47eb8c56114a3f4c62b025e129422947e78826105430583228fcb09bc136836c8fc7189c14a47e18c4e224a3eec25f04ce1f723efc5f711451f7644d808b02420a4a2a2c4490c5615143e3c26d05351516315836d0f6209bc14d45418a8217cc2a247b1825e0db23ccc7fd042208540068783802a1c823b3c2a7057a23dc409474b841a084437f808a8e6f009c034469d92ee213434e89290b56072a399c7cd042a00343e68211042a005438e40198e6e0062395c73d0ecd1c7e38f874a8e3b1ca438e47218e661f8a38dc7350e351c6639d87188e2f1c8438b470f8e721c3a385c73f0e151c2639187088e0f1c9438347058e5a1c12192c3a506490dce39883728d8b1cbc36242e380620b8a32ec02f0cb90c861d2832086470e9419146ff8e621bfa18ec39d06390c6e1ce831a86330e7418c43738e560dca00bc01706e500360068372802b00541b940198fce00623b3c7ed00311d2e3a580188e3b1f1c00c471b8fca006238cc7eb00311c5e3b380188e1f1fa400c470b8fde0062384c78300311c1e3cc80188e0b1f7400c46ff8fc20062362c7df00310db61b6801885c70b8c00c42e585ca0062170c2e100310b9e17380188ce71b1433946c38d8a1b0a35cc6c50d711ace36286b28d4f1b14353469f8d8a1a7a34dc6c50d351a4636286908cf71b1433d435f8dfe0d7a03bc6ff00ed001637f80048dab1bfc36a46e38e2e1b8a336c7170cd91bb638c86ec87b31c641ec46a38e321a8a346c7190d191b4638c86d08dc31c7437047038e3a23321a2c71d06891bde38e870e8de31c7437846c98e3a1b2235ac71d0d6919fe38d867e8ddf1c6c37b44fb8e1213ea376c70509f51bae38584fa8dc71c1c27d46e18e0613ea1ecc6eb07b11a1e37783d88d071bb41ec435f8dc20d7a03bc68700ed19fe33f80768ce31a0c03b40058ce20012336c66d000919ce33980048db715cc43546898c56238a340c2e71105044613e81108cc315d4454432585c60c922e5c3a10b95128e1cf84a2893f0e7c24f44a1873e12821dec39b07790c3e170830e80b300ac02c40578056015a1e3c3a3078d0f161d183c481eb00b407a465d848e21520f4c02f03d117461d485d083cf00bc0f341eb805e07aa25dc3a709750c4617083108ba7) (ReplayFast.packedGroup 6 0xc2618487ec95b700f44b14ad98c4e188c31288a295af00bc0188540951f0e941d48540936f271c4db4891936a224243bc9d710ed276e1cf89da946317b45184a6993aa2a3a1a1c55706851fb601387ec92370e7c48d4a61874229a22b4c39b0ad124661cf891891c70e7c4714a27873e289a335c26d0cd5286e12b8a609273152c49c49838ae6286a493c5af1305153e2a78926957b15e455e4ab78af22ada3f4c3e30fd12126281884891531e7c45448a38f6e228a54fc629153d1cde1c78736864b00c4192432380620c8a56ac5f3004e147a566c813001a2b32158c3cf07a219cc36b896706320ac2569c21505352b461da855506652b3e1da8332959b204c00b80150e152b2e2aa83171493292420546dd8be61462134c2690db9289e24a8493144d2b262bc8516946f15d451b485389de17b4429851c93f707044fd432180620c82563c6030821012613480490409098616c82db04c228ca550c5550b7e2a82562c50503c214fa561c3b7099d2b061db833a957f184431e4a119422102a55ec04d060a0d3255dc29f0f552ae62df8a1e956f01341024ab58c22047a559ca3305ad0d3e18f834e92bf0ab44af4ab189321902557c5a50a352ab62d28898955713c42a58532955300dc083405980b20452553c02302292a96238892c814707fc051820295470a8c3ec48958eda2252550c317092a14c42f4863c92a3118c4a84a9f8c5627da126c249049a06ea4cac3a5074e0ea4304899508352a6e00b8a9a87cb0f9405b8452953b005400680d095370054006837304e21ada53aca7504f12a661f785ed0a2127ee28789fb079e0fba54bc2a30f852a5622d849309991a0e49486830c3217ba27ac3b5099513ce27984f49523181c5484a9388b6124c2654a918b9e0afc3264a8f846a1344266809b02c219c2546c1c1109928ce0cf8a8e8e4f1f0c2af87bf0aa61f04519856d0efe1ebc3ca88f10f72098c27e8549119e14742d782e9151a078c0f0821d044e1ebc3db872713d201ec02f8a8f8322022a546c8f10f7223f444087ba943713f447e8a1b0cc92a2e04980950bcd2a260cd89b8950f13bc28f4a8582f20402541c01f05f52a0604a8091099d29fe508840694fb01f402b4a7b862e103253cc0e7020a055c4a34a77830e0412333c1d10ccd29d60f8810294e705cc07a4a7188c613324c5c0e7131529be491854294db11644944a6b94ba1442530c55714c129a62e185bb10e9299e011820294cb0ed42aa88d094c70f2c4a94a618b82179252fc555062e0ce249bc54b0b7e24da1e4c54b079124e62df893894bb17a43194a5b83aa09e40e181bd129d29661da84ce94af105c208817314ab02d407a4a53823e17a42984a51862e14da526c619149926b61e684068b3f167c4d64a4f87b60fea526c61b10e9292e06d8412949317b42984a478c3618f22b4c3bb0ad1291612a85e494870c542064a418ce61b3206cc3b50ade1792069c0d30012036251fc19f147b09a416f4005800a0a9251dc1d5059128e641d894e946f13f42a14a3581b6123c3f34a338ad61eca518c3cd07a214d4517c345145b1b3c18c495b84da256a515c26f024a0a5a514c5d70665289e18c86d112512166299853103a62162512c1011302133242cc8590631059e0b380f494470fec427c029062100d601a810681cb0f4c1ea884a81c30394070884e944312542654a1f892a18f24b0c40712c218f250ec3f313260bac43a4a1b849e079a50cc5110bda0faa507c3bb030e22c2505c58b0bdd21de2f385df07760ec443b43438b7e177c0f78532831f13a41a184e681bb0aac1548670815315b406e8a0f14161ee43d787b70e4e1e5403d825504ce043c3de80a9031d285e18a8338942b05540af84cc942724240aa891c942317b429a485b84ae216a27ac92909ea2132507c0dd14161ee43d78727021e1e543de807b0cae09540c7c18f0f8926de38189e7136e21d2506c0e302011646231851a840f081c2c84a0b853e0372504c2ad050d171e2e3863e940f05fc0718104940b16ec31f46df8dbe11ca501c0410671280623689ff8b5218ca4f5c0990bcd274e1cd839f099526f61568274936b0e6c1d085dc923f1674318891f0a3d233e27e85730a311b8e3ce887481bb03743c9461f830e16f601e81068b1f0ab431f45898c16233a158c5b90a6103762b680dc831b0ab413a8947039a23f441140dd81ba06343e141bf8d32212a0d9c27510fa09da0c6c75b103a06cc30e818d05621a544e281590c82209c082848f093a0104273882308461fe20c6c9bd0c3a20340df829d038606f40e286e3031906ce3ad89fd0fb206cc12a89ea836720743ad88350366209c3ec875b0b1220b441387d90eb61eac39e880f101a02a4046826705ba0a9c4a388fb04ee09d44118831039a074443e88fd10d600d401083370ff1162639e880f101a1eac054808d04ce0b74153827704ea071c43e40a9815226d20d9c8350fb220344e9899311be1eac14e81c3037a07140d9877881bb15b406e450b8306040206ec75b103a1f0c406829d038606f40e285bd1326142c0bf89e5020e037408081f5109a056c4e989290c3e0a1c2c785890bbd142e14e81c3037a07142de88df13262034285825703ea19c4081884d01621a644ff45bd8fb2209c32b8835037e0632285c29d0ef207140de81c30fb2)))) (q (q (ReplayFast.packedGroup 6 0x7542df861104f218f429b80db080a0d4a0f4c0e50ada07b41d28089074e0ea42fc85fb0be2183c4b4862704f209d440980db054e106c14988010372151c40585bf133e101429b4177901e0dac1b48361053e228c13780e50f9a1f8440986110f3e0a8c44a80ad0e62031c3fe8051140205dc318846311ae200c0d1807b02a20b4410f829282ef203c1cc851b07da168457083cf12510396072817683cf0dac1b4836111460e9c1d48ad9057a19520bbc36906c20dac44a82a3101d03961b5836906c2052445180e5101e1cc41d183a70f3e05dc15389ed0f9a20040cd87671006032c3fe805100f60b4427441778f9a0dac1b483610292228c3cf812501ca05dc56c895b162505de40980e50336203c39883a3074e05dc12a82dd00f619643fe842b160105de072836b06d20d840a488a3024a15b40f385e7162615b41d28399074e06bc4ad85fb0be225a413c89d903ee09d406d8095083605da0f3c36b06d20d840a488a3101e0494072856d03da1cc41d283990112021c03f83a70b3a169440380c90e961bfc0d7826d12b614040dd85fb0be225a40f4827913b207dc13a88cf01b61fcc20d803f02ef20044f380eb0689052614f880e81cb0da4043893503ce1d440a480e50532204a072c80f0c2218d43cf814903e6202c072811f054e256a072c1ed0b3a203c2d2880710160da41b5836101ca15f415186310a422254174812507e61bfc18687fc81cb0c9c4078611023e267c0b085a5100e16842d4859d06d20dac1b081bd03860a8c44a81250dfe0c1454385bf101e18442b683990a6217bc513843d01ca05da0f9c80f0b4a201c2ce875103e6182c46788010fe6176607389088683199c13c41f3901e169440384fd0a4616842d4856d102618441d2836b0752151c4ac81cd0ae61fcc02081f704b2095c2ec85db0c7e18f419c8161123221aa0f3c14906c20da41b5880f0ada1d4414c88130546225409287cd0a361e7c0f68399011202f41408b0d054e0ad4159895b03ce1bfc00d834110161f1c40080e704f2073c0f985df0bce16ec31d837901ca10220f9c25503e60b5c51fc17902090d0640786110ada0e640ea85bf133e14cc2ef85dd087213dc12c837910e90a661d383a9161a0a9c32a86090c0e200451d880a82931e7c407875106c20a4414681ed06d20dac0a4825516361f34151889502860a620a4c80f0ada0a0c1b08ad9052217f42fc807f147e08b458e85a5100e146428f80270e6e04940a481430dfe06bc0dd81cd03ee276402087f3119e0c0c1a0880b0ffa0dbc5188952963b203c2b6828306c22b64409839906d20dac2ef82a30b7e170c44a880b024a019457d86ff039a06bc0fb89d90076253c13c4a3f8ada204c2f885f9074a0dac1b0859d0b66177c2df880b15f625640e68573147e07da58dc255044e1e7a3e3c3a5074e0ea43e34b1984420a5258bc45512592c560c184cc9627032437f4b118bd6267a587c3a501120ea4300826d03ce151a0dcc1b903cd2c364f6894710012c2e3a5829a961300941174b058e62021c03f874b045125a62f885f9074a0ea40e681d512d12bee1d283a90bf217c42a34a3f80821fca201c4030a6927b61d283a7075223ec13a82771016073406d87c691af11541b4836b07460e9c1b0889908e2235c40149af835227b21a4c3030691235e44a81a309d10d1e1d383a9068d22de06f8278912f054409280cf0dfd1f1e30588d684c328fc44d82608cd70ed42ee424d802208441268afb0cd60044108824d0f8e25f40528897116e08b40908b04912f225c3c047c7912e0844126829302421f1a44bc0110016225c108824d15fe26ba3e3c8b70f0119ae12682110022002c44b80170f8e048445b866b15f61e02335c24d0cd52c1e02887ce960b0e440a84b03879a20f2470c937133e0c544704afd8c52189c2e9498193021902388c35f0e2216b2373c3450dce0ef257dc7dd044d0d0e55787d48487090c4bd824d068619ae008800b112e084457f82270fba26ba126c0110016225c033824d0cd525ee0f0897a868700441088afd12f9090e008800b112e090c335806704220a4c09088b70686032c0a08afb0f012bf63ee8780916f00444be8265116d0d0e1088243052607b4065814115f61f5c121895b0bf2004400588970cd624541088293019607b40a08afb0faa090c4ad82110526032c0f6814115f6189c3ed824304220a4c06581ed02822bec3ec84f10b4a0d0a57dc2110526048400889450531090e1268211044e090c008800b112e08441268aff0fba229a121c24d002225f413280a504862bec57e4b018902139257fc82b045924562d8891495fb0844008800b112e05443e38485002d20ae2d7882a849b0844008800b112e09b4033805f002e226c46385070f8e05b412682c695f705b4045482b8b62005a2b1cafb0ac6155c4154afb8f1e152c3c84af985fa12141fd4963807e258a44bc1290c561f9444b49fb839227ea57bc5d70b861344265818711c52bd630d84930c7a175c26547e3857a1f8a579c2b905252bc61e68495080d2bbe1e583ec95db15941778a9895d7190411e863c95d300ec08247c78c521f1a573c20d044d2b963158129052d2b8e24a8a1f099a133c2dd84590ad12b860e181bd109925ee136850512f526c60e689b095bf04a43f54add8bfe145a3f6c03b14ed) (q (ReplayFast.packedGroup 6 0x9da51aca350c81090e12183df019e0b920b6c29502da0a6a559c3050a4128fe2df8a3e95432984526863e953b190c320861b14c1292e1e683d101dd05b60b6813290a309bc428413f84de04945698014823b07542ad853704f20c54525408f88ca2a241f686930ce20f440c2811d09a2023c09f439383aa0e4a4f6c80b0f2e09344f64a9b846609d2022c9d900892a3e2fb8ac695130fb41e88ae08623009c1884897849a032444b40f581ea0c6a543c611140229824e1c097138529ce2f786370a6529562978642947f14cc2f4899e94672c4420449ed81921c724f2c77715421da24efc15d0811270e04d84ce935f03240618018932b16fc321498d943e14a42f7496b862e1da24b4c18515851b5636a86a491cf0e7447349598196030c064872092a70f7456f4917922e07da4a2c179125524d631284b10ca9235e3138a2a91970c3428f48c7834a065404548b3801a005400b870e91370a9c2db848f0ca5225e061871c869710740d1848106950c962a383250a7d210e2b5833290832a1416b482b90460a7c3dd4813903a203e14f87b88cd715ac335480b83f21f62403c00f000e004438e46ab81b61aaa401c455125520061be83328ffb0f6c20f8af88fe70a743bc47dd801a005400b871a8f9b0c341838373002a005c17047c7802a005c00687188f6f0c1c2d885208f3f005c382478982ba04123b6c9cf0ef91d9e18687168ea309bc00c474b94e610421a4c4d10872128a130c3db0691015e02b8260849b015c126473180ae263237fc05710551ae602b8afe8487015c12146b180ae2aca2edc0571539175602b8a9a8b57015c519400d80ae003200ac05700290ece02b85d48753015c4a243a780ae1f7200bc057002d029602b80a4874b015c46343a380ae22ca1ccc05713850dbe02b889a8117015c045434f80ae210a180c04d06020d3a163c20d058d0dae313826d12d50da6033822686c32a8c3b2435380520fea1a4c41f106d0d1e252831388f60f8456f421b899a0de426741f38ef2121423e89f683cf0c5c568419d812a179202bc057101d05261dd89de81ff1ae415240f58ce61b5a043c19b0fdd015e14f819d010e1ff4065805701fe03d440183990ea209dc13c8239020604044f280910d7d03fe07f8751053e015c40987cd03ce18240a440ff810e1ff4065819c81eb021c3fe805710261f3432b80f50ea210ac4d740f580ae204c1d383a90ca60a9c4a382771002036c4ca408780ae204c3e6808700ae204c3e6860910020f3414f87b7068e195c4a98802810f0a7c0f340578f9a18d402b8659010e06a407f80f50ff903fe3e6863500ae196404381a907460e9c2158b010339021e04387fd062620041e6821b03e603fc2bc8751074a0e8c1f782e9069a00cc4b94313874a07cc10d83a301fe2af43a880870c6a015c32c83a70846104c18980db006628fc1a440ff810e1ff431a80570cb21fcc07f84e101eb1f340f9873101e903fe04387fd0c6a015c32c87cd0692068c3b684711196021c1a4821b03e60e941d383a90826036c07f880b0c1613f42ba853c86931ff431a80570cb21304028836e81ff16fc3a880870ffa15ac31a80570cb21f340bc81a30eda11c41f983ed01fe17b41958530810f086c1d28087074e0d841a487f306d2202c1a9880114aa104a1a4c1f3074a0e8c2bc834886c3086c31a80570cb2107421488010fe60d4c358421b8c6a015c32c87cd03e61cc41b583a3074e0d8440385b30b4a146c151829f08aa1e7c3b687b704c6068c272807b0ffa107421488010fe60d4c405897b112e01940638b0481eb1e7c072c26300f5015e308805705461db407287cd03e61cc43cf826300f60b640bc81a3054e200c31f88990bae22c2072c6110f9a07cc398827d0ea20a8c3b6879f1402098c03d81790346040440180e31132283c4c980898b4226da02bc6110f9a07cc07283990ffa0ecc40085ab100e015c13e87510112107420f88030fe60ed42b58369101616fc468899f023e17942d485a10932124c15986ad125200f40c386cb06762aa417d408987b60e941d384130822036c05e88d904ee1edc03fc2a70fbd015e1d988010c221f340f980570c16202c08f82a70bb60b6202bc3db0f9a07cc1d28089010e01fc1b583a710c6106c210841f01b602f407a80090026015c46c827704f21edc15381cd052607f4131821a8d630da440545db84c61e7a2d5c55f0b4a0ecc40083db0c221f340f980e507320a8c14f879f0eda1edc1318a890b56202c2df84f1023e17742ef883b056a1ac22d5c3a5010e0e9c305841b01b602f407a827704f202fc15381cd15f60a5a1d9c6110f9a07cc151879f0eda098c544875101ce09dc15382b505660b74420817915c6200a1b4c1f3074a0ea427e85750a7a23bc54785f1039a078437f82a3053e09d43b687b7054e28aa1a9c5bf0aa6184414cc317159614dc139811e83e703943c441e980ae07f20bbc317080d039607287cc8293039c40040e581ca05243db40e5901e05dc0728731074a021c03f83a90f3e07a40f982a7057a23ec13a89ed04ee204c405880101da1844320863f01d6126c20085bb0bde13bc14c81cd0a8e006c2fb8b0a8533073c407856d0732213433986671252096437585ab0766179a0f9c283101e03942b681ed074a0e9c14b87df0c062c3c0f3880b1026) (ReplayFast.packedGroup 6 0x28763e0829f1061283615188308e33093439d8aa1090a11f438c87c700ca2df24a8c27d154d25060258204869f017c032806706de1c641a78a2a918716ac579820d028608aa1d2c7a90e76019402f8067168a0e9450e46158c2a1164319489b82fe283243cc61d10f1022630883bb0111225e2ce851a8fd3038c4f182768ddf0604574417b81c605ec08045c7857a189c32b88c287eb17b41f6433188ca041c080888b132623a426683f506620254071801f06ee0be436386ef0cfe198c25182b30b8d1cce0be84cc87eb11944a042c787ba0fd416344a990620a8c14f87a90eee1f0412680cf018e1c621c7caf302a10d3e31586290f8d0d1e300895086271bfc4d942c78bfe0f7c5af82e484d7156418b889a831f15c40ea831714fe2d9c2488537092e13e427b827504f208f40758b9881771e5c3ec80bb0fa61f2c5b5838b0f9d059e2c285ee817707143ea87d903da2e6c44b8b9f07ce0a7c3d781670f9224740bc8797049a063c05d871d00ca05440948b8d0e6608b41178397041a0f0413540bb84de049405d815100ce04fc3158b2b07ca2b9414d84a9058d063e1268029061e1c741c78b2882cf2e7c3ec81c50faa0a7c3d78b9b0f2e09340b382e905fe0c14440871d0fa21fa409f4167912e2e7c3ec81c50faa0a7c3d78797064e0d1c2b987d7031e189c5d189970956059c300851f06262e320c7c1c50faa15cc3eb87d9112e2e7c5cd87290f961f6c32d8611023e267c0b0848f031e05e41a7810704622c321a3c29f0f5e2e6c1a387d1174a2e342904ba586c6123c56f85ff0a390d1e14f87af0a420d1c5c64ba3964e1f425d0cb8d0a3d2e7e3e7879716d7202c1268b6a912f1f643a48797112e07e25cec62b11892e6e02884810f9d2d3602a857704051cce126813f0e662d3438e410b8226042c20b4ab38af22aca499c44d126503c61f180f1082d2e664b1887512760eb41a2803906712a9e16f82d9034a0dba02ccaa700b12e5e13c827502ba03ba0b3c60909560a545ac86548213042405a81668fe727a43f94b9586e6005c006801505c20b941fd4ad983e22b625c9c5c103a614da5c8c03f171f09640fb4a35855a28d22c7c61d0b1d2e362d885af118929de01e8a76971709d407182b6964f039c1e6840b06c609e44a381d503a20584473803b02050d064fe83408abb15745934a498122046a44dc0e7128e292444d840c971302dc14b4b418c522d025c3c25904ae21d22d1c6130b4618ca5c2c627052a2d643264b83849a1d125c0c49508192dfe57283b2967f16e459f4b7d842a0e9c1154af38b5608345794b7b84320a525bcc5b10b5e00525bbc2390d7d2dd620e8a4e81eb0f3446e840701d603d25b9c409080e03b44734b718b7e07542ab8b6f147e1aac29b4b6f83aa09e25b6c63d0c8608d45264b6b819e031c38e47118bca179c2c1871096d3057c13b4b67862e156429a478982ae1e225b2c7f911e220c25b1c0e710452c3e2d78b0e965b169440c40a381462cb40ff4a8d83922a325b0c01d008d2d7e37f851e9657129c5954b0b890611ec1b944a1961612825aec4b70ca92c4e2308b1296b7154c29948af8b6e22ba5acc5990496174235bc373002a1ada5abc7790906209a4f1c15713c52d465a885ee96ab1ffc43a487b889a21ea5a9c011042e022a197c06f047a178c2ef832f07792d460db8278969f271c308880c83bf077c0dd4ad38c522b4a5a6c0650459009e1c7802686170c2c44a4b4b849a1c625a4c00f000e1c7a5a3c27504ee076c0ec894e968b1ea4126813f0e312d0e21b87cc968318ac3e64b3f89ee14c22aac5550aae1e1259ec0c7019e006251ac61d146a236259dc3fb06a6031c1704b3987a6102259bc43907a6101a580c5791602228259ac5fb0c5218ac3e683fa95ff00e457f4ad1818e033c38f4aa1890a11f409f46b7801a005c35b415582aa09da0adc15b04ed286617985a714310ac61e682b08d0b15dc342493595a22a8223ac61108e9154615988ac815307b405443938aa20e4a342c4270d090c062bb8300922b140448a43118c1224d2123c38f062106e612381b8966715b40fb4b318bbe17941bd83bc965f16742ef4b2d84ba022a23ac6190c3617ac23a4b2b88f62b7a3cfc015001a1e7a594c12502a12c9e02081f6827f04fc3148014964b151c18a840a95ef0f340bb49b1937a26c431f4027804e0c3a23ac47511d10cd619a833b0ab20c7250ec62b02521f9414b497195ce1d243e987cf143a1f6423186110f9622642ce85a10b52169457b87d515ea0fcc5078b2512520ba401088750d96148411a82f90a9225c250ec7d908c62872592c49902ae29c258dc2390a651ba633d86e8943b264c3e583ed125a0f2c2f587d10c8218fc08f848f0932170c2dd87d70ad213440c38a1d16361f2408180db0b112c8e05a80d496432a040824b1f839a2c760198200963700741f683f30bd60f3c31f85c314c22c34175885e96270bcc1f94b1188c20ec42684b0f89fe1462586c01d038a00ec02081bd055d2c2e3398700960b186c2498640960303343404aff807e199a529c5bf14a52bee0f0820095f319cc34349e593ca1dc2427c84f149d2b9e3ec82a313db1d9406189ec95c716943ea4ad983620772568c3a1073e190a563c25d15cd2af6065836094ff157418b8a7e89eb125427a49819302))) (q (q (ReplayFast.packedGroup 6 0x1ae39e802d0022001c00782a30fed00b6085873500222d2403f8007001e006403582a90e4210d40838101003a0edc1fb87c1091e00c4015872f005a13441f683f3075602541e585ed05d216241a680890a922d1c31d82730a650ede1db848f07ef29c439e43b78e6a0044003800f0e161824018802d0836298c39e42a980d6001c007801100321cf4151871702161cd403f841f0e5a0f6c394829f0e0e0aa42ce8031005a2964247841b0c1618240448a650e7d0aa60088007001e0064085873500fe107c396808100f2020c43288031256119c22c862f0c620edc154872d04aa098c4c8848c876f020403c808310ca107c3968031005e1cbc4a9848f081e12c41cc84cf0e7e2b941db8979157e2bac30082b50b6e21d42a385c501110aa64898229042a0dca035c01116921b5407d8007001e0064394818702f201fc017802b00d61c8421a83f704ea0aa4391844b0e5e15dc2bc80890e7207245a343f782161cd413983f7005e157c39c88fd0f210fde1538011000e003c00c83f70ca31c8c140891687ef00bc0158011000e003c39e895d0e72223c383406b80222d2436a80fb000e003c00c8729030e05e4085873500fe00c4397802d07b6107c396806b0836182c30480890e7e15641fb82a70566296c33a872287ef061c3978275168e008419d8337098e2952035c10b0e6a01fc20f872d00222d2436a80fb01be001c007801903061c5c394817f030e05e4017802b081e01ac13a82a90e460fdc225c20104c61c921fbc27503621cbc2a483f70e7207245a386730dae0c7447f43f78a9200c4017872f146e02245a3802112990aa639781c310f901ae03f810b0e6a103c20f872d07b600445a480df0e52001c00780190106020403c82a704e601ac11a82b3055208f438588650962189c39e870707ee1f8c300844b0e721944391899103ed1946018802f0056098c51b8229040202242ce85490c2a21da225c031005e00ac28481c50e46098c16e82010c8a151c2bd43f7842a0dcc242806702a20a3c30283f70e7215940e2872304c62cbc48943f789de13f43db80890a9214ca035c2a70106020403c872f000e19c43ac8a8d0e7e194425d8739055a0fdc1fc8365089621940a88297052601ac30082230a3d1b56003800f002200645a4872902fe061c0bc827704f20a9c11c86d50e5a242439187590ceb0044003800f0e0e098c33a47598e5e18d435f873b853e1cf236ac011000e003c00c8b49030e05fc11c810b0e6a01fc193841f0e421cbc33f867702062c345b0410b80222d2403f8007001e006439783fd01ce10cc08587e90202061c4a3873d04f20a7c5bb44c586361b540ee44138abe1792142c1871641042e19380e7092a251c5c0840905660ad42f58279143e14bc2db873b11ce2b5c3f685770e4501fe209801102162d24003800f0e5e035403f8635098a1cd407387e9128e09e40818101047206c4048801d0d7e211c14283d501651316304875880ff104c008810b1692001c00780190e7e131403f87348eb300c40088007005a003c437841715de1c82262c94701ce09e411c8495056a132c20485eb07a6287c2dd8568882700440858b49000e003c00c8413098a1cd2209c011000e003c00c807f0f821c8203fc031005a104c2478083010201e443786090e7e194443c886500fe1d62262c011000e003c07387e90206040404884c5081209dc1ea8279047200740d8884682170044003800f00321f5c390810b0f83118c39e410b800e1f5c007802b005a1f0406b8137022a004439080f9003200c43978809125a0fb447487350796104c085848f0c12132c39f809902b22bac45d47c18022003c00387d70e4200640bc88090022003c00387d70e42006423287c0901300c4016892d133213323fbc0cb0e2d1f5e0088007001e032c3e3c7a90e2d1f0638b819b0e391ea6151873c8f23154c04447778a8e1cea3acc60b0c1202244ca873e869700c401689470e6a10741a584130e7e123c4bc44a9802e08721a7c0b712650226254881b0fae0224412873b10620144151829f0eee1f040d187a900f60d3c1d48121071d1c661d4822e811302243eb873b10620a8c14f87770f821ea41a7871907221d6440d847d0f8e165c1d382268eb3022402888308e3302243eb883105460a7c02887770f821ea438c881a89eb0eec12c85e6869f093439d834e874b2a3433840d3876a2a4c27a849508d2133c4b4817d14c22db42f2408989521ea404485490fae15b43fb879104c60e94069871180aa09f410243a5811215b4388879081131ea42548089106628343bb8a1d10361cec1d287d715d20e3c09083a916891c46254881b0f521cec3eb8a1d15d20394418408989522714388883110362c444c9846311d6022445847118e222714254881b13261ea439d8179098e1d640c3883100f62a1c52247598f521d64506877714fe2872388c9c5095213044b8881b13261ea440489cb169605e45af81870776270c3ac84cb08c61c440e2879116d606143bb4b6b94fe1f0430e8641054e1fba5afca610c7a2db447484c90bc92d2e254881b099a118c41849c5895213044b8881b0f521cec0a989c509320ea43e087330eee2ba45a2c07b10611cce2328732965729845b685de965329640abc15702a92ba60a08af295430b7c16d826706dd29fe06180c91695) (ReplayFast.packedGroup 6 0x1d4402887e48033206c3de87a50cb220a431382bd12b6235c00c8065074e083439c82210d6226bc14043a7874e089a3a8c7a5045e244c03287511049196640b87d3104e206c3de87a50cb220c43b980510fca20cc0cd807a90671ce414048318546209a32cc8270c6a196440d87bd0f4a1f4c21885ab8e7e06442d583a905720b62412c7a5049a019402f801906de2dfa12ec26504ba022a39cc82708621f4c40d87bd104a1e942d5873902862b1a412c8270f4a09343e9826300f62cf440b481b853e209a404c2150b5e08b2403c5b7037d200e0f080888fef15e448347e78a020b9a3f2c3a70752087c090838e81e30c7c07847d7883e140a027c04f02291f1e15985c312ea09d23e0c107020606044a746a1937a23640ee80df0d411ec6207831f14ad1ea61b782968ea309b43a84791877221aa3bbc2a712451d6607388d88e631cfc39881950751077e136821703bd0b3e13682d5059e0a540558b5282db004c108824d02d91d2e1ed840f0c09001e0038ae88e7f001c550473d800e254239dc00711850b1e00382c6871f001c1c74739800e2bca39ac00714691cc60038aa681cb001c07240a3800e028a397c00716751cb60038b008487001c1214729800e231a02bc00700ad1c9600387308d63001c35845ab800e16aa391c0070f611c6600387e48753001c1d442e1800e0b82173c00705cd0db6003836c8db7001c44e46d5800e20fa172c00705c915160038544874f001c1d3468f800e1f9a03dc00700f5029600380a48747001c1d1436f800e0dba340c0070d01022e003808a86a3068c1a8468583c2051233ac0070722019409087188ccb039c38d45238e96105a122c523048919862918b588cbb148c5c24089969a0222328c9b10111183656280888c172c94044460795f602222e8c52313c9173e436808885170a2c04445cd8d0a0222192c32501110c0618080888917122c044436b86d602222b1c5230ac516262c480888b8f25ec0444581946e02222beca91011115ee53780888aef19940444575930602222b9c9610111151e4678088831b06340444543909202222a0c949011114fe45e80888a7b1984044453b8db6022229cc903011114b647880888a0b23f40444503914a02220f2c1e50111078e0f1808883c30784044431f863e022227ec5cf011113ee2e68088897f1414044445d8a760222225c6070111103e305808887ef15d404443bf8aee02221b9c57301110d2e291865c8647148c2e841eb8a4607aa0dfc547011105162a0808881df14fc04440838a860222040c53d011101e629c80888063140c044402f89fa0222016c5230af500ae29183228023148c2be400f8a461832003c011000e003c3e3802d0e5201e404180810056221439e801101962d241a581a3001e001c38382a701aa195c39f82b3056a04dc260872f005e0b5c13187230ada00c40de81c304e6253c01d8650805f00b439480790106020401588850e7a00440658b490696068c00780070e0e0a9c06a86570e7e0acc15a813709820b54017841d0e6a039c018c72f02022924081402f805a03bc39480790106020401588850e7a068c0078011000e1c1c0658b4906960a9c06a86570e7e184424081bf042a174c0178151045e04a41b98387071a13945ba84be805f00c4017814500ce1f7c1b9895315ca123c300899f0eed06fe11381450525035616e82db04c60a02015c02b00a21cf2015c137005a130439783f70e7e11d41df802b07ce003c00380d50e52068c20782a704ee09d432081b1091e10fc2738425085e1cd439683cd110203ac17881be881f04dc01684c10e5e0fdc39f8475077e00ac1f3800f000e035439481a305ba0b6c12a811304fa13b439183ab037a070c39e834d0ada280442585e70c6223321fbc3bf00560f9c007800701aa00b439481a301de1cbc2e382bd0e6a0b6c1e6892d1102044c13e869908aa00842738723091e06f446e80eb0e7a0d3442543bf80560f9c007800701aa00b439481a301de00442c08b0b07ee1c2c15e82dd05b60954089827d09ce13b425383ab06e60efc39e89910b42179a1fbc02d0b022c2c01583e7001e001c06a8729034604dc260872f08ea16ec31f863d054e123c4a582da80570f9c007800701aa1ca4077802d0022195c39e873f0c221c1c500802b0e4615b40e281bd03861ce41a683f707a227e42f782e9089616042dd840f0c7e17dc09382a70b622b941b9444b8e5e24a41af870309f61b2c47d81d505f22e444f3440f89de020c018802f0b0213dc2e9877687ef070c0de86110e5e2b841a289290b76168431f85dd0bbe026c4f3434d88ba20ba085c3b90bc903be0088007001e1cec43f407f87120f1a016c7a9005901ae0e78b96805b0044007800700d61c8401680f900fe0064041808100f21cbc39e8463100e233414f886502160a9c15e827704ea1cfc1cc8a1511ee184428d84930e6a03bc31f84270d161a3c11d85830e5a1c0c369852d12360bac26880910669042e0078011000e1cf400c806b0e42118c1f98807005a001c00780110e2e006403587210e0e021c391834d07ee264c08543f7800e003c008801900d61c8439e846306fe23aa1dbc1d516b50d360078011000e1cf400c806b0e420aa623188c082170044007800700d61c8400c873d08c623343978ae1125100ae017802b1111)) (q (ReplayFast.packedGroup 6 0x1524265806d0ce201dc5b987cb0cee1a941be833b0fa6010c00081dc80db125445c861b0c86186413b80ed04ea08ec2f584070a5e15a426584cf039a16dc18a81450a9203ac47b806d1502061419d837d0cde178437a847705e206c442643818132132a036c06d092a22e440f85eb0c36186420385690636132c36787030702179a40fc49513851f0608087c102051f1630889790c7e09dc2dd815f0cde220a39bc66f0df91c2e2ce85a50a3e1dd233ac0910d7d053e14f82a30f5a1f140a7877a874f09bc3d4812b01150e3e13e866880bb099c02e822e86d308542d784ff101208a428f82670e6d053e126814f06ce0dc409f870b042a01941d3414f829e1f940038369159a18ac094838f00be01941c3c7190f510da6126806702a20494090870b06d2008c117820d070e02ac045414f8cea053c40f467582522b3412681250cea1c2a436c02f01dd219601d8b8e903f1f6c1c78865159a121440f486588fa207e41a8051103d217e2bc88a090b324fc1984241848207aa2a7c31709e20bbc2988a290a9d138e24783ab09c5215e020839d0205212e0d0808a90930dbc14a47f1811a1fc2423c4e7070a0062421c36506e216ca41fc1970356022a419c0e7102920c60d182dc90531824255864e904f014c10048258e7e0b640d5836e903718a43158782889b113425d481787ba11e441b46d38da61bf217bc2f710231b2c2f0480d862e0ed452f840b081a00dc1ea8497100b21342a147ff8b6e02023e0c0910235003600687c081a70034069438b801a0e2a198c00d06610e9600683a4831f00340c7459f801a167a3fdc00d170d0d0600683408fe7003442547f1801a2d1a3e9c00d15fd11d600684748f97003452644f3801a13ca3dec00d1175023e006808e8563003415847b5801a27ea356c00d0d591a0e00686828f6300344a14667801a199a35fc00d0d7d038600680e08f4b003451c479d801a21623c3c00d1209037600680dc8237003408d41b3801a06ca157c00d055d1dce00689e68dbf003436f476b801a21d21afc00d06bd198e00686628cdf00343374703801a1c0a3a7c00d12cd1a7600688568cff003449d4077801a01da338c00d0cfd178600689288a8700343384451801a2352227c00d0d390e8600689e0873f00344aa439d801a253a1cdc00d10bd0d6e2b5878486b30ed4199833b007e21aa1aac13701a10c0622784510c09072e259845280eb114409a407395c61f62038c4a30073003437d86f90da21c0c18c8b3e801b072c006401588461042006c74f007200543c3837306b60d641aa807500e601c41ce8b55081e0c7c28281e10ed6108c5a788110a8612ac20883e107c60b94180800c802b0e7c1ad807100ea01cc1aa8359073a2d5418f840f002a1fec1b9880d07420e6c2a1856d0bc2177421184ab0b3a104456e83e105fe00321cec015073a1fea3b5c80d002a17843fd4015802a1d3e402880d07420e6c2d2874e8ea30dcc01788d2873f2d3c40840a789ce029c271403980721fc21cec39f073a26b2362c9b516550cc60c18330865f08d4197439987460e6232fc557172515be2b78b9081e3109c07844c185061fca21ac4c1086906b626081ac890f13042434433898210ca275c4c10cbd0f1626083c48977130425d44b9898212e225ec4c1097912262608488803313ac00c44e589ca0062274c4e90031139e273801889c7138c00c44ed89da00620d3c1a7003106ae0d580188327064c00c4197832e0062252c4a5003111ee23d801889bf137c00c447988f200620d4c1a90031107620e801889c3138400c4425884a0062211c423003110be217801889b7136c00c43c1878200621e1c3c30031135626a8018895b12b400c44d989b2006226bc4d7003112be2578018894f129c00c44ab8956006223fc47f0031120e24180188903120400c41a183420062215c42b0031195e32b80188347068c00c44298852006200ac0390fe2072c296400d802e005400686c48e9f157c2ee469f87b61ec228bc40f063e020a01cc39d073600e41748842807300e43c381cb0d3e145c402469f87420e6c2b285dd0b4a203228bc3f7005e0e841cd85170b3a15ac2ee45e188c6274a01cc3270ae20e6c1ce86f30e9e0ce419982e900721a7c3fd82ef100a072c0fa802f07420e6c28f859d0bc11a7e1aa839f073a0f9c5a788110ed600642158751080e0f540e281bd0d3d1dae1cf839b0996275409d80cb0ed51d463ff83db09561a3c06d8277054e275c12a87cb0352195c16e46f38ae2280a34fca4105f50d46073840c83970d541cf839d07361d442f684f109f20d4400c87730fe215640bb87ff06660ce400f81cb0f3a0bec36586f306b20d541cf839b0996275409d84768397007c1748355073e0e6c265845508c61fec17d8a4f0d9a108434f874f0082072a3b9c7730ff61e761a8801913a6118c40647738ea213c440284ef07420e741cd83030aa614dc2ee859d159207543c343518f96154c1ce83a10a6e1dcc40881d50f3a1e1c131880d05460a7c3b583510f691dce3a885e9138d1d462a9839d074214c239cc9d514d2119c5364243849a090c39746b1875a119c2684651855a194232cc9e3156110c631f863d0566246200cc0190f4a209c151829f0ee61ef41268b3c8217096408540198fa6209c218881b0f7a1e9441388170032) (ReplayFast.packedGroup 6 0x154203897f040511462b585530f360cbe044897f080d07be3be835f0ada07bc3a2832f10b615b40e181bd14ea11441ce844f812e27aa197c35f11d6118c236834d038a18bc19741ef8efa273c1af88eb08c611c43b0846d08aa0d3414f862f0f2e030c0f7432f837a070c2f086630e161fcc36586e503aa23ec4fc8279065e057417c856f0dc507be3be856d037a070c3ca88b5089e0324383858b0bbe177412a81ef075609d413c82a702ba0e8416b863d0226123c272458b8b7616e42c587ad0bde0f2c1b545418d1609640f7867f172e03b413c444f8a12178438587f30d9605c44fc82f910a60c9c008435f8b4216a41af877d069a1b021afc5a90b4216941af81ed10ea0d342f0868d0c6224b41f988cd00422e5c0ec844e86bf16841a685410efa0d7c30885a90cde1bf438185a510ea2ad44cf82b3056a1dcc4418a0f093d15061af86110b5219bc37e85e10da21c0c2d285510f4e220c2a0863f10de237c3b945418f4618d42df85d7063a1504379879a910703e403b8aa501ce21f63f487c08fa71dcc0d9435f86be16a4360c7d30bc10d7e3be85a510ea154c2d4835f0d820a7c31888cd07da0fcc2f680211076113c0ec8b8b04f121d63d3859d07ee18c44d4486f8c7a18fc15a849e90db11b44e847d38c622a22385c1bd15c21bb40b846e186fe0dec19d46a58bbe177411a867781361ab232dc41d149d0f4e1df83d28c6f140442f44198aae10622edc2e9134117463088ab88a6b22bc26543d99422124429a80eb073d02c605880e707b114ce2bc84290f6e2c3c40b85da8a5f1294229416b82d6114a293c0310b350c06180845288ef17443bd440780aa10bc08a4403903a033439543ff87be0b921f5c3c30115069e0d383c300310f4e25f81e10a2d0eb60e685490b6e149c207886c871f145c4bf848a8657036c13c430b853e1d6a036c04300da1d04110c0e704ee0ad4085c2b30f8103fe07f874e81a7039c1e683ef130e040c080802114ea0cac048839a80db010c036875f0ef21d9426981a90ec2098c3f782a7071e0dba036c77901a60f3403680430c2217bc31e8761091e1d9402881a900f60954500856d0bca177c1d5858509ca10c421783b90ed1034e03680430ede10ac06982210a5a00bc3b485710ef2184431f810b0c7a0ad42f7848f0eca0f541ff8401035209e43e98339066e0eac17484e508aa1c2c28d410b8616073c2f480430ede034c03682210a5a1da4284863f0c7a126c2b883ad02161dca1d6c6f10dc20d5c2d084730a350c2e3b780d300da0884296876904ea09e415a82b3061508862ad81d50a6e14cc13c85e9080a18f2036c5bf00da034a096c6191415034e0e2877480db1d94021806d0ede16dc3bc876107a604b430883cd005e06a403d82d10752154414f81530ec6034c1d6837301de15cc0e6863b04e904b63bc86350b5e16c432d889513d206a403d82d107520884096829287a7010c3bc876f0ec218441e6829f0eca01443b181a90e6201ec16583a902a60f4c2fb85f11632034a1e9c551005e0eb4217837309ce123c2b943ad87fa0c843b481bf039a09e4185c56f047f03ac10dcae10a85034e13383a904be17dc2f887df12b60a541d3812d042a1c5c185812680db1de4021842b0ec201b423f8479112a0d841b489e880db1d8406680c50e2e0a7c3b18b3504da08444ad8777047d010e24a8043056a0acc03b80f900da0a8c194846708b2086c0bc80d3099d086e03b806d054627b424a8043056a0acc03b80f900da0a8c19484590c62115415682a70c6a086c31a88f905ba09543c3856d0e4e1d7c3f2877c87030f540758408843709f447c82da80db01b402187d900ee03e415982b5092a05e40cd84cd0436133c3bc845b01a712541dd86770f96287a036c0430fb20a1403b82a70c6a01b41c0877911f20b6c13e8793038a15b441680d316c90e0614280cb00ed0ca61c087bd09990a1603b804305660ad424a82850fb2207449788dd0ef209cc0cd806d07d60f341d68495135a0a9c31a846108ae0ca43b5856f11f21e4c13e82da875b18645058a1e86530ca418d8a1f0d9e186438143298c6e101a142c07700860ab4151832910de0a12194c2a3092a2afc03b8043055a0eb423182858ede1ee43d0824d12b101de02182b5092a01dc55f82a308ee0ca43a980e7050a100c20483ad07a6119c530432980ee125443a832910dd11de03b82a3092a2afc02182ad0a4a039c23b81b104f114963a3874117062b4223bc49508120f54142840302061dcc01b834480ef010c15982b5092a1d6c073828504f2102420680770bd61a9450f852f15b2040a05dc0bb0ec9101e2f784770b160c6c36885e0880712540738285081a0acc15a88e7080e14942978402865326b41f98329099521d61b184630eb50eb602182b3056a125428d84cd0702132c2c187bd075a039c59c876a90df184402182b3056a12541e6846315e226344d6838111cd1b66216883687d70e041e683eb0db22dca40fc02502a102e605c8b8887030e042664145839a09cc52181448deb00bc28c46778b7629842b4821b099611a43de4403880609e2203c4950bda11dc2034403880629ca23bc5e90a52287a036c043092a28cc2a98273147d010e4a3849504ee22e432180ed01d617ac30d86190b6e09d420381cd04760c5429781450ad2))))) (q (q (q (ReplayFast.packedGroup 6 0x14ae1da87030ed61b3c18e88db0672024c00f80910a5622c4279458d869a1cdc4bb43838a1210741ed88e1133e2594247884f0d1e0e0c08484e487eb16fc1fa85308b170ad433382788acb189c15e864c8ac30754433827909f20e7229dc31715b60b2407381d903b62032295c5a509190cfe0208561067e1e4419d44e38c2218cc2ee863d08aa138a289c6d10a850bce2df8406856313c417782f305610a461ed82908a070a7454b44f390220bea04cc03d0672026408244ed909a03b42a144dd883a218a26bc3990e05130e26184d08927124c52344c38872133a25cc74308a31d7c065878a86bf08f458d4291883a1cd2142c46311d6176c45f41b78326212a03bc0770ea9051e1428814825b187432841178772179a02bc7b515d900de0ab87bc801f045c3cb87ab00ae1e84065874515761e5401b82910a12003c15382bd06de251c13a82770f5a023406f80e30c2225e431f849304761a7434385ef025a14ac0db86ea801f1eac02b87a105222aec3ca8117001e121423e835f1151003e3d58abb0f2a045c0a3879b00ae1e84007835f819e1142148c1470f3600dc1da856b0f56015c3d0811701961d143d389cf0b4a0a4424685dd046e226c083803d0d5900de08b81470f361eac02b87a109022aec3ca8797006e033c22882a7057a0d7c3d644518c52045c51582190e0d0d7e308811700ae1e84065874506be047c4a383f90f450866314826d16f506d637d8183107210cc52c845b036a128a0a3c7ab028e08643d1804308a21e8455d82a30ec2032c3a2894701ce0fae13c82390443226c08086750205051e3d5814707d61eb422887a104321e8c1518761019608843a243eb88a21e8421487ab053e1e543cb8657057a0fac04282a30ec2032c0d1883105b61c9414041478f5611443d08481028d086610c841f0971086610c84b988a21e8210cc11715761e5410c879715761e543d582a7057a1eb43088ab507f1086625c8ae5019e1ff4454862914560a5410c8706897309b413780cf0e0d11b62a985bf14a609dc355864286570cac281445180ae1eaa226ca610d8a130c2ee436b82fe0ad41b5443b830e2a2c0834433830624aa0b7c16f09710fae41f84e709da12bc1f541858bce06140be86ac88130d143e943f987b6103c4c043c18852205a1d6c55310ed0e662c68a0a8713233426e4045808a2cca1b5c0e302b612640b1435f885610743a289470f450cde1538946859f05bc226429182fe061c2b285090eda07b40fdc5a5076a12340efc5dd046e1ab20dac4f30d05034e01e839c80c32b643518542806f1eac0698745001e1e9c2d2829f0f2a159415187970ec200dc3d180e7128e09e4153823900c21eb43138657106209ac12a844b1261018607382a3056a1f0201bc7ab05461d843cb81a301a6003c3d385a5053e1e542b283e7064e0f6c20e803711520dd406781b50cae1eb4308851b066e139424784ad12f2267c31e82a7081e16dc2dd86df087617bc27781c50efa1c9416b81df02a20a4c063806116a61c1a0efc1250e0e09b430681e103f606ec0ef82910116018416743378712135c07b8150836b068c27384ed091e0eac1e085e707320954418400f8a26003c08bc1170ec1003e0da87ad0c4e003c1ed8609019e031c38383078a0209b4302400f836a1eb400780d30e8a0c9c3d1830707f610cc06780c70e0e0dac13586570f2d0c1e2ff83cb0bea1eb431382830f46039c19383210f5a251c13c840b0812073418b848f02c2182c2c083070b6e1df41d080d8860f0d7c4a341b5801e034c3a28117036a196c3d180e70fd20404081803d128e0acc08d41b581a61d1400787ab0c22045c3b080cf018e19643838501136614742ce85490a36185423383b514ca1f1c1fb88910ef9045e15187aa806f0f7420e84a50d1e02f43f5400f81a61d143e683f90f5a1eac308803707ba0c1c19385b5022e003c2df899f0b1e123c3ca87eb15be02f43b0868f083a060c235892a822f103c3d180e70a7224243be40f7817a1a3a01bc7ab01a61d14174830d07ba0fe43d680370c2203dc3ca8b410c0a00bc280872313461faa07bc0d30e8a0ab44de88d90b1e21e44a380db091e1e8c20a841b075a03dc20e40378bfa1c643ca82ad128e1e8c30e8277137a18fc32080db075a08ec24784530836045c18a8a0911b60cdc0da803707390fe61ee830d05d2034c3a2862507f2114423686050e32144e55d879488db0f740698745064e00bc280802b0e0e295c1f287a3091e039c53d4451889618242ac87a301ce0c5c16481d903b61fa4205810311b60f5401b880486bf0a9c3cb86570c9d080e2ce85150a261ffc2ee41ef889602020bbc48f02ed034e06987aa81ef0c5456740d38196051a02bc35f12de1e5c0f78abb05461e543b081a300ae034c3d686570c4e0af416e8a2b10521c9407b84af1191034e02b874506be23ac317846d069a0a8c0f781ed02d2278c15987c101a6036c3d18203080e2a1c227ca8b089e041a203c5df0cee1772101c56b0aa6157c3cd87a7084614ea0b4c9470f89015e1af88eb0c5e11b41a6879705461d840d18abb0f2a07bc13e80570cae1eb4228889f04fa11440f687a704061e6c2c5816904ee0a9c15a840682d306c413987c5110203ac0b4458b84ea09e4153815d080f0b5c12a85e70bbe0ee454342038af2) (q (ReplayFast.packedGroup 6 0x23e21d7c3af07e30ef43af43af89821d7c4cb855b0ef21dec00381d516de23ec2db823b02ba1afc15b86bd0d961a341d780f914960e840e2856f03ee276454586310b520be41f843af8e82237c1d74689812e179a343c2b5080d1a0651883ec8cf716842d487f28cef06f41ce45ab90ca0e72283c7b30b561da2068c15f0945009601280d0841f083c04543918f1a05343c942138a0e084c2cd42b185ea0ac219fc2c7106d0bbe177833e871b144c28c4087871a0e441fd400f810e003a1d7c3af001d058e0b1800e870f0e1c00745338a66003a33ac825001d0da61b4800e80bb017400746739012003a331c7e5001d16ae2d5800e8c431cc4007416d82da003a12ec25d001d0b1e163800e8b8f171c00740d581aa003a2d8c73f001d16be5c6800e8b5b2de40074561958e003a051c0a3001d1576587800e8a832b4c007413f827e003a29bc7b7001d0936126800e8a532c2400745138dfe003a27bc927001d13be4ad800e89af245400744cf8d72003a255c799001d0ece1d9800e89271fbc00743a98752003a184c309001d01ee03d800e892325f400741118222003a02fc05f001d083e107800e8447088c007420b8416003a112c225001d087e10f800e84bf097c0074215842a003a109c213001d11062d7800e80cb019400742118422003a131c263001d08b6116800e845708ac007406780ce003a031c063001d0e562d8800e845308a4007422f845e003a132c265001d099e133800e870b0a9c3f8836e8647094419140e581ca003a113c01909ce0e141e3420d841a003a043c22704ea0a9c04387ef034a00941ca441983fa07fc02a802c847708ec202c23d04e90f660b08b68879f089c00743bd8b7e001a121c6630e1a16b211fc619140907d6121800e81bb001c0ea855b122223ec15581f5076e03e414e809107b2037422b846103aa23ec1558279137a24442dc83cf047e1dac26783bd0ade01c206ec2ab0122233426883bb01b90f661db829d07b20a7c3bc43d981960a7c40e43cf8b7215a21dec5b903aa23ec155827912220ef4248867507b10ef62dc8529080a17bc26786210ad102c6073831909a2130c37d86f908ce118c05884d6876f0edc18540918f7a024404b81f6876f075445b855b11f6075443280dd95c203720fac8fb054e075413c89bd000e16dc14f81f5106a0edc32984ab16c61d6a0fac29f03aa26f441a80070b6e23ec14f87d903520a9c0fa83b78cae1f621d7c6570ca612ac25783a910620cb63a080e70ee108fe1e78a4b0d221d3a0fac653095e047600783a905b9001e0038119008a10945b8811d033b12ac0a7c7db029e20d204ac0b50229011604a855b03aa01140fb823f1045011608c800701f207542ad81f50a6e06742f2832d008a1ba459841f5812a1f64003811903520254411825511f60a9c0ea855b05ba195c41a841916de101451f4095812a07542ad8537000e03e408c81f5033a177c2f285a9065a0ef43748044833b09640ce4095800e046404a81a90ab607540fb8255001e0ebc03d882b054620543b8842b0487120412143af8ab607540fb823f84ae23ec13c815d04b208fa1c9c0eb15c102562ad81d511f614dc13c815d076e13e42f484ef072604643e887d514a203ac20287c90c7a02540fb82590f2e0e8406e884d00420eba04ac1f50bbe17944ec85a9012a1b9a1d7c8810f9e0c0c1e08ba086f7033434043138626003a1a4c8230ff2098440e43198692133a08cc3b709ee17a42ad88fb03aa09e40ae85370726001c07c811901d60dec11a825903ea1a741d786d70e260c641da85dd0dc216b21d7c29f0b6a0e8424987fa86f703642f2831907761b5c33d80448233070c1db84f709f217b42f4855b11f6075413c815d0a6e0e4c00380f915c20d14349868b06f62e5c14f85b5054610141cf811908b211021bdc37b046a15021bdc0d903ee177c2f2809506f601142d686f70cf1001e33b8a3b000d0cd604b891c800f156c33b81d510ca001c0f68513076e09e419380410aba13bc27b80e30022095c2a1800f0ac21b4400d8021066a0ebc42a851d161e2d0c3b545138ab6075443288b7076e14dc13c84f90ce60c6407182570a25001e0038393105919ce2ae89d9145d001e33b81ed0502003c151829f03aa156c47d8b6f054e039c06f83b7072614dc0e184f90faa1dd43df86730dae001c18c82d704aa157233bc6770eb607b414081d50ab61d2418582a30e8e003c3a085ab0346195c47d8b6f0eba0a9c06d8a3f05ae123c46483a88cef1d6c1db85e90cee1d4c1518683853e149233bc75b05461d0414f8749001e058c3a346758ff6276232fc297052a19840b7c68902de19522abc4f10b7e24dc41d849306321b5c36886b30b3e17742ef83bb04b514c64de863f039a201a24bc7190c0908de2f382370bb912562bc871083a7155c2df83b507760ec42498495147e190c31e81d30bd217ac30c87cb0a621c0c24b8a2c892b155c2df83b507760ec424a84990f3a13dc4718a270cbd001e00387d482c7014444c87e50b3a1cec03d415b86722a0c199415789320ad450a815b02ae058a305c47b0c1519be20f869e870f18ac0d1847b0252054440f805f070d19461ee8836897f12fc173460b96ae27da246c56b0919125e24b89de8bb7116457a86148baf18442e1863f046a17922dac46713fd) (ReplayFast.packedGroup 6 0x7b42d2812f0ef618243b8832d0442251a097c01b0eea157c0368a650aad01163b2801b09821d8c13187750abe13c441d81ed107e1de402285a50ef62ad42df8686803f03e405e812f09821d8c0b4876f003e1dec036877107b6107420a80b710f5007e3b286570cba007a097c01b0eea157c097877b0ef216940f7889b0eca006c26087630fc608343ba86270ef216940f6855f080e16dc0b78655096e21ec04580ad011a0e920f7c23b0bbe08cc11a827483cf157c0fd412f81f202f400d81ed0eea157c0b4876f0c6a01b41b582cf0ee20f6c20d8415062a107c3b483b515b6049c2d28778824f1f1c35685e6809f10ac13e804e816b0ba447a82028037006c3bc40458cae26fa00dc01b09821d8a00dc0b500361d94022859d0c5a04bc09382630e7a08a4106883f137e03543bd818f854e2ad2093c59d0eca1d7c00383bd0b6e1dec2b28627057a20a42f9812700221462097c0450b3a02d400d87650cae1dec55a899f054e123c3b281690ede0ef4036875f0ee2098c1ed841d0452083441f84930a6600ac34784dd017a1f7a022c0b50aa6006c3b280450cae1dec3088ab50b7e267c2ef8161046a0ef42034045816a154c00d81690ede04bc3bd8611156a16fc4cf85df09c6058411a841d008a101a097c0b50aa6006c3b281690c4e0af44148771024e1da44b5826b167e1d041bc81a909262974487875e824f1d9409780d50e820cb454240b589a6049c0b4876f016a180c1ee83df076605b43b340b5816a1dec308802f075e006c0b4876f060e1814137871700da232c18687710b3a217432d4127805e05a43b784d30c5218ac5a08895072a147a05ac3af00361d94269801f8cae189c2be8252803705a43b785090eca049c3b484d306d2006c3af8263016a0e5444a83dd0c56007c0c783af051600bc1868496803f049c3b480b50ad616741da85dd0b6e12340b4876509a60da41ca88950c2a006c3af8509057a0c443b88321003e0fdc01781ee803f0ed42ee82370b72079c52f801f151613cc356846712ae1ac20c7c3b50ab21d940b4877b11f2184446885db133e16fc2eb873d0b6a16842f288e30e8217840c380930d962aa417d894c816b1d9400d875f04c6134c0b4876f0a7209ec09385290e2e0ffc13780b7016a1f843bd861100562ad44cf8477054e123c3ef841a8037091409387690ae21d9426983690b3a0e5444a83b50bba16dc00d8a650ef60af4188818f0ee1006e2ce81270ed2123412c8571076a08dc26981690ede1d941b48395112a18ac1ee8283075e00bc302871900360cd43a08041110e06cc503886b00860e82122c4d30eca05a43b7824504f605a43b78335018a1c5a19ac169019a1dba13dc9b3042209b45a0884904ce08a2122c1270ed21d0412280df1211091602085710386281c0de824503ee09d413c8235066a0e72122c1d50cce00bc4fa8ac0824f0a7c0b4876f04f61d44181812f0ec6049c3bd81690ede09ec3a883030a4215e41f841278eca05a43b78627057a13bc05c8717004a232c339822f024e18041d4824516ba197a13dc76502d21dbc2ce83950882225413d84550886112422383a284f705a43b7812f0e8209843b8833f0a02217c296875f0ba2237c19683b7008a07543f4827b0b821afa19fc1690ede09841ca8441112a04bc3b2829f0ec618ac19f87170e461c6405c83e50fc20aec25e433f82d21dbc13087710eca14b42e8877b057a0cfc2f986010cbd0cfe3fb833f0ebd0ece0b4876f0bfe0f741ef83130e2e232c1ca844111290e8e28d86330ef6185c3b182bd0fbe0a4c32a86610a590cfe1968b6e825f05a43b7842d06060334062829f0e2e1d8c18982110a8a0cfa095c69d0e01018e1378295052e0834097812b01160ecc12e8063045d0de659b86df06f2200216ac3db0fad0ae61318494850b0ee419d4253857a189c32b883f0c9e1a444df40f1877e01541e980f10db505a63bc8765050a0b540b48741035203920b4c2d503da0a143bc83a30ef618443b28a0105720a7c1a6876302d2039415382b3056a098c0bc883f020e078c106803304a608a410085b70b3a152420342d5850a1de41d1877b0c2228043af82d50e820d342b6855102d2070c0de8a75073a09cc43242d58ef20a141d1877b00a21d9415c81a900f601b41d482670ee212b4079842509ce122c02cc2d500b10a163bc828507161d7a142c77907461dec3088aad0eea0ae41fb828487471de415c83a308c60e2c45f895d11d61d7c17487750b3a14f21d1c3a30e821de414f87630c4e1d9415e82b90896195c3278829091e0d8c3b843a38eca1a4c3af87790572039414f81a50e521d8c13183a309fa14fa349c7650572112c3bc829f0ec60af4313838b0352195c03d864f0d2312bc1d4453f841a14fa1fac20d01150ebe225840f0ef601b43b842f390d6221c3de42b98eca0ebc3bc80e502f21a4430882b9107e118c266892b1132154c58883f50b42289a15cc691075e1de407282b90e8205e4080826303da13043b18231041a038c114859d0aa60bca348c3af0ef2039415c874102f2040426087630ef6189c15e86910cae20a41964691869a118c0a684cd1256154c588803901a10ae60bc83af04c613043b1877903521ca413e873d08c60ae4106868b0ef6189c3f184ef04de257449587170eea2adc3b4468b8c6a))) (q (q (ReplayFast.packedGroup 6 0x8e16b82d90046067c042819f00160124134807d0eb615240f681eb09b1008e16b807d0eb60b640f6808b032205941498355004608140fe8549069613661fb868b003a20b21aac2d700fa022c0c882d9010b0d5405c868b07c901f603e8085026e033c06381410e56085c14942fd85b20b5c40e883f0356011426c84df09c204242e6882307b6293c2b083530d1e0bf403445cd8b9a1d6c07388408b9b06a416b45cb80be01941b784ef0e5609bc09287a886ef0ddc17b45c980861eea2cdc4290bf62a7c23f88ec8afb06741f584bc8acb06741f584dc8ab324b4411454f883a103c29143df8f1e1e342a7878485db001c3c9417385820afc045416b82e605aa138c00b04e10a1e13e819b05bd0666176876a815f187414380af0c8102961ed841d07d606741ef868e81430a9c13a81cd058a022c3ec82a30aae066405280a104fe07f4122455780be006a2a5c48f01b6162210fc01b043e0a4a2a2c0cf07fd15062db84068a6b031c067871c8237076c08d453384da14c43148b9c84b7165c11742078b4a16d430a829f0a9617741dd854b0bbe13c40f78aab04b6076435786a9040e1c0a298c21102da04a414d452f82420a4a25dc41702e612ea293c5b709611406092854089fb00c424a84bd037e067419044fb873a21f2029c0530786017c05544f982420494094825d02da1c7402680650ac2022c0d083c30155138e27185ff07c216bc28c44e38aba138c17f88c508f618ac29744e38a3a14842fc85af08f614ba269c3e505360a5c124834b058a022c12e8826864712f419184b68913123c0ce8af70fa106b606480c30e39029e27380a70326022a09bc1370359035e09b80d682a304dc2444069826e01a2099c137026504c609b81308037054400d41938326006a0d0c1a10035120e241801a88f711ec00d41918322006a02fc05f00350196032801a8193032400d40cf819e006a0a0c1410035052e0a5801a833f067c00d41998332006a0cdc19b0035030e061801a818f031c00d406780ce006a242c485003504a6094801a8247048c00d41218242006a0a1c14300350496092801a897718d425d44c18c6a174a0a7c655029d12f6325814e896f193c0a744b58c9a053a258c653029d12be257814e894f195c0a7449589f6053a245c4b5029d0b0e161814e858b0b140a742c18582053a15fc2bf029d1206258814e88fb12dc0a7447789fa053a15ec2bd029d11ae324814e8897191c0a744478c8a053a221c44b029d109e312814e87e3188c0a743eb8c12053a1f2c627029d0f7e20f886885e70bcc08d43d385662a6a194c55306510ede2b5894c8767184431f43798c562142147c629051d05b6136816c834f10bc0d3409f89fe0de203fc09f00fd06de0db801a875f129c0a7439987321daa1d1c4f916b50e6e12a822e851f085429341a3853e1f543df838b03460a8c00d41a383460a3a1c3c2b715c21af20b1c6110546058c00d43798882232a0dcc1b90b350da60218822859f0b3c00d436188fa006a1afc5f50bfe1874298424d854601b207bc4a501ee114a09fc2a3053e006c3d98387049a033c09f8704867f11fc4794335841a20fc06a432d860a147a194c55f0ad62d9441643118c1a1a142078320861306a44dc428f80a2198c03d411982ae0464147863b11f50b3e09b860a851f0ca457585c90bd20d7c321426b960e1f62129c25d079d091605d8780846b0c0c1e083128467010c3c6422187b22ca2101c8b5003507ee1d4822e83eb0d7c0b0840683e7202c0fa836083cf11ac03641b580360ffc397404782f607bc0068a8b073500760c18107003a142c06f893f113607040eb8a8d068a19b437d81b50cf20c641dd804683af226c0e480570f6a07040f7843b073a05be1cd810282d31c542a185cb13b903c618285cc8197109c20780f080db032c00d404f85ae0a9c334836e801f07341a5800e8097120400d40458346006a00fc75b128e208a00dc01b0eea007c0e2875e803f1d940b4876f09821d8c00f874104fa098c3108025092606a439488f9041a189c3f1829309de17dc137887b0e2e1954025824f03f9009615382bd06de0b4c13b88f901b6013a00fc01b0eea07243b284c10ec605a43b7801f054e0af4022877b00da0e143b883af07b610744c086110ef1007e00f8024808b1d9400d84c10ec607b43ba855f02d21dbc15382bd06de1dec046806d06d608fc582838504ea09dc3b880db01be0f6c3eb8769076a049c2d3876b03ae1fca012c765003613043b1877502d21dbc13182930fbe083410a8211004a09bc38b804504a61de4184877b0b4a01b428d877108aa196a022c01b09821d8c1498211004a09bc38b85fd042a1f7c0f687750abe05a43b7804508aa07cc2d185a50c2a07bc28d877b1136101c2b48534808b03e426080450ee20cb403683eb128d011630181690ede0d4c0f6841f0ed2006c3ba87791136187c0f340258eca006c26087630526085413181ed0eea157c0b4876f0fc20a5c3bd85fb0c1e18ac0368779112a1dc42d2851b06ea07bc22a890d0ed20094022861506d6101c097c5bb0a55011620e865b010e091c117402580da1dc400d877502d21dbc0978382803f03e400f876509821d8c137828f04c600941e7401f89821d8c00f85f1075e0a5410680450ef2006c3ba855f075e13c441d80f90982) (ReplayFast.packedGroup 6 0x129c01a81b3096216dc1768443087a11dc25b883f0bf20f9421382dd0f8627dc1d481531222071c42381a309421e4c10c844305de039c16481cd039e102c18a80830afe0c9c2148b2710390bbe4118423083a1fe4177881c83670a9c0b9808d038e06ca052c0db014a207201ac79301f2129c24784af033a0ea441180e704ee0e04153852705ba14c437781790f8600d41a044a184320dfc04c81a30ac616942af80f9094e1284293853105421dfa2b1c099057a2612298c4a7050219d2250c4a70941149e02282dc8433068c10c84df838a1e4a21ec44307e2125425a43df884e0fc44fb42198546026410c8045094e068c2938563087a1e2c3a1805109be0b741d484af09ce10bc21283de887b026410c843d0345149e02284a7088610f43c5874300a2137c16e83a9095e12dc1f2898489bf011425382bd058205cc15f83a905be155c06181131266029a21ec567008a129c2d2843d05ba128612a83a90bbe12bc293443d808a0af416083a900f6204a084c41d033a029408484e68433026402284a700da0a0406a821905bd103625382bd01a9102e205840d087a0f54250425b8b6e053a044c25b0112022a128c19d07d60f942be8251096d026604c87d888bb0ebc25b40998546137c0d188a70a621d242d2855f053e09fc04c87c903fb10a40f9409983de02643e889470592039c0e6845d006600f40fe86bf02a6097222ec1050f121afc1dc868881330c9c3d783e507d606742b280a5062a00ac06d809904ee09e415386bf039a053c0a9845d0145150619387af07ca068c2af8947059207342a0825504ba179c0a983b90d7d150615381ed03fe07f4016803308861e242a084b48a6301b426f452f921608aa286c47109fb269c0d144df8346157c2d287cf11d62a6428683e909b318bc2f7448588860fc427e43f587ca11a21bfc1c503450b162db857c84a30944162808a82fb132c37d817d0945068e41682a303450a3602284a7057a0b6a0d1c28d09b21a2c0d1428d905a16243ea828d033e064404583a903360dbc10682d90526050c2b08280851b20b42c484d906fe1f5441685b107ea0a341b782cb08aa0d8424288b300be085444b822a87eb1f5416e83f50752084429744d9905a16243ea83e5057a13bc1fa4141833e0644045820d02820a4a1fac4d906fd086e0208a1312da086a1bfc7d5105a16240d1882d1032118c475838b0b3a1e3c0728263033e06441fa822884330b041d441a38a62068c1bf88190faa136410884ef04320a4c315812111660ea4033849089b3031c067870e83470dfc40c804b03461f542538045054e0a343df806d0eae20b4308895f09bd0a361b784d9051a155a1bfc7d5008a068c416805106fe01ec3df82d187520b4410fc121043d162614f87be8347068c298c37f0f7d137e4a38821083a0fe21bfc29f1059068e3ea804506fe068c40c804b09b20dbc03680d489b3155c0948125019e05b438741a38faa16c441684d905ba098c0d1878e89b30b2c03d437f808a18ac31488b300ce120c00d828d0242047217dc4b705ba12bc1d440e191be1a743668909022a247407082fb05e60dfc53244c58b2a164c2bb446984da14c2111c1290aae006c1b782230525116e073892d124a0d8a1c7c423033a0e3a223c00b043a094a219c2bd09690e8e047839f87b21cca1aac5d9164d0cbe0b984b6850f098c143432b81ce0562194c3e509620a5425b8661088505663e0815902010c6e0cf808a85fb0b6416d825f107d09a60d58a3c84b70f94162825a81130f94161808884b7048414b4241895e1c9210bc19d096d069612d83ce822b01041db40f1925e2072065c3db0d1d02163ec87f903da0004065875b010a0a743e140cb8866060c285889b08d2116c554810701be0e7c01e883b0f4a1ab43b581d90746160c43b4085810a1fe2044c20d0529021613e82630c421a2c15e802305ae11944a2407d8016299c120894080931e4c3fc882d0092022401787930ff215e428b88230eb614b440e83cd01ce09e41b18987062a0c6c04186d708861a9c4a382b30c722d440ee4049905a1e4c3fc81cd0092208c04280cb039a1cb402a827901b601f440e892f0fb2066c13e811481970784065872d085e207449781a481970734042c2c90eb50126416857901961d6c024841f084620743ec88590109012601781e1040a073419540018abe154c2b6856b105a00bc3c987f9009203c43ad8001039a0784164882308460cac102c3e30fee0b92078c56b0ff215b43c98553009201f603e87d8819703c4065407d84fa06a419740018aa6157c416802f0a9215ac3fc8517104615b43ad800106522072000c0e7005e0f3434c888116060c5418d80830d9e110c364894705f20acc13c8001098901262b587f90ada1e4c2af882d0aa600bc2a4807d0a2e208c044875b0086039c2218581062a261c02440898fb209f4044407d8ad61fe42b687930abe20b403e82b90fb10696064819581861caa03ec7d90eb6154c2b687930ad61fe42af882d0a9201f4042c75b03c2078c0e6802f04f209d406d80e7054e208c2bb80850fee1caa042c1cd07c6162404287c3137a11f4223808b033e0352042cafd04de049414b407d8aa6157c4168859009314b440e402384c6207416b82fd0046066c0628403034a1ca40ca826d042e0a4c424862b0265)) (q (ReplayFast.packedGroup 6 0x127c54686fa803f00b405c800f08521f0c156895f0c3a0fe400f40b98eb6068c2af800f005a10a40e480cb09e216fc41d838501fa0ad4203859d04c608a410885290e56166c05c40fd928e11b441140cb801e068c0168263077e09042e38277056a0acc0698279039a07240e0820103ba00cc0c080fc805b00b455e802d004b01b40d48263053a124c1848025152d00b606587d904c61d6c0fa802d01a611a42488067153d065654f85ca81a7031c067872a805b068c2af826301a611e423f87f9005a27dc10a81c9038208a40ca81d881a7003c0d1855f04c61fe40bd81c9038200b406981d900de170c1e981ef0566104c2d38947153a0eac411848f083a13920ecc17b001a00f40ee40d382f220fc08381010462034a016c00f034600b41e481cd0392076c0ec8b1d001907d6148800e81970a8c065880b037e171c29a40cb819606fc2e381a3053e003c30882a30abe169429280c7019e0b8c17281ef0a9e19940ac41bf8346003c2af85a50c2213c42df8ab503ea267a065c00f0c22068c151829f0b4a157c3a380cb083a20ac0f7832a8197003c30881a30b4a157c28d8455053e1ecc1618747054601140e481ef0196091c03f806512ca1394063848f02b212fc43f863d01c607040f085b703ba06fc01e83b9142d032e00d80c7017a056449980e7019620aa161c00f0c22068c49c838310550a8615087ae857f266c25d841081ff003c30c861d01fd0ac6045820d05250a463e182ad0522007a0eec67f0a860d1435181dd116d0a863ac82910fa1092e12584c083d315dc2628517049e13020efc0df15f1075e30e85ee82eb0c7c156887911b20d7c2a5416f85be0b640cf836e828306f40e18408816304543d9406182fe061c2648174801f068c0e2800e8033050c149400f8346006400780610b4a157c14f81ef0392070444d8407023a061c1dd8a8b0162041208ec39d03ad03be0ef826703d20ea2030c1a3038a0182050c1d511f609e40ae83a10759018600782a3001e028403080ef023a1d0c13188ab01f70af407d82d6823b0a7c0cd806d0f161ee415e849281df003c03080ef02071a0c3a940fb857a0502077c0a104fa1142030c1a3001e257400c401d82e60b6a007c1a3038a01840d18019003a02843c980610eb6003c13182b0801f028413e8263001e1062030c1a3038a068c08e801905421d6c01a81c901de05bc1da81c9113603ec081827904ee29dc11c806081f7070407380df151a0d1437d86cf06320c7407d833882df1fe4120827904ee08e4080818702dd03be0d182a10eb600640e480a1006a1e4c13184f110760afc193802d038203bc0c3839d02062c7c13c42bf89e220ec0e3c1c9038203bc0c381c6832b16740f740ef8202037c1ce884d08760eec261859e8063110c018849501dd047605080190346065440e811d0eb6071400c801d034504760e2879304c60474158c29d152e0af4249872908ee14fa08ec4650a9a0474445414988ca00d4445850f119a05240f7839f0749047608e83ec832b00640d1881d05421d6c0e28194854302840d184df0223066c24982a702e609d40e68110852b0a9c3f881728483036c07382d51045085e0c8831a840f0f9421941e982e6064416d41df85b20b7c0cf817283af1afc13b4013802626aa0e3c39d02df226c0b741ab87d60194116822f0b32097423e84bc834b1b5413785008333110c1f08481063e106a00ec55f003906562af81d6826b0fd40ca4133845e08a402f8065069607a2050c01909d6068c3ec88a7026a069440580a103da0f9c09984670f92169430a80f90abe09fc0f781c9033213c428882f70c2616e4103419981f2110c1df81990cde1f420ccc3e503da251c16482a7039a12d405185b702a6101a099c5a50c2a157c53585a300420bdc09983b1030e05fc0bac1df0bcd028600c82a307ca0a0c0d180f90b4a157c45383b5046e17742db827f033211542a087d107d612d425e817505860284045828900be094a0ccc3b50b4a18542af84d114d6168c0c3817f0331069600c87cf032f118c27e4135826a1f3c3ec82a300da1d2201bc1ef006d04d64ae87d88267185426885a306ee29aa08ec1c1056104365518244816f129c0e382410a4d029e4ce85568133129c25784d5023900d62af81a28033029c00c8099006a129c13185270cea140a053c019013200d4253826902e5006604c803504fa006405b810d0a0502961f582168033026415e850301320b2c1668173054e006401a827d0eb6068c25389471046067405383c30ff209dc02b80a4810f021c5114019803200d404c80b70542129c09982630ce904ce05b827d021b0f94253833501aa0a540cb85f708ba04ca05bc4a700eb098c29340198032026415e82a0803302642538035057a0b040b982bf034a04341f581ab0e4a068c2af85a50032029c1d584db0bba155c2db80b700ea12f2053c05f09d2120c11783cf0b2e16ca00cc0a7003211541d586330bba183c162410d8e4a0c240d582a700be1c940d185a51156043431984550aae02dc09a8843045d043630b810c834b026415e81a505430a8454b41a5813200d4225846b075e05cc0d582c10e4a0af402f8219090606942ea4219869e155a0e3c4a707ca12dc2fb83288267129c1f28335052a0a4c13781328367156440e4035843212843c981a30132) (ReplayFast.packedGroup 6 0x1e4c0de81c3001904560178309043e0c0c145872b05a60b5413783790e461d2c3ef83371045038617a87f900021d6c01781af01c21e4c2a881c3022a16740168856822b1fe43ad81c504f60ba408a829082b318ac18340e180160c2413182cb0621008617a8611005e0f9c1c1828105460e140d7831b0a920cec2ce81f5069e0a7c1b081ef0a4a0084022865b02b2088c073882a804307bc345833306d610ec283802101c2077219dc1af038a09ec174829f0efe1ecc3a3855103860454020833b077213ea18dc2f507060a8c1c2828f035e0a04017831b03fa0d1c2ce82e906c20d6c14f81ef0666011409f82230efe1d1c01681c309f50cce0f7868b0086141c1da83b704420ccc545886a86b715b41ad4385870a0e321cac0190b610e3617a8383071a1524308802f038a167414f863308aa031c1ca865b0a4a033c384871b01ce29d21cac2810d16141c29280cf076a088421d804303de1c2443586f2871b00bc0fe83858392031c1704383805e0c2410f826305160b2c18882e10546031a188c3090622181c53e84c0840b07640e2400f8fce003a024c205001d007e00f804881c3007c070433f867e003a04fc09f001d0e06271800e865b0cb4007427b84f6003a05ac0b5001d08d611a800e86ff194400742b98572003a1bdc37b001d056e00f815a86ef14f400743739196003a1afc537001d0d3e289800e8487007c1214349899e003a1a3c38d001d0d0e1a4800e8683247c0074307860e003a19cc637001d0cd600f84f286630f04007432b90be003a194c6d9001d0c6e37a800e863319cc00743138fee003a186c72d001d0c261fb800e860b173c007402f805e003a181c539001d0b1e163800e8603151c00742ff8b02003a17cc01f06610bde1b9800e85eb14b400742ef8aea003a173c505001d0b8e1a3800e85bf0c4c007428b8516003a16ec5af001d0b6e559800e85ab2d0400742d38b5a003a166c9b3001d0b2e2ae800e858b215400742c38f9a003a130c261001d0aee56a800e855f13dc007428f89ae003a144c6dd001d094e429800e848f22840074241803e0aba0c6c18d001d08ae00f86ec843f23bc007420d911a003a104c441001d07f628e800e83eb145400741e7860a003a0efc01f05f107661ca800e83930c3400741c78a32003a0e2c51f001d0706290800e837f13fc00741b185fe003a0d1c303001d04be2bc800e81ff16ec2d085dc80f3003c01788cb04f60a3c5a083ff00f2181206fc00f005e1d441b981e88177109c1d7847907ba0c0205bca0700e625cc04dc31d10d61b440c386fb063101ce0e882571665015e15e80b6803f1424007c00f0fb20a8c02b400f86fe003c02b801f00470a8c3c9401f84fa098c02b80ff05460a743e1873d009e0b4c011400f80ae003c151875a801f007c00781a300ae060c0808a950392037c2af88390135015e02b80bb00e6015c3ec801f001e03fc3e7812f0a36079c3a4407380e6015e0d181c503b2068c0e38057001e007c0e480430f2606c40e081bf0f8507060d184f101fe007c00782ad11b2075c0e08b0503bd06fe13180e30922034a0d8c1d90346071c02b800f039206fc3e1858f137a08ec0d886a0837f1e4c2e380d280af003c30881d9003e068c2af85a500ae176c2da865908761132097c1bf025d071e07f881d06fe06fc1bf81c703b1011e1b782bb008d071e07f881d025f007c00780430346157c2d2812f03de071a00cc191033e0ea41b7808b041a006411541db83220ea20ecc0ff03b21d4c341875a825f003c308801f034616941da85db03de16d4110812f0bb907661bf80ff003e003c25c868b050d060606780c70e3d0526033881a80d71a34035884c81ff068c07f8149003d03fe0d181c9003e157c4c98b130302026c07f8870832f023449a41958ee622b20c0c197003d045e02285270173087c1d4404780be155c1448252806b27cc1ce401f8346071400f80b90f16011c3e78045006a013c4094035806a02e400f8753022e011c0d181c9038205160f7844f09f5045e05c801f165a2072057c20911b20ab434a80ae81c7019c0ca40cb95ce1d2205cc0cb0346157c3da8047001e068c23a889e808f011c00f82a31039015e0078aaf0345011e28681a3038a02e43ad81a30abe015c19387b51532008402340cb8346157c46683f3105e286417a809a80af068c02b87f881730dfc28680b903520a7454b8793009f09f4131804e8137068c0e0800f151a0d143f9859f0b7608fc4c785dd01361dca023c1c1008d02e63ec800f003e1f3c2388342810f18a40b6402d84b2045a012c0eb09d900363fc80410aa2003200fc37f003e00941268792804b007c3a1800f0f26068c15181bf0abe009421485a50c2207bc34f832b0f19009600f8743001e1e4c0d185a50afe146c22a82a3053e1dfc012841d0f1a06fc00780b9128e0b242db863b0289009606780c70e1211a410885fb010e288c033822c803f007c0128abc803f007c0fe802c803f038c0d1801f0b4a003c131802d08520a7c28d82a30e8e11540df80b9077e16dc06583bf0d0a181c306833d12c9038e14181a3003e1694007802d0852146c1518455037e0efc2e38525019616dc05cc1a3001e16942af81ef0d0e02e2065c0c7019e0b9c17082e312ca020205cc1a30b4a003c28d827712f2251c06f80e30872)))) (q (q (ReplayFast.packedGroup 6 0xce00480330176021c0408823125e044422d875a810f110c23b8086817707b405d800b0b3a02fc1518465003e000449583b503de061205fc1ed12de044400f875b00020ed421d81ef0bce226c35640bb861207b401783270aee11dc00f80818546085c07240338042207400480bb0612110c010802f00661fd4190800b010216742db866a8067098c010881503da110c01782b90ea6251c4198279039a08e410682ff064a00cc18a833d0b6e29e4082835106ee061c263859d0d5a178a05dc44300420c0c2ce81d904121e0c213848101761fd42b583b5053e17743dc85b7057a053a05dc2e712fe0662047c131060100de091801a8013002401087cf0fb2043430888990b3a0c0a009c2e1038900260048021006e02fc009808f060202ec1fe802106b6037c40e87c30f26264c15689bd022a08fc0e783cb0d32075c11585e081bf00844078993021102ee010830904c609f41bb80bb03fe009c1b3852e811f004c1fe800900420a0c180800b011e20743c980df08ca264c0de83a3071201bc0ca40df8ff2002c3c98571004220740cd80e30d16264c110855101be0dd407f89ef01b21e1c2c1824281ff0a9c0cb836e81bf121c54f89f70192006c0b681250da9023e00580210c22058c3fa878b0ae2176c2da8221076a154407f852a802700240108013006f16740ec82090086146c23187828027008401b80130016023c3ad87c30f26070c46f8892811f203c231829f119a1d1c3bf88df0281004e01b8021001200bc17b857705ce093c047801305dd023e1318377045206c42cc84a8806f0c0400580370eb61fe43c9804111be25b40a0403780160a04151868b0729002e010826301be0dda004c00b0b3a0024010868b006e051c2c88368806f10dc0108131011e04c42ce80f9004204dc40e87c30ff2000414e82870f2608842c7802d006d023e2ce80f9086e0a0c310827d06b6049c40e87f90f2608841da8551005a023c2ee8037806e2c4453041278b3a184431982a308aa066c111400b8042002c05fc14706d20a7c0b185c881770ae405d400b801210dc1b8836507c202fc05d800b022b103c1fe835b02121e4c3fc87c3137a236443c80db091e106c18a81f11201042601086110b6a04dc2d0829f0efe1ecc11085510a5502ee010830904c609f41bb8941061d002e1f0840f001210dc010802f050602ec00582a3103a1e4c2a883a2801718ac06484968013008400484550016167428d881d0eb624b40ab88230b3a04c400087f903de10ec1da821b024d002e00484550042002c084807703650426010800b0012111422a8371081e02ec05f8435057e0c541ad8077103a1d6c3e187930ff221cc56d889280ef0144407400b804200240a8801906060a0434585b0801300242ce802100ee0f840988109086a18ac00540778b3a01dc08a8165026e0da20b2c129044605660cf819106de0ac2084c0090b3a00841f08109026210d4005c00b026f184444c8812826300bc17b81e8823b0084017830903d20b12084c3e1081e1a2c010802f0c0a0c1c38c811d05020bbc21a8109075205bc02ec2a30eb601743c9411d80520a2a005c7350f850026004862b06020084017800b038904561518b630a150426259816b0829002e1b88365004e0c3c117822d0016097c10e40df804e08ba05fc02f05ee15dc173824f005e0bdc260857681770dc4010802f0612098c1bb822f0452009c125857680130d94181800900ee08cc18083030502008434580bf072a02a405d819100ca07ea05fc2a300bb24843fc400986060a041b2802f081e0f8430283010d16017405d800904e102ee0178021061e071205bc417017e148a02ec3e10b620e5438c805d026e05940e5408783c60c12018c48505ee00c200ec1a9094e09f4134801c80f30314395404383b208244fb4021810e010c01087c3053a01b2010c08700421f642218043005e01e41f282bd09de0f9c1bc8402816b0f741bc8159019a0db2058c4a707ca0af417d4087849a010e02180b1010e1f6425380b501760a7414087c3057a0bf2058c0870eb6010c17a87f9088600041da80b10f26221c02080b68183129c0774087810e00840608aa30042021c04f80c1854602d205dc4a7088600bc184821f022a109c1ee80bb08f20ebc38c84b708a60b040608130816b129c17a8443005e012c077810905020c84184821f0516031c04181e105c102c618180b50515027e40583f50a69021e01082f5088600bc151829f0d06033c063808706b6027c44d80b101be0b0c0fa82e107e2125410940df838a0b7c2ce87050e1207bc21d821a8163109c1b681af08d21dfc3d98041038601cc46f811c813f07f408a82e90392109c1ee86050e321d1c058877e810f0bd4221802f0612087c181828b018e0454170842708d21c9c3d983b50169008601087d9049a010e01080430e921f6417a82a1054614d4147853280871f641518043048a1f44181828b081e037c3e483b50ad602d2010c02103ba09ec036842b005e0f9c06680c5058e100c19f829d0f862a7c108826d09de1ddc0dd407980f227dc161820480f300bc08a8209013e0714043872b041209bc03c427b8086208c21083db081e0f9c06f87350f860314201828f153e0c1a0eec24d004104560fe82cb05850386094801a804300843ad82f501c2034c14e87c3022a) (q (ReplayFast.packedGroup 6 0xd453a400b800600040178021103a1f6400f87f903da15ac14e800b0f86167402181ef086e00c43ad81a9009d00c62b5817b080e16ec01883f311d20bac4db8033807a27c2018c46f027616f43b5401f83da0c9c00f402f8546000a00ac83f0161001638180370fe5000e00080150006001401787d906b61e0401087cf0f92032c0e18041037a05141a6896d0cf500be3c082f7004200bc1c78ae70f9e1d241aa87d0800b000c00a8001008a129c2218021016203bc14080050062044c004403188f6120c16780510f050016017849507e208240024009808a129c2738045094e12bc10c83a902e6149a002c1b90061000e00a80210002002400187cf0fb21f243c086110ae20014573807b0e920954020835503ee2424509896d15c209cc37d89c8800b05e4101891d0e91000e00a80010012000c01987930ff2154400287c3055a26f443c823f039e276c0e183d1015d0016022828301c600143ad808f06320b3a002c041038606f44b6800480670114010861100a201ec1ad825504ce0ea40a9829f01721ecc3bf80a90aa203e4013882b079a17bc019805b037a020c1154027884a12b40798059044d000e0008009002a008440e878b0fea18442b8880f004e000c01f835d06ae168411f851b005a11cc3788772807f070c07c85710aa201ac15a805b037a00fa035c1c301f215c42a8827504ee073c076803f00b5000e07c85710aa218440108815084a103c05181c301760ad402d803f000601aa01fc5710c220084115884d0bde02b41eb8073066a1dac01f828480b719f434b8543031600fc1dc8259005a02742d4805a8177260406485fb07c611a417240a38c220d742d085bb047e00b443782b5025501ce1ba881b08d2032439040278f1601141408753038606f405d8026806f073c2b7877304e900ce178888080130054010800100661f3c40580090fa201cc0654033802a00840008033006e207405187c3055a05d446c8879047e208c20089da8147008440e80450012208c58b808f81c6032407080c30e5608441a4403785ee10bc051808f008a0084407807b0752014412a829f0efe1eec2b680df03b2082411280371145037e1e68611005e070414482e90ae60fcc247863111ca1392051c04501460366028807b0173099c1b780b8817f0cb439040a380420c0400bc1d90412005c3c140838b4216ec2ef4033800200540108281006620743ad8793010606343e14083864e002459388228067011401080330106021e02880a91309020e17b80828067011401085b1001200cc03d805105a100ce0228753102a251c153802785ae0ea405c812108f6120c2558292802b000400a803301461f644058087036e008401387ce8147000401984a7050e00cc00a800100ae129c04381b70042098c06a800b058205cc0ec820900be0f3c22384a908f6029a019c015000200cc0518203101600843e787d9004f09ac01340a3804200cc3e78015061200043ec827f04d6202c0138193036e078c0514027804201ec12e81210036009c112837680670054019827d06120084017826312820b12019c0330612000405f875b0f860ab401789471046103c09640bf808a008407288128067000400a803281770a9c1b782770c7e023411d839c80df16ec4374033808a0084131800b03b2082400b803300850056000806f0176202c01083f5002a1f6418480498f9e1f44129892d079a136200ac443005e067418f8049002902ee000806f010e06dc029c4a704c601d4029817280df000403787d903f202ec2e381ac817700843e7802f0e9201cc3e88313023a0c0a037c001008a02fc03780ba817f0114184827d085e015404a80c910061b6a05dc30901060c9c0f680e5003d020e010802f0f721d4c1568947102a103c18f857a80e7039c1b18947093a042a037c001064e01140f680210606098c0ec8209003e005c019c07b0f05005e23d8164801300bc17b82ef0aee0b9c23481e515f9000600080210f9e00bc3ec810d061207f40e382e90b3a118c4c48898800300cc00480830f2600043fc8021103a0ed400b892f08ca2a244c9817d1255005e1da8021103a005c49584cb07b224b42b8807300de02ec1ae831d0da6128a00bc3b5004220742b8845708c203641e683550eb6032409a87c31222005c05f40d9804220742308457076a15c4039875b019204d43e18911002e0d641f480bf817e090c2c285870bdd02fe27a83990bb9005e1ec82ab02aa2962000c021103a005c411892f0f26008440e8017104624b4010881d10460d543ad800105ee0c9c23080c9026a1f0c4888881038606f417481df01ea070436383d90b3a13d4338401785ee00bc177857705ce12540e6827901b606640218017013706c40e04083801200cc04182a3053e02fc1c5805108c61dfc3c282bd125605e404d40bf85460a7c1c5877f07ea0bbc1c8409b817201ea041c009004200cc3c580830fea02fc2ec809a817f0084039809b8ea6008415180c901360fd40618720813700844094073876a01044438a0700e6026a041c03300120bdc010878b0546110c05f80830ea6008406480c3053e1c841fa87b88107008440a802f038620cc16487ed039a020c18a8351107a0f641ea8666817f008417783f5101d01be05d831d0dae1b4434d816900de062205dc96305e6074412b840501b1) (ReplayFast.packedGroup 6 0x8243cf836102c9006e277822f00c601943824015800203740164009800216fc345801500120bb4001800b050d002600080090d160054151819b050e0ef40104015800200242df8553002a0ed42f2801b077a08841e986ac8037025c04988b1020e1d6a00ac0030ff2058c422400b80160002004c009002a0004151803e802b000400a80f90012000c2aa806d103a1fd43c588fb03aa001c08c863b056a0acc2e2845908ce0244561876a802b002400a800300b90056000868b0b7e0a041768ab5054e03540ed82d880130024000881d054618444078263000a047c34589c0801300540368009002b0004001800b85460212004c0010d16000c13180090ff229944af859d00161f0a004c00104c616fc2a981ed156a2afc153849901aa085c11884070b3a052c1174005842e05640a18560800700040188025002a006c0048041103a001400188230f260bb41e685b907de24b41be845f0bc20e4c5b7404186f60cc411a804306e601e2018c001004a00540204025802a006c0048025005f0a7425387c307ca0af405288230eb610340bc893c804b000400a875b0b7e0bb40008009002a154c14e85bf000204bc0f687c3001200c4131802502f6007c2ce82db045200bc034401f83de101a001c001003606a42178009025e09f400140058036129c0d4842f001206741f584e7108e00144dd400380aa01f4001401b802a011c411800901e200540238823003600241868793009a115400f8001061a1e4c1768b6f11f608ec0ae80eb053a0e1a00fc01f0001013621681a3065203341bf82df07fd011e00d801500020c9c0048047103a119415c87930ab607540e181bd0d01011e00483e703460dec0628403008e0fac14e87c3016a0b7a023c001061a00fa00dc01b002a1d6c411893f0011006e00a80090eb60ff4023801b05f22072023c0010f260bb45b7823b0386237c33b401b8012098422a841f07b61d6c0c18a250be60caa00ac2a30011003600d8065164500260048001001a005415c8793009a0bb42db8001094e011406e88fb0f860a9c023808e809b000400a8041857200fe1de87928013003400a8041085e011401f804d00a20364004404d800201b401f84a7000e16dc06e88fb0f720a9c08b8047813212c2020c001085e011415c806d0f160364028877f12be002201fc3bd0001005600a800d007e00f6000803d0f2500fe000804500a6257c3e180e3004900560068015000207b401ec281077a030200ac00d002900ee010878a802b011400c801501b203940434015803200543c54019834610a402582350a8a0fea00ac001008a154c02986110b7e2ad431e8161002a167435240158062098c09782290382068c40784ab08f60052006c001001a006415c803b0f260bb447d8b6f047605741de85b901ba0adc35d86c3037a1ec41c4403b80320ae40cd838b004303644c2401980020ae4036878b0ab623ec5b7800701ba0ef411e815d0f720fd435f808d09ea02242ce860104de02fa006c0010032003401d810f00421e4a01dc12f006200ec3ad803d059627da01ec001086e1f0c131812f03da00f42a9895f113600fc000842704520a24117820b0cc2017c04581730916053a01ec001086e1f0c09781ed0aa6257c44d803d007f16740f7887708761ab201ec001084e0dc411481c10512087433082e90492053c4408481104500ee000832708c60a7c07280810e8e05e4118814d099a1c9c475899310da0aa450783d911c601c201bc15d0d7d0066000800d064e00643ad80e3004a1e4c17681c3037a170444d88df04810096000812f04c600c42488561153e07ac1008827009a0e9c3954019801a118c06c89a500310036006881d101e000440e8753050600b43c5812f04c600c440d801508aa121c22480250c020a6c3d4802f8696209a012c001025e0c4c0e387190b3a146c26940158062206c01285f30c0200bc00a4031825e076404d402f8252059414b8019008d00b6000855b038606f40ea800711f62dbc45b823b02ba0e741a2884d0076061c35d81f70e72171415b4025825e0b2c0fe81c7036205943c1402181ba1f0a00fc1d314410036000800d03460c9c00f875b0f260754164834306c20b7c069401f800200340d1829f003e0b7c166843706c216740b2877f077a028200fc1810002033c0638709038606f453a88fb11be001c11e839c802b17e430081bf0d6d003619c812f0346091c1af82cb038217cc2fc86010d6e0d840b280cf01a6031c14f887e8017038c1174005894e109c1d781a7065d000e04a80d68003000400180050546110c551829d094e1f0c00a8477040d001600180210002002c151881d0fb21e4c00f87f90ada070c0de8551001a1d6c0d48031000a208c1e6892d0d32117c01a802d004a00ba01ac2430c32059a002c1c307fa109401a882f11d22a241f988cd0df60bac0378004806b06f40e1856d08aa117c2378035005a00bc01b84e5091e1b1415a80e9047e001201bc3ab00fe0e6c2f34035848618642c1858510de05c457086fa80631fe42a8856d0b3a010c016802f01b600944118425094a0f84347402f84ee1dcc2c5838907a204e4059401f864e0a8c010881d0f261f642b681c3037a154400f875b035210bc180859d0262208c1e6892d01ea115409e848f07b213941d589cd04820964545809c803f))) (q (q (ReplayFast.packedGroup 5 0x2c00080450b7e098c07286110aa6000c00f859d0b4216a411784310bc2019c365813f062e0ee40ad401581ce2b2a004c001000a00240d480150f1a257c02787ba802b00040d48015002f1e4c4af804f0f8500561518001084a06a400a879309260a9c236401580da06a4001800f0f1601ec13380270751003e000818f0925002600480010b7e208c3088ab50c7a0584151800110462ad4153878d04c6154c2df895f003e1eec2ce822f0452003c03382150c561f72004c0090046000400480050aa616fc001801505461fe43ad881d02f6007c01980170bd6186c34c8034802f00042df863d023e25dc159812a802b00041318009000a154c2df8003005610741ed833f05461d6c14e87c3153e03f4159817b054e101c277859d045e018c39582bb0a45002600080050b7e011400a87930c2218f4247803b008a000c20e83db0096002419f84e504ce0f1a00ac0010b7e000c13180090016207423a863d023e10fc0b0849f0df21ad44af82a48017000413180450c2201ec08f82a7101e005c0078149045d0026000802b083a0f6c025833f06a606d41578b95094a13742f880f6800b00040048003000a002c008801500360a8c010401b80020bb43c985c10035008600083b5004200b200dc01b000100b64c280258336036422840158002154c00187f90f0a0a8c00380dd16de23ec2e087b302ba1afc04684f50112167430081c68017000c005811080270a8c0884005801200141408013076a009400a89210045009600087430043286c00dc1d501ba2dbc47d856f006d00560008553000a004c00a82ed0f2617040ea8b6f038606f42d5401580360af400a8984803700041da85530a7600543c6829f07d61dfc1f280fb04aa0ea42f2847d04b5004e00187f90e9a00543c240058006002c131800500261d6c010822f0036017c0b940218b3a25bc081401b86161d1c1f2800e802700041da826303da154c001801b02e602340cf805f045e16740ec85e7046e004c1e286ad015605fc0af8860803700041da82630aa6006c29d882307d600842ce80430bba109c240825a804300041f5822f0452017c033866100420f7c0a74021890211f410789f6803700041da826303da154c14f853b00361eec1f580210b3a076410485dd0026228c2db848f084e053a010c00107d608bc114805f00ce1984010814f07e2109c4514021890211f410788a2803700041da81ed0aa60f94007859d091a07bc2ee85b70026123c1ec814f0d5a17dc0468088802700041da855314b20184265400f89de098c117806300ca003c009400580061fe414f87b3057a098c00183e5000a03643fa801b03b2) (ReplayFast.packedGroup 4 0x43ec8005077a1e02002c001000607b400287cf0e92154c2df8611076618f450089e30016007c31885a1125a1632002c00500060912002c0030e92003c00c8005000216fc0018001000e00543e8400f80061d2400481ed0017000430885b50b7e154c31e84990bb6047c159801f0b4215a43b581870c621342004c0030fb1001e001841d03e500163e480038002001400581a90012129c001802b000e004c008800f033a0fac2128411151e211c2ff85fb07c21adc0e385930af9003e253800300021fe41768793104616dc0ea800e80270014004801d0015001e002800b001200040098007054e0af447d8984800f004c15180010aa606a4253852700da09541d484af096216dc00385e5004a0eac03b84e8801f000413a8b67054e17b40bb84b08017003c002800b001200ba007c0050012000c005875b0ff2003c3e189fd002e129c03a803c802f00041538173052a09d4046811b1551002e151800a801f001402b82810519002e0008005008a000c00484a7005603bc140840d01aa039415388ab053e1ee44a385650f75002600083bd000a002400580010352005c00085530b7e000c308800f05321e12005c001000600242df800b0f0a00543a1400b8002000c00485bf00161d6c00a87f88017002400282a3000218444cf849d0936)) (q (ReplayFast.packedGroup 3 0x1f3c3ec829f0f5e002c3e4802b001e000400180050112180c3e7848904d61d244c587d107d6094405b84e1083602f4006400f80061f640d0826500f5002e00183e509f2000c09787d907020122004c003013d001e00180010aa61d2400280070f9e00240c1892f107211944958993020200e40688b148013000c1228003000e1f3c00280030fb2118c47582e310161674044805f04ca08ba003c0090006091400180070fb213ac00180010f921d242a9800504fe0a7c29d87af0fa20f941f5800b0646120423e82dd04ba04ca005c3f507ca08240d581a480130a8c004400580120a8c002400780060ce429a40058006) (ReplayFast.packedGroup 2 0xc573800315460004001800b0f02001c3a480050fb200243e7826b053e1ebc00780890342155c00680a70252004401482dd0381003e00085530c020d040e181bd02890036001826b0342017c1e18557014e04a40f382dd072e0c64462400b8006000400280070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474648 : (runProg 6 (evenMask 217) (s2474648,get4 s2474648 0) p2474648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h22 h26 h27 h28 h32 h33 h44 h56 h58 h60 h64 h74 h94 h122 h126 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u30 := (R (R (R (R u26 (R (R Z1311 u10 10) u25 25) 26) u28 28) u58 58) u154 154)
  have u18 := (R (R (R (R u26 (R (R Z1312 u10 10) u25 25) 26) u28 28) u58 58) u154 154)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2474648 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4117,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1019 u82 82),Z2183,(R u121 Z2943 121)⟩,⟨(R u71 Z327 71),(R (R (R Z1444 u90 90) u91 91) u124 124),Z2368,Z3384⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z1751,(R u121 Z2523 121),Z3757⟩,⟨Z769,(R u37 Z1913 37),Z2700,(R Z3984 u32 32)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4141,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,Z1106,Z2253,(R u57 Z3124 57)⟩,⟨(R u71 Z365 71),(R u30 Z1510 30),Z2406,Z3500⟩,⟨Z628,Z1813,(R (R Z2593 u82 82) u122 122),Z3898⟩,⟨Z799,(R u37 (R u7 Z1974 7) 37),(R u56 Z2755 56),(R Z4008 u22 22)⟩⟩,⟨⟨Z161,(R u71 Z1161 71),(R Z2299 u173 173),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z430 65),Z1589,Z2435,Z3611⟩,⟨(R u74 Z679 74),Z1858,Z2643,Z3939⟩,⟨(R u26 (R u18 Z873 18) 26),Z2052,(R u56 Z2813 56),Z4060⟩⟩,⟨⟨Z288,Z1213,Z2340,Z3317⟩,⟨Z497,(R u101 (R u65 Z1692 65) 101),Z2480,Z3668⟩,⟨(R u7 Z725 7),(R u101 Z1889 101),(R u56 Z2659 56),(R Z3961 u22 22)⟩,⟨Z947,(R u121 Z2102 121),(R (R u56 Z2882 56) u184 184),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4122,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1046 u5 5) u22 22),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3037 121)⟩,⟨(R u71 Z332 71),Z1487,(R Z2378 u126 126),Z3390⟩,⟨(R u74 Z573 74),Z1756,Z2541,Z3773⟩,⟨(R Z779 u32 32),(R u101 Z1935 101),(R u37 Z2710 37),Z3989⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4152,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R (R Z1124 u82 82) u94 94),Z2260,(R u121 Z3149 121)⟩,⟨(R u71 Z370 71),(R u27 Z1564 27),Z2412,Z3519⟩,⟨Z635,Z1819,Z2606,(R Z3910 u32 32)⟩,⟨Z803,(R u101 (R u71 Z2000 71) 101),(R u56 Z2767 56),(R Z4012 u22 22)⟩⟩,⟨⟨Z179,(R u71 Z1169 71),(R u101 Z2311 101),Z3256⟩,⟨(R u74 Z477 74),(R Z1605 u91 91),Z2450,Z3633⟩,⟨Z687,Z1865,Z2647,(R Z3945 u32 32)⟩,⟨(R u26 (R u18 Z884 18) 26),(R Z2061 u120 120),Z2824,(R Z4067 u32 32)⟩⟩,⟨⟨(R Z295 u69 69),Z1225,Z2344,Z3321⟩,⟨(R u27 Z505 27),Z1712,Z2485,Z3696⟩,⟨(R u71 Z739 71),(R u101 Z1895 101),Z2663,Z3968⟩,⟨(R Z968 u91 91),Z2122,(R u57 Z2923 57),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4130,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1054,Z2217,(R u57 Z3106 57)⟩,⟨(R u7 Z339 7),Z1493,Z2383,Z3430⟩,⟨(R u74 Z587 74),Z1761,(R (R Z2562 u58 58) u178 178),Z3816⟩,⟨Z787,(R u101 Z1939 101),(R Z2722 u181 181),Z3994⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4160 u126 126),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1129,(R Z2273 u124 124),(R u30 Z3178 30)⟩,⟨(R u1 Z402 1),Z1569,Z2420,Z3548⟩,⟨(R Z646 u69 69),Z1831,(R (R Z2615 u59 59) u179 179),Z3920⟩,⟨(R u18 (R u1 Z814 1) 18),(R u56 Z2025 56),Z2798,Z4052⟩⟩,⟨⟨Z185,(R u71 Z1175 71),(R u101 Z2322 101),Z3261⟩,⟨(R (R u74 Z487 74) u90 90),Z1641,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3645⟩,⟨(R Z702 u94 94),Z1869,Z2651,Z3950⟩,⟨(R u27 Z922 27),(R u57 Z2074 57),(R Z2855 u120 120),(R Z4071 u32 32)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1282 u90 90) u91 91),Z2348,Z3325⟩,⟨Z523,Z1727,(R u57 Z2490 57),Z3743⟩,⟨(R u71 Z748 71),(R u101 Z1901 101),(R u60 Z2667 60),Z3972⟩,⟨(R u18 Z973 18),(R (R (R Z2142 u10 10) u58 58) u170 170),(R u121 Z2935 121),Z4103⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4134,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1067,Z2221,(R u57 Z3116 57)⟩,⟨(R u7 Z343 7),(R Z1497 u94 94),Z2392,Z3472⟩,⟨(R Z620 u5 5),(R (R Z1787 u3 3) u33 33),(R (R Z2589 u82 82) u122 122),Z3854⟩,⟨Z795,Z1958,(R u101 Z2742 101),(R Z4004 u22 22)⟩⟩,⟨⟨Z157,(R u7 Z1146 7),(R u37 Z2278 37),Z3227⟩,⟨(R u74 (R u65 Z421 65) 74),Z1581,Z2430,Z3604⟩,⟨(R u30 Z662 30),(R (R Z1843 u44 44) u164 164),Z2625,Z3928⟩,⟨(R u65 Z849 65),(R u56 Z2030 56),(R u56 Z2807 56),Z4056⟩⟩,⟨⟨Z190,(R u56 Z1201 56),Z2332,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨(R (R u74 Z492 74) u90 90),(R Z1654 u94 94),Z2471,Z3661⟩,⟨(R u7 Z714 7),(R u37 Z1879 37),(R u60 Z2655 60),Z3955⟩,⟨(R u27 Z932 27),(R Z2086 u33 33),(R u56 Z2863 56),(R (R Z4077 u32 32) u126 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),Z2356,Z3352⟩,⟨Z546,(R Z1735 u33 33),(R u57 Z2503 57),Z3752⟩,⟨Z758,(R u37 Z1907 37),Z2689,(R Z3978 u126 126)⟩,⟨Z1014,(R u74 Z2158 74),(R u121 Z2939 121),(R Z4112 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4119,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1020 u82 82),Z2185,(R u121 Z2944 121)⟩,⟨(R u71 Z328 71),Z1447,Z2370,Z3385⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z1752,(R u121 Z2525 121),Z3767⟩,⟨Z771,(R u101 Z1932 101),(R u37 Z2703 37),Z3986⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4145 u126 126),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1112,Z2254,(R u121 Z3142 121)⟩,⟨(R u71 Z366 71),(R u30 (R u26 Z1519 26) 30),Z2408,Z3501⟩,⟨Z629,Z1814,Z2594,Z3900⟩,⟨Z800,(R u101 (R u71 Z1988 71) 101),Z2758,(R Z4009 u22 22)⟩⟩,⟨⟨(R Z162 u3 3),(R u71 Z1163 71),(R u101 Z2304 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u74 Z467 74),Z1594,Z2437,Z3612⟩,⟨Z680,Z1861,Z2644,Z3940⟩,⟨(R u26 (R u18 Z878 18) 26),Z2055,(R u56 Z2815 56),(R Z4063 u126 126)⟩⟩,⟨⟨Z289,Z1219,Z2341,Z3318⟩,⟨(R u27 Z499 27),(R u101 (R u65 Z1698 65) 101),Z2482,Z3670⟩,⟨(R Z728 u143 143),(R u101 Z1890 101),(R u56 Z2660 56),Z3964⟩,⟨Z950,(R u121 Z2106 121),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4123,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1050,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1488,(R Z2380 u126 126),Z3424⟩,⟨(R u74 Z575 74),Z1757,Z2547,Z3774⟩,⟨(R Z781 u32 32),(R u101 Z1936 101),(R u37 Z2712 37),Z3990⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4153,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1126 u94 94),Z2262,(R u121 Z3150 121)⟩,⟨Z386,(R u27 Z1565 27),Z2414,Z3524⟩,⟨Z637,Z1822,Z2607,Z3914⟩,⟨Z804,Z2011,Z2770,(R (R Z4015 u22 22) u126 126)⟩⟩,⟨⟨Z181,(R u71 Z1171 71),(R u101 Z2316 101),Z3258⟩,⟨(R u74 Z479 74),Z1637,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3635⟩,⟨(R u74 Z689 74),Z1866,(R u56 Z2648 56),Z3947⟩,⟨(R (R u18 Z887 18) u22 22),Z2064,Z2832,(R Z4068 u32 32)⟩⟩,⟨⟨(R Z296 u69 69),(R Z1233 u120 120),Z2345,Z3322⟩,⟨(R u27 Z509 27),Z1723,Z2486,Z3701⟩,⟨(R u71 Z742 71),(R u101 Z1896 101),(R u60 (R u56 Z2664 56) 60),Z3969⟩,⟨(R Z969 u91 91),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2924 57),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4131,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1056,Z2218,(R u57 Z3110 57)⟩,⟨(R u7 Z340 7),(R Z1494 u94 94),Z2385,Z3445⟩,⟨(R u74 Z588 74),Z1763,Z2573,Z3817⟩,⟨Z788,(R u101 Z1940 101),(R u101 Z2729 101),(R Z3997 u126 126)⟩⟩,⟨⟨⟨Z141,Z4161,Z141,Z141⟩,(R u7 Z1135 7),(R Z2274 u124 124),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z410 u10 10) u25 25) u137 137),(R u27 Z1571 27),Z2421,Z3551⟩,⟨(R Z647 u69 69),(R (R Z1839 u44 44) u164 164),(R (R Z2616 u59 59) u179 179),Z3922⟩,⟨(R u18 (R u1 Z821 1) 18),(R u56 Z2027 56),(R (R Z2800 u120 120) u126 126),Z4053⟩⟩,⟨⟨Z186,Z1177,Z2325,Z3262⟩,⟨(R (R u74 Z489 74) u90 90),Z1642,Z2464,Z3647⟩,⟨Z705,Z1870,(R u60 (R u56 Z2652 56) 60),Z3951⟩,⟨Z924,(R u57 Z2076 57),(R Z2856 u120 120),(R Z4072 u32 32)⟩⟩,⟨⟨(R u7 Z315 7),(R u27 Z1358 27),Z2351,Z3327⟩,⟨Z526,Z1729,(R u57 Z2493 57),Z3745⟩,⟨(R u71 Z749 71),(R u101 (R Z1904 u69 69) 101),Z2676,Z3973⟩,⟨Z976,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R u121 Z2936 121),Z4104⟩⟩⟩,⟨⟨⟨⟨Z35,Z4135,Z35,Z35⟩,(R Z1072 u69 69),Z2222,(R u57 Z3117 57)⟩,⟨(R u7 Z344 7),(R Z1498 u94 94),Z2394,Z3475⟩,⟨(R Z621 u5 5),(R (R Z1788 u3 3) u33 33),(R Z2590 u82 82),Z3866⟩,⟨Z796,(R u37 (R u7 Z1962 7) 37),Z2748,(R Z4005 u22 22)⟩⟩,⟨⟨Z158,(R u7 Z1148 7),(R u37 Z2281 37),Z3231⟩,⟨(R u74 (R u65 Z422 65) 74),Z1582,Z2432,Z3608⟩,⟨(R u30 Z668 30),(R (R Z1844 u44 44) u164 164),Z2626,Z3930⟩,⟨(R Z859 u82 82),(R u56 Z2031 56),(R u56 Z2808 56),Z4057⟩⟩,⟨⟨(R (R Z272 u5 5) u22 22),(R (R Z1203 u22 22) u32 32),Z2333,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨Z493,(R Z1655 u94 94),Z2472,Z3663⟩,⟨(R u7 Z716 7),(R u37 Z1880 37),(R u60 Z2656 60),(R Z3958 u126 126)⟩,⟨(R u27 Z935 27),(R u121 Z2093 121),(R u56 Z2875 56),(R Z4078 u32 32)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2359,Z3359⟩,⟨Z551,(R Z1737 u33 33),(R Z2511 u33 33),Z3753⟩,⟨Z759,(R u37 Z1908 37),(R (R Z2694 u120 120) u124 124),Z3979⟩,⟨Z1016,(R Z2164 u122 122),(R u121 Z2940 121),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4120,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R Z1022 u82 82),Z2188,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u71 Z330 71),(R u30 Z1450 30),Z2373,Z3386⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1754,(R u121 Z2529 121),Z3769⟩,⟨Z773,(R u101 Z1933 101),(R u37 Z2706 37),Z3987⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4148,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1118,Z2256,(R u121 Z3143 121)⟩,⟨(R u71 Z368 71),(R (R u30 (R Z1524 u22 22) 30) u32 32),Z2409,Z3505⟩,⟨Z631,Z1817,Z2600,(R Z3902 u22 22)⟩,⟨Z801,(R u101 (R u71 Z1997 71) 101),(R u56 Z2764 56),(R Z4010 u22 22)⟩⟩,⟨⟨(R Z163 u3 3),(R u71 Z1165 71),(R u101 Z2307 101),Z3245⟩,⟨(R u74 Z470 74),Z1595,Z2439,Z3613⟩,⟨(R u74 Z683 74),Z1862,Z2645,(R Z3941 u22 22)⟩,⟨(R u26 (R u18 Z879 18) 26),(R Z2058 u120 120),Z2817,Z4064⟩⟩,⟨⟨Z290,Z1220,Z2342,Z3319⟩,⟨Z500,(R u101 (R u65 Z1703 65) 101),Z2483,Z3689⟩,⟨(R u71 Z733 71),(R u101 Z1891 101),(R u60 Z2661 60),(R Z3965 u32 32)⟩,⟨Z956,(R u121 Z2109 121),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4128 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1051,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3050 u91 91) u124 124)⟩,⟨Z334,Z1489,(R Z2381 u126 126),Z3425⟩,⟨Z580,Z1758,(R u18 Z2551 18),Z3810⟩,⟨(R Z782 u32 32),(R u101 Z1937 101),(R u37 Z2714 37),Z3991⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4156 u126 126),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1127 u82 82) u94 94),Z2264,(R u30 Z3167 30)⟩,⟨Z387,(R u27 Z1566 27),Z2415,Z3545⟩,⟨Z641,Z1825,Z2610,Z3916⟩,⟨Z806,Z2022,(R Z2778 u22 22),(R Z4016 u22 22)⟩⟩,⟨⟨Z183,(R u71 Z1172 71),(R u101 Z2317 101),Z3259⟩,⟨(R u74 Z481 74),Z1638,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3641⟩,⟨(R u74 Z691 74),Z1867,(R u60 Z2649 60),Z3948⟩,⟨Z917,(R u57 Z2067 57),Z2843,(R Z4069 u32 32)⟩⟩,⟨⟨(R u7 Z304 7),(R u121 Z1279 121),Z2346,Z3323⟩,⟨(R u27 Z512 27),Z1724,Z2487,Z3703⟩,⟨(R u71 Z745 71),(R u101 Z1898 101),(R u60 (R u56 Z2665 56) 60),Z3970⟩,⟨Z970,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u57 Z2926 57),(R Z4100 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4132,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1058,Z2219,(R u57 Z3111 57)⟩,⟨(R u7 Z341 7),(R Z1495 u94 94),Z2388,Z3469⟩,⟨Z597,Z1765,Z2579,Z3821⟩,⟨Z790,(R u101 Z1941 101),(R u101 Z2732 101),(R Z4001 u22 22)⟩⟩,⟨⟨⟨Z155,(R Z4167 u126 126),Z155,Z155⟩,(R u7 Z1137 7),(R Z2275 u124 124),Z3211⟩,⟨(R u74 (R u65 Z415 65) 74),(R u27 Z1572 27),Z2424,Z3599⟩,⟨(R Z651 u69 69),(R (R Z1840 u44 44) u164 164),(R (R Z2618 u59 59) u179 179),Z3924⟩,⟨(R u1 Z823 1),(R u56 Z2028 56),(R (R Z2803 u120 120) u126 126),Z4054⟩⟩,⟨⟨Z187,Z1182,Z2329,Z3263⟩,⟨(R (R u74 Z490 74) u90 90),Z1650,Z2465,Z3649⟩,⟨(R u7 Z710 7),(R u37 Z1873 37),(R u56 Z2653 56),Z3952⟩,⟨(R u27 Z926 27),(R u57 Z2080 57),(R Z2857 u120 120),(R Z4073 u32 32)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),Z2353,Z3328⟩,⟨(R Z540 u91 91),Z1732,(R u57 Z2497 57),Z3746⟩,⟨(R u71 Z751 71),Z1905,Z2677,Z3974⟩,⟨(R u18 Z982 18),(R u74 Z2152 74),(R u121 Z2937 121),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4138 u126 126),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,(R Z1075 u69 69),Z2250,(R u57 Z3118 57)⟩,⟨(R Z360 u136 136),(R u30 (R u26 Z1506 26) 30),Z2401,Z3488⟩,⟨(R Z625 u5 5),(R (R Z1791 u3 3) u33 33),(R (R Z2591 u82 82) u122 122),Z3868⟩,⟨Z797,(R u37 (R u7 Z1971 7) 37),Z2753,(R Z4006 u22 22)⟩⟩,⟨⟨Z159,(R u7 Z1149 7),(R u37 Z2287 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z424 65),Z1583,Z2433,Z3609⟩,⟨(R u30 Z672 30),Z1848,Z2641,(R Z3936 u126 126)⟩,⟨(R u26 (R u18 Z866 18) 26),Z2033,(R u56 Z2810 56),Z4058⟩⟩,⟨⟨Z285,Z1209,Z2335,(R (R Z3313 u124 124) u126 126)⟩,⟨Z494,(R Z1656 u94 94),Z2475,Z3665⟩,⟨(R u7 Z722 7),(R u37 Z1885 37),Z2657,Z3959⟩,⟨(R Z940 u3 3),(R u121 Z2096 121),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4080⟩⟩,⟨⟨(R u71 Z321 71),Z1437,Z2362,Z3375⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1749,(R u121 Z2516 121),Z3754⟩,⟨Z762,(R u37 Z1910 37),(R (R Z2698 u120 120) u124 124),(R Z3980 u22 22)⟩,⟨(R Z1017 u82 82),Z2170,(R u121 Z2941 121),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4121,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1044 u5 5) u22 22),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3036 121)⟩,⟨(R u71 Z331 71),(R (R Z1473 u25 25) u157 157),(R Z2376 u126 126),Z3388⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z1755,(R u121 Z2532 121),Z3771⟩,⟨Z776,(R u101 Z1934 101),(R u37 Z2708 37),Z3988⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4151 u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1123 u82 82) u94 94),Z2258,(R u121 Z3144 121)⟩,⟨(R u71 Z369 71),Z1553,Z2411,Z3506⟩,⟨Z632,Z1818,Z2601,Z3908⟩,⟨Z802,(R u101 (R u71 Z1999 71) 101),(R u56 Z2765 56),(R Z4011 u22 22)⟩⟩,⟨⟨(R Z164 u3 3),(R u71 Z1167 71),(R u101 Z2310 101),Z3253⟩,⟨(R u74 Z473 74),(R Z1604 u91 91),Z2444,Z3632⟩,⟨(R u74 Z685 74),Z1863,Z2646,Z3944⟩,⟨(R u18 Z880 18),(R Z2060 u120 120),Z2821,(R Z4066 u32 32)⟩⟩,⟨⟨Z293,Z1222,Z2343,Z3320⟩,⟨(R u27 Z503 27),(R u101 (R u65 Z1704 65) 101),Z2484,Z3690⟩,⟨(R u71 Z736 71),(R u101 Z1892 101),(R u60 Z2662 60),Z3967⟩,⟨(R Z964 u91 91),Z2117,(R (R (R u56 Z2885 56) u64 64) u184 184),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4129 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1053,Z2202,Z3105⟩,⟨(R u7 Z338 7),Z1490,Z2382,Z3427⟩,⟨(R u74 Z586 74),Z1760,(R u18 Z2560 18),Z3811⟩,⟨Z785,(R u101 Z1938 101),(R u37 Z2716 37),Z3993⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4157,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1128 u82 82) u94 94),Z2267,(R u30 Z3168 30)⟩,⟨(R u1 Z398 1),Z1568,Z2418,Z3546⟩,⟨Z644,Z1830,Z2613,Z3919⟩,⟨Z811,(R u56 Z2023 56),Z2786,(R Z4050 u32 32)⟩⟩,⟨⟨Z184,(R u71 Z1174 71),(R u101 Z2320 101),Z3260⟩,⟨(R u74 Z484 74),Z1639,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3644⟩,⟨(R u74 Z696 74),Z1868,Z2650,Z3949⟩,⟨(R u27 Z919 27),(R u57 Z2070 57),Z2850,(R Z4070 u32 32)⟩⟩,⟨⟨(R u7 Z305 7),(R u121 Z1280 121),Z2347,Z3324⟩,⟨(R Z515 u3 3),Z1726,Z2488,Z3706⟩,⟨(R u71 Z746 71),(R u101 Z1899 101),(R u56 Z2666 56),Z3971⟩,⟨(R u18 Z971 18),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u185 185),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4133,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1060,Z2220,(R u57 Z3112 57)⟩,⟨(R u7 Z342 7),(R Z1496 u94 94),Z2389,Z3471⟩,⟨Z599,Z1773,(R Z2588 u122 122),Z3823⟩,⟨Z794,Z1957,(R u101 Z2736 101),(R (R Z4002 u22 22) u32 32)⟩⟩,⟨⟨Z156,(R u7 Z1139 7),Z2276,Z3226⟩,⟨(R u74 (R u65 Z418 65) 74),(R Z1577 u32 32),Z2427,Z3603⟩,⟨Z652,(R (R Z1842 u44 44) u164 164),(R (R Z2619 u59 59) u179 179),Z3926⟩,⟨(R u1 Z827 1),Z2029,Z2806,Z4055⟩⟩,⟨⟨Z189,(R u56 Z1189 56),Z2330,Z3300⟩,⟨(R (R u74 Z491 74) u90 90),(R Z1653 u94 94),Z2469,Z3651⟩,⟨(R u7 Z713 7),(R u37 Z1876 37),(R u56 Z2654 56),Z3954⟩,⟨(R u27 Z928 27),(R u57 Z2083 57),(R u56 Z2862 56),(R Z4074 u32 32)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),Z2354,Z3351⟩,⟨(R Z543 u91 91),(R Z1734 u33 33),(R u57 Z2499 57),Z3750⟩,⟨Z754,(R u37 Z1906 37),Z2683,Z3975⟩,⟨(R (R Z995 u28 28) u148 148),(R u74 Z2156 74),(R u121 Z2938 121),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4139,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1105,Z2251,(R u57 Z3123 57)⟩,⟨(R u71 Z364 71),(R u30 (R u26 Z1507 26) 30),Z2404,Z3496⟩,⟨Z626,Z1799,(R (R Z2592 u82 82) u122 122),Z3896⟩,⟨Z798,(R u37 (R u7 Z1973 7) 37),(R u56 Z2754 56),(R Z4007 u22 22)⟩⟩,⟨⟨Z160,(R u71 Z1158 71),(R u37 Z2291 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z427 65),Z1588,Z2434,Z3610⟩,⟨(R (R Z674 u10 10) u142 142),Z1851,Z2642,Z3938⟩,⟨(R u18 Z868 18),Z2048,(R u56 Z2811 56),Z4059⟩⟩,⟨⟨Z287,Z1210,Z2336,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨(R u27 Z496 27),(R Z1658 u94 94),Z2477,Z3666⟩,⟨(R u7 Z723 7),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u60 (R u56 Z2658 56) 60),Z3960⟩,⟨Z944,(R u121 Z2100 121),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4083⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z1443 u90 90) u91 91) u124 124),Z2366,Z3382⟩,⟨(R (R (R Z568 u10 10) u44 44) u140 140),Z1750,(R u121 Z2519 121),Z3756⟩,⟨Z765,(R u37 Z1911 37),(R (R Z2699 u120 120) u124 124),Z3983⟩,⟨(R Z1018 u82 82),Z2181,(R u121 Z2942 121),Z4116⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474648 ok2474648)
