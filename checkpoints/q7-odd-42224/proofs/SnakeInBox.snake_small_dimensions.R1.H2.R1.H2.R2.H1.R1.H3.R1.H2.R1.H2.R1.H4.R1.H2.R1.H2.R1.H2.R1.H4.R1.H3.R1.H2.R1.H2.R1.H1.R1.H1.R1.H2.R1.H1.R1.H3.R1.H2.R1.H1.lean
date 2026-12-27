import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s1936598 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10201096216) (lf 155653) (lf 155653)) (lf 26940786663433) (lf 12618104422856248672278) (lf 206716307161192)) (node (node (lf 112711552966797) (lf 117659958689846) (lf 112711552966797) (lf 112711552966797)) (lf 97318457376912) (lf 139103053717709) (lf 3522835)) (node (node (lf 84023517546408279781031942) (lf 136353669906516) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 55530505183301) (lf 8707908163813707907236) (lf 3539273)) (node (lf 88521223381137) (lf 1679437) (lf 15772442795) (lf 3457393))) (node (node (node (lf 873787397950718084) (lf 1278019) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118005452542083208) (lf 136903762043093) (lf 17181941996)) (node (node (lf 1187857) (lf 16644522104) (lf 1187857) (lf 1187857)) (lf 101717107859607) (lf 122610245099679) (lf 3326241)) (node (node (lf 153933775577096) (lf 16913465464) (lf 153933775577096) (lf 153933775577096)) (lf 8412670172896167502018) (lf 1071984270166999206) (lf 3539285)) (node (lf 15235113123) (lf 647239) (lf 7449960551) (lf 3219847))) (node (node (node (lf 581639) (lf 13087604776) (lf 581639) (lf 581639)) (lf 130303739125901) (lf 136904298930329) (lf 141304224751841)) (node (node (lf 1812127763) (lf 15436636262) (lf 1812127763) (lf 1812127763)) (lf 104466155389082) (lf 141302345441441) (lf 3375413)) (node (lf 981871590655615122) (lf 40136939708425) (lf 7047258185) (lf 3318163)) (node (lf 125905424130181) (lf 123709085556937) (lf 7449747505) (lf 1409159))) (node (node (node (lf 79790579942186610048679940) (lf 1409103) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819226795) (lf 999920078253867162) (lf 3449251)) (node (node (lf 14295474309) (lf 14362001487) (lf 14295474309) (lf 14295474309)) (lf 516145) (lf 59930162520133) (lf 3473729)) (node (lf 12819095707) (lf 8560262138234951729288) (lf 136904835899593) (lf 3408231)) (node (lf 88859811084653856798556166) (lf 14698569875) (lf 679987) (lf 14362402902)))) (node (node (node (node (lf 548883) (lf 13892780056) (lf 548883) (lf 548883)) (lf 10920940888539839889416) (lf 119311441748119) (lf 141303956185305)) (node (node (lf 385055) (lf 136351656640566) (lf 385055) (lf 385055)) (lf 3691405347) (lf 8265136760400524181660) (lf 3326231)) (node (node (lf 118208171548823) (lf 126458199326806) (lf 118208171548823) (lf 118208171548823)) (lf 55531042021381) (lf 1892455) (lf 3260747)) (node (lf 1008894837821472912) (lf 6241755205) (lf 7315693645) (lf 3359091))) (node (node (node (lf 4630814725) (lf 1695900) (lf 4630814725) (lf 4630814725)) (lf 163830319898658) (lf 123709622509721) (lf 8255299679)) (node (node (lf 5436088337) (lf 1695811) (lf 5436088337) (lf 5436088337)) (lf 104465954168982) (lf 53332690051153) (lf 3211559)) (node (lf 119307280507017) (lf 8412670172895966150788) (lf 1908841) (lf 3473751)) (node (lf 55528088969251) (lf 1695943) (lf 7449927727) (lf 3408255))) (node (node (node (lf 1630343) (lf 116559507521576) (lf 1630343) (lf 1630343)) (lf 1062946280693907620) (lf 9150593986187843240088) (lf 17249009888)) (node (node (lf 1237139) (lf 2064579) (lf 1237139) (lf 1237139)) (lf 104466155389082) (lf 6913040483) (lf 3506485)) (node (lf 10805813389) (lf 12101424440460528091144) (lf 57731139051561) (lf 3440993)) (node (lf 1026915284114751620) (lf 1008921229322190992) (lf 1657385143260282928) (lf 1523847))) (node (node (node (lf 110510650499205) (lf 15033794656) (lf 110510650499205) (lf 110510650499205)) (lf 16040583343) (lf 1567305453124927564) (lf 3178761)) (node (node (lf 1237015) (lf 15301640271) (lf 1237015) (lf 1237015)) (lf 175926021586976) (lf 59930162274341) (lf 3178821)) (node (lf 14966841503) (lf 876621) (lf 1049465172316979368) (lf 3539303)) (node (lf 127004935774371) (lf 186923151433810) (lf 991351) (lf 15301927012)))) (node (node (node (node (lf 1204357) (lf 125354526933016) (lf 1204357) (lf 1204357)) (lf 101716705222823) (lf 122609976533143) (lf 140754200363192)) (node (node (lf 1433745) (lf 13423296584) (lf 1433745) (lf 1433745)) (lf 1499191) (lf 6510338135) (lf 3473689)) (node (node (lf 6715326495144419672198) (lf 126458870415456) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 125907840344261) (lf 108203214755541699262988326) (lf 3211601)) (node (lf 6644080675) (lf 14832771277) (lf 139104127639725) (lf 3375481))) (node (node (node (lf 1155205) (lf 15302099044) (lf 1155205) (lf 1155205)) (lf 129205167038635) (lf 123709622493385) (lf 7986864191)) (node (node (lf 10805715081) (lf 14228676692) (lf 10805715081) (lf 10805715081)) (lf 101717107875993) (lf 1585320401457348640) (lf 3375401)) (node (lf 155033153003538) (lf 98531217785703672605851654) (lf 57731273498665) (lf 3178845)) (node (lf 55528088969221) (lf 53331750395977) (lf 7449927727) (lf 3539327))) (node (node (node (lf 40133315338245) (lf 126455112319016) (lf 40133315338245) (lf 40133315338245)) (lf 1433647) (lf 6241869907) (lf 3227907)) (node (node (lf 14161207443) (lf 117661166649416) (lf 14161207443) (lf 14161207443)) (lf 516143) (lf 15504023779) (lf 3424567)) (node (lf 2214846487) (lf 119310502125765) (lf 66527500509225) (lf 3539297)) (node (lf 56627600613411) (lf 5704933395) (lf 974947) (lf 13422362631))) (node (node (node (lf 110511187435657) (lf 2064556) (lf 110511187435657) (lf 110511187435657)) (lf 401455) (lf 139103053766869) (lf 3326217)) (node (node (lf 30238650343447) (lf 16643981391) (lf 30238650343447) (lf 30238650343447)) (lf 680003) (lf 13134568224772871192612) (lf 3227975)) (node (lf 2214797329) (lf 1794253) (lf 7315742763) (lf 3457387)) (node (lf 127005875298467) (lf 121510599237843) (lf 974951) (lf 16644104312)))) (node (node (node (node (lf 1335431) (lf 11275567144) (lf 1335431) (lf 1335431)) (lf 128105521225897) (lf 999917878962077846) (lf 1007723)) (node (node (lf 1433759) (lf 14362820694) (lf 1433759) (lf 1433759)) (lf 11437512780695877238806) (lf 6376054815) (lf 3178785)) (node (node (lf 18143619768329) (lf 136354743648356) (lf 18143619768329) (lf 18143619768329)) (lf 125907571875973) (lf 128108608413863) (lf 3391829)) (node (lf 11476967587) (lf 15906611405) (lf 139104127393965) (lf 3473785))) (node (node (node (lf 1105927) (lf 11544100904) (lf 1105927) (lf 1105927)) (lf 1053944579064422562) (lf 119311307448473) (lf 1720442135784570942)) (node (node (lf 14027071633) (lf 15033983072) (lf 14027071633) (lf 14027071633)) (lf 101717040758936) (lf 141302345490649) (lf 3506473)) (node (lf 120409073885339) (lf 8486430125394151096454) (lf 66527500755017) (lf 3342685)) (node (lf 125905424130211) (lf 53331750363153) (lf 7449976913) (lf 1278087))) (node (node (node (lf 22541666230281) (lf 1523884) (lf 22541666230281) (lf 22541666230281)) (lf 91277957943850287122169894) (lf 14832853147) (lf 3293443)) (node (node (lf 14295474323) (lf 136352864600136) (lf 14295474323) (lf 14295474323)) (lf 105015911309487) (lf 15504007331) (lf 3350935)) (node (lf 6375596055) (lf 128106595147913) (lf 128108608659625) (lf 3457381)) (node (lf 30239724199971) (lf 14698586323) (lf 1007699) (lf 1695879))) (node (node (node (lf 7379382255801213173892) (lf 109963377180726) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 401425) (lf 123709890928797) (lf 3260687)) (node (node (lf 47832446984211) (lf 117661971955796) (lf 47832446984211) (lf 47832446984211)) (lf 1728707) (lf 125909316706469) (lf 3408201)) (node (lf 10625756950164884619280) (lf 1794243) (lf 15906726115) (lf 3285391)) (node (lf 8486322024707295297670) (lf 990910679573217476) (lf 7986798647) (lf 92369177608216))))) (node (node (node (node (node (lf 286725) (lf 13087473688) (lf 286725) (lf 286725)) (lf 26940786647049) (lf 12618104419007622332438) (lf 25233924214)) (node (node (lf 918828891648401540) (lf 123157516910646) (lf 918828891648401540) (lf 918828891648401540)) (lf 450611) (lf 121510330736797) (lf 3211543)) (node (node (lf 100615582834835) (lf 16913170516) (lf 100615582834835) (lf 100615582834835)) (lf 42336097181701) (lf 1044961022799544484) (lf 3162443)) (node (lf 123705863938201) (lf 5436448837) (lf 1071986469458690218) (lf 3482023))) (node (node (node (lf 1089541) (lf 1597596) (lf 1089541) (lf 1089541)) (lf 8560118009301034123400) (lf 119311441764505) (lf 17181941980)) (node (node (lf 2214731785) (lf 2064570) (lf 2214731785) (lf 2214731785)) (lf 105015642742935) (lf 1008928926708908190) (lf 3178789)) (node (lf 12416393367) (lf 7822338331541218279556) (lf 1044962122311188646) (lf 3359063)) (node (lf 1017906985415508131) (lf 778319) (lf 909419) (lf 3416479))) (node (node (node (lf 1122439) (lf 109962437656616) (lf 1122439) (lf 1122439)) (lf 130304007577765) (lf 136903761928345) (lf 17249042680)) (node (node (lf 3422740499) (lf 16643981379) (lf 3422740499) (lf 3422740499)) (lf 12752216234) (lf 141302345375905) (lf 3391797)) (node (lf 10805813403) (lf 44535120453641) (lf 7047258153) (lf 3342687)) (node (lf 125905692565637) (lf 123709085556881) (lf 7047094321) (lf 12214255623))) (node (node (node (lf 79791760533807327459983364) (lf 1695916) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040452267) (lf 1810525) (lf 3482023)) (node (node (lf 85772108710020) (lf 14362992726) (lf 85772108710020) (lf 85772108710020)) (lf 516129) (lf 59930162520101) (lf 3506497)) (node (lf 14966579355) (lf 8560262142083443769480) (lf 136904835899561) (lf 3424615)) (node (lf 88859811120685952352403462) (lf 8043744303020015894674) (lf 13651140118577370775602) (lf 15033171975)))) (node (node (node (node (lf 548899) (lf 116558433779736) (lf 548899) (lf 548899)) (lf 10920940892388331929608) (lf 122610110881991) (lf 141303956185273)) (node (node (lf 9961593105864873607174) (lf 16912924726) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3691405331) (lf 1826911) (lf 3375385)) (node (node (lf 118209782161559) (lf 136353804124246) (lf 118209782161559) (lf 118209782161559)) (lf 97926090784102505085681668) (lf 61029808136231) (lf 3293515)) (node (lf 1335331) (lf 7315497029) (lf 1639370194860933196) (lf 3391859))) (node (node (node (lf 1122437) (lf 14228357204) (lf 1122437) (lf 1122437)) (lf 96218878664867) (lf 136903762043081) (lf 8255299647)) (node (node (lf 5436219409) (lf 1597519) (lf 5436219409) (lf 5436219409)) (lf 101167352037526) (lf 53332690051105) (lf 3227943)) (node (lf 14563877001) (lf 1630279) (lf 7047274597) (lf 3490135)) (node (lf 6778298403) (lf 1827023) (lf 909359) (lf 3441023))) (node (node (node (lf 1122313) (lf 117659019165736) (lf 1122313) (lf 1122313)) (lf 1062946280693907596) (lf 9150562459341049888920) (lf 3162371)) (node (node (lf 1269907) (lf 13422420040) (lf 1269907) (lf 1269907)) (lf 1564735) (lf 7181475939) (lf 3522869)) (node (lf 14832345229) (lf 12101532526851584983048) (lf 8121032777) (lf 3473761)) (node (lf 1368103) (lf 1728595) (lf 1657385142991847472) (lf 1597447))) (node (node (node (lf 92919001325701) (lf 15302230116) (lf 92919001325701) (lf 92919001325701)) (lf 1450033) (lf 1567303803656110156) (lf 3211529)) (node (node (lf 17044108140563) (lf 15302516836) (lf 17044108140563) (lf 17044108140563)) (lf 1597507) (lf 13134568226422340206660) (lf 3195205)) (node (lf 1318945) (lf 12175328519692063703106) (lf 1117020815994978472) (lf 3228009)) (node (lf 100617059377319) (lf 186922681647172) (lf 8121147495) (lf 15435874311)))) (node (node (node (node (lf 1335429) (lf 126454038577176) (lf 1335429) (lf 1335429)) (lf 101716168335497) (lf 999917878962176198) (lf 140754200232120)) (node (node (lf 1695889) (lf 1523791) (lf 1695889) (lf 1695889)) (lf 11437260579116744491030) (lf 53332690001951) (lf 3490073)) (node (node (lf 7895918115861830975622) (lf 136354475212896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 112713432342661) (lf 108203214782563847118569510) (lf 3244369)) (node (lf 2886000675) (lf 15906513101) (lf 139104127590605) (lf 3408249))) (node (node (node (lf 1351813) (lf 15436316774) (lf 1351813) (lf 1351813)) (lf 102816082649251) (lf 136904298930389) (lf 7986733119)) (node (node (lf 11879456905) (lf 14362001475) (lf 11879456905) (lf 11879456905)) (lf 136901614297257) (lf 1585320401457250336) (lf 3408169)) (node (lf 155037179559963) (lf 98531217821735768159698950) (lf 8121032807) (lf 3195229)) (node (lf 6778298373) (lf 5436448841) (lf 131407411994799) (lf 10200743943))) (node (node (node (lf 22541666164741) (lf 136350717116456) (lf 22541666164741) (lf 22541666164741)) (lf 3288719399) (lf 104576584825608357357961242) (lf 3252619)) (node (node (lf 14161240211) (lf 123158724870216) (lf 14161240211) (lf 14161240211)) (lf 516127) (lf 15772459235) (lf 3473719)) (node (lf 4228128799) (lf 128106595147973) (lf 108807751456828358694338600) (lf 3375461)) (node (lf 30239724216359) (lf 6107619411) (lf 974931) (lf 13422878792))) (node (node (node (lf 110512261177481) (lf 12483739702) (lf 110512261177481) (lf 110512261177481)) (lf 3288670225) (lf 121510733455517) (lf 3162383)) (node (node (lf 47830836387863) (lf 16644694136) (lf 47830836387863) (lf 47830836387863)) (lf 811075) (lf 13134568226422339960868) (lf 3260743)) (node (lf 53328528744465) (lf 1925325) (lf 7449960547) (lf 3178861)) (node (lf 127005875364007) (lf 119311307530437) (lf 974935) (lf 2064391)))) (node (node (node (node (lf 1335443) (lf 1409180) (lf 1335443) (lf 1335443)) (lf 6789194545579406164104) (lf 999917328870719638) (lf 1007707)) (node (node (lf 1695903) (lf 15033909344) (lf 1695903) (lf 1695903)) (lf 11437512784544503480342) (lf 105784551419033653416149022) (lf 3211553)) (node (node (lf 153933775577110) (lf 16913301604) (lf 153933775577110) (lf 153933775577110)) (lf 125908377247941) (lf 131407143526567) (lf 3424597)) (node (lf 15235063971) (lf 8707854109071898083468) (lf 1135037413930598604) (lf 3506553))) (node (node (node (lf 73735) (lf 100066832859176) (lf 73735) (lf 73735)) (lf 130304007577771) (lf 136903762026649) (lf 1720442135784439870)) (node (node (lf 14027202705) (lf 15301640259) (lf 14027202705) (lf 14027202705)) (lf 136351858475176) (lf 141302345490641) (lf 3522857)) (node (lf 102815008776339) (lf 8486466157489704943750) (lf 66527500754985) (lf 3211615)) (node (lf 125905692565667) (lf 5436416017) (lf 7449976881) (lf 11274616839))) (node (node (node (lf 40133852274697) (lf 1409091) (lf 40133852274697) (lf 40133852274697)) (lf 12819243183) (lf 14967070931) (lf 3326211)) (node (node (lf 10537345157) (lf 16913072200) (lf 10537345157) (lf 10537345157)) (lf 105015911309471) (lf 15772442787) (lf 3375425)) (node (lf 10805829787) (lf 8560262142083443769540) (lf 136904835915977) (lf 3506533)) (node (lf 56628540137507) (lf 14295916691) (lf 1007667) (lf 14227767303))) (node (node (node (lf 1155085) (lf 12214460470) (lf 1155085) (lf 1155085)) (lf 97318524526761) (lf 139103322218701) (lf 3293455)) (node (node (lf 47832447049751) (lf 123159530176596) (lf 47832447049751) (lf 47832447049751)) (lf 1859779) (lf 130307766132901) (lf 3424585)) (node (lf 88521357631641) (lf 1925315) (lf 15906726059) (lf 3375473)) (node (lf 1384489) (lf 1761367) (lf 7986667575) (lf 11543969816))))) (node (node (node (node (node (lf 548869) (lf 109961363914776) (lf 548869) (lf 548869)) (lf 57727112224777) (lf 12618104422856248573974) (lf 206716307161192)) (node (node (lf 253969) (lf 125356540198966) (lf 253969) (lf 253969)) (lf 417827) (lf 139103053717661) (lf 3227927)) (node (node (lf 118207768879251) (lf 123159664394326) (lf 118207768879251) (lf 118207768879251)) (lf 55531042054213) (lf 1062975421309026468) (lf 3195211)) (node (lf 123705863938193) (lf 6241787981) (lf 1941613) (lf 3506545))) (node (node (node (lf 2483101701) (lf 13423050824) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034107016) (lf 123709622509769) (lf 16980476124)) (node (node (lf 3288473609) (lf 13422362691) (lf 3288473609) (lf 3288473609)) (lf 855785096552431766) (lf 1004422578034032798) (lf 3227941)) (node (lf 14563877015) (lf 8412634141899923931268) (lf 1071984270166769830) (lf 3408215)) (node (lf 1351717) (lf 909391) (lf 7449960495) (lf 3359103))) (node (node (node (lf 1237127) (lf 11274936360) (lf 1237127) (lf 1237127)) (lf 130303739076749) (lf 9150593986187843240136) (lf 141304157634784)) (node (node (lf 5570224147) (lf 16644595832) (lf 5570224147) (lf 5570224147)) (lf 12752216218) (lf 8302034753247350751392) (lf 3424565)) (node (lf 10537361549) (lf 44535120437257) (lf 66527500738633) (lf 3375457)) (node (lf 774711505958748292) (lf 123709085524113) (lf 1657385143260479568) (lf 12214919222))) (node (node (node (lf 79791760605864921497911300) (lf 14228488276) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12819226791) (lf 53332555817045) (lf 3514795)) (node (node (lf 116558434287748) (lf 15033172047) (lf 116558434287748) (lf 116558434287748)) (lf 4228259873) (lf 55531981545509) (lf 3522881)) (node (lf 12819095703) (lf 8560262142083443753096) (lf 128108474212521) (lf 3457383)) (node (lf 96218610196643) (lf 1744981) (lf 1859795) (lf 15033491552)))) (node (node (node (node (lf 9518817198302440767492) (lf 117657945423896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331913224) (lf 119311441649815) (lf 141303956054201)) (node (node (lf 1187975) (lf 1523779) (lf 1187975) (lf 1187975)) (lf 417829) (lf 53332690034775) (lf 3408153)) (node (node (lf 118209782145171) (lf 16913186902) (lf 118209782145171) (lf 118209782145171)) (lf 97926681079912863791333380) (lf 108203214782563847118798918) (lf 3342667)) (node (lf 2617548835) (lf 7315628109) (lf 139104127639781) (lf 3539315))) (node (node (node (lf 11074084997) (lf 14362574934) (lf 11074084997) (lf 11074084997)) (lf 102816082665643) (lf 119311441666201) (lf 8255168575)) (node (node (lf 82209907429036952849055752) (lf 1695939) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 855785096552431766) (lf 53332689952801) (lf 3309863)) (node (lf 14564139161) (lf 56630687899719) (lf 66527500755045) (lf 3539287)) (node (lf 2751766533) (lf 1958095) (lf 7449960551) (lf 3473791))) (node (node (node (lf 13745036271621) (lf 123156577386536) (lf 13745036271621) (lf 13745036271621)) (lf 1062944631225090188) (lf 1794139) (lf 3187075)) (node (node (lf 1728659) (lf 13893173320) (lf 1728659) (lf 1728659)) (lf 4228309023) (lf 6778806307) (lf 3359031)) (node (lf 990879889489084556) (lf 12101532530700077023240) (lf 8121032745) (lf 3490145)) (node (lf 25841275035683) (lf 5839167571) (lf 1657384043480219696) (lf 1105987))) (node (node (node (lf 110512261111941) (lf 15436447846) (lf 110512261111941) (lf 110512261111941)) (lf 3288719401) (lf 139103322218715) (lf 3227913)) (node (node (lf 30238247673875) (lf 15435874383) (lf 30238247673875) (lf 30238247673875)) (lf 565315) (lf 13134568226422340206628) (lf 3227973)) (node (lf 2214846489) (lf 1695949) (lf 1925227) (lf 3359083)) (node (lf 127005875314855) (lf 1531274456545771588) (lf 8121147479) (lf 15436144742)))) (node (node (node (node (lf 1597573) (lf 136349643374616) (lf 1597573) (lf 1597573)) (lf 128105521160359) (lf 999917878962176150) (lf 136904768684216)) (node (node (lf 1302663) (lf 1695930) (lf 1302663) (lf 1302663)) (lf 11437512784544503578662) (lf 6510338079) (lf 3522841)) (node (node (lf 7896026205551422750854) (lf 16913268832) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 125908377215173) (lf 128108608643271) (lf 3342673)) (node (lf 6644097059) (lf 14832738501) (lf 139104127590573) (lf 3424633))) (node (node (node (lf 1613957) (lf 16644276344) (lf 1613957) (lf 1613957)) (lf 129205167022243) (lf 123709622493337) (lf 7449862207)) (node (node (lf 14026940553) (lf 14362894422) (lf 14026940553) (lf 14026940553)) (lf 136901614297241) (lf 1585320401323032608) (lf 3424553)) (node (lf 102815008792731) (lf 127008023060679) (lf 7047274569) (lf 3244381)) (node (lf 10773348921001831055364) (lf 6510223437) (lf 131407344681134) (lf 10201653272))) (node (node (node (lf 40133852209157) (lf 16912810024) (lf 40133852209157) (lf 40133852209157)) (lf 7449485359) (lf 14967087323) (lf 3260675)) (node (node (lf 10537345171) (lf 125357748158536) (lf 10537345171) (lf 10537345171)) (lf 4228309039) (lf 15369789603) (lf 3506487)) (node (lf 6375612447) (lf 128107132035271) (lf 136904835916005) (lf 3391845)) (node (lf 56628003282983) (lf 5839151123) (lf 974899) (lf 1695751))) (node (node (node (lf 110512261243017) (lf 12214362166) (lf 110512261243017) (lf 110512261243017)) (lf 401449) (lf 139103053766813) (lf 3211535)) (node (node (lf 47832447000599) (lf 2064463) (lf 47832447000599) (lf 47832447000599)) (lf 1614019) (lf 130307766132963) (lf 3342663)) (node (lf 6509830169) (lf 1794255) (lf 109412288176133265261609002) (lf 3195245)) (node (lf 6715398561535624495238) (lf 14295916741) (lf 974903) (lf 2064519)))) (node (node (node (node (lf 1597587) (lf 12215091254) (lf 1597587) (lf 1597587)) (lf 8560118009301034123428) (lf 123709622509781) (lf 141304224653533)) (node (node (lf 1695919) (lf 15302344804) (lf 1695919) (lf 1695919)) (lf 105015777091751) (lf 123710025195735) (lf 3244321)) (node (node (lf 153933305790472) (lf 136354877866086) (lf 153933305790472) (lf 153933305790472)) (lf 125907840311429) (lf 127008828350631) (lf 3473749)) (node (lf 11476983971) (lf 1695823) (lf 1067481769849749676) (lf 3539321))) (node (node (node (lf 188423) (lf 12483625000) (lf 188423) (lf 188423)) (lf 95119232770189) (lf 136904298930377) (lf 1720442135247568958)) (node (node (lf 7674638256168252833928) (lf 15302418532) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 136351858360472) (lf 141302345490593) (lf 3195179)) (node (lf 120409073901723) (lf 1646665) (lf 57731273269289) (lf 3244383)) (node (lf 95119098552453) (lf 6510223377) (lf 7449944145) (lf 11275395112))) (node (node (node (lf 40134926016521) (lf 1597612) (lf 40134926016521) (lf 40134926016521)) (lf 16040468655) (lf 14967070875) (lf 3350935)) (node (node (lf 14295474329) (lf 14227767375) (lf 14295474329) (lf 14295474329)) (lf 105015844126878) (lf 8634112179769926238370) (lf 3408193)) (node (lf 12819112095) (lf 7969930299079227113608) (lf 136904835915945) (lf 3539301)) (node (lf 56628540203047) (lf 14698602707) (lf 811091) (lf 14228185172))) (node (node (node (lf 95118293082253) (lf 13893025846) (lf 95118293082253) (lf 95118293082253)) (lf 97318390276241) (lf 123709890863261) (lf 3326223)) (node (node (lf 84022336846697872777953286) (lf 125358553464916) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1613893) (lf 1062977070778040516) (lf 3457353)) (node (lf 123705863954589) (lf 1925339) (lf 16040943843) (lf 3408241)) (node (lf 26940786663461) (lf 52232641372183) (lf 2039929) (lf 100065759117336))))) (node (node (node (node (node (lf 286739) (lf 10201194520) (lf 286739) (lf 286739)) (lf 10920940892388331929636) (lf 119311441748167) (lf 25233924200)) (node (node (lf 385041) (lf 126456051843126) (lf 385041) (lf 385041)) (lf 417811) (lf 139103053652125) (lf 3277079)) (node (node (lf 100615985504407) (lf 125358687682646) (lf 100615985504407) (lf 100615985504407)) (lf 55531042086981) (lf 1062977070777794724) (lf 3244363)) (node (lf 123705863905425) (lf 7315529805) (lf 7315742821) (lf 3539313))) (node (node (node (lf 4630585349) (lf 1278031) (lf 4630585349) (lf 4630585349)) (lf 1400875) (lf 136904298930391) (lf 140754468831452)) (node (node (lf 5435957257) (lf 13423370312) (lf 5435957257) (lf 5435957257)) (lf 104465954168998) (lf 1843297) (lf 3309861)) (node (lf 101715094462601) (lf 8412670170696942895236) (lf 1071983720075411622) (lf 3424599)) (node (lf 2751766563) (lf 1712335) (lf 909415) (lf 3383707))) (node (node (node (lf 1368199) (lf 13892911144) (lf 1368199) (lf 1368199)) (lf 792728653582860428) (lf 8265118743802991411352) (lf 17249042656)) (node (node (lf 10109185075051814371347) (lf 2064451) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 12550750362) (lf 1859683) (lf 3473717)) (node (lf 14832345243) (lf 12101532530700077023300) (lf 66527500738601) (lf 3408225)) (node (lf 1026913085091496068) (lf 1008921229322191048) (lf 1657385143260479536) (lf 1523719))) (node (node (node (lf 92918464454789) (lf 14362706006) (lf 92918464454789) (lf 92918464454789)) (lf 16040452263) (lf 53332555767885) (lf 3547567)) (node (node (lf 116558702723204) (lf 15034081376) (lf 116558702723204) (lf 116558702723204)) (lf 401441) (lf 57731139018789) (lf 3547567)) (node (lf 14966579351) (lf 745549) (lf 136904835670185) (lf 3506535)) (node (lf 100616656707747) (lf 1531274456545771588) (lf 1851602) (lf 15301640199)))) (node (node (node (node (lf 1106053) (lf 123155503644696) (lf 1106053) (lf 1106053)) (lf 101716168335525) (lf 118211661586583) (lf 140754200363224)) (node (node (lf 1302673) (lf 1597626) (lf 1302673) (lf 1302673)) (lf 20669939748) (lf 6510338139) (lf 3424537)) (node (node (lf 118209782210711) (lf 125359358771296) (lf 118209782210711) (lf 118209782210711)) (lf 117111747322053) (lf 108203214782563847118798886) (lf 3178833)) (node (lf 2885984291) (lf 14027432133) (lf 130307900350637) (lf 3252619))) (node (node (node (lf 13221568645) (lf 15033663584) (lf 13221568645) (lf 13221568645)) (lf 102815948431523) (lf 136903762043033) (lf 7986864223)) (node (node (lf 11879456909) (lf 14227767363) (lf 11879456909) (lf 11879456909)) (lf 104465886920854) (lf 1585320401457348688) (lf 3326247)) (node (lf 7969822190145161576584) (lf 98530627489893313900199942) (lf 57731273498697) (lf 3359067)) (node (lf 6778331173) (lf 1712209) (lf 7449960495) (lf 3506559))) (node (node (node (lf 22541129293829) (lf 125355600674856) (lf 22541129293829) (lf 22541129293829)) (lf 1062946280693858444) (lf 6376104027) (lf 3195139)) (node (node (lf 10403111059) (lf 116561655005256) (lf 10403111059) (lf 10403111059)) (lf 516151) (lf 7181492323) (lf 3408183)) (node (lf 1302559) (lf 12101532530700077006856) (lf 7047028777) (lf 3514795)) (node (lf 30239321546787) (lf 6107603027) (lf 1007735) (lf 1597575))) (node (node (node (lf 92919001391241) (lf 16644407416) (lf 92919001391241) (lf 92919001391241)) (lf 3288719401) (lf 123709890977949) (lf 3260681)) (node (node (lf 47830433718291) (lf 15436734566) (lf 47830433718291) (lf 47830433718291)) (lf 581699) (lf 13134550210374361710628) (lf 3211591)) (node (lf 6509830175) (lf 1679555) (lf 7449976939) (lf 3391851)) (node (lf 100617059360931) (lf 186923151433796) (lf 8121147447) (lf 16643981319)))) (node (node (node (node (lf 1204359) (lf 16912678936) (lf 1204359) (lf 1204359)) (lf 128104447402121) (lf 972895731106496662) (lf 1153058409375531192)) (node (node (lf 1433735) (lf 14228602964) (lf 1433735) (lf 1433735)) (lf 11437512784544503578646) (lf 6376087639) (lf 3195163)) (node (node (lf 1253401) (lf 126459138850916) (lf 1253401) (lf 1253401)) (lf 117111478853765) (lf 128108608643239) (lf 3375445)) (node (lf 11208532131) (lf 15906480325) (lf 130307497500845) (lf 3449251))) (node (node (node (lf 13221798021) (lf 2064540) (lf 13221798021) (lf 13221798021)) (lf 1053937981860438178) (lf 136903762026697) (lf 1720442135784570974)) (node (node (lf 11879587985) (lf 15033172035) (lf 11879587985) (lf 11879587985)) (lf 136901614182553) (lf 141302345490653) (lf 3457321)) (node (lf 102814874558611) (lf 7896134315035445444742) (lf 7047274537) (lf 3277149)) (node (lf 95119098552483) (lf 6510223433) (lf 131407076245678) (lf 1277959))) (node (node (node (lf 40134925950981) (lf 12215222326) (lf 40134925950981) (lf 40134925950981)) (lf 7449468967) (lf 14832853203) (lf 3285391)) (node (node (lf 14295441555) (lf 126457259802696) (lf 14295441555) (lf 14295441555)) (lf 4228309023) (lf 15772475619) (lf 3522871)) (node (lf 4228112407) (lf 119310502125705) (lf 128108608659657) (lf 3424613)) (node (lf 56628540153895) (lf 14430150867) (lf 1007715) (lf 1105999))) (node (node (node (lf 6198790635083801870468) (lf 13087719478) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288670225) (lf 139103322218709) (lf 3244303)) (node (node (lf 30238650327059) (lf 2064591) (lf 30238650327059) (lf 30238650327059)) (lf 1630403) (lf 130307497681093) (lf 3375433)) (node (lf 6509830161) (lf 1925327) (lf 16040960235) (lf 3309933)) (node (lf 8486285992611741450374) (lf 121510599237829) (lf 7986798679) (lf 10470227992)))) (node (node (node (node (lf 1597603) (lf 1523868) (lf 1597603) (lf 1597603)) (lf 8560081976655523119240) (lf 119311441764553) (lf 140754468831452)) (node (node (lf 927837191354318982) (lf 15436562534) (lf 927837191354318982) (lf 927837191354318982)) (lf 105015777091735) (lf 123710025162911) (lf 3277089)) (node (node (lf 1261025489527685128) (lf 16913317990) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 125908377182341) (lf 1071984270166999238) (lf 3490133)) (node (lf 15235080355) (lf 663631) (lf 1957999) (lf 3187075))) (node (node (node (lf 319495) (lf 11274838056) (lf 319495) (lf 319495)) (lf 130303739125925) (lf 123709622395033) (lf 1720439936224313406)) (node (node (lf 1204243) (lf 15435874371) (lf 1204243) (lf 1204243)) (lf 105015911211163) (lf 141302345441489) (lf 3457327)) (node (lf 120409073868947) (lf 44535120453701) (lf 8121032805) (lf 3277151)) (node (lf 125905692598437) (lf 101553310987325458780586000) (lf 7449944113) (lf 1409031))) (node (node (node (lf 40134926082057) (lf 13423181896) (lf 40134926082057) (lf 40134926082057)) (lf 11745452199) (lf 14698569883) (lf 3416479)) (node (node (lf 14295441541) (lf 14228774996) (lf 14295441541) (lf 14295441541)) (lf 105015575691422) (lf 1876069) (lf 3440961)) (node (lf 10671579287) (lf 8560226109437932765320) (lf 128108608430249) (lf 3359079)) (node (lf 88858040197222780681601030) (lf 14430134419) (lf 811059) (lf 14362001415))) (node (node (node (lf 95118293049477) (lf 116560447045686) (lf 95118293049477) (lf 95118293049477)) (lf 97318457409680) (lf 139103322218653) (lf 3490065)) (node (node (lf 84023517438318590189256710) (lf 126458065109076) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 46734412161093) (lf 1062977070778040484) (lf 3490121)) (node (lf 123705863954585) (lf 1053962173398220994) (lf 16040943787) (lf 3441009)) (node (lf 22542605918217) (lf 12618104422856248672326) (lf 206716307161192) (lf 12483493912))))))
set_option maxRecDepth 524288 in
private def p1936598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fdc40b87ff0ff624bc40584850c4a16442cc837f02720b1c4e98241029924be2b3892f05662822497c615087a281c215880f0e322844406417b8cbe1c641f5413b80a20284011813b02f620920f2c5ef125d05ee44888a70fa6233442f80d5004208bc0db89b1058d04ee09d81e501d2029405180a1004a009c025802302f526c609a8145142a027a4d7c135013d08ae324862282f705ec158871f045626c43e2422b82f60ac411589af138a21f429489fa935f26bc04f89b110ae09ec11682c30bd20b2c13289b30dca22124d7c13501aa26c443b88570042199611782c6845705ec15889b110e505ee0bd822b087210b43ee89af0fc108ae06e87dd0cca01244dd83eb0fc20f2c20b417b82f610e4216822b0e3e28144d089a3013e26bc47149a1826a0b6c162471f9342199638c871f0cbe19943c986c9051e175430149a1885a10e44e4887f13f226824e4c9bb07d622042e9892f93b624bc301422b912e26bc44c417b93fe04bc0bd80d501ba052411589c9111e27142b289e8911f04bc0a189d28457223c44a88590042027c0db822b142b09ec12349ef887227ba09dc1e501d2029405180a1004a009c02580230275284e344836b0cbb19743864a0f8b4e172a0adc4910c7504ee0ad82b110461ee4414881d13b61b0c32f86dd103e206c507809f13ba0b0c162822f0275283e11682c313bb0b2c174415b90521ee4411881f1036056c21c842d105626bc416415b825e274c0ad80cb013e008413d81b713b9274e16282c702ba274a4f2c27b013d079607480a70146014405080270096008c0f289e511b20adc06e88cf0fa62334453889110be2854220842f11a623441e68a1307d5279605280a3004a283c4f282b1136222224f2c1e501ba008c02580270142028c07481e5141e27fc48988c50fe223cc0538901114221bc4f28a15825e05ec0a480d5013e0084119827b036e091a4f2c99d13ca284e38c8a118cbe1d1c24884b2941f0adc4fac56713e9079602881e5104928160f582d90549280e15b85671405079607480a50146028401280270096008c41a8567056e281441a856701ce032c0f249f393e60ba24d0c439085a26842f688f8941b17b430149958446065c112475f932a1d7a505c95d07d528263fe89b185060b3c14789b105d1281e21583eb079a2032502c0dd13ea20d2501c4430c2d27fe21f8183025d07960f282b705622224141828f11421b0c32f86dd05d20b2c16241e583ca269c30a890093a7098404f41e593fe27544e2812f13a6185441a87f101aa05ec010809f03ca28060dc822093ff110c4f287190cbe1b7417482cb058a22824e9c9d313aa04bc4de80490c2a20d406a817b0042027c4f1886e93f717bc4fd49fd89a213f24fdc60113f324bc4ed49f78b2a13fa4fac4430c2927ce16582c50ffd187e1cb83950c3d27c60f68220935311044d449ef887e10b447d89bb120927b64e2836106c60c441e446f38ef21bca3acc7590c0227ae331879893d30db41d383a906520d724f3c335082d26be2f68603079a26ba4f2c9bb1339278e0db827b03ca087a4f0c1e70555277e365828e93bb079410d49db85060a3a4ecc4c90a5a13ba4ebc02113ab0bd417b836092870a3c4a184ee93a70db445683a707520ca41af49d18eb21e0c38e49cf83ce0a924e6c25b1397057404f49c985ea0bdc1b788ad07920d724e3c6630d8d27161d383a906c5270e38c87a30ef924c6498875493831df44dfc7a30ea9198636f86610f2a180a4dec36306c20e3c19449bb879a0faa372c53f0dc9254e4a382e88dcb0ba44a986e493730cd429146978f421a5a4dbc4b51307260c38c49b58b2a18824d9c1bf0aca087a4d8c92d0db91af63d086bc935f0fac4d6c9390f2526ae2968600916322c401049a98c82185a4d3c443087224024d2c5330c01268e3ee88df013d268622184390c0624023abc7970ead267e44787c900412676221842d1215266e2aa860e9333252435849978842184a4cac7a70ef5264e08d86cd8d9a1e9c345499181160dac33a898f8f421c124c6c2a705560594089498b890a188a4c4c5550c21261e371874d8e9e1d324c2c43b0c29260e3d1874693030f5c20b497f8b8e18dc4bec7a50ef51d8e3cb87628daf199c36b497b8ac613fa4bcc7530f4b1e9c3d249778ec61e5c3d549758f2e1e524b9c4d10ab214824b8c94d0f2125be2d385c692db121431246d18f2e1b424b5c40112d31eac393c7970e4d259e1ec85e692cb05d417446cb8cce1b2a4b1c3d708252586361895f8f461a324aec2390d91061e0c3809e8f131e242f1495b81160194339879f0cd1256603e824e92af1bd433ec08b0cba19f24aac07d013d04ee09d802092a71814333879c92a30bf41f5493b92760fa211cc6650e3d0666127824b033208e24a7c2b50876184a4a6c7a70ebd252e36d89498f4e1b324a3c795128b1e5c36f4653801a022c32787a10ce9194600686530ca1250e36389418f061d6249fc3dd083524f633386e492771b7449cc7a30e3124de006836b0ca21e3c383493588ee187a362c6610d8924ce09c82c692631e8c3c9492f8f2624b63d186c2925706140be809e9253224444e8897060a0f9a1bdc37b004116a60eb850f0bbe0a52249c1dd0b52143a166c0fb09260b34493c4010bc20a5a492c31507f1248e29f8533122d) (ReplayFast.packedGroup 6 0x27544de495b8076256a4d5c5eb1355124e2fc84928a0315642804a9387b22a4a516c42b1459061e2c8818693e70bdc4f941e3807e078a0efc03f03bd03f601e80fc83c300fc0f0430d85da0c3224dc3a309350c2e176830a80cb00ec03240638076018a030c03b00c10cce020833286630104198432f80820cba1dfc39f077d040601e810081ff00f407f4391874e0e42191c2f5064501de021807680f3010c03c43c9874e0f221e3c3a7078d044e0228112822b011408a4111808a04420fbc04703ed07d602381f483f3011c0fc44a38756128a1f1c2f907c50c8617a8320864b0bd4192432785ea0c9a2dac3ad0b6916de1d685b689bb0bec26e44a58756129219dc2f706750cde17b833686730bdc19c4a23828e288a0b1c3ab02c52c462d384c90a1d2c3e44f853911212c360df889c96170cd428f4b09879a03d42004b078d0e19e633c808a940f00345038682931f126c1b5898f0e75193e327800c939b019c10d40b7816e2732582c4ed1607177c1474b0184fa027a3c4c7a70f112bfe11782c295fb0bf41f34afb878a131257cc4150bca148257bc7a50f212bd608782a895e7005c00780e695e3042c20c4aef813e2bb6022804705492ad644a8ab495d708c41614a9b8ff206bc40846c38d861e8c3c986030baa174c54d828e95d317ac4d24ae78a8a1812572c499092e264232ec36b0cba1a8234cc69901152b8e257833f07fd2b862cf85268d3319cc3cf869895bf06fc2834add866a106256dc64d0dd12b660e581d7145e21b233cc7790cf10e461c883c895af06bc4354ad5850628aa22cc45905892b4e44d849111310ca617a8328935b0f344d6860295a30a3c35b8206959f01fc0de824c959b041420a4501837e13442804acb879a0fa2564c3ad07521492563c5330a96235a562c45508252b0e07484009583011c0248524957f2afc2a8853910a12afe421853b11ad2af6391879095770f342014ab98a9a180255bc4d10a3d2ad63e4809e956703a424584149563070427f465f860a152c32f4aaf836e08bc1234aad845e068a246c3d3091a0ffa325c79f0c960032376c78f0dd92aae1298294955314fc2ff47958b961e543cb877e954f155c28f466d8f1e19b2552c4430ace01d41b249ad935a0f9a551c34707fe1c8c37b4aa1882e10641ee84a2953f109c20a4a9d929a1ac254dc95d07d11c36386836a953306bc2a1820c952f13242988a2714b613b254ac5850c492a4e238846095230ee41a649cb85560aa413289ca951f17942934a8d879a2a2e18283eb13a327442754a898886159c03a836094fb012c53e4a878bb20fa2542c0f101da194a541c1af13b52a060e582aa8e330c1452c46c38d861c644e3c28f0bc20fa235bc9c70d6d29fe213861294fb072c1054a7b83ce263253cc0f50bf60a5a34ac32d0a211a3e3cb868e8ccf199c34a46758cea022a53bc32d14eb13242864a738ab6183a538c081049927ae4f586b68cc7198c35b4a6f81161c3c3cf867294db166451d4a6b83da0a9a534c5ed079a18144d683e88d6b1e5c35a4945841a0ba44a286b494cf0edc0ba834f05d229964a286fa8eab0edc25a465f8eaa197c3c986050ba2174c27789d107d5298e08682aa8e0f1c1c1b547558e321d5452749b7936e2922530c17504ea017c1068a5f8242297635b87830d21257e4af871894b726fc3594a59899213aa52bc3050a8213ca52ac2b30551294e025820c94a305d408d4a4f89de29362ee83ea94970c144dd4a49860a0fba523c10b0551291616582a694870bf41f74a418ac2183a51fc05f024128f608582b105511c260f382a68caf0dac32b8708947702041274a398c0e046c3cd86938e9e1a4a51bc9450d1d28d62cf832b0a4d061e118824c82ff05fc0c34a338a9e0edc1a64a3182160aaa517c4d1066a155c2914a2d8ab626ba515c5f903ae0a52514c55904390a6601e803f0531289e29881d7040d28960eb853d04111c8e3d387229447032c510c4590281287e26883150aae140a50ec1c1063e140a50dc49d07ba104a50cc3d907f1285e26984fc882310441ae47038bd21802326c64d0e060daa50ac10b13cd28462d384910b9d282614b829501f207740ed8652940f1e8432749ff84f20ef42e649f38676157c19b49e98aee16d41348263058526be19a89e70bca148a447c5f5059e169c29b85a88e3f029405182e882c7058c22e84a28c7f0f34200463d899217c428745cf8c7e173c31e471b8baa176c31d42bb8bd2180a09dc1af12310146133825d0445013e3cb871a809b26bc09d804f009a1fe4028884301d20284012802700961c7c40c85fd0f7a211c15d883d13a620e238fc8190f7a211c41e8839111e1c7c4e9c9a1013e272611689c8935f013c09d8027004a028405180a5014e0144421804d0ff2214c3de884713a60ad441d828310320a3c361865f107a20e436e82e905960b0c162822d135d274e22186150a52156c2b08851109e132427787550cbe1df450749b3862a13f24d8c5a70b8924be19a841a8277013409d8051100a029c05280a301420094013804b004624bc4d888148e0b1c141b549b190121ed440187f70ffe1fec4d981351362027c294822d13f61ff44e4c2d9058526ce3da8809058e0b144f9822d0dba027c32f82db0d86276c3fe49b1826a04dc04f89e3004124be40487b51006)) (q (ReplayFast.packedGroup 6 0x2ea62768207098e072c29040998132023c1404ba792fa171a5d2c04b02412ca62c68624941f283c44b47a1802a1e8256dcadb0615283e5948a0f0ffd2e8e277875d0eb61b2c11c828f0bc20faa5d0c23912822d0a5cfc40d05552e7607482ae961300545844b9b807a00ec08e4b9380be2a62507ca0f0c452dd65ba8416941f19043e3888d1126226c42c8a0f15a622642f98b77079a03bc0798b8f0be605d413a81af0a86297c530805300b22e4c5c5865905d216ac5ccc6db0f4a173a5c9c6f10fa619441478ad10d820744391833107fd283e0ba8893111a1f1c13a83fb141e14a45c9889d035e297c530805300b222442ad889f0992169c2f88b9517160ba436d86dd0f4a24b45a48b978bb60a3a5cac6f10fa60cbc147850d0d7e1b1a5c9c5290ac21554448889f1723169c51f4a0f90b2283c5c7cb891139283e1fd8175112622343e3827514be014c02c8a0f0baa176c14282870fa619543438b8b05d21b6c36f87a50d1e18ec5288b8d892a04025c5c2d105a61962507c27502ea297c02581af14c222442158543051e2b4436486c703961a4c11c89410dfa294452780e905fa28b41b2889f075e283a52fca5f15312e262ca8624970f132429884ec970b13bc5c1c9bf0df12e0649c8a4896ff0a9c155816516fb03240894b7b82ea20ba5bcc87d003e005400e877896d309d40ba8b6905d12dde1e68a5108021c8c3454a3f876e172c3c38667147d2dd60878b738946104a5b8c74d0f092dbe13281f696db13442aa84fe96d71584215861496d31b7c3478b2496cf0a8420b4b658aaa13445a6842b066a28bc28f8047054207cc0f889e70b6a0f7c1bd8577063213f25b1c15b11012d8628f852304ce16d25afc207041a072c025852306c2131c17e84ee96bb0cd42688a2f0a3e099c2da81f50aee065c27f4b5b8c6e25a41ff4b59860a13ba5abc46508ce1c325aac9bf0efa25ba5a9c5cd1382295a5a8c5a30e092d3e26886810dfa17342e585850b3e13f428f82fd06560d1a0adc5f302b52d362158b4b8ab618525a4c5f10b4e18e25a3c6590de20cc25a2c42b14812d0e2a48305149d2c4e00a8b129683156c29049f3802a27ca59fc5850c4d2cf6247849513212cee02c817302412ce602f854f04192a3e547841a964700545914b3787a20fa259ac46709692ca645088a30ffe2ca43114b338ab62cc6215860e965f017c13a854f14cd2cb617486df16571a3c0904b2196420ba2594c641113605d42fa82cf04ea0ba436d86df129225343d2868f111e28fc44f88911636156c2ed871b0c72122c569859f08562c7a593c3b513212c960ba8a3e9647007400f876496431b7c3478a3e963f0cd428f8b1d8bca104a58dca79052a0a5c4588898963316142e64b179332081a58ac33506b92c4e00f801d133d2c2600f801d0edd2bbe02f8a328f43007c3d048c983a623224f9c01f003a1e02464c1cf13d123161d08957066523062ad8832917b161427648b98aaa134445ac50309fe0e5c19148b181d2072c51648ad8bea0a52455c845107e194a453c07d048d21de48781ab10bb22dc47287e30ca5210613e827b15dd208e0db81e705560a9c08382d9013e01bc13e821a90072bac00e47e9878a02f23f0c92d0d9d1f7609f849d08c11f5e26985e68823104426247d3850a0a1c32847cf8f4e0b12160c13505b60b023e6c06701791f2e40c87c1835e20c23dcc283052d1ed614182948f4f04fc1bc47a391be08bc11880150f4300743c7479f845a08bc3a0809e8f2f17ec58440218fca00823c5c7f50f151e0e3da87828f031fc43c047798f8a1de23c7c7dd11611dd63f087748ee31fb43b8476f8f721dba3b6c7e90ed91dae3de876a8ecb1f043b2474f8fa61d3a399c3a913e50dfe3ec837e8db31f5c399403980721b6217bc04905ed0bae3e682ea8f1b09a4589433b87520cea19bc3a9066d0ce61d483388e831f643a0433387420cca198c3a106610cbe1d0832e86670bbc199433185de0cc2197c2ef065d0dfe3e7837e803f007c1bf4015802a0dfa00ec01d06fd008645c80208f1723240104783900600823c0c8c500411de643b80208eeb22d40104771918200823b7c82300411db645e80208ed72104010476590ba00823a7c8a700411d0645680208e6722ac01046d98f9600821bcc37900410bde17b802085d70bac01042f985f200821b7c36f00410bd617a802085f70bec010465b8db2196a357c6d90d5d1a8636c86a08d131b6434446718db219c21b5c74106d5022e3a0808a801b1d0400646558ef21952337c7790cdd1cbe3c7876a8d571e3c35546a58f1e1a92342c78f0d091bc63c786f08e0b1e84382464f8f42193a395c7a10ee91bae3d087328dcf1e8437546738f3e19ca063c6e7018d1aee37386ba8df71e5c37d467f8f4619fa33bc7a30ced02b63a780ac8e171d3c39546ff8e9e1bfa33dc7830cf509663c182588dfb1e0c3c046bf8f061d92340c7830df915d63d3857488a71e9c22945e38f1a178a33fc78b0bc515d63b685748cf71dc42ba46778ede15d2229c72f08a50dae385836a84b31afc12c40c78d02031a056c67f0159022e33d808a8ce719cc04546598cee022a006c6590019195632a800c8cb7196c0064b138aee16d2504c5f714112a1626885e694c3153c53049e9807a2a12166c5fb059927561d689e8937b) (ReplayFast.packedGroup 6 0x252449c86810db624a41a784670e3e2cf2675c7a90f5e1eb44df86ff0dfa13bc1a785cb034a33a6025826b0435339e16785d709922d2444e87b10f5a158c36b86bf111e20f2672c5a7113622645698a11065a1ebc3d6870b0d7e0ffc2ee850c99c717d44c08c8301d2122c2e787b10dae1ee2670c4d70bcd314e3ff8c53112d337e44f85290f920cac19c850d0ac2132444e4b27877a2c9a66ec0f514f2178420044f18bba13c25c3c1af170d336e20085d902b5336601b832299af16143104cd58aba1842663c859103e18842c88cc6997f32fc2e54cd3859e3346174894b0f71261e4c382e8999f0edc2a785ca999b05d43ff8ccb81ba207a664c43714e5331e44a86230b3232c2662c93907d1330e3be89bf197133063c38667024132fe3af850c997b14343b387630e161eac1ff8cbb8bb2312265cc1af09d932ce659889c996f225c65ac43b0ffd32ce0d28b6d0b2a2162658c475162532ae2a483051745325e64b8cab112a11ec23f846d162632be2c8881a995b1aec59c4cab8c821882654c32d16b5329e0ba827500be0edc2a781210d221a3c37e86df0e92172c1748635096532962cf85a7184a227a651c641188932860cf8615043a088421b80b300f1313e1968c4e993f28ac4a582e8993b1c2c3b34b918a6e09d40ba8b9098bf169c62f4c9b859e29e264cc477192f19043114c95841a297408f4b7196e21732649c6810e95324613a8b38991f06ec0e1837a991b22542c685931625322e2688522991313441334c87825e06040734c858dfa1b82641c42112c5320632786ef065d31d612f8c7498d731ac090868d125a24e4147802907d531fe0d9828e98d700940138c6a98fb31ec57f878a98f704dc1624c7982ea03b4327866b18f20ba436f86e30d1e1d3409084b3014e0edc0324c7984a609e44f44c7794f231043cb4c75833a08da625cc4b096531ce14182cf052d2a3618284c90bee0cb454689bb0e2e1c744a686810a1a16e41a34c7185fa0d72637c2e90d7e1b82636cc0509d52e8e0d78ba30bbe1774635ca0b051d31a60e58a4498cf0cbc632c6f10e0d2e8e0d78ba298c3143c28681d518c1318e2c48587126d31864ab832e98bf075c515851318bb1afc3694c5b87f2316601a832498af014c0904c558bb618e21eac3d307aa24da629c10b130103be07980ef0ca53146144828b0c9d313e2fc853d189e177c2ee8a2b18820ffa627c5f903ae14443b487670dae1c2c51585e107fd31364be85c498971a3c3a44c498be6124431b4c4787de2ecc17f899084cf148c28f826703e93116213860e92bf257c08e4c43860a152427585dd07cd310638586d4987f25f42e54c3d821a0f7c4f34c3b809e1d5c526ca4d09d530e64698335120930de44e8a2f11212bde57b863a986b05440ac84b09867095c12a82069863132c27545a58bba1442137c26f0b4930be1038c2d83960a9a615c707099a1942614c7b7104226425e5c70505aa2f2c4c84c278e0e1bc44c88499065d309626c81f10a41308e24584c4984326fc49c83090362293a60fc39f074612ba60ec2f105da0f9a5f0cbe106191c3e38783be98370e7c1d285c4835313340d44c1989a2155c27f4c1790c21efc42d8990982b23a445d87e713210b5e16b883c98270f742f345a18b421432464c29511920a5a16bc2d7114530460b88658981f135417d4c0d80a606c41064947928e0aea605c20d031a082a604c257041516962d285c697932edc5e48c078b121c12602c5890b0e13a4386865b18070f441f54c018b8e173412b8a6f94de0efa5ffc73108d12ff647b801f002a00743c542d785ae225a5fdc48b0c751e8646f87a085af0b5c3114bf981d22a025fac5ed0c7d283e2b5851e85af2fd450742d585ae0b5433a41a9835213b25facbf50ffd2fde3288b8a97eb0aec3ce866717aa1e6437e879312721e443d28893111a1f1c2fe854d04ea19242538bf512a605b454a85e90b9a171c5f485a30b5619d439f87050c3618ea5fac54d05761e743338bd50f321bf43c989390d76224c3e38a9505a209d42e685c717d2169c16982cf04ea2e2c33e86ab0e2a0efc02f8b39041606340f14b518b9a2d441de867497e72f441f48bdb97ba2f6a5f8c207004a082a5f7c46509612fb601e803b023d2fae1cf83a50b952fa61c2838307dd254e2a6827512a6181a5f3c2f905f6179a5f2c39f074612ca5f1c30d13752f86029802904192f7e1da8467095d2f761f4838907d52f6e32b873708d11cfe5e886730cf21cc439f849b079a26ec1f4838908d12f6617882ed07d52f5e2ab8b5c97ab01640b881208e77193c39d849a97a705b40ac811a97a30f3c22783e8979f129c324417389220402056c1730159114e1e78465091e114a503c3cd07a2281c0804bcd8ce619d4374864f07a20fa41f583890619054e0a981550c7509de1d283a30c6d02b602c8277077a02b25a8c5cd0b8e0ed45a84bcb8b5618e25e4cbb709e60c1c3824a0f941e20f25e2c84717892b860e58ae0978f16243834bc5802a007c00e876a941f283c4514bc396e2172a4dbc3b7136d2f0621e8b4a977f1aac0f14a0f941e22825dec5a70be218da5ddc4b3177317042e74bb78b0e132c2764bb581d2046a5d9c3cf08ca0fa25d8c5cb095a173a5d7c5a30b0e171a5d6c3110aae13f24bfc5370b4e25fa5d5c5f31215))) (q (q (ReplayFast.packedGroup 6 0x9c417444e18d021bf41a385cb04e22312228c3b7092a12442d385ab0b46231459e846705fe12d4649834685cb0edc0ba827900b633042e585a70c6a227c1748a670dc20c145a7889c821f325c44d87c7111a224c30a85290e02043c44885610ab6159c44e889f107a13242d385f104ea0b94248848f08a20ef465f85cb065e330c3788587178d114613a85f10b4e132416882d317163184378894d065e1dec65f8baf164d0b9664b8615021e22442b3883d04ea156c44f85f10b4e158444e84c90e020b4416982cb179621cc294889b0f8e223444982e508a22c9c30c858712fd11462f8861b0c6e1eb435f8c2d0a1d0b9664b889b045209d416882d30f8e223444985cb05ca1df431b89bf0c32186c6798cb884530ef4494410f8e02325c30a852911360edc087889f0aaa157444e883d04ea08a4228817700ba12cc3a887490e961aec37d86fd041a0d3c27485cc88a3325c44d86150a521c04087889f0aaa22742ae883d045215d42d18275076e0b4416987c7111a224c22887470efa12cc25785cd0b1226442328ccd112d11463e3870111262e2c64b889b0c2a14a4087889f0aaa22742ae883d179621cc11485750c62168c13a83b705a20b4c165888d137e11442e685891322138427184b30e8a1d4439186bb035e13bc59c820d040e1ffc1a081cb091a0ab4085889889c70b8c38044e18d561bc42ee84cd09c2138c0f182070d621ae439186ff0e9a0d1c1a784b30666012c02f816b08021ffc074812e88a31f1c380889317161aac34286f1192e226c30a8529021e227c2aa889d0aba20f45e582290aea18c42d1862b04ea0edc16882d30ef61e1c3bf87850e461aec37d874d096612bc0b581750ffe207c67a833308a21774266840103c603a4105804b025d11464df87c7111a224c65c85891322114433f84010187030c07e457584ea0edc16882d30f8e22344498ccf05ca24a43be877f0f0a2e2c4df86fb0e9a1bc425981750ffe207c67a83331892175c30c861b1322162467b422984ea0b4416987c7111a224c3168635199e1dec3c3877d0efe1aec4df86fb0452017454c4229876e19d467686bd0996161c2ba81a90451043e19e870105a20b2c5e58873192e1854294889b112a1f243e3888d112614242d385f106722f0c2458ad31906106444b810b021e1ffc1538b91039620f42b181eb113a027c51984c9060a028459e850f0b0e1d844df8c3097870cf43e48509067217c42d383b705a20b4c29487c7111a224c17286370c32186c49485d7132228cc44e8563107a09d46678cbf0f0a0cb43a6889909662f7c0ba8c52925305dc13c8bc309650b963d787ad0e9a1bf425982e50b951c0664b86150a52226c3e487c7111a224c380883d0aba159c2b1889f0672224444e85a70be213241db8ce5125209e41388a3318e21ebc3d6874d0d7e1bf428785c50396161c6758b3d05fa0c14257889708c6337e1eb83f898e3169c5a485cf0c322cf2519c3b70992162418089b1138213aa494c891076e169c2e5877b0f0e1df43d2893d12722d242e782e90bb2122c2558c8312511c065e58873192e1854294889b0f9209d4380889d0aaa158444f83391122169c2f88ce5199e1dec3c387a5127a173c4b2848b15e21ffa380c275179621cc64b86150a52226c3e3888d112631c466f85a70b56168c44f855b11220edc38082e90dbe1b8437186fb0dfa1d342e684b5096616242278491092a28cc67649df8c362642380c893192e226c0b78615179621cc6388cdf0b561f1c0bb881f02ea1ffc2d3889f0ab622441db85a304ea14a44468cf90b9a162459e8991035e1c6c30d815b118a33d44ef870099f3325c44d816f0f8e224c0bb86590de2207c0ba87ff076e22343be877f0f0a26fc37d874d19da12bc2318cf50666056c2eb861b0c4a26442c28cf7860213aa67ac347060a037444b4ced89222cf44628301068d337e13a85291136173c2458ad319be22441db8ccf0f0e1dfc49e86fb12ca0ba43ff816b02161064097832b00960d3266fc495092209d429487c711260cf42ad889f0be2132463785cb0ef61e1c4a6893d18c205dc1744c6f84ea0ef42568c6f18c131c613a85290f621ea43d6893d0d961aec4df86bf0dfa0ba40b7817719da172c66783af1122156c44f85f10992337c0d78a9909de012c6384ced8f8e223444985a70b56227c32c855b112206bc54c805719c71f4c1474bcb992e18542948ce30a1215542ad855d113a20f45e58ced0f612f2e13a889b1122227467385a304ea0edc16785f50f8e22344498cf50c76056c24a848f19da0edc2fa87010f0e17342c48bcb14671c1c02e86f1066628ca67ac5a30b5609d43e3888d112618a430d8ced0ea21e1c25985cd02de05dc679c589132133b63658a8299cf226c44883b7059e17d42e585cf0c721dec3c3877d09162b4c2ed85d9129224f449c829705d203a4255841507ae24a2671c2cf0bea1854294889f0b4e339c6718567107a075c28787690ec61b5c3d58a2b0bb62d22671c89f0b4e0b3c2fa8c970c2a14a444d87c911220ce46728cf119c633b2678c5a70bea1da43b186d70f562d242e785db09160a5c677c0e9083133b644b8891076e339c2d382cf0bea14a43e3888d1126124c28781cb03ae20f42b1889d060a33ac5a485cf0bb6176430c848b083203a414b86cf0da6) (ReplayFast.packedGroup 6 0x21cc15982b5107a1ffc0ba897f0e9212cc25883af077a0ed4339873108d6186c24683d316b61cb4392859f0b721aec4df8983041a2ea4025889d062a0d924c1c0c1056620f40d78cb292ff05d42f986c50e4e10141ff85e11656016402980ef034e0a3a4b5c5f3192e226c3e3888d11261bdc39383ff0bb218ec3d8893d199a0ba24abc4851529066666388990be6325c56980c10c1a182c44d87c7111a224c0cc82b7056a20f44398275059e1bdc494c2cf04ea1ad436887570ec61ed444781cb113e148c268889d035e2d7a37bc6df0e921dfc3d582e90b9e056c0b781770b56168c30d899116a22c9c1c684ae833317cc44d87ff033209d441e82b310e60b5e14182cf01ea29e40e3c6d50da21c2c3d58cda8333226c3ff817510b21bdc17482cf10e60acc41e881f0332012c5958749096612c41d7846306b60b5c18a8a5f1139066644d836306c20ebc1c784b307921d2c04880bb00fa1bf42e585cd0b3e169c6528585113e093c0cc851f006e134c0e346f78ffe1b7c371868f0e9a12cc1d78ba506c518f664188968b7f1064550816915e90ab615382ab059603a44b585ce845313441b9858d021f2db466c84fc8183325c44d810f018218f4156822905a612540b7838b0966170c37b86db05d10e2e3a287510f4a24f42e785bf05d10ab6060810f192e0ab4569842b12522242156cc9711360ed408782ad17be12cc44b817519690ab60608cc7021e18243e4874512921e941568897084210dc44883370a8214d42a7889d113e20f4268838b0a450ab63a389390e8a1e940608cc7021e182464b889b055a22641e68bdc855b10ac44885410a6a153c229889d113e20f42e985d909a20ab431d463d8182331c0878609192e226c226848f0c7a25fc3a2874712ae24e444c842b0842224444b85410a6a11941e7889d113e0f9c2688c8d05fa13f24bfc4b3095e05d42328cb692af0f4c2f9848f0c361c8c3d2840102b603a416582cf055221ca31ec48f076e1bdc4488745088610dc3ff889702ea2fba114c0c1021e325c44d89571122110c21584370ffe2264569889702ea17cc31e85a70a5608a430c8c490f621ebc49e870b0e9a18fc3cb84b301d221cc2e189dd055108a62d381750f8e2234449864d0e0a1dcc4bf84b30ea21d2c49e86fd09c619d413c822892ff1f1c44688930dee2c9c36d84e28c7b224421b8897085622641e684430ffe05d43e3888d112625fc38386f1066218f43968723127a1d142718b27096525fe2f986190b4631245ad87b10f5e0cc449e874d0de2138c25983bd0cb1255e06089298a8214d42a7889d113e15d641e885908a316542ba440d85d232142e442e582ea09e402d8b2c855b0b2c167887303da0ab420685228453162c2e440c1998e043c3048c9711361f1c446889305ca08a40b7817502ee1ffc221842f0876224444c8897076e0f3422987010cea1a5c22880c10e091c0616885ab04e230fc2e7445388ce0bfc5ef813193060f9a060c5f30c36119425787450e46114c31f80c1026111461e683b70c32168c62487a90f5a24e437e845107d508a63e3888d112608a41db83bd076a2244221842b086e1ffc44c8897079a1bdc36d874509c612c4232870112521c9c3d586b905a62ee417446b98be61ae44c883310c32168c5ad4929912210ac44c85f3086e225c22187ff0f8e224c31e863f066203cc4ab47018be61f1c44688930b4e1c043d787ad0e161afc3cb863f10e603a40798991099e2a0428747018b4e284462482d30c32264237bc3b7112210ac44c85f3086e225c22187ff076a0ef43e3888d11261c8c3d2863d0c7e03cc35c83310b4e284462482d10d7b18644ef46b98dea1bc433e8b8b0b56173a114c4b30e8a1d443a4874b12921c8c3d286bb0df61bf4114859f0b4e227c35c81cb071620f413a82070b9a06942c28b6d035e227235cc7c90a421494268832b113a18f44488337068e108418288968c7b10ac21b8899112e17cc315c3cd07fd0e2e0e581ed10e617d4167871b052908a62598751127a138c3a586fd0e921bec33387450f4a253411485cf0b960b3c169826b04ea21cc41e88590c56012c1c58891088604843ff438b8b9609d441e85c50f8e2234449834f05fa0e2c22886b9112e227421085871132264430d8c488c57088c11281cb03da06fc44f863d113911462e58275107a0bf418286b911390b96663810f0c12325c569842f085610843ff8891112e18ac17e8305113a0b9444f84d109fa304c64642e5860a227417f82fd112622343e38c97113605d41728451076e17c45c8883d0d721dec3c38cc1129a24f41a084e30a1a133c59e46b98b8a161456f88588c57224c44687c7192e226c663810f15a610ac4488421112e10bc3ff81750c120b9422883b7091e12542708b91107a18ac34089410dfa0d3c2e5804b04d609c411288590cea06940df8bc9113918ae41e85f1076e05d43e3888d11261b843a587ad09c612d433a84670e0a31c426782cb059e21cc35c834f00961af4287894d0ef6172c2e2826b0b0e18ac11246bd8d22072c5da82ac8d73133c37b86fb129a1dfc28785cb0b8a072c1358587043a18ae586885889c3224c44687c708a20edc24a8491113e1384370874b096a119c27188c5167a0d1c37d877f0b96171413a85850b0e20f442c889d0aeb06fc5b644e385a2)) (q (ReplayFast.packedGroup 6 0x18524bec74d15c60f9a3e4c1af040d1bee29585f10b4e29d235cc52b1621197e2f985a714ed030606088a28b7b07c415744e18646164c1ca8624891b152c182865f03560fac2ee83cf18d9066626a850309fe164c19140c5876e12ca060c0c109c21ffc0918199198e030427087ff056e20f42a782750b7a21cc1678c970c16123444d83b70c1a1ae40b78177103e031436786d3125a1bf466785a7113e2d3c541889c818b1ffc14185f507f6226c3e487c711261ed43dc8a2b0396074c44f86590d0a03fc05f80c50df615d42cf852112d7136406d82fa8df7122c25584150bca0f5c29088970b3e0fa44e18cce8d73153c13a8283059e17d444d83b7067a1f1c4468893193e0ba444f86db0dbe1b8437189490f4a1ad437d8b4f0e9a1ed4673889d0966074c2d18a99092a017467644e18b7a21cc1418cc7059e17d464b80c10c160664246889b076e18343e3888d1126045c0ba82b903f6216435c889709c224a4074841708320f2c2458c6b09661d143a889490d961ed4147818d18f124a64c987b889c316f443982cf03320cf464b889b0f920cac19c850908a22274182854109c11cc620b8731082513860ba83b705ca0d1c27086fb0e9212ca35ccc97198e03042de8859022e0ae40cc860b091a0cf430687c907ae25ac19c86b907f200d422883250e5b166431246b9890a207a2decc970182066444d82b3056a20f465387fe891b226c1db889915a6123441e85bd10e60ad43ff817500be12cc2e0cb2b0e9116f644d83b711322b4c246883d0a9e09d42f9833d0f920cdc3e3888d11260b3c37b8ce50da2227c3da81cb0a4a167c2bac5cf12fa333a246c5f3056e0acc3ff887302ea03d416784b30f721b5c3a841998182325c44d81990b7a20f415b82b30ffe21cc0ba85f5059e123444c8ad301ea0e2c25985c319a1123606085bd107a0acc4398283059e17d464b889b056e1ffc0ba81991122224c246889d0a56227c58d86cf0daa2524368892d0d261d3436d87ab05d2138c13c8bbb18fe048424a895a891b331c06085bd107a0acc43982cf0bea325c44d82b70ffe05d4448860b0f8e22344498575113e170413c827110b216540df850705fa0c5444b848d0e421ec41f7846718e1170666385a701820acc43982cf0bea325c44d82b70ffe05d4306860b0f8e22344498cd105d203a407886db0dc225243d286fd0f6a2d242e781dd0c32186c2458b27082a17242f283df0b0a13fc55881b9133d15d62ba85bd8332224466380c10c1607ec29b8543113e22742de85c116ca2d722e0c4d10182325c44d889915a617040278cc70182182c42c859509fa0bf418a89bb112d17063e3888d11261d243d585cf18920b3c16982d10c32186c4398b27056a1ffc0ba84b28b7b331c0cc8537113e150c44e84d1112203043058c9711361f1c44688930b3e16ac2de851f06560cd444c8ad30be621642ca84fd05fa0c5444b83cd07fe1c94391872712721d143d583e709662f7c232816f02ee1ae20ccc1991122331c060860d0c16170413a872d059e21cc494877f103e25fc44f833516ca27742cf851f0a4a17945b349dd8b96171c1d7858506c60d6c312802f090a0e54194497f912206642e082750182325c44d872d059e21cc15a87ff125221643d5877f05a20b4c1fd87c7111a224c2d385f10b96171c1de83b512fe19cc32c87690ee61b2c35d89dd146608340298b949467161440f8859198e03043058895034a06bc44e858b1712141c2b68395196124a644881990b821cb416788730eae1ad4494889f0be2169c3b186c5192e226c06082b50ffe05d416983fb0f8e224c42c89dd18c2016459549dd998e030430584c70bbe132444e89838b2a13fc0d2828e92ff17c42d383bd076a31842eb84cf167a18da396ccc7112206642e0827507f60304306860b192e226c3e388930e5a0ad43ff89650db61b7436f86e10f4a26fc35a86fd1252227c2d385f11692173c2e585d7092a31ba494ccc704ea0304306860b066a260c5b28b5f11391cb613a81fb11221f1c44988730bea0a0c396816f02ee25fc494877f0f56277444f8b5d113a06bc5d8859f0a4a072c58b829493bf12b42e549dd8bea0fec2d38cf11692175c630497f8bea0cac19a8c5f113d1cb614185f504ea327c174889f0dbe0cd449445c1998e03043068c9711361f1c4468893107a0adc15987ff10e605d42fa82cf0506170436d86dd0dbe25244a687a5125a1a3c3da87b90e5a0a3c09080e9031a009420c848b18f11706167817505d2138c13c85c092d70f5c20b8c830e63059c06481108e5b0cac19a889f0b4e18f65a485d70a1917062fa87c7111a224c24687510f0e1ec45dd848b092a123c2dc84b50b82169c2d1889f167a0cd4233863c8b8318e42e28619071a2cf22dcc5c1164e186431c448d8506223444986cb0cce1b5c3da87b91636227c0ed89e9051e009409041999122030464b889915a617cc0cc832b091a09d441e82b705661ffc43980f5059e1ee46208404891b1f2444881990676142419588990be6325c56980c111361f1c4468893091a225c1e683ff0e5a1c9439187270d7624e43a287ab0dee2f7c16782d305a221cc15982b5130620f43ff820d00b22ecc35c448d9132325c6638ad30f92066419d832b0be60304306860b11361f1c446889307ca25ac16782d305a2) (ReplayFast.packedGroup 6 0x5423e859707860e6a6a2c6390b462fca590c27516412ab626c81b715591b3608f86cd053534a636b875c98e717d463945f989920adc15a8855111606bc29885f90506075c28887690dae1aec51582e1144d2e8654186c917421b1a673c13908c11e5629f87950c0116e61cf85b8980300fc6004bf397b22fca613c2ef184d32860098ca0940f0bbc69449ad85e2281a411c019104517b62f689ac99771574673413f802e04fa37bc4910ded2f365ec8bcc988f30746234c0197d6300239fc3a30e7d0ab62f982ac97e70e8c5f94c278746309a51fc54f147d17de2fb8cba9943066c6504cb38ba632ca68dc5f31a351386270832694eb0e9453a4b27873e2c9a493c5fb124d2e9e01f8ba699bb17ec66e45a98bf216a2077c03d01dd2b961d18ae4967b0e8c59e4411884a1042694c3a31a5134862f28d208333004c0cc43d38c360f4a1eac2f107a92a3629a8a8c940f00f45034c29904e30a2411c2b1104522ae3dd88aa939734544e54a15885a2852673c2b319cd33962ac8ce494f7006453d465f8a56197a4e6c5ef0c011c6613e89cc8a5f14bc38c4cc7998e27126a1c2b31981343e2b28d0e80a30acc0284bad89a22eb2462c04111891f761ef87dc9647218c5914b13912a2c4a4f9c8f313e52c3e5878d4099b3011c66c473380921cca19dc04906750ce602483389a83030445047e980fa1fa22d0c3cf07a2196c2d04d3f833a07da2d0c6f50e1a0cbc2d04d3d8a6e09d410345e394f21b5c2f14d3b8cfa2d5a69cc75309dd34de11882c6946f28dc08d4115811e01bc08a812e9a6b23545ad89069a671b7c1744d3192020f5c4854cfb82d2116c25147cf892231da09fc13f003600441be87cf19f60b1a645c1ed191534be2ca824e9a5b03843c04c4d989a173a4e6c1bd139934ae54a85c69a5312442478c669a4f0c5450bc565142d322e2ac8c8a92a3131c2ee89510a0531e60d58c789a4b27044d8498d8a4a034606883f39a2a2632087c4d10a3e2d841b98577021d0cde2688447066e147c5b0857707e613f2110c049066d07260e48079044107ae0f582d9054d348e3ad874d018934861fc803501920bea68fcbb507ae10842b1855d0672320c5ba837108aa316a5adc5350b4e2d6a53dc01b14f534761ef810d0835339e673861487730ee40bb84b48d2b14bc26486949a3712440ad85d907fd05961558165054d34660fc801300f2265268bc3e30bcd34560228047055509fe10e81c904fd344e13e8067037a08923afc75f0b8d33ce0678cf28327064c0ef4d118be20b442d886388b9316142e44d0f80da07041124d0d87260f22685c9c109d9342623186229a0f0e5c1944d058b3e1492681c3cd1a0317dc2488d010b4e072c1564d018b4e17cc67a8cbb0ec603a43d58cff855233361658a1086af159c30a81ed04460d5c29280d1199933f619a836099f7098411b42d58bea0b5433a8cf9892a18ea4eec4c913b933de4ca81f8997712442d38cf50ece1d8c38587ab1976100267ac4c90a56143a663c36d074e0ea4663835a99e7057c0894cf180aa0482676c1f1055533ae015812e99b3146419c4cc7805e0ca2560cc3911f62134655890e83930874059822080a307b402881c9054e157430a8ac103da09a453385230092331a560c1ed0aba270c5608cc7866e110c4c641c980a2157430a81ed1592004400b801b05560a9c0b28cd91386148466384d10442088c0e48b0184b62c0266cc1ed01a30a9c13482ab01a2299c2f3405183da298c2ae861519ce336402881ed173f299c5cf852299cf07b45cf89c299cb13440e081b905ee148a527c3050a82172c3be8939137e293a66cc55d0c2a07b45cf8ccd808607b42ae8ac91386148c26c82ab054e2f9c0b2826900ce027a663c357066d2c264148b08826304c42574cc389a215542918b610a3e07c42bb857f0bce2db427e82c901a600dc17c4cc18aba185265ec7630f561d9c38585f307fe176431b4b5b865a17cc2488cbd0bae17745ad4af78bd20aec1678af6997f0f5c20e8cb988ee316a65bc8f30b1a164c4f94cb58abe0cd42924cb3879617645fd84609963098413281a2992f007c64b4ca987c2032c2304ca5803a00540714c97803a00541bf8be6992706bc143828e98f313a460283cf07d524c62ea85df12621812637c463096931b61db84ae9857132c6154c5f8216108c4c04c53891e12ba61fc20713d6181261bc3f916070bf458184ee926324c427649f1856227c2618c2b1020e04ba616c6ab0cb130660d784f297970304450854d179607b441e4c1381822284609853f1139304e45180c11142304c2a6883c98270304450854b0a66224444f88590b2a06fc60c4bcb818222842a5853f186d2f1e05380a309652f0e2f5853b0c0116962d283fe97730edc4ad4bb588421852016c223043a00b44c98078974f074c0e78652974b0bf40258360972b199c3d844038bc2100a5c8c3d708421cc25c1c20b13320a6a5b3cb490b4e2e9a5afc6fd0b8d2d762758b83068d2d462b18614965724e41f34b1b8aaa185258bc0e905552c4615985630c212c361598cd495eb0c1444847c98a861f221e9c3d3092e17cc2d38ca887e70fcc2f34ab185a20b4c4c84a818ace29de21b861494eb16ac2d1899094cf135c2da4a33805600cc11049dd8a5613b24e1c55d0a49264e215897f8ace)))) (q (q (q (ReplayFast.packedGroup 6 0x1b2c49c86fd050202ec1b5801f090e189c1cd80e50c920bf4193828f094e27bc611871a86d715b42c1859f0c72171c2e5861b070e0dac3bb858a894b27942a681471aba08bc122826b0cca090c0db819b034a12943ac8902894b12943cac2cb15fd12964f2854d04d619940d287030f3a1aec106803b0f321bf45f582070f2626fc365893d0f221e942f48243036e066c0c586e50e3e1e542cf85ab0b4e12944638b0313f6078a581c6a90d5a2f24045861b02a51296122822f1aba0b0c12d82810176160c252801e8f2b1c0c3cc86fd17d61e4c4df8bb70f221e942f485c70f2a18e45d885890bae186c27782ed060a1c3e326870e93cb3574117824513c609ac3328243036e066c0d28855109e14fc3acc5e90c020b0c3c8879d0f260b2c12d87a50d9626fc14080bb094a007c2c1859f172e18e2332cd5d045e09144f1824d0b0a35b448d86650c8721543218135058d19962f4853f118e23d43f986010f221e743cc89490d761bf42e685c70b56169c48f84d90346072c0f8820b17e2222c05382cf052a0a6c3728c5102a219d2252c48716060e6a0a3cd5d045e09144f181471ade129426c87e90eb22bfc16589e503460694332824b0b0a246c49085470bd21c0c3c8879d0f261e643d2893d0d7626fc37e85f91832175c580c63b04ea0ba43e4820d0b9a02a40a98345070612b46004665894a279457f87e9028e096c332816109b2006c06e82bd05be0fcc538c3d70bcd279657f82cb094a1fa412287591ade051c6ae822f13c6072c0cb81f1048e09ac48d8921111617bc3e489990f6925e62a389fa848b091457f47e983d22ab23accd6f10a9190e00c8aaf04fa2792252c4a515fd17e612582470b0a069427644a5894a35bc0a38642894b091400c866502c212945808aae894b09144c58d5d045e278c2528855035e246a252c2451316357411789e3028e12946ae822f048a278c48d814700323574117824513c6199449085850496058412d809f017609340cd850510aa247c5e184c90f2626fc27782fd0b6e160c00f8483073512964c58505124217a448d891f05831d644ee4147845e00646ba8147086e29c42f282c3058e09140b085f9032e32c4125835502860b021aac55b0f1a1482160cd6f028e10dc538822f058609142f282c110aa051c21b80191aba35bc6ba8a71045e0b0c1638161048a278c2f282c10bf20694658824b06aa25e42528d670b0a1fa44864d6788f213124bcc0b51acd1fa616589151236247c5088979170d0d560a3843714e208bc161824507ea00646ba82c702c232c412585850bf2065c0d285e5058235744f182cb1ade32b41d78393003e15dc1aa83610a4e14a46b387e9121a35e448a4a9784ea2a5a6bcc91f0922169c6264d77922e2a0c4434d678b0a274c6bb435586aa148419d4cb1886e096c04f80b301760fd4656c36506ba156c19d45f9828e10dc53885e5045e0b0c12282c1058e05846ba8019048e32c40d1809f016602ec2fc8a770ab60cec1fa835c8bf30a7406e82b8858308bc54081b7155e08440d14147845e00641608433028e179416182c7048a05842fc81b7155e09f4658809e8bf3357411782c10866051c161824513c6179423c8d751ade32b42fc49e38376278c1264cad845e0b0c16381610032129465680b704b6131405d809e995b08bc1258247032e359a2fcc4330ad2185442a891f04ea236c486891b065a06bc32f85f90ed232b440b42c181ba0b026bbca9704ea215254bc8551116246c54b891e9ad7191c30742c185822bfa530c27510990b06122822f1ad609340d282c1003219940b0825b013e09f46b78a61122935ae00c8d5d13c61614160866502c2096c04f827d04d60b2c6b78d6b122935d61eb842114e135ae27d86e10dfa236c1db8d690b9913ee27d82e89ad3358c2a0884e93c7163c6b444fb82ea205a160c245045e0b044f1824b048e13ec0cb819b0ad2359e2f389d50a4e0f5c1104245845e00646ae808100fa007c26d82c702c2274c16f8cb104d209142c149e3845e00646ae81b7155e229c040801f09b60b1c6588d66858308bc00c8013058206dc453807913c60b1c6b3c161013d0b066b7822f003235ac16082d9013e229c0cb819b0c8e183c21082210a4624346b389149ae72d6c48f4d718f4a28426b5cd6f057235aa6b7cd5d090a18946b6c5990b22007a6b5c6470c2135a62cb801e9acf247c6b2cb5b11b52d8e426884310962d6c4284a719aba051c6b0801f09b6179a4aacb631105141628285430a6e245a282c84f0a5621420a3c22f0032357457f81470376135465885050636007c2c782c7049a05844aa450589aa06ec1fc85050906163c00f4147845e29c41fc8147058d29c61178013064a0e5c538819b0bcd358e2a1854f11a9298642a881714c2236a6b0c30f09060fe26afc42f088608821ccc6210732188a6aec1390cc931e621b8924926324c41474b3998fe31e414749eb8a9a181c4f58b389ab7281c2864d59860a29326abc1390299355603f824e9aa71b2c6a8c939138d353e11682469a9b04e4162457b8af60b0a566c3df1599352e33c86870201352616788849a8f2d9447e4c7d835a069c32846718ce21bd234cc69902f10c7618e8cab12350c76653891515d6351c47b82c518fa04e418e80149a8f2bac3fa88f713a60b1463e807d0272) (ReplayFast.packedGroup 6 0x262c31088df0b0a16544758543035e328435a87571752295c2ad88cc994309d436f877f12ca173440483b7056a23342ad861096a709d40fd837506ee0db41488c2311de25ec29485550ab623ac46681af11ee2c244c583f50c42237c4738585076e2d4a611c2cf04ea0dd41bb836d0a6e169c56a88f70da22c241fa87ab0bf2239a600c41907be04425dfc0e9080900be1ad802f00ed2ec619688cc972f1f6404d809301b60354511879f058d2d5623f86269657124458ac71b051d2c2e0d786c296070ea41d5841d12c52c0658e8526956f05dc33e4aa583ae0a4a547c1bd1aa927be0de8031049d27963ec809b01261d043cf81b7049126de1d483ab075a28ac14a829711de072c0748a8e92f70ea404e83ad0a3e2b2426c81f4862f0ea404983a7086e0d6c4e2831700ed05160a282c6926f01d44e242c18a5a0b02456c3a9075a2ada2dbc283059e22b21f9c31506b50876159821c8727053409b80e10e8108ce2438475003d0726231848507d2237a0d1c9e507e601ca0d0c47519cd0666683835b137a02d4686407387ea01cc3128463090a121c0d081990466136c11a858307260b0a0ccc09b013a23bc47388df11d607240f381988343135449b41998566340c4718759132620244668175136d01ce1fa858500e60db41bb809b013a0dd447788e70346121430e88df03320b7c1598b110c2223ac2948567119a14bc1db8d24833316dc00d8aff058616740d085630332179c5a283e283470fd4473809d0136188c0d181c985be2bfc43141a386da0ddc2db83a9013a0eac00982b303ce25ec1178595034623ac2f281c911c62d6c68188cd1502237a0e4c2b308261d644c98609039125ee0f382b312f616722dbc1b9036e16721fac641078f11fc311439384d216da039c393046608d416182c7026a136c2f3837d0336004c00d85850b1a01cc1f18d07078e0b7c0488d0d15490f1e1598993160101ce1c982330b1a136c2f3837d13160f5c19d858513de34341e380730ace10dc1fa836093df066c1fa89ee8727066c1b88399090e190431285850b260e5c1c989ef0bce2a941fc860d0c1210ec6504aa59602004c00d8aa501c927be00d89ef16062a044c983e296072a5c1eb8b0190d621b4295886510be14bc3ab877f10d20edc4d84aaf949e219a4f7c2b70c1618344f783d706760d6c54bc86d14bb219c4348a4f96b6217a513c9171a6a243a4f7c01300360392119c19b0026006c00f813908ea0b1c312819d046606842ce897b12ce0adc07249e591ee066c438497b8372158c13f4937837225ea1f9c4d90fd207a42ae8ac90a420fcc159887108af136422b85e687e713640f4855d0a461484564801b126e18542f38d5f080e0fcc22bc9d508ad278e5da8a77044127760b281eb013d25be21e8427044124de3f488708b67295c2a087570efe0edc2e2445789b2189422b8487003e08d416385830b660b0c09a82de8f2b156c585477796aa277214dc1af122d0a4e14d85d505251a7e49c89bf1499190e02f820b14ba0472252cbd9115d0e6e0bc869f0b5619e21b5c43d0ab60d92193c1f10b7a048c153425b8f5218e2122c94901d231ca121c54316aa2e1a0cdc22f048a090c123819b032e06945578327002635740598d6d1242278c0a389030b0a006c07289d504b61d6468b425b90aa246c4458a9715061484363855b1282295c46d42439aba08bc12289e3016635b42c282430c8609ac12d891a84bb177c2e8829484b7150c11781af0f2a096c103836b03961d5c0d1877f09b225bc48f425b835e1ac43598949137e2e1c276891f098e17440d181cb03e21ed444540b3845e091412580b304b6247c12e87951aba08bc122824d03361ddc0d2824b04d6278c48d81b710aa169c2648543028e240c25286c10e2e1d4c3bd84ef0b960bf41cd47778b06007a1cdc3af0736118c4e344a5848a08bc12681a5049609ac00c8d5d13c6246c0db8855094a222c2f885a7064e248446387f3033625343d28cf51692173c0ea861909160b0c4e98583016e028405d801f07022b9459e890d122a109c23e84c4894b0b3c252425d84ba16da12dc245045e09340598327124235740a3819b032e006c12d855b0a460cd468b432984ba16d212dc0b3048a08bc12681b710aa35744f1891b028e240c65588da816718941178245049609340db82c304b60a0405d80b3058e0584165826b0336065c0d28147002635744f1818b0036118c23f84870652007c2b685830b3e188416f86490b6e179c1e583e307f61d644cc8777102223544878b69109d1dde3bb8843109221341db8a4e8eef1ddc49b880b100a333c1828b2b0ef926662158b14926f150c4b286db0dba1b7c37087a5125a24e435a86fd0b9e324c1068c0d17d6171c247803b0b120fa445789368eef23ec56085231956156c4694759856a28c2332c64b0cd117e636f877f17620ba2252ca2713322b521b5c20709da072c26381a2864f3574117824513c6062c1938aaf0496091c2c28d6d034a1fcc47a891b10aa14fc2f4870304ea1e443ce87930f321e9449e86bb137e1bf410682070bf2277460c85cd0b8e175c58080a70b560b3c5df8b8a864f17f40a3801900263574117824513c6006c1358665034a066c0db824313ca1534252891b11d222ec2f4870305861e443ce87930f320b2c05b825b0f4a)) (q (ReplayFast.packedGroup 6 0xa4c43e474191be0c24183853f0f2626fc49c879d0d961e443d288a90faa0e741478bb70bb61f4c3838bd10c75112646f84490e8125ee227863a92af23ac423c8f7171226d423f86488e830f343c9893911ee0fa41f5846310c62e2447583050f2624e41e68bdd07d21e443d287410c76056c6a247418f4a1c8c454839d0c32186c38286570dde1cdc2348a110662346a224c8df079a0fec44a8793127223dc16583e907d6118c224886315fe2e2447588470e8231ec4144847879a1e4c49c83eb060a233429f88e705fa1e6437e879d0cce112c01783a9073a0e9c011806d06be0d742af843f11de202417182e10242046c0ab82d10b4e256c05385ca88930b2c2fe84a71052218c63d82fd11be23dc22583a9074e2bfc5c4874111d60c14466806d06ba036c22445b3839603a415243f388960ea41d3856507e5112e0178846862f14fc4e64209805e211c0f68ac883eb00bc42381ed0aba2b220d4c463152900be104887d03520b2c0fa82e3005e23cc08b854d03f60c5a0fac2cb06ee0dd41b681f4835323dc104887d0b66129c01788f304ea1534454839d06ea0ddc1d383ab06da17a44ab88090c0e254c3c8879d0f3205ac0b681710f4a1aec37e8b0908fe13144bd88df0352238c21288cd00be082c605844b0c72171c2e585cf0c32186c1c3898e88971f541ce844a92f700bc479854d0c0e1e6437e879d0d761f541ce84310c4a23342c2805f0b8e082c605844b8b4e16ac61681e283530fec1d583a7005e23cc104887d11ee255c4a9816b0b660db41ba8377161211fc262854d0c0e1e6437e83ad04ea0ea41f2844b035223ac31285850b8e169c47784d1154d06a601788f311ee082443e85b306da0dd41bb89571012254c584847f02e205b454a802f11e6082443e854d0c0e1e4c61087990dfa26fc49c87910e4617a447b85b3094e09d445487d5073a171c0d485ab01de1cfc31f4957805e23cc1d685b30a9a07ec1d4860712a61e443c9894d137e218c4ab8435085210fc46f88e3119a25ec5c488eb0ad6197c18288ef0a3e131c6bc84ea92f700bc479854d08c629a24abc16b005e23cc2a683a70756255c26288e308c611dc53488de92af0ea41d58af08b6700bc47982750a9a181c2d989570f221e944ba88e703f622a43ea83a9073a0eac1d688630c9217e437b85a711c623bc08584190836188421685e50b2a283a2d9c02f0b65255e01788f304ea153447388090c0e1e7449e89650b670b2c1ba837706da19246508b12862f0af415480e91471082601788f30a9a17bc300879112920a0c1488375013a026c1bb836d059e0b7c4db81f5962620244318b0915fe072663d80db0e8100be0fd87d90752027404d809307560eb42fe8a571a4a00bc43e8d7b11ce0b7c13a8c23059e23bc4bd86091a82218c1618c7b03ea1e7c29385e50826238c2488d0701b62022017ca571afa00bc69a880907520eac2538a571a4a0dd41d68275194e191c466842b08322dd407485e5079629443ca868d0d2223bc49c86fd0a6e169c0e48d2a805f238c2d989c51a4a295c0fd8093074e08244ab88cd005e23ac18b8543035e182c2ad8d5d11de2ea465680e100ed2ea6264849105fa13bc3a98d010f4a27b62ec8bbc805f129c1d48093074e355401789ec862f0c5c6634957938a12442d985c1101108264e289570b66202452b81fb07520eb430686091752357418b88cd0a9e017c5ad88ef115a2b2428f88eb0396131c0d784ed14b608226aec9c5092217cc2d9880912ae22a43ea88df08ca119c13a8b7701d203cc15482cb12ca1b6c36f87a50d1e173c5ea8a749753118c6bc45c182ea017c2e080c4938b35f452b495794ae35f42d981fb0752024c1d3895711d622b46aa88ef1aea2d6c4e2495791ee06bc2a185b3101212444ab8a57075a09d40ba8243096223bc3a887470d7626fc5d4860b1ab9255e2d988091a4a295c47b864111ce05d424884b10e8e24e45658956938b27144664d7b9af6295a6baca571aea35f64738d7b8c8223da6bac5b310122d6c24888cd086e237c1e683e9009e1d240ba84b08b67295c6ba8609088610ec22088cd11be239c1e683b70a9e22a43ea83a9073a0eb42f98b5b092223bc22988ad0a3e23ac26381af060a13bc09887530eb6118c2328d790e461bfc3a685b308020d3c25985ab0b4605445e389909af3161431288f69aeb0ad447b86151abb295c32088e71aaa23ac13a8d251aba340c121895792ae237a6aeca570c82239c6aa88eb04ea124429485f3052222a43ea839d11de156c46683b70e02357425984af05c605dc0b784630dee196431286b50eae1aac2c287c91adf06a40f14d5d94ae190447383b704ea34943a287510e961c8c35d86fd0f9217340e585850556189407484850c7e237a6aac8ad0ac223bc5ad88cc9a6b0ea41d5842f15e134961b6837506ee2c2268bc7ab0bf1341e4b286db12921c8c66e4cb19802104a4e2c35b138a0c6403b41f5833a07d2600c3a901360eac60049b7936e29e44714a5794ae169c29b827511ee32c466b85c69963295c47b877d137e218c31085850b2a2e1c4754c85990a172a52bc5fd11ee295c1658d411943026c1628a230c45295e47b88ef06ea0ddc1b68a5711ce0fd458448ad8aaa22b25a9c65b0b121c3252bc8f716a621f413a837506ee0db41d688631612) (ReplayFast.packedGroup 6 0x120c2398bfc8327121423884811611047e26c85e5066a107c4f3896316ea011422a8d20813b24844c588348137247448482b31622159c4cb891711ae23fc039c30507d50046008807311e617c42fa88ef03ea21f2039c5e90023004447980730c0500be2a586068023004447388f707ea20a2008c44b0752027404d83ad005e23bc0fa89c305be07a40088809112a07244144011805e23bc0fa887d002203d408f41578aba0adc4c2411f805e23bc0fa887d059e112c1d483ad1386072c0088157012712440e3402f8022112c1d483a716b623342b38093101205d401788df086e0d8c0a2804b10fa03d4167811f172a2842017c01116b62334049880902ea169c248802f11521f541ce83cd03f20db450883690f621ebc3d68585127a1c2c3a686bf05d2138c20084b3096202ac2e180f308ca196459386ab0c32133c33d81930a1d0db60088b5b119a024c40481f910fa112c15983fb01360b2c5be82a886d300445ad88cd012620240ba849111ee28443d7874d0962118c31241f989220b3c3cb89691421051615986148127112c2b38443126d004647b844b07520dd404e809b0756238c64188df00220adc69a842f13260b7c3098b510c2a1064466864111d614a42ae810511ce23bc1db85a7112a00b42c28863058a18945cb8140805b14bc4e085c480230ea41d588e31906237c47b844b075a00440168cbb056623bc4c988cd0126239c088c64114fd024e29a85a70b0a23dc1db85c50efa26fc29788eb0b2a218a016c0110b0a20241d483ab11c6320c46f88a90faa0e7443e82cf005a10ac466842711ce05d41db83770b4e14d42e28c4d081a1dec3c2849504f209c43d2874d0cfa31c425a836916ad00b61d483ab19610046471844b07520eac0a2801105661834658401191ee238c0a2864111ce112c4c988cd06ee14242d38535002223dc32088e70896264c46683b7101205d4431802d04d6172c3c2874d18de1892016c3ab0752347447b8641190623dc225837506da225431289e5151e1222008c8f70c82239c2258993119a0edc4048175013a024c43e82cf00223004304807904d634640164079990a0ba2008c87d089623dc4c988090c82239c0ba83a9013a026c04983ab0836104c07481110c12004400d807903f2088c1358cd286ef0edc40483a90756238c64188df02ea112c1d688ef115a07d44e1855d11d621f40e5851f060a150416785e5083603a414986cd0da61b544a4805b0d021d3436d8347018a138c24a88c4828b188447b407388960ea41d6879112920514479807311de07d44e181cb02af16dc43e4073828a23cc3cc86fd0f361d343c8894908960ea41d585a700e60acc15b887d10120a0c63982cf14f203a447184190856109c46688e702ea0dda039c14511e6169c3cc86fd0f361d343c989390f221e9422588a90faa0ea41ce83ab00e621f40ab88e70726238c641899311be233429a83b70b960b3c1bb827904e218e42e784ab18e2176417f83e68727055c473807310fa1e443d282cf1421055e47b814511e6190453f88e300e621f42d387910f4a252416786390bb6175c0ab89a914f220220abc14511e6169c3c8894d089614a42b38bb10a1901ce47b814511e601cc69a88e302ae110410ac6410c25055e22588e716b627d44664073828a23cc2d388f70f321bf43cd874d0f3a24f43c887a50e46112c45487d5101201cc32088e702ea085430a8377119a10ac54088e311be138c2488c49142218fc25986190c36055c593437791ee14d41db85c5035212d210ac175089622a43ea85290ac6159c47588cd076e03142e585c504f209c42c382098b122cf2039c14511e622542d3850911ee1e444a6844b06ee2c44309861111d6159c37d8cf5119a072c19682ab11c610242f384dd00e620a20a2c8f7042a0514242882883bf1924310414591ee18942c281450bfa08ac47b4145828a0e4c10a87990dfa1e444a6802f0faa0e7421883f311d614fc16782d110fa082447782c10b4e06ac67a85c703be09e43558b8a828b20a443188f7072608542fe835f059e21f40a28894872723dc10a85fd0f222524414898b072621f4141829701d2112447180f501ba2022224c3a90756106420e8648872723dc3ce893d10c608544148485112a2e24475853f0c4a16144c585fd0f321bf43c989bf0f221e944a687d5074e0eac3248145067a10c46b3816b0dca138c13c820911de2d242d386fb0992186430d85cf0b8a13ac1c18c268413112c2af8208828b2c0c47183ad11ee12141b68b8911d618944c58791129a112c1d488cd0cbe23bc0f687e90a4e179465c84c1072609040a2435f8c92262a10ac8df0bfa1e4c4df89390f3a199c22588a90fb21f541d4839d06ea026c04983a70756225422488e30b420b2c167887d1a3a28f416182c51012050417188630242046c3cf8847009603a401188eb08360aa4157848d0796085446683eb05fa0d7a2d0c8630bfa20a44ab88df0f2626fc49c879d0d9622a43ea839d0a7e16841f585e10bba0f3c1e8828f18fe13ac0d58c628b43237c224853f11c61e444a6894911520e741828307061223343a0828d09ca06ac2d08789131e23bc30c861b18ce1bea4c7c44b075a32d40e581ed0f6a21f22d0c8cd11c625344a4844b11521f541ce83ab075a0f2c2d088ef196a24bc0e581ed01d2))) (q (q (ReplayFast.packedGroup 6 0x249223ec9810542148a19bc4d10aaa2c6c5da89e314ee0cdc224c0470a450eb6382846318a50eae24e846f06eb0f74673426f884235aa0f9c55b188a156c213861500d3109c61e81f30ab601a20f9c011084e0cd450d855b0a4a28b4291857d008a136417d801506260f041ad406980220cd461e804703e207cc1508be715ba127c25d809f00d20d8a0fcc1f90be617d42f885e90ba217541ba826f0fea248448a890d123e222c1ce8275106e0eac14785150d8e236c3318941066a35041d6855b1236150c54c8ba509dd0eb619a8b1b145e0a7466143ab924206940d7891b10e22db42c7859717fa12741ee8ce71a8109be1ba81f90be20eb413789110c820eac48b886d0b2a189a1d5c5f10be609bc0fc89111212190462285290ba217540d7828f0d8e250459f84ec84df07e40fd85f30bea175413783ab0892337c23e88fb1106298428e890f158206bc2a18cab051e234c363855b06c2198c529451d96ca13442aa850311a6069428a447d84de17cc0fc83ab0892337c3208c451666266c294847d07ea20c228ac5d5051e1adc648447d8c8217442ea81af08fa0a3c41286c7128213b42c28b5488fb32ac1fa882a889307e42f989050c82266c30789070ab620b44688cab131623e21d5c449084e108421588fb11a632ac487855513fa1654434426f83f2174c2ea82fd04de11f42138421085623ec46983ab07d511f62f98449920a25bc219843d11f22344655890706431554087426f85fa07e42f985d104de2414320899b0c1e241c294855b035e13bc4688a5b192109be0fc81fb0bea045c137888305720442137c2fd03f217442ea8449064211f45b2826f121d11f61f285d311a6017c655854f121e0fac268855504521c745b0868106560d2a190c3e50c822ccc4cd861f0641112617e81f90ba2112423e8641188a2ccc4cd8529091a233c47e827500be06bc54c8a5b09dd123665f8483872e189a23ec8fb07ae00d42048020889307e422488fb01b220ba224c3df021a105c3208c4507e714542f343ad86ea07ec2f985f50be217a408b891d12160af444483ad07e6240469883f90892043453189810a3a179a224c0350891112e01a8c3d08931e04204c4d90bcd0fce00883ad0bea17a4444811703f60af42f9890b0be224740fc891306ea0ea441a8d4110de24640cd8cab1a2a23644e98c3d066a0f143c08069006a0d721d6c5e90be6242c0fc891306ea1074212890111b232ac48c83a9971221ba1bac1f90be617a41ba839d0752244c23f88348753118c0fc85f30be2174c2ea83a912222414210842b11f6234c1f483ab99561c8448786cb10d213441d643a9884e11fc416439d92422454213890c86eb118c2f985f50be217a41ba839d0fea2484486891f111609d441b847908fa11bc4818bfd09ae0eac48d8b1b1336155425b83f311b6017c1d480e9153e21c41ef858f191e13fa1f9ca2f05422b721d5c5d5035e150c6558ad111b6072c2ad89b8873b11fc2f885e9106a1904307839d118220921cec05f106609d430785290ba2266c3e0820d0d6626fc31088bd10610dd623181f903f617cc2fa85f10bd2174c2ea8911122624544418375073a20bc24288fb19560fa439083ab121e1b2c43485e5075b15544c143ab920a2dd45428ac08753174c4af83e8873b11d4417437583f607e453085f5110617a448985f3120a17c448888d31872156c5b2890f035e150c1ba8ac516e90dd62ea85e50a46072c5684369872e1892137c1af051e1b1c4a0854309dd07fe48e890b111234c448088d9023e179a0fcc26f04ea07fc0fc81af034a05d42f885e9123a240448c8a1f11b217042a783b70c6618bc03c426f83fe0da40fc85f30be209bc14d890911fe0f5c63c8ca711ad09be0ff81f9035e129c2f985f50be209bc442890711fa0f5c65385e7023e2352137c1af034a15542688b6d0a060e5c13785950b1a21944b38b2284df329c1ba41ff84ea05d40fc81a7035a06bc2e9839308ce11941ce86dd0dbe1b8437189390d1e1bf43a68bd907d62fb4592811b02422cec5f2830d040a07fc37486ed0c9a192c5c580eb179a16bc12c857104dd0e760ba81f9034e06b40d782e905a20b4c1ce87510e8e1d2c33389390dfa2fb45928121167608145f58bcc873b05d4174863305a60b4431885e906d207e40d381ad035e17cc2fa85f117ca12cc1d487210e3a199c37e839c875317cc2fa85f10bd228fc1de8bcd0fde1fac3e187df0fa22d943f3439d82ea2c9409082050b8e1614312837512410e4e0ba85d307d21c84027893d0e920e721b4c1f902ea174c231836907d21c84027893d0cce1d2409084b104060e4a1b4c1f9035e07ec2f985f50be217a40fa83a7194e0dd41b48485105a20cc3e58b6510490e9e445887f090a20721b4c8ff06d223e21cec4b1072718cc17443778c9202721b4c8cf1a8e21fa0fcc17503f209d425381fb0be617d42f885e9022e17541478d410d921b1c362869304721d3433186df17da2c9408d8b3b17ca0ba407482cb05a20b4c3198b8b09621a1435584630202001c0f187c9179a0da415e82a911110da61b48375921a247c44588db16ca246a1b4c62506d20db41eb8421082a058c162436d90ca2e2447e4369920e165443341f98baa014c0908961051d07d64808835090a24820e4c4b1070a12ca0e3c903106e) (ReplayFast.packedGroup 6 0xa7e03485d1056a183430587f9101e17c42f98813101a23043fb88170ff61ffc14f829d05b60b6425b89af065620142a783b7119a204454d849f1016237e1828b85068d127e1eb849e919b182c26888cd0a4208a42da48cd87ae2a12460c7f7102e1fec3ff82c503362bac63d81390f06005445ec599090e1892399c5270e661482456c4250abe0cd458e8522915303646964895858a1dc42468139037a09f4536801490fb11d42438b7890c711d424389f2908f16644f9484187ca064c0e348298b0a2d72411c3d7083e3582404c41d063e337a401c015003a007c3ba47d9803a005400f80208fab165c5d647c1803a00543b6431f863e0c6c1bf801d003e0bd23cfc8851712215a0fac1f507511e5e0228049082d084e10983628f2b246c65589028f0b23ec039890e8e8323ec23f882a8dcb188c2c884750f411ade26881bf0a0519ee0e582cb0549026e23b809a8c6700741bf801517cd18c61ec8bc48c5f2b5c41c449f890a18940fc83f90b320c92119c3d7093d0046008823288af004422b461f80222772308c0111ad902ce00880b2833700440cd41478022051a2dfc011194916860088c968afb00442df40158022005200ec011003915c600888408a3b0044411401f8022007a05bc011016d145600889ca896f0044550417f802205fa246c01113a5027e008809e88a30044495406d80da0c4c67e431d90aa240c18e88da8897188c1cc862107ea11b46578b08888f00445758803002a2f9a1f9c485032608c440d41ff99ca28a2034c5e900d207fc49043ad875a35020ffc5e91a8217a403485f3121607fc1d6c86f106a11fc31285910b3227cc164c49d06e907fe03485e9122607fc47882c906d3192468441ff8bd201a42fa89010be634c448583ad0be207fc48e841d08ee0fe419e85e709a20da465f43ad8bd201a448085e900d20dda0fcc03507f107ce238848113e5026e1fc861f18b101a62fa809b1116026c2fa80690be622042158879084e220c210887f0be2221c0fc883b10f6174c2e882c908c6215c22888850c4a150418280730b0a27420ccc94109d5026e2f88199123e17c40cc80690be6242421588d7084e244421088ff117e23b40fc88510bd2174c2e881f30a5218242b1809b076e245c38e804f060a1a044a08749068e13ac19985850b12161c37783ad0c4d07ce00885f1033201a42f98909084e244421088ff03f2214415988ed0bd20b246a0886d08c618944198d15171216440cd89d309ba344c2f383df17cd066603481f90be6045c0cc842712de212c159855d03da26320ccc1f303320acc3238cd483e706640fc8854833301a40cc85e903e635041abc1ed056632ec2ae81eb173d07ce00885e90be601a40cc82b30aba045c0f681f3088e0d5c6a0886703d609f468a8165013d0e4e2c3899083e710844f1898c833307e442681f900d217cc425842b084221240fc88450592118c41c8b8907e501a60fc85f30bea17c40f98887110220ec2ae80691946222a034c5f503e6222c2fa806903e621fc44185f1110e07e441d855d0be6220443d85d30ba20b2423186250b0a066443c885708a222142a08a8a83330cd41c9819900da00d41b0439389a22ca45b041f383f217c40f9885105660e4c10a891e872700442f881f3122201a447f81f910a20acc28e85f31212174c4c988d7067201cc2df872101d2199c5284263816a02ec11141f38be217d42f981f90896098c0f980691a862124246839308fe2062246c1f91a8621521c9c8430ba61744320899b109e35a403983050e3a250459f84ea84c707e40348d43108a2124426826308c60b262e983e9009e1d243908667127a07e42ea817509c629441c98c6b024212d461a82791771098e0fc8d4300d2212413185550ab60fcc42a426383f2350c03488490be217d42f9844b0c1e1854323883d04c60fcc26885e707ba0b221f9c8430ba617444278d6900e60c1438e8941152a13aa164c229178a0a862c9862484c70cd41f985e509ae279c20982a1053e058c29282c904c616d21f9c3350f2a2d84291857f05420a74164816315b901a603485f507e60f941d3406987e617c42fa85f303f2112c1eb8069067a123442883390566320c4cb8455096e2dd2246cd430be207e42fa85f308960fcc1eb81f910aa11c42408ce117890fce2f885f50be607e422583d7022e0fe428a83f3110e20ec2ae860f091a1904445448d8bea17c4443833d006a0f5c32385e709a20da419243f38be217d42f981f908960fcc24688510566265c320891e891b0fcc08b85f10bea07e42f9844b0a2a0cf42be84df091a15c42ae8854891b0f5c1fc8641091915f61f981f90afa15c630781450c8221521f9c1170be217d40fc85f30896145419e83f310a20ce41598981008a347a1f9c5f10bea17cc0fc844b07ae0fe401a81170a2a0cf42b884df064a0dc45ba839707e6183c31286468ae307e42b8857d8aba155442745718be217d42f981f908960f5c0a28a85109d14561eb8069110e21e419a873080d315f428a8571176a183c0a28069108515f642888d705662a022b8c515176a051408f88428a3b214448b82b316a114562ae855b1085112e42589091a8622020ffc92107ca34c4444890b123a236420f81ff08ee112c1fc447d88420f5c2e885d507f20bf44a1411f823e0cd423e449f883e)) (q (ReplayFast.packedGroup 6 0x1d343ce86bb0f221e9439183b9095e12c41d882e702de0b8c0ad8d1b0b9e1af41a18c08941f180c3c985fd104a20644e9883113cb257c40d41f193ca07c44fb4a0180fe1e3a4fbc0dd120527960f881e30bfa04b44f2810b13eb0d7c22249e599da03744c649e38c061e4c4eec83d112222744e9c9bf127206bc5a141f183c617f41f28445021604b406a80db055634540f88be68c4f192431349d189a2179c1ee8c8d03bd27062c681de92c305bc25841e392c2078a4b1c04f0e921d524b0c2b103da0ca609282aa840f148c29284d70651078e4b18961138220bc21d8d5f08860c844158443104a0a442218819106206bc6b18509060a2744165882d10421edc4138491079a09d41db85750dee114c38081310b461ad43ab84650e0e081c27786ab032a078a4e8c2b5024a0aa24e0c9c1056a030468a89b710d125f61e687a90f5e24e4385897c938327044e6c2b5018234544db88389397168c5ab410f8a52043c6b449c181820ad468a89c1138b26dc43349c1856a345421d8443092226dc42f886510b61efc430898304ea153c1e682cb0dee1ad402787270c7e0ffc07482ab0396082c1a083ea937321c40cd89ae936f066c06a83f4935f035406d878a935303544c7c0db0ee9260e63d82c5054e0b0c09c898318e9263606a80db0f1d258641a812d024a25824c4c3d919cd260e1f18ce092c7042c217812d106a258606a80db19da1e024afc6491369255e2c881de84531364114494398be037c17b4671868e0d3c199867100c1230600a801f1181111e1bf844680d317a403449378aa2181a495c2b103da0a9247bc8c5069923ce3c081f1054d23be2fa888a91cf17c448f48e38be6241246fc5f3121923360df89f6918300743c147c18302027a3adc6fd011d1d6600a801d003e1db232ec83110d611d40cd85910f8118ce2ad842f0c1d185e09389bc8ba7167c04745d181b603543c04569979219d223ec2b105550fd606d8be6872319740bc422983e2148a10ac1e7140101c6038809e811f09d46674069811e01a42fa888880d30a7c3098069042a10bc11482b7198108a614f82290bea222c1fa881c853f17c42fa8886845317d441d82290bea220c30985d30a5215542ad888510f206bc13a83b7111611f4182829f0eb61d5c11c877f07ce06a42e64229872217d441d8069042a184c21786150bea220c3e28275045222140d78543062621e41db847d060a0a7c3ad87570dfe1dfc1a38569199d11f643f83a708f90c4e2178335145a14942918105024e135c26c89d706c60d842da831301220f22114c5f500d20854309842f0c1e191c2688a2f04510e462fa883b0ba2072c1c885290aaa156c4428879035e09d4103888b0d6626fc14f84ed074e2a521c8c069042a184c217860f039617d441d864704ea0e4443c8617110a06bc3e486b3137e0a7c42b887f11ce207230bc5f503960e4403482150c2610bc307864709a208a62f383d707ba08a45bc8593103a21f43124391907609d403482150c2610bc30786470ba20cd45eb8885035e150c3e486b3137e13bc27682fd0b0a18941b0835b00e20e42309c5f50be6220210ac5f50ff9023e034808f042a20542f885f305622474485856b83da28c2134c06b19d602dc019821a842b0854134856b0882350c08582b3132605143098339083212f43ac8217025d15ae2208d4311c508561598069042a09a421783ad821615f41acc615066f15742b3833884d301a410a88cd04d20d5c060426980d20acc66088cc842b0acc471855d03da0d646a18d5f0a461494153826914cd023e10a808f124217cc1d6890a853f174414f408f842a248410a8337122617cc48585f1123a214c03488150ba209d428c89190276150c047899d084623642b58901076e0c14277875d0eb61d5c35d86ff0efe1f241a38ccf0bab072c2b4c32b1a09023e28c89190a8604ec4898069102a17cc485810b0be224743f885d1013a240441a886f1a82123404784b706560cd446c83b711bd14664da886e866f0854324429f8a922d6210ac29f042a0cdc3198441018220dc43885f30306066c486810b19d603543c54337842a01a42b44215853e01a4320833714fe085422083598be6203219bc29f0c820d6214fc29f066e175431985f10be6247c486842f02161d6430b85190af918ce03488168bab01a419b8569856a205a19bc29f0ad2184c19b842f11c626244a785f30ba90cde14f8069066d15a614f835980d20ad419bc7f70ff61ffc0cd86230732188423a85910c650a7e323829f00d20cdc46088cd11c610bc08586150afa15a41ac8049025e01a446685f1106621b406081810919230619b829f118223bc2f985d5085e042c30a857d0a320aaa2eac5d10baa23e44258907035e150c47b844311e523de2a181af0ba2175430a855b11e72344182894291df10ec30a85f311d6317c28c875891d7037441648c18a120cdc14f80690ba21fe440788c110222a6c2f982750596150c40687f70ff61ffc5a688051a2a0edc24680a111ce202c18284ef0ea61d743ad87570f4a24f437f85f905d20d1c2d5816f1189239e210849e866f0a7c0348337119a238c217810b16d60ce42be48e38be217cc48448cd8be2204a19bcb1b0aaa0cdc46684431abe043a466c4d10aaa2c6c03485f3101a2d3408784070bcd0cde58d843b066d) (ReplayFast.packedGroup 6 0x25d4391894d0f4a294c5588491113212441d18075067a0ac40f5809f0142169c2998b8505962e2c15386f103960cbc2894b858b4e12441588b490bf207dc13588670396086c28e81bd0ee92ac63c8872305622ac404f8bf503d62262558c0a10f221e6c39187a50e9a0bc45298bf511c2169c5de8bdf0b9e186430d8ab096df1e4c49c8b4296ab17645a141df825a077c5aa883505620aac0f385d096ab04b40b28b548bff2b4c29485ff0f221e945acc5a70b9d2d5621682b105520aac16581e716aa20b45a3883296ab0aa4165842d01aa036c3ba8771168f099430141df87ca059409681df0562111408582a905962c5c19c8833104a14e42ff87910f261e9449c841b16870da41f4441b879617645fd841a964b18e468885ad167907de2eb86290a1d077e1f2844502160ce415880d501b6345415482ab03ce0be41bc899f08360b6c251412d825a05940ef81f684b7133c2d6867f04b507de4898d41056a20bc0fb886883bf04b40b281df16492cfe1558b6f05512cce5ad890a964b2484221891f11b610bc5ad890c83bf04b40b281df10a610bc2218b6283bf04b40b281df162d2c7641a843b10552c5e41a8833085e110c4168b1396b620920efc12d03bd2ab6485843b11f12a2e16182a7149f097c69f45198c9e125433a41df82ca0ca40ef843b085e269c47c88ff16b6233a194c5191239077e6a0816503be247443682b503ed077e0b281df1a82146422183288a33192413a85191232335c12145838462160a194c3e5088a0ad419481f7149d28a64e9886a86530ad443381f7833627240fb832883bf10bc216891d10de236432489b50a7a09d41db85a71232172c4e9877c825b04b40ef88368c230b8c25842f185de0bc4459849107fd077e545812d824a05940ef882f025a226a051c0a30d3104b643489c9033607dc09682aa86ff08d41bf43f1955a0dfa0efc611103218440ef816507e20f9421c8abf1452181a581c83315e30cb44124ac3807a010420243f18bfa111419e882b105a180c3c8879b0e9a1e4c4df89390f4a1c8c1f885fd1585184606e81df0c2220f42fe8165113e226444b8ac38a760da4534461183be17f4308819b046a0b2c41c860310ca1e444ba8ac2846b0b0c11a801104552b0e3918a530f4a295c4338ac31a352b265ee86bc8c23077c0b2861110a2212c15d87910f4a04b467f461183be0594301879112ea1c8c3d2812d158a07dc30882a4958b0b64152825f058501c602180708c230b2c52b86111a360104561c3a1144709d42a686f68c23242429d890904ea169c2fc42659ae21e420efc12d02ca10b419c82ab055209940fb81df103e006c308493f833620e20efc12d05560594154826503ee067c69f85fd127e077c42c493f93420b1c511822a8c232ab416d881b045e24fc16341df8bce0f7430881de955b0abc0ce82c2927f058c49f81408ad720ac41289d310610dfe15782c304be07da0f8c5cf03c71244486416583e22b040f1816503e217f43f282b103da0dfc44d856b10d211141558aad091a157c0818d13004105960f8816515830ac40f6881f10360aac5568d150c3e040c38c876e948b081c2ec8ac3055528be3c882ba93ef2c5c5fa420783da29140ad416583e215ac0f185fd02ca15ac103835f13ed081e15881ed112e11144328aad055601d42af810313e206f43c741658c061e6c3a6879312721e4415881ed0bfa1424148811707ca111419e80750abe28bc111827b04fa081c0248165013d15ae158856a83e307c4553437f86fe2452553c82f1543226c54fc869033626dc00b800f0041254e25881c908ca1c12061c7a5018507c60f88439085a0cf40f185090c061e443c9879b0e461e9449c89bf0e9a254c1f8c837105620644108827105a206c248862b06621bbc37883f10962072423184650e0a2e2430c88310f9631242a384cb0ade13b24a9c953151726e4451462b892218aa52dc3a1168d254e0f881e30c061e6c3a6879312721e443d28723087210b419e850912a6211441f8849107a212c41c8491079a0ffc19886ef0de20fc452d84b103920b2c23287050c32056a4a9c43912a6299e44b8a3f90ca28b60cd898c92a7078c301879b0e9a1e4c49c87910f4a1c8c216833d0a120a4408b8953113222344498ad31459254e08b82910a12078c19e842d0c061e443c989390f361d345178a3f14b60b2c4a94a5b8f221c8c2168a5b09222fd407482af008e26da52dc2c502722bac45e8802947f180c3c8872314a61e941718a57147e0e8468d88e094af1e9439182ef1a3622ca529c03d00822aec3ef4a3f85c605dc0b786030f3a1aec3c887a50e460cf42848a3f08c6119c23284ab171218ec2e785d90c321af438286ef06620ffc2a68907035e30ca51fc2e30c061e4c49c879d0d960cf42fe85091462271c0d7895f120d28c63cd874d0f221e94391849102b6346c2f684af0c32186c198838318c928be3d2872310ce216c4308491145b0f345fa83ff0ae70cc437786f50de21a241f884b10392119438280c38c3231240ad857305a6030c3c443f1879a0b8c0ad8bb317ba186438341f183e220dc0f883f103c5283e32c8b8b04da0ba21f8c603141e28a21bfc22b08e212041f88ce10bce0dfc00a801f003a0bea514c5fd1056209440c88210f6e209c2118551105a0d0e1b484910f36))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ea4514885e8afb09d424882cb056a185429485cf0e360e9414787bf10b61b1437b44b78ab60ad407e810b096e33641554071856a185429480710afa1fac45f88ed11fe242413a8491018220cc68a89a115160b2c16c86f7013e1ad439381810c7e03a41558a7d025d19165ad88f88afb0ad430a80c10afa20b44158b130ac2340c418457d856a185406d80d506fe219c55788651a0615844354071856a01c406044b7856a1016085857c86ff066c68a8be6813b2a9c04e835f906a036c06a878110de066c6a0409d813a20641a1c1df1079027604e8327914608be4dc8836813b2ae4193822f013a045c6658342864f2ae4117809d0f2225d4391837f01ba20cc416849115860bc406b80df01ba209c3b7832709b20b6c2f383d902820d7a1bfc22f080a20ac1bf882c880b28fc132837f8f2624e41e68b42846b167c2e7422f813a03f4085822f01ba037c06b898107ae0bdc2f384d9106508be085809d01fa2ae4117881f01b603544cf889f0b7a0b2c44b879d0d961e443c989390f4a2164202863b09162b741bf422f83de027411a88330f2603f411781298252206a11ac79312721e443d2810b01fa036c06a89a1096e0bdc11a82cb16aa18ec245841507962d0a2b9c3cd15c617b21a1c291112e1e443918a5305e21e6c3a6879312721e944498ad3113218fc31583cd06860cf42b940c38186254a1a1cc1311260d0c448437f8f2627444ee435f858a0b2c511432981421232117c10b142a2b740cfc16319f60b12094c95f0ad5027604e889b013a2a7c417409d813a332c094409d8252037441a812901ba206409480df01ae02740c583e50e51062e08583d7055634545f3819f0bcd04a609488a302520274194818b112e20f40e08898831708bc07e810b0afa042c40f80db01aa062c17b41298c6e04a40f7c695105504a607e8509013a01c41bf81c1024709944164071821615f468a8b3f05560aa419c801b002607bc16d809f00e2321a04ec129024624041af864501390d7e09183298a120ca442941238252048c117cccb112d048e09188190252048c424835f10a9048e09480fd02461a54117872997861a543c887a5105a124440d882b01be035c3b78aff05962d62117c81b1056037c06b83d70ede10541178163058d1a5606e8a3e8cf7064c4154129825235040948637906a036c06a8781033621ba094c1230252207c06d80d5133e062e0c586030f321bf43c989390f3a1aec36587910f4a25344518893107a1f1c29d863705960b4c16882af0396169c69e82750b96333c67a81ad077a2f3231bc859169210162ed85d9051e0fa40d78463171d04a6094837f9032077e06d80d5127e1daa094c1230a1203f40e081df105a0fc429d86030f220b6c09441df8382048c07e80db01aa26e40ef82659352066c43341df8c061e4c49c8bd90f221e94284837f05960b6c16c84b700920bdc04f819b01421efc5aa863b09162c9420a83cb17b9070630187910e4618ac1d0849115860fec178879b0e9a1e4c49c879d0d761e941e682650a760b4c1688a6905c2119c23281c1178e2b24202899083831194233853b065a0e84248820d041606bc0d6850b0c6e186438386ed17c5059625980ab05d104a625b832b025104b62478bee825725dc2e741298b4e25343d2850d0a26175c0e58b4905960aba092c1b7043609ec13e809e81fb04b415881df024a0594488812913c210bc482843b11f60f3422188d3065a22dc4728291022e04ac33d817b0a6a169c1e98a8d121e070407e80e6838328cc019803503960894283851304d616143af40fd817e0aac15481cb0596144c3b087670ec632f449c870b0f5612645ee8abb0c7203f430c8a1282f70f342b18b17121e1d84182817a825310bc482844311a60cb421d88fb0fc622dc15880e9020604a455d87290e4e1afc37e87ab162e070413585350b4e14342e585d7099e0eec1d98d1115ca2ef20e0c9950446089401081cb03821a544874b178ac6197c487412583be04b41588165024a278458b8833172b036c06a8770962f110c58b8b13170b036c06a8aac962f10bc2fe89a9162d2af63ba8aad96b61d3a4d3c0db133d077e0ef812d1136269c28e8868854b1e9415249a7905e19ee06d80d500410a96391894d07fe17642ee863b0cf614420efc1df054a24042118aad02ca24744d389f596b62362202c5ad18910a960ef8165054a2af44fa80e90216078e0f1891f0c061e44391890d080a0cb446d4abd8872240a4fac2a503be04b44fa84451563037441b49f595622e12152c1df02ca0a94074810b13ea10e447c88ff09222ba43c887230f4a27b64f6840093eb11141af85a5092220b22d2c6030f221c8c4168b0308090a960ef812d02ca0a94216843911f223fc30187910f4a20ac158898d199a273a152c1df054a16942488b85105916960ef812d156227d2152c1df02ca0a9447f835f10650a960ef812d157a2e1422286030f221e944a687230562035c06f8b590596273c152874f0eea072c19685390b492e16211882a957b077c0968ab101ba1112558c2b1084627844c641df83be24840ef8165123e077c558842d106e24342488b8501d22fd455e8ae8970b04b421682b1135e273c1658ae90f221e942d381f0956304b41f2844503be042c15882ab03ce26bc41b41df824a077a378cae90f22) (ReplayFast.packedGroup 6 0x295c315815b07420cc430c861b14621bbc2338704855b017469d428b861213ba031c54705d230fc106816f02ee074c32c866d1842018a144c305068e12a45c042698f2624e460e8b370c9d0946435830510bd088e4ba8a22842f124441d884910a60b3c15d8af70f22176c4a487230f4a0a5431582158a16173a0bdc11702f610b44ce88811096081e15d81e78a760b3c066417b90f2210c46c82cf05762afc0664125859e21ca083c53d020e181c47888c30fde240448c8889060a132427787530eba25244a687a50d7628ac2d48a2505120a2c38d85b100ae017428c41078a7a1e4c06689bf111221fc442830513b103f630180cd8f3a1aec3c887a5129a25240eb8a2b154a16a412e851105161c6c01e83a50b620bbc24a80ff0d061a1c628867904e62fc2047c5a7011e1dec3bf8949129a25d44478ae9111101c6128809e80d71a043cc4043929a1e9428785d71779004607e80710022350c021806b056224440668a8114ba226c28e80df01ae0082066c2b111f603344bf88d2819b350c0358905056224440bd8614808703f40088071008601bc1588d15040e0ac415582170c29010e02180710562004468a80fd16a2085454080cd144e088c0748103020e079c06f883316b617dc52e874f039604920f3c2b11212297406f877503ce0492111c2b113c2035c06f8222842b01c4158801101fa2d44035833b042a159c544803513790856038801101fa010c03581e38ad620b2035c2b10759010e038804300d601bc03a80fd00e2085415880111a2a078c103c107040e027a0f1c2b113c2078a111cabd0ee1078e06a89a9170a1dc2021c0fd00e20ac4008897f01fa01c400882b11a2a0854021810701aa081c06d81e304461dc438481a305b9088e1588b8503ce049434a420783d603020f1c107056224244d481e7024a2972021c2b101aa0cec4f080db13521dc417a8a89170900460088043105d0336158810b13c2035c4a14043954200460088921002201c415880fd0086345413482b1121a03340748207145d03360f6847c8087004441b80dd00220ab403882b1019a010c03780751146078c0748a05013e0b6c4e789ae819b0044156890d019a03a424882bb0f221c8c5fa8902819b00441568071056203f44d7812f0032079c4e782cb016e033411185ff113d0ab603880fd042a20da008c2ad07aa0042103c4910e461e9420085d9040d10160f6855919ca27c21eacac100e10ab607e807100220ac468a826903da0f5423e890b02060ab406e8900855b12440f682b1079a0ab42cf896b0e650f560f682b105761e4439187a507aa124452243d5938a2262134c1ed0562042c2028a631256278413482f6842b035439441d1833626a20c5c9170aca0d8410a83190ee103364d0812f158a1f02008c071002203340c58835106626ac3c882b107aa20b20c5c0710562033408580fd0556072c0088405065620d441984c90a5a18044b88510819b01c406680110562345407e80d50e5203740c5891d121624041588d0283170ac406a82bb0f221c8c0c5849103a2225c5fa80e909f327844d341d1856201d406a81eb1342027c0c080db025e0dfc0748bf510c9062e158807501aa242447c889903d6268404f81810de204ba066c071056203f419c84050a7201c415880fd0672101468a80cd123a2ccc46c40cd85620aec3c887230f4a033444c8491113e2244587832d03a1033615881eb1342027c037818101aa04bc06d80e906fe2f9c38482cb10ce124466d401180e20ac468a80fd00221694066833b106201d41588565042a0d8c1b0831913ae040c09780b90a29033607e8831056201d4085812f1a2a28f405b80cd1a1e062a066c565056201d4085812f147a145405b80b91a1e08941b280e709f203342f345a580e20ac407e8339080a14e641682b10a7227d448e45398922169450680e90f220aa439187a505962c0c68d401180e20ac468a80fd002201d406a85391232245c394889d03d6268404f818101ba04bc47e86f181d21bc2394c2b1021610144f080db05ed14e6158807501aa159410a80db13ad004603882b101fa0ce42028011120e246448b88d5092214e415d832d03a21e42008c95f01fa01c41588339080a219c436864904560e6431084750b1a004400a801d15591a56557886c854b188c1cc862108ea1634591407180e22a9a0e8c723177e0a9204ec3d918b501c604e8071129e191c03881d10a2f037440c44b789ae160a0e8c09d0182027403884b703a203f428b809c8c7f072c3e44517896e0ad458d89850ab623ac110852901ba20c43db8827104220943e5863f05960a9c15482c50a2e040c0838967028118fe13a84910aea1bdc2cf86b50d8a1d5c3e481cb0a4e179426b8193186d0f562d3894d0f4a33d46348a1083a3030415a89850afa158429488eb01ba0ad42488a8b10621edc41388330f960b2c26482750b4e284412187b10f52161c2c486bb137e1f2454c84ef0396074401383d5055915f647580dd0ad72c4c41944b7856a037c0c5c0d7031501c604e8071139a2062038c0fd013a0ad40388615096e030415a86150ab62c6c294857d105a20ac2488831104a0f34182856b04ea0edc22986f90e8e1df4098834f0e0212cc5d78465178e05bc614457d856a345458d89b70c5e260c4338865056a18542ad8b1b0afa)) (q (ReplayFast.packedGroup 6 0x2dba255c06313c909ce16781290b9e0e94139428b8c3218a46ad4273859e18ec38d85cf0bb2186430d82950456095c23184af09620f9c1c181990e1906c60d8828a842f1b443d58b5884031e944a4833515ba03a42fb41e7895612a41748273040223da031c519059e004403181e7108a20fc3dd884910a6212c15d8491042e0b743c8879b15ee252439187a50e9a18643da85730b9e095c5ab81990189079e0f3853c876312444a487230f4a1ed431585650b9d079e193851900c603f416786030f222524094879d0d96295c4ba8a83120e23a45114063864e0d0c03183b082f70b3c0eb853115aa132436786d30da226fc35f87ab170e13bc288850f16b215bc1838a0680c7146407e83fb00220b3c04781170c061e443ce81e712921e94031817b066a17dc0748add13ce122c2f2871b0b9e2b8414a45f785260a5c0e585db0e3618e4245859f160116c656e819f13cd05ee3658d7680c7146407e860300c61e743658a8311f9018e28c80fd022e05ec0314565839628d2031c2cf0c061e444a481290f3a1aec49e87931196018c46a453b81b61dc228cc0110a322072083c85715fe041a28cc01110e6108e42b822383360354083c0db0ef1023e047882f020e10e421183e5011e0044111447d84ea261c0624223903a2c7440c87b7104e20844168825059e088c49b4107820e023c417425d8456118c1f74107811e20640478011020e20dc6af8443085e17f440e8b1d0f6e209c410882d104a0b3c24883cd189e20cc0cb88310a920c1413a83b70dee04c40d48c3a833305bc55b4107811e20dc0478106825300f401f8292821f30744574107906a043c167812907f6111419e8107105504a63018793105a10b4094410f80222072047c0dd1542023c6af8443085e00440cc883b16c6210c424884b059e2154190884f060a043c1db8491079a04c423186250b0a31342cf81c10c12188a0e0c51f0a4a131c0e584eb1a521ed20ccc08f0022357c221842f038206644868903079a124416782830532231c47a88db0b62247c0cb891b13a61b3c39286b30f521ed4166815b04ea114c54c81d300ba1af20cbc555032d06660e08d5f088610bc16781990fb622bc46e88f9119e0a0c2488c4f11fe0c846b188fd04ea1bdc0d786b50da21c9c10682cd00ba015c23e419984ba0b3c14185190532066445288cb11aa358c13a83ad8dee1b145414199859e0a0c14c83cd0922358c29c83ad03310a6601e8093053114e61d282750ae90eb617782ed076e2a8a0ccc2cf0922313c29c8199059e124462785390a76182413a86f70aea1b442cf83ad0f6914e648b829b13a609d437b87a90d8a2caa0ccc5650c12066228cc2cf06420ab43e888a51196235c56a86d104ea14dc37b42ad859e0f342488c4f0fd622fc476886d1712118c2a782750dee013c1f4425d859e23442a78275076e073c48483210a32241c30489d30c421df458c41cf859e2b542d3875b0da5070643f842f1102124422188791abe070416982d1039e35242a4887b10ea1f0c4e986b30e8e1df413a8a99175e0ab463641cf90f20c845ad8886838310bc4408d5f0886124443c887b10ea1f0c5ad854f04ea221c37b857506421ad42cf88850a721f2430483ac819b276412e408f811e0d0a061c19b01b603543b5408f811e0044167888910fe0aec3cd874d0f221c8c43d88750f860b441698117019a0cf4216888109220f340e0862b01862fd2066c2cf111221fc44582bb0f2621e44e988850456270443e408f811e033421681cf0fb622bc46e88f91202088c15d41cf885a073c29ec921076321bc115895710c5073e19e85090022045c15d82dd0f3a1e4c44088e10fbe243449e86bb10ce257c0318906819b299c06681cf12410d2e1dc8c35118a0d2c1a3820107620ba435e84ad0c75073e008888911b2073c48c813b1741073e4af886e80c706bc13a806280031e6c3a68000819b0334193415d82ba0b7a066c011019a0aec3ce86cb039e03f454188d4839f03f40bdc2bb0f2626fc49c89e30c9218841cc86230b0a19742318c4281fb19244af82a4819b0aec3c9887913a6222c42b895f1109023e008808f067a10b407e80cd12022d1c47f40cd819a041c48e8ad50da21eac5084107968e0b7207ec17b1211033644488810382221a047c011022e11141fd85f7019a023c48080fd11fd023e04780cd957e247429e88d8811f00442fb844507f6045c083808f12420aec066891e820f073c301813b123a041c46c41cf8f26033446b89d3122d023e0088117039e180c48e808f11b10c8e0e18322839f1e443cd80cd12921d343f588ed11ae21b43dc87b51712074c0e7846300030ee461a86750cb209a4342800101fd17de443808f10f117b618385ed071a13ca2e9c0a90d3116c61968ad5188218aa2d2c6210b321b922b2c9d30d9e1ea43da83d50b9d066618283cd0922188c31084630b0a25f41f3815b0e3a175c0cc453b9236030431183990cba188229cc88b0c46188443e859110ad146644088d1120e274c367877d0f6a072c2e98524832f134413385230026065c45c45159102221c5ad887884bb0c144df84f3170213bc1c684650bae132c266825d0e0e18e412b86ab03c1030e1988a5b0dde1bd40bb8689018511f614a829701f22e9a1eac59f075b072c29242dd87f60aec3c887230f4a) (ReplayFast.packedGroup 6 0x60440d41a990de0aec3c887a50e461114433833d092218ac10a82dc800321bc2a283fb0f361d3437f88610f7e07ec00086490c460edc23183b90ce100063c989bf03ba14bc0d48000819b15144df80cc830308ac23a848713822c8a08ac18101aa0452082c2b707be041430a8337082d0d0e0f48522864706f40db877882f709ec6a74039859e00e201bc037154d00e601c817a828f12446364037806e0e4c41b40df828e023e1ed80e105f100de0478517006d023e06f8323006e023c1a180c101ba206c416849102f620cc1d6840907ea07e406b876e87eb0eb41d8cce103250eb61ec83db032e0fcc11886250b322c220cbc2c3032e0b1a1a5cb23165221aa1a1c34b006d085e1cb859c81bf004401b8343042e03741eb88330812035c06f876e872b12441678a0d15ee1e443cd85db0c32186c4a487230f4a1d3414a82cd0b9e12cc12b8b268727037401b434b80220d0e06e881c864700dc558803701ba2064008803701ba207419188350f9625e44184323806e03744f240438b4e010a189c6cf0f521ee43da863901d2072c2cf8af885ef024c3dc428992921c8c3d2857283af29d435e8638806f00dc0eb881884cf173c31d861b14e909960e585b6844729d42a0870107263132100c5cf0c7616ac2ec84530d7907de63988b10b6d079e5dd82e883af00dc1a141bb8d7a19fa0cec3cd07a203fa0ccc28312921e242db81dd0d79065e0b0814080c7169c13a8491092a0ba403c86db076e0ef41da894d0f4a31842eb8b24809309d42d38b9905d100de031808f044600dc4158197009220da01cc03903ae176c5154049891612444168acd10421edc167881b042e20cc13a8199106201244128b4d0ab62b7410080450d6218fc18941998b2a2db40e181bb0edd065e01b822300c6023c008882b1042209c3db82cf106e206c0bd8833032e20b40cc819d106106661e6855509a216545c483b109fa118c38b8afc832f0b3c415881b018220dc0bd883304ea0fec0938831033220945a6855b0b6203a402287b90bfe0c4a093c55509a216545c48bd709fe13f41ca8322806f00dc48180370446018c0cb812683af169c29b8b49007225dc2d44197892224342488495011e065a024c491092a0e8c16783050a92274c36e86cf0df21d1c3d48c730f6a074c024419784ea085c323891f1336246c319853111b5049e01b822300c6023c323817b024e247c4cd891b118e1fcc47a819d1219049e0bd83fb024e247c31981970dba246c4e988da832f09d416782e91236236c0b78530824f05ec4cd891e806f018c0608037147d00e636887ab0da61afc0eb853703ee2d2201bc0390446018c01b80c08093079c1a540378922099410b82cf0916018c047801101aa00dc0cb8049066a16c45a6855b0826049c2f289bd0026099a024cd630092144442f4049842e09d42488495091e122c16783b700921b3c36989490da21a0436d87ab0bf20ba42d585a302ee23141a3828905fe3052024c0d504ea31cc074841900920bdc0cd83f485ef14c4435419781aa085c436819b0a7500de13a82ad0aaa2f5c0cb80370da6252436d82e9095a0bdc1d6885e85ef066c2fb82f6875b153c5a740378aaa13443da81cb0a42115c4ea82f709fa00dc5b642ad90da066c2fb8770842f09d41678ad50b4e14dc3688d168073018c0608039044505ee16782168073018c0478011007205ec14182cf055a0a6429e80d5075915ce3da862b0baa173a29ec3a1074a238431589690b9d0a6614c87de875b0b3c1d68539035e150c0ce82ed05e6295c69c4539833614e21d6c19b131d0ab642d87bf10c221ac433819d859e09d42a183ac82f70044047806300720b3c0bd819b171217dc231848708ea06741f1874f042e158415643e3826e34dc00e42ad85ee32243b8419d867a088419082ad0fbe15ca0bdc2cf042e21b4268853d10be036c06a876508ae179c5a083e3033a24ca01cc0d5007205ec167821707f606640cd80d50a22036c17b8771169a156c30b85b08acb035429cc0db0ed914460cd80d5039f036c3a74199867a358c1678275033200f401d803f170506660e782cf08fa05dc0b7833d1ac60edc38088c504ea15d42d185390ae60664231846708ca2d5c3128c1505da0bcc414417b87f60b3c317886b0aca217c0bd886d0b6203a402282750f7214442ffc6d30396198c3e44565859e21843df885b0a920c144e986dd0d9e1be43a387a915aa31cc3da863b03a618641a58b57033211f201cc2cf0aca066c5c484630bee00e42b9874f17ae1dc410bc21715a915ce16785390ae517de5c48475090e01fc0e18187002915ce16782750a9e11f41db8c6d0aea05bc0bb87010e8e168c49c8c468acb0b3c29e885f17ae2b6443682170f6914f613a82cf10c21efc42d81cf0a9e11f42ba83b710da05bc0bb85ab0b46155433e8b4f16ae1d2c636422380c60044111881c8a63150c4e98305076e1be43be834f0b960d1c02e85ab0b4e2312288cb4d0ab60c4a111c011044512ae3a88d530e8d088e42b8223018109ce1958cee840f315414a406380c620dc031882b106a0aec3cd874d0f2624e43c887a51292208428c8207105a09762488272840f023c28c8063103220ac41a82bb0f2624e43c882cf022e0fec1038833095620c4288848b04022094182825c8a2320d415d8af70bb2))) (q (q (ReplayFast.packedGroup 6 0x1fbc48087f11a8212340508167123204ec25581ef82ea06042588a0f09221a140f78721166e271c08086c90d2629420f7c6cb0cce324c0808a5082cf35040cd83a90bee121c23a83e30f01043e00086030f221e743c9879b0f4a199c49c874d040209740b38c1f021e07ba0b3c79b0e9a06043c989390f3a199c3ff8167112d097601e8a510f65080630d848f0c2218ea0f7c00102ba180c3ce87930f36199c49c89bf0e9a06040cf81cf035e151c0f7822309de13cc2ee838707ce0802111c307070608064058175096907be2a381af0c061e6c3a681810f3a1aec36587910f4a25d400081fb057a079468a848d014207bc30c856f0c720b2c1708c2e83df264413682d1186617e20f2c547035e24c20e7c81102ce23f20cfc19b0bee08ac243847507c61e0c3c781678d8629441f481ad034e26b20aec7fb10ca21bc15d86c30f3a1e4c3cd81ad034e199c49c874d14a2055e1f48181135904c62b0850709fe0c646074109845a0572048c55d09b20d0a02ec05d174d00de2d3894d0f4a18f2000c001154d00463238996800300045588001006e0044084843b056e055c1ac8115012215f2091c5911005024615b843b00ea159c5448363061e024208ac3591326320c4c08b5102ce128c1b8847118b2337a084c00101ba041640d822b12ae064a05dc83713720302016c757009e13c41f34001864e00b401b8001105603040d1898c81230f2404880bb19ee098a022c825132620b2016c519006e0004091803700020adc6608519005a041402280c0820b0cec16782b7105a20cc17b8b1301d201d42b38a89025e0d8c05c838f0791011601b8001056e330419d85190022011403a856715120d8c1c781150791011615b8b51044204143678939008a07940cd80d50212073a082c2b716a2088416785b7039601140f2819b01aa073c08287170213036c525876c820b124439187a50c56173c196859f03dd01160d189a8805b0004060803700020adc30a83370aba14a45a889930a320b3c02287b7104e2084412883110660edc2d38305099200b42c285890c4a118c08280e90f721b4c36a86d10d7e1d343d58493077231c2082c41708320f2c2458130808b0adc30a83370aba2d444c98283059e051c07487b9008a217c3df819e808b0adc30a8337028e042402281050336036c17c837916e5067e36887ab07261b3c49c894904a221ac4368c03169217641004147882e067c20c41238182357c22182cf024612440a38825162620cc2ae8321051220c438b8a4a828f0b3c17b80fb085e124429e83cd05060a646af844303ca066c06a825d0e8a099406d82eb0e9e1db41db8453028e03142328177044509962b18595037e17dc270850684bb066c16784911abe252439187a50b6e18ac2e781cb0b3e142c0f7c9c30a75079616782f701f2124429e83cd05060a6442f81ef10d60944100894904ca0792100c85b0d821c5c3a98c7f07ce118c23384650c4a30ac2c2854109d507be190869483cb124439187a50c56173c196859f138621b2091c42f0245000600081db83de225a0ecc4d30b1a13fa0e8c18d03c1033617480cd09690006000835e83330c245058c7e830312544b0416585d212d412a85b881ef0c2463f895d07dd033612985b8817f02fc07f81d9160d000628c82cf05761e440008a57001a048c44c400d859e0aec3c887a507262524094872309220e5400682cd02ee0802000c3fb0a32045c0008269019a0da416782bb0f221e941c989490b6e31cc094879b0e9a1e4c49c879d127a307459b8c3501fe02fc34381d90cf202ae0bb82e9015612d2066c2bb0f3a1b2c1fa89da80030fec28c82bb0f22252463980e9059e1e941c985b702521e6c3a6879312721e74365893d129a0a0c000803703f6045c066833d030221ac42d88590b6221b429684c903b631fc05f83d101ee2f740cc878902ee0a2c0b241818f2624e440d82a5045618742318475090e2c8c5218a16819b0b3c15d87910f4a0e4c4a485b718e61e4c49c818110d6094442d885f0a8a300c06681b30665003615d87910f4a1c8c4a482cf09220b7431585cf0e36142c14a40018002003444b8a2d105502fe32d86550c9e1a1c07f8089010a30d416a861916ad003600080bf001a111419e8519059e0a0c14c8001022e0aec3c8879d12921c8c3d28a570d960e4c0f289db07ea097441681d1113109761ca82dd059a05dc50441e585761e6c3a6879312721e443d2894904ba09a2006c00d000202fe41a8d4103361742006c42d07f614640008037022e09a40f283f5001a20942888890801b0aec3c889490b6e31cc3c9893903f6045c5ec800d017e0f441f58305106214e444e43f5804606cc418889d033603543b6400d831a0b3c15d87910f4a0e4c4a48129066600342a286a703690e4e1d283a30b9d0cce16782bb0f222524094879b0e9a1bfc3ce893d066612540b780c4866703fc34186870d0a193c37981d903b60ccc32c871f152109a615d8791129216dc63982cf0b2a27e40c68791129204a43cd874d0f2624e43138463166e30d41f780ff005209a434142158d96276a0eec5b909690006000886483531bf42e540018a3200dc08b886f059e0aec3c889490b6e06a4216885f059e21bc15d8791129216dc0d4886110b631cc3d2879303f606044358251019a06ac0d980008303) (ReplayFast.packedGroup 6 0xb43bf40cd80021ecc400880703221ff414189db0d821b2436289490f4a08e43a686df052a2ecc27182e904f22eec066849503bb119c0eb419180021fec06087f7134206442318b890c46189440885850b3216444608139058a0b1c11f823b048205340c480b1033e1fe4159821b044a07b415183370ace18244098147100a2a34406419f84ea150c17486dd125a26fc58241918f66200401386dd0e8e1ea427182e9025a03f60c081dc804f24b46a8400d801a240c0068001102e20dc43888a3122a231c3f988f5124205d430187910f3a252449e866714a20484013828d004a03f4167829509f61c7c14440fd82ea180c3ce86670242231c3f988f5004e0094146879312722ecc528879b0e9a1e443fa888b033e0b4c16881e508ce0b7407e832905a20b4c5c586bd0d0a1a940da8007032204041e6878885bb00940d7805900be080e0d38bcc83cb00941f483ef096a26b41a280a7034e256a0cfc88b034a180c3c98939176605d43ce866702421e6c3a6893d0f221e943f988c709f61c7c135820310aa021423380fd12361fd447a87f3118e12344ac89d509c631c448f816583da25ca042cbb302ea0fa40c085d902c9009e301879312722ecc0ba879d0cce0484528879b0e9a1b2c3c887a50e46276c361828f08ce176c013808503ca016402987d31716067a166c71f024109a630c89490f4a0a5431c85ad03c1094e30c82cf0b5e18e43d8893d0dae2aac17441ef859e1b0436486c512921e9434986df052a048417482530e3e075a0f3ca750c7100361b4800c82cf1a2c34787a50dbe1d240f340f7836605d409081670db61e9465980f682cf05d40908a51036606ac17484e302ce1ebc3a680c512b60194075866482cf06cc6598bbb01ee1d12006c00d00022054480891302ea35043f887ef118620d44378167123207bc0d282cd0e2e1c8402789490f4a24f43a4820104d2123444482cf019a16da134c07d030e09a2166c1b30356244c3f788c311e22ecc59b83ef0ca20c1c383856d04d3218c11541ef801a20d443781671232000440a8913120205d43f788c311e207bc38b8721009e1e9449e86cb0cce1d2410089db051e29440908181096a12c42ed8287014e12440808685171605960b2863883df05d43f788c311e20fa456583ef1492271c1e585d912160c2418388d90d821b2436287a50d261d3436f8a510242060425a84b101d2029c245892f123a3444592895b059e07ba006c00d11f60da413442a58b9e0a662ec861917e50a2e0908ce905d109b6417889b0fca1f8c45b88e513b60a3c44185db0bc212345ee83eb01420c243e98735171625ec23442698002203c301879d11361e4c49c86670f221e944a487e3116e2cdc36183e915960fbc2ec83cf005209a444185b718e603c457b818d0e7509a6434882f0fca1f8c45b88e50002203c24680a112be243c0d586510e7a2e2c31d8bd30935043e0428026801b00043018793127212943ce866704ba1e6c3a686cb127a1e444a4810f001a1fdc4158827103605d40908a51025a09b4231846704d220c407e82cf050616dc4ed82e90e3e31fc144c18d04a627a2136c6030f3a199c4158a5101d205d409088270f361d343c989390f221e940c086c307d212d42588acb07de00941e585d9014e0d14245882d104a256c4978d11106500361b4800c84c7098c23587370cae186431d8639092a16bc33c42698b2a189a0b9c02502bb06344f440278bc20a1414383eb004e193c32586830dd20c341a28341096618ac5c640fd8c061e6c3a6817517ca1e743338a5102421e4c49c86cb0f22021463f828f035603f416989ad07d603dc2728bc70c5a1e2207ec6030f3a1b2c14781ab18fe1e6c3a6817517ca199c52881210f2624e449e87910f4a1c7c07b85d919f226b207bc07307d60194272866b0f1202fe30c8704810b1784142828700e60fac184864f0cd61a0c032808502e62f1a006c0010c061e4c49c84a50f3a199c12e879b0e9a24f43c887a512920604100815d059e16dc63980ab019a05d44058b37001a03f405f40cd8302033205fc283183e204407b80be82bb0004301879b0e9a0604087879312721e74333815d0ffe225c60981750242294459b86c314d212d401280a707de04041a286870cde01920aec0010c061e6c3a681810f2624e43ce866702ba1ff443f81750242294436183e901fa00944d681ab1109057608789a102ba212443289c9134609f403e822b0497121c23a87a10f461644125415d8c061e6c3a681810f2624e43ce866700022cdc07e815d04d205d40908a510d860fa425a802515960fbc4d68be902020d140d586830dce0c32134c0010ff208ac0e7c19b090e11d41f188c10f0616441188ace82bb1fec43581750242294436183e9004a06ac4d6410f8002180c3c98939094a1e74333825d0f361d3449e810f0fee20ac4138175024201641b4815c833f18e42b7870682bb05d40c08b37033d043e00086030f3a24f408783690f2624e4252879d0cce09743cd874d0d9624f43c88949183e06040ae87ff024a225c0ba8b370156067e3618c7d141d05760c08c1f04ba057416785b70156074c32c819f12be2a0c25288fd166e31f44ed419f894a219459b8c7d0d8505760ae819f039e2c2c43f410f85220da408742638c36123c31d410f80020574087881511e2)) (q (ReplayFast.packedGroup 6 0x159c1124005801a00b40ba80c1019a22f4027800b000a1ec43d487af0f5a24f436586670dae24e43a684e305d2294409084a517ca09d4052803d051a009403280f782ba0a52032c175024200945f28bb314a2002c0ab846308ce2e2431288850b2206ac5bc80ef02720744440403d93b6043a002c02d02ea013c005800d0182033445e85fd0726001413c83bd05d21b7436f86e10dc624b449c868f0dfa1d342528bb314a2048459d84b500b6013423184670c4a161420685cd0b4e168c383872f0fa6154c14781ab09ce300c3284005872605d4005800500c9002e01e89290f8500160ba82ef000a002400582ed10ea2f64141892901e21c5c390871d129224f436586670d020a5427182e913b604840e581fd12b622ac13581a50096087c1db8529068d01961c9817502920e4c0ba892d127203f414680f301ee24a407680f102861b6c36f86e312921a3c3a6829502420634012864f0cb627a4335825300ca2d5c3aa414397660e4c0ba84e303ba079207bc0f317660e4c0ba81430dbe1b84371868f0e9a2944090815708c6119c5c48625110a16142c881cf16f2125407b4157804a055c0c0818f031a09c42d58258828703cc5d9839302ea138c0f2846308ce2e2431281d7110a164424a814316f103de09c80f683cb05d42718393010a0fa41f787510bb200a433386390c7604842d18495188e256a079c39304ea06b405c896512962322027c00d005a05d406080cd117a066c000829101e603ac02787b10f521ebc49e866712721d3427182e914a204842528be504d609d4074804b021e069414680250302118c2338b890c4618942c881e50566053c11284dd066e159c30485e7028e0f2c5138073035603bc46841e582ea04840128bb314a2213c0d58bc501de04e442581d181ee0f742458ce6830305d45f2818103c903ae0cd8175014209e424682e9002e003c68a86df05661a3c59d876a809f0e4c148817501d60bbc0048bd90e2e1c840278723127a199c3a4862b09c60ba45288bbb092a352a075c39302ea03ac0a4c6dd0e8e05220c4c18908ce0ed425a40eb925a24e407540f3808200ec12e868b0d221a3c39186810dbe294c17482750f760acc4c987d104ca0edc1a483050fcd03ae5d9839302ea030414880cd033603f40d2828d017203ac1598d15091a01f413e8959030e16142ca814f09ba179c1e583e907d62f740e78223092a245c0b3830514a2235c07989931211053e2ae81ed043903ae5d98393117a05d4075846308ce2e24312884f0b0a16440e78bc5092a050e09c816701ed03ae1f483ef079617642f38b490c7218ec42885ab0b46134459e8307109d02e65d9839302ea09d40d681a712ca1b7c37086e30d1e1bf43a68a510242055c102846308ce18942c281cf0b8e03ac05c40cd90c2216c0ba8143019a215c1418929029e24b40e8828f0f6224f433386d702e7138c1748121052a02940b9414f82ea1b7434682cd029d07460ba892901d20a0c3e7886701e221843df885b125a24e41478bb30476118c23386250b0a073c0438279077a0ba420686db0b4e168c4a48b57052a1abc0e841cf94ea075c0e78266847721843df83e90bb2106c5a4863910da16ac2d1833510be0b9462340cd90721efc42d817501820a4415989a11a2a07ac04f80a1029e24e408781a5047621b42d380cd0f621eb449e86670d7e0ba4090828b04d6012c0e5822519ea158c43540cd90c21efc42d8175019a118c23386250b0a088a11dc2b30aba07b413f42238b4e31c42e781cf84e212a4206418989c60ba40eb8495177503361f48acb0bb2219c5a48639019a21b20a7c8610f7e216c36e87470f52052627182e9025a2eec24a81d70b722cd2087c175125a24e4013828f01fa119c3d887af0cce1c2c3a68a51021e04820a1c8610f7e216c0ba80c104ea329c4b2885f0db61b7436f86e10dc625243d2892d12721a3c37e874d14a2048459d805301fa0a3456b81a7040a050c46488568287218442d829102ae118c3128b290b0a164c2e38b230b56169c09f80ef055a2d9443340fd97660a3c4e385db0e36119c31c849514e903362cf8cba8173196c4e5402d801a00043fb87fb0182066c45e802d059631ec3c18aeb1a9a0052016c00d00021fdc3fd80c1117a0644408802d1536073c3118625040216142c8814902862304226816b036606ac0d287fb0f66200440380cd08ce03f4135827904e2091c11382230f521ebc49c89bf0e9a08ec0a784950312031425980b1017220142e18567149a089417e860d06c908ee35e899114ea132c33b422384e209e4135816b0f6620044038c71102615740eb814f092a06245dd80b10e8a089410f89490566072c2db87fc81fb11340b587b31002201c17486db0dba1b8439187a512721bf465983eb05fa0c14273880513fe2ebc2e685c70e0a0ebc53a85a70dde053c4098331031218ac05889991019033606684e305d209e407e87a90f5e24e43a68b370302194a07ec44d19660fa4027874901f9033636d86dd0f4a24e465983e8805b00043fb87fb001a03040c88811019a05ac1008463039e1fe42a1802c840318942cc8591118204e40a6816f84820b1a016c2e702ee05bc3d98801004e1d1c3be87a9005a08041338a7513bd0336066800c8323066c5c485f7090e11d41f18782805b088c1da85890b9a) (ReplayFast.packedGroup 6 0x233a022c00d001222f400285a511f6013c4e489a1134601f40228849056609f412586250b221e8409c803d058e02c411f8225029e086c19b85670c1223fc15188cf028e1912022c009000a0034000880b04ea23ec4b286df0d1e26844e489a3014205d446e88af0fb600b424888f90236329c07488cf085616c447f853700c500b6371874d0db61e940e482630961009e2eb861b09de13b42c48ada80132194002c005001a002416580c1105e013c434400980020014407800d10d2030400486dd0d9e1d8434687a9105e22f40168883050631cc07680f1008a05ac0b8802708ea04e401e816f0c49009e0cd87e5116e23943ec83e3004e0dec42680231191011614187e3116e239427182e914c209e4013844d08ea04e465981d717122f746358877042a1c82013c19b0fca1f641f18027037a0dea016c82f117a066c3f287e3116e1234050807d005a05ac0b6803d0fb20f8c013856d06f606940e18023037a243c426854317460c1c13380450d9208e45f98bd10bb2079a022c28f1926176c14286390b562172013c19b0fca1f641f1818700fe0dea012c59104620922005c5670289002649c892d001a0014434882f018222f4000880f0fca22dc472800b11060a0c4ed80090f621eb449e86670dae1bf453c8c73052a241407680f1031a00940b5817105ce009c23186251712164448787d9036600f41ee8ce710ba01f42508070804f1f8c45b88e507d20fbc1e780291192192c42e86a30b5606d460284e70b8d009627182e9024209e401289e8801324b44ed8939105e22f43f188b711ca00244948c7302d605c40b686d50d26047401384630c4a16443ec813902de00f2013c02507d20fbc2ec83cf0c7216ac53a82dd05fe256a004c92d13b624e441788bd0fc622dc076800908c618945c48591121e1f640d5844d027232cc5ee84690366196c39c40099272066c1f480090bb201fc31d802109160f8c23a8ca8801700340028869105e030445e8001101e1f94246807d00161ec43d6893d0cce1afc016816b007a1f642c881870c4a06942318026807b11d46ab402d85d2046c1358a6101d20acc15581cb03da24442d38cf5121e06fc697400b90d220bc3f280c1091a01f40278939125a22f400484630c4a2e242c8890f0fb209b409c81a5035e32cc0a6884d0f0a02dc05882b30016234a004c939004e0fa40d283cb0bb2061c31d87d909160682002c005001a00b40ba800100121ec43d487af0f5a199c49c874d0dfa09745288121094a03a40ba8be512722ecc16882d3059e0b2c06082e1009a02ac052805b103a01140334009800a0b8416882d3059e0b2c006802d02ea0304000803d0e4a1a3435987470efa09745288121025a2f9407480a517161a14004804d0156207415482af0566072c40c83f1194e1f2441288310b2a2e245d684590911002617780090c560402055c2cb02ea04b416882d3059e013c02640a5877a2f1c05584b4809b215c15482af05860acc63a88390ada016460b8b27166900f600282e105a20b4c16782cb001a00b40ba80c1000224e4252803d103620741628163009a0ef405286910d1e1bf43a484b5096602ae23186350b921892052ca51167603a4033ca551031016e41387b7127224b4013828f014a118c2f08b8907d60c24418404d81820b144e48aff104e1edc49c804d034a011440c82b300a234541548cf302be033c4c9809f0ae21dbc51081410672019c112862308be1824209403d800a0b2c00680c1007a013c3df403d801a00b406080050596000449c84a5059e00f405083bd009e016a052c939176624b4013828f08c6119c2ed85df0fa6189416187070b0a089c2d1867680b724e442b82c5058604e402d80a508c618942bd8b2318ea164c15382b30c5d02960ba83e9096a0f2c3a885e70cce16045288c751739016e1628139058631ec49c892d004e0a3c23185e10c4618941f5857b1a1a0bf45918c750b260a9c128860d0c1603940158364807b030416582d105a60b3c01e804f917a066c57582c50272111a026c939176624b4013828f08c6119c2ed85df0c4a29d416182770b0a089c33b8990807b030463d893910c2215c33e82c31342089c01e80451072068c15981eb055208dc089856d13262d5c623885e808b329c0d781ad040500f649c8bb3125a009c147846308ce2d5c2ed85df0c4a29d42c28676800b00340168175000a1edc4138821008a1ec43d487ad127a1b2c33386d70d7e138c1748a51024209d413c803d034a0a34012804d01ee2072026c2e904ea2064090804b04d60acc028828b044a20cc0e585630b4e33d4418404582ea208441387b7008a1b743a382e9025a09e40c4404582ea208441387b7125a24e45d98045103a0a0c49480ed13b6013c0438279077a0ba436d86df0dc62524347874d052a048459d84b5031a013423386510c9e1c1c3548268809f05d449480f101da0a0c5d980f302861b6c36f89490d1e0a54090818d004a194432d89e90c96094c351870716ae013c0da404582ea029413c83bd05d21b7c371868f0e9a048459d84b300b6206424882b3008902961488939176624b441088270f6e05d407e80b910320acc02888330b4e2d2450885cf0bb21864022849517ba26441db853504e201e2032c08702ea1c7c090868b0d1e09a43a48b570155013e18383ee8017)))) (q (q (q (ReplayFast.packedGroup 6 0x304445810110e220dc575831d0faa043a080c0c1059609d405c83e512361e542a188db10e220dc1718aeb021e0f04063804b14bd031e1b582fd174502ce1938816810b2c6c084896f064100d605c84a7006a21543f988c711ea1fd448f8275007214dc2d3888b056a205c0608871106e0434042848d014202cc2eb85d902020754063816d05d201e4370838716bd0406287876112722f72063c2750a6e02cc2ec85db06ce169c33a867d0cb21a5c3a1813302020a3c0d681a718fa031c1c683850712171c626877d0936049e49c89ba818f169c063849b0b9e33143d440c7959603bc063872082031b0436487a504720a92059c5a716922d9c3d68387035102162d382750166175c30c861b091a193438280a10ee604040ea867502da01240ac8084820314dc080850f0b161d7a059c5a70a6e09d405c84a716922d9c3d887ad127a1aec37e82e90b9605b40b880b3035e06b40d3828d024e1c4433a83bf03aa017c10541278e56193c2c583d104b5043601a8855123e00e444587f3118e23d415a8817018220dc43887f507ca0b2c16882d315d60c740878381021a0ca435e410f9a9a2ff2086c33d0fe623d401c888b018220dc3fa832905a60b442d3853704ea02e42538b8b0cea19f437686eb0e861c541df85cb0ef61e1c3be894d0f4a1aec49c8bbd021a113c1e7849707da31842648be0821b11a4565849a816714dc13a8d3d041a075405940bb849e093411682808167016402f8a6e806b215401a891f0072222a01ac855123e02ec05c84a707ca09d429b85a7018200d408488db00be20dc438819b167e03a4321811d03961a2c34682a70f4a24e41658099854a2d2201ac2750182045c68a891b0f2a090c46d88710b0a20dc0598b3f087a03243c58035005600c4019824d049e08c4116809909ba027c5be83c506ba103c2f34109887a158430a40bb8176205a080ccf5153a1f22075c2a701d2072c07540fd88be0b1a07bc44116a103ce17782f30a1903460f68d43084e25bc06889c281e30cb42d3853507a6172c2e3850d070e0eec267899081d7169c29a832d1576327428940cf82120b1a066c3e107c502e61f28008816f04e45e240b192d21c6a055c3df021a1052052c4870541021651b82e880e317845f940678bb2186430d806597b62a1a029c3931192014c2ed82d480c70e4c0eb405398a22322026c5630b2a2b7a022c47506e900362b181d880130034004890280871b6c36e87a5125a2c52006c0091146002448a8045059e002400682cb05a60b44026888b0fea191c41b887105c2010c58882b3161a246c15482a7123e03a40e585a714a233d435f8690808723d4463817510aa0c7402181a7035e06b448d8b45121a12445bb80ef077a312c59d404391ea1fcc46381750086246c2a18a5f00a6016433a86590fa60a3c36486c7047225045d98bc880872d142b08a41121a12445bb80e9055e072c021891f09a2330c1a889fd0a0608fc16140438a6e34f402186b0809b000440b40458012245441b8001001a002440b864702ea231c47a8871008a2154026888b050624a403187b1127a1b2c33386d702e6276a031c2830f9e24340ba892901e203b447a87f3118e018c4ed81a500e2246c63f81ab0c9e194432d86ef0d52019c48f80650db61b744a48939052a07dc0f088db04a62d5c52440658d5205d427180650ce9019e2958b4900ce186430d832f0e0e2d5c01b83b50e8a12d2038c8f50fe6231c5a285630c1e236c033891f16da1adc19088b90b1e165c17e840b080e005409c846108c6258c1f74067876e169c29a8b4900f2176430c861b04e209e44c8846712c62f72031c175125203c414186c90d8a08e43a686df1766021423381ee809b00043238817008a215443887f516220acc48d8b0d123e169c29584c9009a1ec43d686670d7e29445fc850e809b246c47a87f3118e05d45a485d901d6123413e804d034a229c4ac82310b0a166c1c08c71044624ec271404d9692176c29585a7051e1b1403182710bf1011647a87f3118e05d413a8b6909f6236c36d86dd0dbe1e9449689390d1e29440908b3b00a603f40d381af12362d1448681f10b5603ba004c0051056003400480450596013c0604045800a225c00288fb0002202c022887f009a23e402dc0f505ed0136000800d000a23ec0048045009a21fc45e880b00b609ac03388cf085601c405286250b221e8409c83dd08c2122c398832b066a23fc2d3812b0df502960cd847504960f8c50040638b4e14ac5a48c71076a018a038c8fd06da16540df84750f460922033c00d000a00044058009008a21fc47d804d00b609e413883fb02ea237445787db067a099447e892900ce06ac0d989e880cf24a407689db00ce1b0436487a50d2633c42a083b700e218ec31c82d5091e12542d185bb0c9e1c1446284cd06022d72038c541076e175c03185bb0c52348c27640638c32175c2e7820900c5019e2a083b70b4e132403185850b12161c3128c71167a118c3d7874d18d9018e68585c480b723ec0ba82e919a21b6c37086e301d225244a687a50dfa1d3402d88cf0ace07dc21588ff028e169c19585cf0df6122c47e84150bca233202dc175067a0edc3aa826508c623f431285411631013643f8283101605d442482b904ea259464f8cd10dbe23fc07a86b511f2049c5a688fd1726) (ReplayFast.packedGroup 6 0x30405980b9026604bc40f879d0f261e6423f86bb137e1bf442c883d0a9a09d45c4889d1532057c13a87c90f8e224c16882cf17161aac0a0413381820b2c0598143103220e46a68132828702e416580b70c021e7435d87990dfa00fc0ae81430142058c0a48d4d18f6053c57f8b89091a003c3b6416385c22a640afc0a70261050e05c82cb02ba18043cc86fd05c22fac5c586ab0285057623f847b08da206c5758b0882870b2c0a181491a9a053c5758b89117a1d620a7c34b014a21aa0a4c831028f2e2440d41438c020b843c989bf0f3a1aec16882cf0f92050654a82431add02de2a6853f1032213c23f82c5014a2ca405b413395d622f45e24131952a1732097c601141a14cc44c8bcb113d00fe01d803f0f7609d42a6820a821f01d44e482c502fe30c40658141013e288422e8afa818300d440a8d41059620d44378aff0ba102ce01a80b9094e03043f988c711ea248405986030f221e743c987a5127a199c49c810f01ce028e033863b17a6028a087c0351242180c3ce88a30cce1fd405c82cb059e222c41b887105c62bac090810f009602044e4848d08a209f41e180bc8257180c3ce866705c6046a093cc51052d04762e780370bb6186c14b83fd093504062d382cb0bae18b428785b313d903de4098165102103ae3fd8a3d10cd039e0b8827905d1030601a80b9094e21543f988c711ea248413a854d0c021e443ce87930f4a24f449c88a301820ba4059816d02e2019c05140d180e605e40e686510d3901962ec806481831fcc47a88c70cce1b2c16882d3020202ae5ea82e31716315c09087d305ba0a3a051c6390c7616ac39f40738076028a01ac0b9018e030401a80730ac602e407b8117123e1344068888b10e220dc45181bf0d6e2db417e83970b1e2d845fe896f08de0b2416780b9094e243411080ab024e051a060c0b9018e03ac0608073006a158c05c88db10e220dc45181bf07561fd409885970b1e2ff2060c0c101d600d403985630172142419d84a7121a236c21e800b11160b3c08e80ab1691030601a812b01d602e401a80730a12158c099833b07ca205c46d8441140601d454480c106c60c64261812f01921e2c0d180e681d700d407b80eb0566045c284833d067200d4039856301720f9444582cf0292109c50d814310e103ae07b803500e6158c05c813301d6052601a80730ac60f942d38535121a0f3419683d3006e1a2c38b877b17360fac2528bdd05fa23d443881bf0a0e25442c2850d0b8e1d8c65e827904e21eac24c81d681d702e403980350ac604cc167890d01d6222a07bc035025602e4039803501ee205a098c50702620c441f1411d8f62199c07a8127174a0472093c1270f51050e0df81430bca1cc20a1c4ff116a165c2c780148267109c30a40eb806a0acc16580eb055101ce05c80c700e503b62bc84dc81570a0c167814918ed01ce451891b006a02e408081170fe6231c47a81430156247c2ae80d111160a0c09985d70bb2186430d807311b610f45398bc101da053c63b85cf121a1ec436b81f6829f02e4253848b0292243419a8b1f115a146c107821116c215dc2bf824910e103b62cf862918ee243419a8b1f196a12ec109407385060c142a0807303321c5c390871d12921b2c4a08297051e13ac07681ab16a504ce14180350aba02e409988db087a051c3d886d714f207dc4864147850602e425386390c76167c2d1848b163e24341e68a790d9e24e45f94133850623d446387f3067a0c142a081330c7218ec2cf848b028e053c0ae86cf062629e4486415d925a24e459c414f8bfa129c4b7839d0a3e0f3426385e2828f07044b782210d3e0c4a068c2b301a102ae0a188f5118e1fcc01a85fd0172169c29588710156222c1418147029e31dc2e787b10f5a04cc36586d70d7e0a3c63f82970df606ac0768c80829f186c30c85d90506132429585a70a1223d446380b9094e122c0a4839d121a053c19e81570d821c5c3a9877b051e05742c484e90c9a2ffc1f6415d89d6171c2e2830704f21c3a0abc949006e09cc14b414f91b60ce40398419048a1c5a0a4c28314f21b3c49c8298828f0a0c264852b11ea231c3f98b490f621ea43d681330dae19fc35f88db052e29e41e586fb087a03a4486832b082d02ae29585a70fea23d446387f30bfa129c159812d11b62a341ce890d106e066c0998b490b9e122c14c848d01561c5c3c5894d0e32072c35c4133860a1ec43d486cb127226fc03981331499050e47a88c70fe600d405c82cb059e222c15982a7039607b448f86b90ed21d843658939137e04b446d80730a5e04ce2f08b38825b10f4005412b856e205a080c22f102d03f616380cb032d03362c98b22810b0f1c0424035817200d4063c641089502163108623073216342368b08806b02e41f2803510aa1fd4059810110e2031c2aa84d1106e228c04280cd13fa140c11f85970b1e2ff407e85e6819b066c18883190f1603342f34085914620dc08b8085057213442aa831d053a0b6429085b50f1a0dcc1be8b6d07c6323a063c87104ea1fd447a88c70fe602e41f2891b0f2a150c46d80c1106e043454c8c0d00960164063810911160a0c54187e1119104360d7854304ea1ac435986b50f4a24b44df8c93051e176c2ef82850c7206c432885ab1a6605b46084109878a1232080c0b310aa00d41f282cb059e)) (q (ReplayFast.packedGroup 6 0x252406987b701a205cc2c285cb0b3e189423d846d096e2c2207bc035018219843fb80730ff2026405c8035016602f406084a70ff6064440883170a7e1e443c989490f4a26fc14181630b6e072c07b827904e203fc0ac80fb0c76173c40685d70b3e169c2dd881309d632d4182880481ff26fc3d2853f1002201c3d98007811619f433c86ad0e861a1c032819d03c2001c0c6819501fe17b40dd40f7817202cc05e87f702021fea079c0870b5605e431c85c70d3603c630d8c0681a31c0c3c8879912921bf406981730b99026601f881d08461ff2039c0b9094e02f4059827500e60264068854d0e061e443ce879912921e94037893d0dfa04a417480d302e617342c28143103d034605b807384ea07ec05c84a7017a02cc01a8099007203042a687030f221e743c9879912921e94037893d0d961aec4df86fd02520e4c17480d302e601cc2e585cd041a167c2c280f101a203cc09980f3106605243e5847b08da13442c18b0881e7050c40d40f18fee1fec0c88a9a81a705440a985db052d030631b8814813302cc01f80bd006a02e440e88890f86180c23f854d0f221e743c987a5127a1b2c35d89bf01a21e7a037c7a5129216ac0e9820680cb25242d3811d169100fe037803f0dbe25d40978d40807f01bc032803f056202cc05c84a7017a207c42c87c71a8204bc3c887930e4624e405f809904f209c4060889f01a622640c080f28187156407840c1911a350444980c2817f350429485330a7e227c078889c813302f4174806f1a8204bc3cc86fd0f221e944a68723111a224c3e380b30172207c23f8065007e0ac425380a9113e034c44c80f30932125c04c80870b5605e42e585c70c721a6c1c380be8133030404c40f383da27da069c1ed0562042c53184f88183055431481730b9502660a98173026101be03280350c6e198405c8035016602f4032803f0c6e0ac406986010f221e4c39187a5137e0e4c060827904e20264037851d139203cc075cac1106501be13582b110da1efc42d81ed055605bc0748103021601bc0ff8867043621ac5fa8499034a125c2b440998c021e443d287931272129c2d38098818302e40598065007e00d405e863701a6030417440d38a6614fc2a580d310d6217c40d886d00ea035420240c18562129c1f286010f221e4c3cc8723129a1e9449c86fd01520304075819b139203ce5ca81ed1a2a0aac0b7871901aa042c17d837b0b6a1cca075c2b110da07b4155816f01d2040c085806f080a219c43583cd17ea2ebc5f940a98726169c5a485cb0b8e03cc2e786190c360e1c054815507210306158881b021e2bcc41987e913920b6c04f81ed0e320aac081876e807f030433080c1007e02e405e80b3103e216441e847f0f8e04bc2a687910f3a1e4c3d286cb0d7626fc0688b8e818300fc05bc035114100fe03280b3006a02e401f86370a9a14cc29f854b016e20643de8851109e210c16d82d9030611fc268843f013e2ca405285e7078a2f1422d84c480cb1ffc01a8815016602e403285330a7e03ac060406581661fdc05c847f006a20544008807094e02f407b870302821e443c9827904e21e9449c89bf0ff62e2440880c3102607b40c486190c36200440380648313129c31c863b0b3e16ec3d98d59100a32d4406818189321cfa061c7030f2624e43c887a5018500e62f8803882af17c40ab403b80760b7208fc41f023d05fe295877682e70e7c2e940378be200da08ac421022905be68a861e80db157c03641658bd60b02020c04114b5058e03487b882bf0cf46b441418fee00d440a86010f3a24f43fd80b9020311fc174816b0401030e0338b48807f02cc05e8035017203dc31b86010f221e743c987a5127a1b2c35d89bf007e040406980d101862062069c0d3026711fc083c19b17121592069c149106211ec2368b090462134c163819701a6179a068c1af01a20bb417984ee820302e401a80b3017a03dc31b86010f3a24f43c887a50f2626fc3cc86fd0d7600fc365881b1072216c23f827501a2053c435837d027e353409c80db05b20b1c31287650b6a31d42c284d50202171a068c27505d20e4c05c84a7035e1f2454c871f051e176c2ef828702a606c406841018b4e21b46128a850a4e155c1ee822081ef00d405c84a7102a1ecc40387f70ff209d430087910f3a1e9449e86cb0d760ba43fd819110222a6c54c828f0e3e176c31c8153073503c626888cc818320542a687f8817b0b2c16780bd10e6207463d81070ff902f606082cb016604cc05e87ff056203c42998a6b113d03c63ff881f025e1e6437e87910f4a253439180b9030611fc16982d105c20ac43e3888d11260b2c5358a47113e22642d385cb020203c41d78bbd1122122c21f84c4817b04cc06082cb016602e405e85330a7e03ac1588a3d14d60cec5638833087e01d463d818a81d71fdc07b847f13aa189205ec2cb0172129c30087910f261e644a689390dfa0b840ae8141056228f45768a6b021e31ec4d080eb0ae202f2075c2cb1a9a05041588a6b0f4a2534391814f01d621b45d783cd02022fcc5de410f856229ac5768a3d02ba206c419882d02921bec581843f021d05063fb87fb18f6353457f8aeb0f06230400781bd0b32050424640bd830614745c4848d00de01f405e80db13520f143b8876d0cbe1d3a0a1c47f0c49050613e8a3a8267) (ReplayFast.packedGroup 6 0x320a044c069001100460008087015621540578915022e004444582cf016e24342108088816f01a402d401185660044059c90d122a236c3238b0d1ae502be04e80868157236c000808700be027448a81751a8202ac48d88db0a9206bc05782cb04ea2512057c8370fea0f944388aeb0336037c0e380988157245421080a912190276219883710e235043fa809c815312442e0402181b2038401040a7880629e2044c0891721028e13a8aef14ca259204ec19b011e11e404cc3f903f2036417a4089866e35aa043c069006a240a038c00511fd017607a894900ea0f5414940438b32164404e89f28003350400080c080470014480400180460004021405780ae0172000c0690002031c558406787b22de2021c02300d200d400080c7120500fe2d386fb0ed21d8c36b87ab02c62acc2e7403b87ae328c19b873080471ffc034803510161fec3fb819b004500962248cc2804703640708782800b001404380231a810016011803f000e0f9416582d305a204946a0888d0f8e224c03480050c0604ac25382e105c6304c3c8879d0f261e6407487a50cce24e437e812100ce010c44f8025009620f2012c0231a820b4c16882e3000e01a4301879d0cce04843c989390d9624f444987c7111a2f5401d8c5719c6283a011c023010e008c2f480070c061e6437e879312721e7433387910f4a02e401f83e505960b3c16982d1094a2e6c01282e105c6046c09080e900e2215c40e8c7b15fe1de403f8323030e1f1416182c51a9a08b409a8b79013e166413e89ee80e3129c0ae804b00e22bfc5c48aeb12462fac033804310661fb463d889480e3218443680670a66010a025c1ed055d010e2d38bbd0b96029c39f4025800e008c2f486030f3a199c5cd811707ca1e4c49c84a505a20b4c16786cb0bfa0af4012887b015620ea012c2cb055203a4095402380d200fc003811707ca02e401a8835004621bc23f87f10336010c025878100fe009413e827b013e1144032c1350299012e3f8813718f60b1c130823108a20b7c0a68169010232a44f940258fe206f403f8025048e093c116859908a200f44f9404388fe1fc42468089030a01f413e814d026e0afc0728033114d008e01f80b9006a20d423f84a70046214c13a886f1712246409d804b05d2067c36e80430b0e24b449c8071051d012e01a885304ea00fc05c883508fe001c011886f171224643f788c311e2043454c8119009622240b187e11505012e01a803f017220d423f80070046214c4378b891232150c13a87ef118623c40868a9917460bf40b587c90396012c65588d9022e0af43f88109055610445bf402380d20b3c165803f000e045c05c8035106a22244d08c7b05860194011886f0113353463d87f1091a066c575827d0f02211c4f7402392320b3c44488f111861fc43f782cb10a60af413a813b0a860a9c0e58a4f04be2b44479809f050a0a1c01180a117ed021e2f480070c061e4c49c879d0cce2e6c5ec80070bd2180c3ce893d01ce1e443d283930f2624e433380b9094e028a03ac5f512921e9462a8a7880e7005400f8be680cb11fc6a680a5165227ca01fc0690165001e0348065000e1b7c4ba82bb016d001e03280b30132001c05f8858800f02cc01a80bd0172129c032881f114211fc38187910f321e9437e839310b22e240038087011209c427185ab02f2223444e86390b8e1a6c5d780f0800f02e405e806500ea00fc01a80b3094e01cc45087030f220a0c4a481630152207c04c885908fe2e242db81cb0f4a0e4c0948793137e223444f889d015e09e4003815901f618ec2e788990bae167c2dd8cb515ea13aa057c0b9017a019401f80350166129c45087030f2225243d28129103e11fc06882e881531e942d380370b9e0ff424588990852055a01fc03f00ca21ca04cc07300ca20f2041c7910c0501d63ff8065806a03044a380f7017200d40598073018202a40c1847f00ca14a4299853f0a96077c083886d10d6217c0a780a500ea00f409f80db0eca06e40f48083015e087a032c0b3015202e423f80f7013200d405e80730182129c38187910f2625243d289bf02520e4c069827904e20a0c0b185b70396077c03280d503362e2406d82eb0eda001c0ac80fb0c76173c3ba85d70b3e169c2dd84eb0ee20c1465a874e80cb072c38187911292058c3c989bf0f4a01940ac80fb0c76173c43385d70b3e169c2dd886d196a25cc12884eb10d50196381879112921e941c98129011619f4356874300ca07840c689fa81a702f405c84a7006a030404c80a90e061e443d283930f321bf43c9893912920ba406980f3010e16ac0bc86390b8e172c34d86a10c32186c1c386eb0e1a11a460e40f3817a02e425380350166030438187910f4a02644a4812908fe034654a80d0815300d405980730182206440d80a90a6614fc41980c3106102a604c80b9006a02cc05e807301820aec3c88949103216dc0b182831036129c054826b04f209c40798149106211ec23681bf004a2c22079c1cb05761e4c4df87910f4a206441087b7104e001c0ac80fb0c76173c41685d70b3e169c2dd883309d632d41828824800f26fc3d280068153026405c8035016602f403980c105761e444a4881910361e6437e87a5129a208441384a705d2034c0548833018620c45d780f3094e0aec3cc86fd0f2225343d280a91066))) (q (q (ReplayFast.packedGroup 6 0x1e65308911121e090c2c2896d105d01de0008117059635041628cf307e1014668d85cf02b6072419885a3009b186c63240498c262134425883b09220b5a015c4370ac200aa01cc9110072220a022c0890087031c01dc069006a240c4518871106e066c07080d90f1500ae18a836106b602d40158076804b191c59840118ab6047a006c90311be00d2004cd410022009400680090002045c021803b10dd010e1eb8477083a18941fc81f9072e32fc65b849d0fba0114071403b8456255c0f94009801a0044004800503e90026006803b17560ddc004403b9a8200340088005120211dc312862310de010c2c88599097227cc5498139106900b60498a7901623372012c023001b00440008117005a012400683d7004a04541598b9106722a140008117002200b4024800d004a108408a82b317220ce41eb83b107ae337c31281f9072e0c92012c4210c8229fc159803a801b012401680250022000402880df00f201342b18221001a13440618a1d017a02dc434400d809a032405b8869037e2e240068192809b219c02681bf17120c6c0068471100501e62b182211916051454b804d07ee2e22028c049005a0094008800101be3504110808500a201e4051887880f30144048855d00d2023c03c8175076e124406281670e8a1d443a3838b0e461e9402e8a57127a26fc380839312aa173c44280e705d2175c2ec8cf1017d023e02888b30fbe241c482888102ea20b424286250b0a27541db85410aba270c28f81cb098e16dc36786d30daa25244df86fd0e9a1b6c27585c513fe031427183010b462cf2042ca27010a032404780a391a202dc469408f811e03d405b891102c6317432f408f8a82241448483b70b4e219c41688bd090a18942c28591189a200c2458988810b045c14882b31a2a29ec04280d1090a262c304808f0131021608b82b314f634540f5807903c612144d086950c4a027c45e859101da344c4b3801d06fd01e6010882e8093034c008402d809200b40088001022e030402480a9002101260168011009201e403480090842035440c40798c82109c0348035010a2122024c001005a009400880df0092108406a882516f609d417486e30e9a20bc05180c5065602aa024cd630092017c002827511fa1f6c45788fb12ca05d41db8b2f0dc2251423e8079060213a437e8495091e27fc53a408587ae32fc23b848307f1012600288ce805b00940088001005a01244258085109a05d4425884d0922210c1108b63018a1554268851f01ca1d12042c5f3006a32644244049844202a404280db11a2234c248817504ea01244b288d70db61554268851f01cb1e9411a40db810a2c840ba8b7b090a2e2443440c98a2a220a042c641010900b60128011005a000204dc8e3006a23ea016c0d3193201a41f2809b1086232c45287d111aa23444698d6304ea06bc248817512ca251402c802c813701a40af809b109e211441f884b109a12440ba83b702ce03143808cf10e8a1d443a387230f4a24f44df815b0b9e0ba407385d70bb202fe2dd84ed080206ac077409b82be01a413a805f013612143128585164205b40b88175120a243c3f188b7035e2a6435886b30d6a1e944df877f18322edc2e383010b562b94133409b80be09d45bd8b2c804b0044000811705960b3c6a0809b004a032407283d7017e2e445428338819301a401a80c901b6031c44182210ac614542688a1d0179036e08b80da819321fc00486411621009600080111a82026c08b80250152030621080bf05722c6c19c8b90817f0f5c21085e709a20ce40608477017d02a603480c8804b00040088d41059e009441d88791102037c054888281bf031c00840258596026c03480c9022e013c06f8221059600945b18825194e20ba06fc641086624d430785930b1a13d44b385be819300d40048641136a219204dc2cf0192037c072842107ae026c08a82b301aa2072072c069001200d408882b310fd037e06482cf0596045c06f80db10f1037e06482cf0596045c06982e105c6031c0688485009e1894442888111060edc2c2854109222dc425940db85660aa467982c481a320b440e882f00a215aa064c0c901a201a401a88cf0842035441240d18192034c21083d7013603545bd82e101a220643e585c100be358c5598c9481ab0f5c3cb8485093e035204dc6410135035604c862519be179c26d821681a701a4063800881930b3c165811700d200d406488cf10f2013c41240c9822e01a40638009019201a40638009105a034405488188193013c441883b01522202027c04f0191034640d882f075a1904219809a819312141628625058633cc2bd8c75055d02ce0cd88a8802324840008011015e0324451856301660344477803501a903462b1814506ae0342059c915121a02cc44582cf016d03260578011000221540648855122a236c08b80d311de222c01a82cf12062e4419580a281a703442aa80d301ab09bc48140d380d200d2068c8e7006a240c21080c08193000405780111a82237c48a890d0922088446d805f02ea032448f855509a2148c0e580d111160b3c07a86cc81a3245401282cb08f903266b2890c81830f5c3cb83391302320c5ba80c908aa337c0fc85e709aa0bd205ec091017a1de2012c4d10aaa009205fc3d714361f5c40440bd87b6179a053c0f512921c8c05340ab8916) (ReplayFast.packedGroup 6 0x5623b8034801f10c401a400d91ba014c465800d001e23a40148045003a0052007c00111e2003c42283a5073e01a42a386010f321bf413a8018803b16344d94015801e014c465800d0052007402889b3002a16541ec803300f6071200ec59300a9005600f801d002a1b62007c00f00020224478400f801a014c4658047000223c41d183a100d20aec3c887230f4a025c13b887b0bb201241ff88e1009e109401d805b143601c401b86d900da003a01dc04f0075014e00088f10a96024401a805f108a003403486010f361e6437f86fd18361614430805311ba23d423b862480a70e841cf834705fa0c1402988e880bf00044788069073e0e8402f8807012a0374413405f8aa2017c1a6806b0c09003600680088123129c0484095800a2372006c0950bae01a400689a4812b01a42998095129a1e444d24097859e0e4a04ac3a1074a1432048c009011302442fe8089020a20da048c0910127228c4388005120603640cd80e10025024604484850bfa08aa039c27d04f60172015c383061600ac1df4035806a000448a8649131620ba01ac03511f5003e0078072811f003c04c408d801e1e9a043c00f06f10176007809e80271e2c00780050f1e0dec3b788410c4a004c2ca87648027003c1b7837906f6004c2ce402187660082008c05d0021012e0258010810b030c008407b8812004203ccce1002101de4b9801080e308a4008406f8e660042036c06d0021019e3f4801080b730f40084055975a0042029c5010021014650f8010809f0cd4008404d89b20042024c1ed0021011e2af8010808b155c00840438a4a004201fc521002100ee2918010806f135c008402989a2004200cc53f0b95005e0b2802909d5003e04b8095011a2ad400c8017001e1dbc3fa808d012e025400289a3131600242fe86490fea023404b80950032005c007800513461214312898b0eca00dc1ec813919ce0b1c25e8241007900e606e876e806f004c2c8896c806b01a405c401180e2227c436883301c20364008402d94f22524517402b8dda1c4a000c5fd0001009e0348aa8804b10041ff80fb0081008e0d7820c80430154181834e803717ec0534013917a1682008c19b0ee100363c887a504ed002e00281db101500260048001106a21bc0598d408013008c000c0090002045c0088567001a004c598801b001608cc2408471090a187469385be801700240068001022e004421580130016006c5c8833506560f5c3cb80211a8200940138830804b0f5c3cb80251066009e24281a301310096167803e80430024008800d0856004c00583d70f2e350440e81a307ca20741d38098803700340048011015e159c0124013802200340048567010e328c044400d8012003400d8c99002210dc0098613000200ac167802100b6009c4164021804220ba015c009001a006c008843700261f1440e848510ae35040d18625117a02642c8806680370004009800d0056006c04e89148057004c4454027890a219c015802703463502015c48507b222f40918624804f038404c80170ee900866a081a30041006e30982cf00b62432006c0130c2600d4000887f11f20b3c07a800d018e026c248802c8027002400882b3150204b404440118012000408b8043008a009c0088b9106560cd4009884d10760b3c00d82b916d5006e0ba8851107e1eec422884f0a0a1bec01b87630db61dec3d580e709c631c41da85891361004e00480270002045c021804500222e4419a832b007610dc01c82b916d62ed41a98cdf090a35040ba8013059e2072009c505053e09d44b286db0dbe1b8437189490f4a00dc35a86fd117e1fac4438917181a01bc02980a100b202b44ff894500f6161443681a50175004602280270012010c00980111699004e022802707ae002401d8001022e004c119848108e212143eb85be80270004004803b004e011421b81171a820f5c3cb85e7002612144118625013215e40cd859c802700ac26e801b0026038a015c37d0b0203f2013c009008a10dc0008117008e0ae45a58009007601140008117008e010c02483e5067600ac01382cf1a92221c0d783a70c4a09d42c2817e808f011c41e80010076002402280770f7a045c41c8819090a156c53b8437009e066c312829d010a0262023c045001201dc664855b0076011c26f831513fa18742c9859518f20f641a54047800201e40ba804700ee1424004833d04ea259436d86e30e461e943a68393009a22ec483849100a10136023800900f2000413a89650db61e941c986e30e9a1b8437e872302ea01dc284833d0a862ebc04784911a36056c52b81c9009a0cc2047c54300f2002401d8045008e000413a89650dbe1ad436e89bf125a01dc21b8117105a35040d787c9090a013c31281cb186e02162f2835480f3011400480770ab629dc021803b086e000408b87e5105e12146a0804f0c4a1e3414e8c251682179404c404780020024022803b00ee045c1658d41009e0b1467982af008e16f4161843710360fcc1d685e703f2032c17d40778086002401d8045000210dc08b833b005601dc01387bd1072206441e84850336189404c88bd0b2218c2013c50507ca01e40348009067a000413a89650db61b7436f86e10e461e944df86b50dfa0e4c0428a1102b60bc414d89170c3230340134085872622cc4848907169206bc6068baf004d)) (q (ReplayFast.packedGroup 6 0x5e00489030bfa00340004015806a1682006c029179e0032000c001106a0aec41b8015000a20ac3c989bf0f222534000883500ce20c400b84c90a5a2f3c00186fb008a003c010401780ce20c4000883505761e743658017103e1e4c4df8005105620dc023853f051e177c03c84ed10822a5200bc017000220d441b805f0a7e20c200ac0050c420054311401780d22064000883505761e4c4df80051056006c40e8837103e0134023883100f2179c42084c70c4a188c2c284eb05fa0fe4000883505761e444a4800510562f3c6398019002e008a00dc069103201240d28063000220d415d8793137e0014415806b106220dc40f80eb008e00e403c85e70326131c312862300c2161458484eb05fa0fe42da8bcf008a003c00e803b00662dfc1108a931952010c046813d0062086400d406b809a20da034c1fb0f96019e41b805f800a20ac000805e80c7207c41b80051056011c03d401b80ae006a018c03101c5005601a867a80070054001400d801a000a030c72d0005017e03f800280bb01cc001405b94da000a02bc17b000501562d2800280a32a3c001404d810a000a025c8bd0005011e1d680028083066c001403f8f46000a01cc9c9000500de11e8002806b1644001402f8102000a016c1bd000500ae0db8002805326d40014025845a000a011c7f701ea20b2010caf11059006e3e6805c802b005400d872d0b0a16442d084eb05fa00da00dc0150c4900462a68008801b007c5c44007806a00a2001c871000a219400d84df0022215c004881b090a053c030800307b2217c00682330ff6219c167800680372194020801110ae002443583170f222524010861d0046167400d885f0506206c41180dd10ce326c3fd40238022215c004886b062e2164010881b050615e43c889490af60b2c2f383d710ce29e406e87fa8043002402085fd00fa189200dc01110ae002401685ef000621ac573879d127a1e44312859d072e008400b801a804300b43fd801110ae0a0c00485ef15ce1e743658c7f0b0a1e6437e854510b60edc2e285cd04aa276c0d5817513fe016c51c401b90ce004442b87fb01ea1e943918949001217bc42d87bf0b3a0b3c0738381124e01d414984970932095c031400390b200844388009005a1fec00888570bfa1894311801b00722f3c3c88003002e219a010c31f07b221c42f384f70c49006e01780088023006c4358011001201a42a6827515721e743cc893d0dfa21c442c881b014a00943fd800500422194174806705963534591402190d60294002817510ca013c02b896d069616141ec80510b8e00742d3803e8037006c3fd80211035006e00288650012004403485470c021e7435d8799035e09d402988710046303402c881b12da017c2c28076802321c4034805510d60024008885f15ce1e6437e8793137e1e444a68545000a219442c88390bfa206c4b68485131616145e789d5003613242d386fb09d60cfc2e2401b8092006c2ce8397002e01bc02680d901c21d9200bc04519bd00464388025000a219442c87fb00aa21ac004881b131601a4301879d127a20e43cc86fd12da14fc19e85850096039c3c989bf0bfa2f3c4ea800f002213242d384eb002e00ac2e240118092011c008803e809716144d082cb05c235342bd8c7b0b8e2c8c41181130b4e012a02ac00510ca01541ec881b10e200e44b64055800a219402a881b00cf21c4030c58d12d9015600484df000a219442c883900d2018416582d90b6a01544d285a70f2221c43d285cf0916206c4208ce7029d0186002886510b20b1416184df10e2206c05283f302720d2a012c0251035017e00485fd179e01064c5881a807f01ec40d8485011d00e62c680cc806f11c450c402d81ba206a012c11700430374005401b806e15dc538806e8023179401f4007850600b2001c3d901ea0b3c4a48723124e122c67380030fee03d415d879112921e6c37f879d127a1c8c3db88210bde0b3c00d80750526249c195850b04ae126424b80110a52039c0368a75008200840934003906e009440c82bb0f2626fc00185fd000e20ac027801901ae206c40f807f0c4a0eb4418858503f20fe429f803905fa29640334007822e001a012c2bb0f3a1b2c0128a831061009608b8025000e20aa012c003106e00540a34003859e000a006c4391249000e2f78083016e12441fd85ef12921c8c3d2812905e2249c0ad85cf0e3603ec07c85d90c3618642cf82950c060ffc0e582570f360cac28586ff0e9a010c5938529095e022402f806b004a01c433486ad07120d3c006806100060782044c4910bde1e940ad86030f361d3430d894902520fec39182f10b9e186449380fb0e360a5412b8b2702ee12ca03fc9b5171201f65e7801480ef1bf44a084f300561732014c02900b900f609c8d4d10ca225c0cd8077120634dc163822d019e00f403f814b00fa02043c7805d0f4605a4654403d807a053424387a080ef225c16d82d91a6e01742fe890300fa169445e85a1179e00a401e4057809e188a006c00d00ad01c600686bc80db003433a406b801a022a02fc00d0ce5016e00689e880ab012403b400d801a23d2029c27513d50036002800c804b17ec012405188e62622027c0150e8100d60be8034808b107401a403b898200d2019c4bf006900a60c28034803f11fc01a401d897200d200cc4350069) (q (ReplayFast.packedGroup 3 0x17f40028001001a22740138793137e1e444a6853f001612143118bcf009616841ec80d901c2004c0078003099201ea007c045001e2264448865f00f5004602080d901c2021a005c03512da0012003c093000100160028001112e240c00c800b1092007c00b8011005e016c02b805d000e0192008c8971206006c020800b109200fc2d080350021006e44b803d0011006648180090bfa20ac5e78054802f00ac0168013000204dc1638025006e001c0a6401185860b1c0b0805d0002014409b8012801700242fe8017002217a4300879d000223f40d786bb0f32002c481827500a62a64606805500b22f3c0278a9500ed) (ReplayFast.packedGroup 0 0x8007000a000c4b6801100960052001c009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1936598 : (runProg 6 (evenMask 217) (s1936598,get4 s1936598 0) p1936598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h28 h30 h32 h44 h56 h58 h63 h74 h89 h90 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u94 := (R u30 Z1500 30)
  have u29 := (R u32 (R u30 (R u26 Z1501 26) 30) 32)
  have u22 := (R u32 (R u30 (R u26 Z1511 26) 30) 32)
  have u14 := (R u32 (R u30 (R u26 Z1512 26) 30) 32)
  have u62 := (R u32 (R u30 (R u26 Z1513 26) 30) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1936598 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3946,(R u1 Z5 1),(R u1 Z5 1)⟩,Z976,(R Z2193 u44 44),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩,⟨⟨Z293,Z4042,Z293,Z293⟩,(R (R Z1233 u96 96) u120 120),Z2372,Z3410⟩,⟨⟨Z519,Z4137,Z519,Z519⟩,Z1724,Z2590,Z3660⟩,⟨Z795,Z1905,(R u101 Z2745 101),Z3829⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3966 u14 14),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1020,Z2252,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨Z334,(R Z4062 u29 29),Z334,Z334⟩,Z1375,Z2421,Z3475⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z4165 u62 62),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,Z1759,(R Z2642 u123 123),Z3715⟩,⟨(R u65 Z856 65),(R u37 (R u7 Z1971 7) 37),(R u56 Z2807 56),Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3986,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1112,Z2268,Z3302⟩,⟨⟨(R u1 Z398 1),Z4094,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1494 u89 89) u94 94),Z2480,Z3563⟩,⟨(R Z647 u69 69),Z1822,(R u56 Z2659 56),Z3756⟩,⟨Z906,Z2048,(R u56 Z2869 56),(R Z3902 u22 22)⟩⟩,⟨⟨⟨Z162,(R Z4006 u22 22),Z162,Z162⟩,(R u71 Z1169 71),(R Z2325 u125 125),Z3333⟩,⟨⟨(R u74 Z484 74),Z4116,(R u74 Z484 74),(R u74 Z484 74)⟩,(R u32 (R u30 Z1608 30) 32),Z2547,Z3617⟩,⟨(R u71 Z745 71),Z1868,Z2687,Z3786⟩,⟨Z940,(R u121 Z2109 121),(R u57 Z2928 57),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3950,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z994 u28 28),Z2200,Z3095⟩,⟨⟨(R u7 Z314 7),Z4047,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u57 Z1250 57),Z2377,Z3430⟩,⟨⟨Z526,Z4142,Z526,Z526⟩,Z1732,Z2594,Z3666⟩,⟨(R Z809 u96 96),(R u37 Z1910 37),(R u56 Z2765 56),Z3833⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3970 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1044 u5 5) u22 22) u29 29),Z2256,(R u63 Z3225 63)⟩,⟨⟨(R u7 Z343 7),Z4082,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1390 u89 89) u123 123),Z2437,Z3500⟩,⟨Z581,Z1763,Z2647,Z3721⟩,⟨Z868,(R u101 (R u71 Z1997 71) 101),(R u56 Z2813 56),Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3990,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1124 u94 94),Z2272,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4100 u62 62),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R (R Z1499 u89 89) u125 125),(R u57 Z2490 57),Z3569⟩,⟨(R u74 Z689 74),(R Z1840 u44 44),Z2663,Z3760⟩,⟨(R Z915 u90 90),(R Z2061 u120 120),(R (R u56 Z2883 56) u64 64),(R Z3908 u29 29)⟩⟩,⟨⟨⟨Z180,(R Z4010 u22 22),Z180,Z180⟩,(R u71 Z1175 71),(R (R Z2353 u14 14) u62 62),Z3351⟩,⟨⟨Z493,Z4120,Z493,Z493⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2560,Z3632⟩,⟨(R u71 Z751 71),(R u37 Z1876 37),(R Z2696 u120 120),Z3792⟩,⟨Z947,(R (R (R Z2140 u10 10) u44 44) u58 58),(R u63 (R u57 Z3000 57) 63),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3954,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1001,Z2214,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z321 71),(R Z4053 u29 29),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1341,(R u63 Z2388 63),Z3436⟩,⟨⟨Z540,Z4148,Z540,Z540⟩,Z1750,Z2618,Z3690⟩,⟨(R u1 Z821 1),(R u101 Z1933 101),Z2788,Z3858⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z3974 u14 14),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1058,Z2260,(R u63 Z3229 63)⟩,⟨⟨(R u71 Z365 71),Z4086,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1428,(R (R Z2458 u44 44) u64 64),Z3508⟩,⟨(R (R (R Z620 u5 5) u14 14) u29 29),Z1788,Z2651,Z3742⟩,⟨Z880,Z2022,(R u63 Z2824 63),Z3886⟩⟩,⟨⟨⟨Z154,Z3994,Z154,Z154⟩,Z1129,(R u37 Z2281 37),Z3321⟩,⟨⟨(R u65 Z428 65),Z4106,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u63 (R u32 Z1562 32) 63),(R u121 Z2516 121),Z3575⟩,⟨(R u7 Z710 7),Z1846,Z2667,Z3764⟩,⟨Z921,(R u57 Z2074 57),(R u57 Z2920 57),Z3915⟩⟩,⟨⟨⟨Z185,(R (R Z4015 u22 22) u62 62),Z185,Z185⟩,(R u56 (R u32 Z1191 32) 56),Z2361,Z3359⟩,⟨⟨Z499,Z4126,Z499,Z499⟩,(R u37 (R u1 Z1677 1) 37),(R Z2566 u58 58),Z3645⟩,⟨(R u32 Z775 32),(R u101 Z1891 101),(R u37 Z2710 37),Z3806⟩,⟨Z958,Z2144,(R u63 (R u57 Z3010 57) 63),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3960 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1014,(R Z2221 u123 123),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u71 Z330 71),(R Z4057 u29 29),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1365 u28 28),(R u63 Z2401 63),Z3469⟩,⟨⟨Z551,Z4155,Z551,Z551⟩,Z1754,Z2630,Z3708⟩,⟨(R u65 Z843 65),(R u101 Z1939 101),Z2799,Z3862⟩⟩,⟨⟨⟨Z88,(R Z3980 u22 22),Z88,Z88⟩,(R Z1075 u69 69),Z2264,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R u71 Z369 71),Z4090,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1441 u90 90) u96 96),Z2467,Z3514⟩,⟨Z635,Z1814,Z2655,Z3749⟩,⟨Z894,Z2029,(R u56 Z2862 56),(R Z3898 u14 14)⟩⟩,⟨⟨⟨Z158,(R (R Z4001 u22 22) u29 29),Z158,Z158⟩,Z1151,(R u101 Z2311 101),Z3325⟩,⟨⟨(R u74 Z473 74),Z4111,(R u74 Z473 74),(R u74 Z473 74)⟩,Z1590,(R u121 Z2529 121),Z3613⟩,⟨(R u7 Z723 7),Z1854,Z2677,Z3780⟩,⟨Z928,(R u121 Z2096 121),(R u57 Z2924 57),Z3920⟩⟩,⟨⟨⟨Z189,Z4038,Z189,Z189⟩,(R u56 (R u32 Z1202 32) 56),Z2368,Z3386⟩,⟨⟨Z509,Z4132,Z509,Z509⟩,(R u101 (R u65 Z1703 65) 101),Z2577,Z3653⟩,⟨(R Z780 u14 14),(R u101 Z1898 101),(R u101 Z2732 101),Z3823⟩,⟨Z969,(R Z2164 u122 122),(R u57 Z3014 57),Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3947,(R u1 Z6 1),(R u1 Z6 1)⟩,Z982,(R Z2194 u44 44),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R Z296 u69 69),Z4043,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 (R u26 Z1239 26) 57),Z2373,Z3424⟩,⟨⟨Z522,(R Z4138 u62 62),Z522,Z522⟩,Z1725,(R Z2591 u122 122),Z3661⟩,⟨Z797,(R u37 Z1906 37),(R Z2748 u125 125),Z3830⟩⟩,⟨⟨⟨Z35,(R Z3967 u14 14),Z35,Z35⟩,Z1021,Z2253,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨(R u7 Z339 7),(R (R Z4063 u29 29) u62 62),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1384,(R Z2432 u127 127),Z3488⟩,⟨(R u74 Z575 74),Z1760,(R Z2644 u123 123),Z3716⟩,⟨(R Z859 u89 89),(R u37 (R u7 Z1973 7) 37),(R u63 (R u56 Z2808 56) 63),Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3987,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1115,Z2269,(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨(R u1 Z401 1),Z4097,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2481,Z3564⟩,⟨(R u74 Z679 74),Z1825,(R u56 Z2660 56),Z3757⟩,⟨Z909,Z2052,(R u56 Z2878 56),Z3905⟩⟩,⟨⟨⟨Z163,(R Z4007 u22 22),Z163,Z163⟩,(R u71 Z1171 71),Z2329,Z3335⟩,⟨⟨(R (R u74 Z487 74) u90 90),Z4117,(R (R u74 Z487 74) u90 90),(R (R u74 Z487 74) u90 90)⟩,(R u32 (R u30 Z1609 30) 32),Z2548,Z3618⟩,⟨(R u71 Z746 71),Z1869,Z2688,Z3787⟩,⟨Z943,Z2112,(R (R u57 Z2929 57) u58 58),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3951,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z995 u28 28),Z2201,Z3096⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4048 u62 62),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1251 57),Z2382,Z3432⟩,⟨⟨Z529,Z4144,Z529,Z529⟩,Z1734,Z2613,Z3668⟩,⟨Z811,(R u37 Z1911 37),(R (R Z2778 u22 22) u62 62),Z3835⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z3971 u14 14),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1050,Z2257,(R u63 Z3226 63)⟩,⟨⟨(R u7 Z344 7),Z4083,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1391 u89 89) u123 123),Z2439,Z3501⟩,⟨(R u74 Z587 74),Z1765,(R u56 Z2648 56),Z3722⟩,⟨(R u26 Z873 26),(R u101 (R u71 Z1999 71) 101),(R u63 (R u56 Z2815 56) 63),Z3883⟩⟩,⟨⟨⟨Z141,Z3991,Z141,Z141⟩,(R Z1126 u94 94),Z2273,Z3317⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4103,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1553,(R u57 Z2493 57),Z3570⟩,⟨(R u74 Z696 74),(R Z1842 u44 44),(R u56 Z2664 56),Z3761⟩,⟨Z917,Z2064,(R (R u56 Z2884 56) u64 64),Z3912⟩⟩,⟨⟨⟨Z181,(R Z4011 u22 22),Z181,Z181⟩,Z1182,(R (R Z2354 u14 14) u62 62),Z3352⟩,⟨⟨Z494,Z4121,Z494,Z494⟩,Z1659,(R Z2562 u58 58),Z3633⟩,⟨Z758,(R u37 (R Z1888 u5 5) 37),(R Z2699 u120 120),Z3795⟩,⟨Z948,(R (R (R Z2141 u10 10) u44 44) u58 58),(R u57 Z3001 57),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3955,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1004,(R Z2217 u123 123),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z322 71),(R Z4054 u29 29),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1362 u28 28),Z2389,Z3437⟩,⟨⟨Z541,Z4150,Z541,Z541⟩,Z1751,Z2619,Z3691⟩,⟨(R u1 Z823 1),(R u101 Z1934 101),Z2796,Z3859⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z3975 u14 14),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1060,Z2261,(R u63 Z3230 63)⟩,⟨⟨(R u71 Z366 71),Z4087,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1429,(R (R Z2460 u44 44) u64 64),Z3509⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),Z1791,(R u56 Z2652 56),Z3743⟩,⟨(R u26 Z884 26),(R u56 Z2023 56),Z2845,Z3895⟩⟩,⟨⟨⟨Z155,Z3996,Z155,Z155⟩,(R u7 Z1135 7),Z2299,Z3322⟩,⟨⟨(R u65 Z431 65),Z4107,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u63 (R u32 Z1563 32) 63),(R u121 Z2519 121),Z3577⟩,⟨(R u7 Z713 7),Z1847,Z2671,Z3775⟩,⟨Z922,(R u57 Z2076 57),(R u57 Z2921 57),Z3916⟩⟩,⟨⟨⟨Z186,(R Z4034 u29 29),Z186,Z186⟩,(R u32 Z1199 32),Z2362,Z3382⟩,⟨⟨Z500,Z4127,Z500,Z500⟩,(R u37 (R u1 Z1678 1) 37),(R Z2567 u58 58),Z3647⟩,⟨Z776,(R u101 Z1892 101),(R u37 Z2712 37),Z3810⟩,⟨Z961,Z2145,(R u63 (R u57 Z3011 57) 63),(R Z3935 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3961 u14 14) u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1017,(R Z2222 u123 123),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u71 Z331 71),(R Z4058 u29 29),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1366 u28 28),Z2404,Z3470⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R Z4156 u62 62),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,Z1755,Z2633,Z3710⟩,⟨(R u65 Z847 65),Z1957,(R Z2800 u120 120),Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3982,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1106,Z2265,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨(R u71 Z370 71),Z4091,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1442 u90 90) u96 96),Z2469,Z3515⟩,⟨Z637,Z1817,Z2656,Z3752⟩,⟨Z897,(R u56 Z2030 56),(R u56 Z2863 56),Z3899⟩⟩,⟨⟨⟨Z159,(R Z4003 u22 22),Z159,Z159⟩,(R u71 Z1163 71),(R u101 Z2313 101),Z3327⟩,⟨⟨(R u74 Z477 74),(R Z4112 u62 62),(R u74 Z477 74),(R u74 Z477 74)⟩,Z1591,(R u121 Z2532 121),Z3614⟩,⟨(R u71 Z733 71),Z1865,Z2681,Z3782⟩,⟨Z932,(R u121 Z2100 121),(R u57 Z2925 57),Z3921⟩⟩,⟨⟨⟨Z247,Z4039,Z247,Z247⟩,Z1209,Z2369,Z3388⟩,⟨⟨Z512,Z4133,Z512,Z512⟩,(R u101 (R u65 Z1704 65) 101),Z2580,Z3654⟩,⟨Z785,(R u101 Z1899 101),(R u101 Z2736 101),Z3826⟩,⟨Z970,Z2170,(R u57 Z3015 57),(R Z3941 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3948,(R u1 Z7 1),(R u1 Z7 1)⟩,Z986,(R Z2195 u44 44),(R (R (R Z3076 u28 28) u44 44) u58 58)⟩,⟨⟨(R u7 Z304 7),Z4044,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u57 (R u26 Z1244 26) 57),Z2374,Z3425⟩,⟨⟨Z523,Z4140,Z523,Z523⟩,Z1726,(R Z2592 u122 122),Z3663⟩,⟨Z799,(R u37 Z1907 37),Z2753,Z3831⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3968 u14 14),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1022,Z2254,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u7 Z340 7),Z4079,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1388 u89 89),(R Z2434 u127 127),Z3491⟩,⟨(R u74 Z576 74),Z1761,(R Z2645 u123 123),Z3718⟩,⟨Z864,(R u37 (R u7 Z1974 7) 37),(R u56 Z2810 56),Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3988,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1121,Z2270,(R (R Z3313 u96 96) u127 127)⟩,⟨⟨(R u1 Z402 1),Z4098,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2483,Z3566⟩,⟨(R u74 Z683 74),Z1831,Z2661,Z3758⟩,⟨(R Z911 u90 90),Z2055,(R (R u56 Z2880 56) u64 64),Z3906⟩⟩,⟨⟨⟨Z164,(R Z4008 u22 22),Z164,Z164⟩,(R u71 Z1172 71),Z2330,Z3337⟩,⟨⟨(R (R u74 Z490 74) u90 90),Z4118,(R (R u74 Z490 74) u90 90),(R (R u74 Z490 74) u90 90)⟩,(R u32 Z1614 32),Z2551,Z3619⟩,⟨(R u71 Z748 71),Z1870,Z2689,Z3789⟩,⟨Z944,Z2117,(R u121 Z2942 121),Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3952,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z996 u28 28),Z2205,Z3097⟩,⟨⟨(R u71 Z319 71),(R Z4051 u29 29),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u30 (R u26 Z1293 26) 30),Z2383,Z3433⟩,⟨⟨Z535,(R Z4145 u62 62),Z535,Z535⟩,Z1735,Z2615,Z3670⟩,⟨(R u1 Z814 1),(R u37 Z1913 37),Z2784,Z3841⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3972 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1051,Z2258,(R u63 Z3227 63)⟩,⟨⟨Z360,Z4084,Z360,Z360⟩,(R Z1392 u123 123),Z2444,Z3505⟩,⟨(R u74 Z588 74),Z1773,Z2649,Z3724⟩,⟨(R u26 Z878 26),(R u101 (R u71 Z2000 71) 101),(R u63 Z2817 63),Z3884⟩⟩,⟨⟨⟨Z152,Z3992,Z152,Z152⟩,(R Z1127 u94 94),Z2276,Z3318⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4104,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u32 Z1559 32),(R u57 Z2497 57),Z3572⟩,⟨(R Z702 u94 94),(R Z1843 u44 44),(R u56 Z2665 56),Z3762⟩,⟨Z918,(R u57 Z2067 57),(R (R u56 Z2885 56) u64 64),Z3913⟩⟩,⟨⟨⟨Z183,(R Z4012 u22 22),Z183,Z183⟩,(R u32 Z1187 32),Z2358,Z3353⟩,⟨⟨Z496,Z4122,Z496,Z496⟩,(R u37 (R u1 Z1666 1) 37),(R Z2563 u58 58),Z3635⟩,⟨(R u32 Z764 32),(R u101 Z1889 101),Z2700,Z3801⟩,⟨Z952,(R (R Z2142 u10 10) u58 58),(R u57 Z3002 57),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3957,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1005,(R Z2219 u123 123),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z327 71),(R Z4055 u29 29),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1363 u28 28),(R u63 Z2392 63),Z3439⟩,⟨⟨Z545,(R Z4151 u62 62),Z545,Z545⟩,Z1752,Z2623,Z3696⟩,⟨(R u1 Z827 1),(R u101 Z1936 101),Z2797,Z3860⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z3977 u14 14),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1067,Z2262,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z367 71),Z4088,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1430,(R (R Z2461 u44 44) u64 64),Z3510⟩,⟨Z628,Z1799,(R u56 Z2653 56),Z3745⟩,⟨(R Z887 u22 22),(R u56 Z2025 56),(R (R Z2856 u120 120) u127 127),Z3896⟩⟩,⟨⟨⟨Z156,(R Z3997 u62 62),Z156,Z156⟩,(R u7 Z1139 7),(R u101 Z2304 101),Z3323⟩,⟨⟨(R u74 Z467 74),Z4108,(R u74 Z467 74),(R u74 Z467 74)⟩,(R u63 Z1571 63),(R u121 Z2523 121),Z3578⟩,⟨(R u7 Z714 7),Z1850,Z2675,Z3776⟩,⟨Z924,(R u57 Z2080 57),(R u57 Z2922 57),Z3918⟩⟩,⟨⟨⟨Z187,Z4036,Z187,Z187⟩,(R u56 (R u32 Z1200 32) 56),Z2365,Z3384⟩,⟨⟨Z503,(R Z4128 u62 62),Z503,Z503⟩,(R u101 (R u65 Z1692 65) 101),Z2568,Z3651⟩,⟨(R u32 Z777 32),(R u101 Z1895 101),Z2722,Z3811⟩,⟨Z964,(R u74 Z2152 74),(R u63 (R u57 Z3012 57) 63),(R Z3936 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3963 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1018,Z2250,Z3198⟩,⟨⟨(R u71 Z332 71),(R Z4059 u29 29),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1372,Z2409,Z3471⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4159,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,Z1757,Z2636,Z3712⟩,⟨(R u65 Z849 65),Z1958,(R Z2802 u120 120),Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3983 u29 29),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1108,Z2266,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z386,Z4092,Z386,Z386⟩,(R (R Z1446 u90 90) u96 96),Z2471,Z3519⟩,⟨Z641,Z1818,Z2657,Z3753⟩,⟨Z902,(R u56 Z2031 56),(R u56 Z2865 56),Z3900⟩⟩,⟨⟨⟨Z160,(R Z4004 u22 22),Z160,Z160⟩,(R u71 Z1165 71),(R u101 Z2317 101),Z3328⟩,⟨⟨(R u74 Z479 74),Z4114,(R u74 Z479 74),(R u74 Z479 74)⟩,(R (R Z1603 u96 96) u127 127),Z2537,Z3615⟩,⟨(R u71 Z739 71),Z1866,Z2682,Z3783⟩,⟨Z935,(R u121 Z2102 121),(R u57 Z2926 57),Z3922⟩⟩,⟨⟨⟨Z287,Z4040,Z287,Z287⟩,Z1220,Z2370,Z3390⟩,⟨⟨Z514,Z4134,Z514,Z514⟩,Z1712,(R Z2588 u122 122),Z3656⟩,⟨Z788,(R u101 Z1901 101),(R u101 Z2738 101),Z3827⟩,⟨Z971,Z2188,Z3052,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3949,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z992 u28 28),Z2198,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z305 7),Z4045,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u57 (R u26 Z1245 26) 57),Z2375,Z3427⟩,⟨⟨Z525,Z4141,Z525,Z525⟩,Z1729,(R Z2593 u122 122),Z3665⟩,⟨Z802,(R u37 Z1908 37),(R u56 Z2754 56),Z3832⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3969 u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1023,Z2255,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u7 Z341 7),Z4080,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1389 u89 89) u123 123),Z2435,Z3495⟩,⟨Z580,Z1762,(R Z2646 u123 123),Z3719⟩,⟨(R u26 Z866 26),(R u101 (R u71 Z1988 71) 101),(R u63 (R u56 Z2811 56) 63),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3989,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1123 u94 94),Z2271,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨(R Z410 u10 10),(R Z4099 u62 62),(R Z410 u10 10),(R Z410 u10 10)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2488,Z3568⟩,⟨(R u74 Z685 74),(R Z1839 u44 44),Z2662,Z3759⟩,⟨(R Z914 u90 90),(R Z2058 u120 120),(R (R u56 Z2881 56) u64 64),(R Z3907 u29 29)⟩⟩,⟨⟨⟨Z179,(R Z4009 u22 22),Z179,Z179⟩,(R u71 Z1174 71),Z2340,Z3339⟩,⟨⟨(R (R u74 Z491 74) u90 90),Z4119,(R (R u74 Z491 74) u90 90),(R (R u74 Z491 74) u90 90)⟩,(R u32 (R u30 Z1620 30) 32),Z2557,Z3620⟩,⟨(R u71 Z749 71),(R u37 Z1875 37),Z2693,Z3791⟩,⟨Z945,(R (R Z2138 u44 44) u58 58),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3953,(R u65 Z19 65),(R u65 Z19 65)⟩,Z998,Z2211,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z320 71),(R Z4052 u29 29),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R u63 Z2385 63),Z3434⟩,⟨⟨Z538,Z4147,Z538,Z538⟩,Z1749,Z2616,Z3689⟩,⟨(R u1 Z817 1),(R u101 Z1932 101),Z2786,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3973 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1054,Z2259,(R u63 Z3228 63)⟩,⟨⟨(R u71 Z363 71),Z4085,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1393 u89 89) u123 123),(R (R Z2456 u44 44) u64 64),Z3506⟩,⟨Z597,Z1787,Z2650,Z3733⟩,⟨(R u26 Z879 26),Z2011,(R u63 Z2821 63),Z3885⟩⟩,⟨⟨⟨Z153,Z3993,Z153,Z153⟩,(R Z1128 u94 94),(R u37 Z2278 37),Z3319⟩,⟨⟨(R u65 Z424 65),Z4105,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u63 (R u32 Z1560 32) 63),(R u57 Z2499 57),Z3574⟩,⟨Z705,(R Z1844 u44 44),(R u56 Z2666 56),Z3763⟩,⟨Z919,(R u57 Z2070 57),(R u57 Z2919 57),Z3914⟩⟩,⟨⟨⟨Z184,(R Z4014 u22 22),Z184,Z184⟩,(R u56 Z1189 56),Z2359,Z3355⟩,⟨⟨Z497,Z4123,Z497,Z497⟩,(R u37 (R u1 Z1672 1) 37),(R Z2565 u58 58),Z3644⟩,⟨(R u32 Z768 32),(R u101 Z1890 101),(R u37 Z2703 37),Z3803⟩,⟨Z954,(R (R (R Z2143 u10 10) u44 44) u58 58),(R u57 Z3003 57),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3958 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1006,(R Z2220 u123 123),(R Z3104 u122 122)⟩,⟨⟨(R u71 Z328 71),(R Z4056 u29 29),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1364 u28 28),(R u63 Z2394 63),Z3443⟩,⟨⟨Z546,Z4153,Z546,Z546⟩,Z1753,Z2624,Z3707⟩,⟨(R u65 Z840 65),(R u101 Z1937 101),Z2798,Z3861⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3978 u14 14) u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1072 u69 69),Z2263,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4089,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1440,Z2464,Z3512⟩,⟨Z631,Z1813,(R u56 Z2654 56),Z3746⟩,⟨Z891,(R u56 Z2028 56),(R (R Z2857 u120 120) u127 127),(R Z3897 u14 14)⟩⟩,⟨⟨⟨Z157,(R Z4000 u22 22),Z157,Z157⟩,(R u7 Z1148 7),(R u101 Z2307 101),Z3324⟩,⟨⟨(R u74 Z470 74),Z4109,(R u74 Z470 74),(R u74 Z470 74)⟩,(R u63 Z1572 63),(R u121 Z2525 121),Z3579⟩,⟨(R u7 Z722 7),Z1853,Z2676,Z3778⟩,⟨Z926,(R u121 Z2093 121),(R u57 Z2923 57),Z3919⟩⟩,⟨⟨⟨Z188,Z4037,Z188,Z188⟩,(R u56 Z1201 56),Z2367,Z3385⟩,⟨⟨Z505,(R Z4129 u62 62),Z505,Z505⟩,(R u101 (R u65 Z1698 65) 101),Z2573,Z3652⟩,⟨(R u32 Z778 32),(R u101 Z1896 101),(R u101 Z2729 101),Z3816⟩,⟨Z966,Z2154,(R u57 Z3013 57),(R Z3939 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3964 u14 14) u29 29),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1019,Z2251,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4060 u29 29),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1373,Z2415,Z3472⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4160 u62 62),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1758,(R Z2641 u123 123),Z3713⟩,⟨(R u65 Z853 65),(R u37 (R u7 Z1962 7) 37),Z2806,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3985,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1109,Z2267,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z387,Z4093,Z387,Z387⟩,Z1487,Z2478,Z3540⟩,⟨Z644,Z1819,(R u56 Z2658 56),Z3754⟩,⟨Z903,Z2033,(R u56 Z2866 56),(R Z3901 u22 22)⟩⟩,⟨⟨⟨Z161,(R Z4005 u22 22),Z161,Z161⟩,(R u71 Z1167 71),(R u101 Z2320 101),Z3331⟩,⟨⟨(R u74 Z481 74),Z4115,(R u74 Z481 74),(R u74 Z481 74)⟩,(R (R Z1604 u96 96) u127 127),Z2541,Z3616⟩,⟨(R u71 Z742 71),Z1867,Z2683,Z3784⟩,⟨Z938,(R u121 Z2106 121),(R u57 Z2927 57),Z3923⟩⟩,⟨⟨⟨Z290,Z4041,Z290,Z290⟩,(R (R Z1232 u96 96) u120 120),Z2371,Z3397⟩,⟨⟨Z515,Z4135,Z515,Z515⟩,Z1723,(R Z2589 u122 122),Z3658⟩,⟨Z791,(R u101 (R Z1904 u69 69) 101),(R u101 Z2742 101),Z3828⟩,⟨Z973,(R Z2191 u44 44),(R (R (R Z3073 u44 44) u58 58) u64 64),(R Z3944 u29 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1936598 ok1936598)
