import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2463300 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244315) (lf 57349) (lf 57349)) (lf 8265006124671624773776) (lf 69823350956063) (lf 436900846807679008)) (node (node (lf 647185) (lf 10470088732) (lf 647185) (lf 647185)) (lf 88859811120685952352403462) (lf 1468220762757849094) (lf 9076870067985174806694)) (node (node (lf 47832447000599) (lf 13892911144) (lf 47832447000599) (lf 47832447000599)) (lf 4228243499) (lf 1695943) (lf 16040927409)) (node (node (lf 990879889489084556) (lf 14362992726) (lf 990879889489084556) (lf 990879889489084556)) (lf 101716973740197) (lf 15101272217) (lf 17114816747))) (node (node (node (lf 872488965) (lf 3244351) (lf 872488965) (lf 872488965)) (lf 1351717) (lf 140200551833775) (lf 1859683)) (node (node (lf 927837191354318982) (lf 1105999) (lf 927837191354318982) (lf 927837191354318982)) (lf 57727649128487) (lf 14564237449) (lf 1925227)) (node (node (lf 7896026205551489900678) (lf 126455380754476) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 26941189365801) (lf 5839151123) (lf 1007735)) (node (node (lf 3468267126628559306774) (lf 126459138850916) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 531454995955236886) (lf 14698569883) (lf 4686022498755334094910))) (node (node (node (lf 319495) (lf 3342667) (lf 319495) (lf 319495)) (lf 88255274378863047984037892) (lf 106115691389089) (lf 59930430971941)) (node (node (lf 11879587985) (lf 100065759117336) (lf 11879587985) (lf 11879587985)) (lf 8560118009301034107016) (lf 1679555) (lf 1941613)) (node (node (lf 972865490711134344) (lf 12214460470) (lf 972865490711134344) (lf 972865490711134344)) (lf 97318390276241) (lf 14765719748) (lf 2056371)) (node (lf 53328528793625) (lf 106115288719513) (lf 123709890863261) (lf 17249067201))) (node (node (node (lf 11342585993) (lf 3342687) (lf 11342585993) (lf 11342585993)) (lf 125905692565637) (lf 1614019) (lf 57731273252903)) (node (node (lf 14161240211) (lf 105563585773596) (lf 14161240211) (lf 14161240211)) (lf 59926672416811) (lf 14027432133) (lf 1957999)) (node (node (lf 1286173) (lf 13087801408) (lf 1286173) (lf 1286173)) (lf 3691405347) (lf 9076798002144061472918) (lf 17114783975)) (node (lf 123705863954589) (lf 106115557138605) (lf 123710025195679) (lf 3227913)))) (node (node (node (node (lf 1161947396767268868) (lf 3211559) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 2885984291) (lf 69823216705583) (lf 141302345490653)) (node (node (lf 647199) (lf 11543830572) (lf 647199) (lf 647199)) (lf 100617059377319) (lf 14027382981) (lf 7047274537)) (node (node (lf 84023517438318590189256710) (lf 126455112319016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7449600047) (lf 53331750395921) (lf 17248919785)) (node (node (lf 990895282853224588) (lf 15302516836) (lf 990895282853224588) (lf 990895282853224588)) (lf 103366442524850) (lf 8255152219) (lf 999532))) (node (node (node (lf 2483200005) (lf 3178821) (lf 2483200005) (lf 2483200005)) (lf 29140078338083) (lf 1581121) (lf 7181492323)) (node (node (lf 3288473609) (lf 15033171975) (lf 3288473609) (lf 3288473609)) (lf 468396903785332744) (lf 972891882010476680) (lf 7449960547)) (node (node (lf 18143619768329) (lf 105565196386356) (lf 18143619768329) (lf 18143619768329)) (lf 26941055115281) (lf 1794259) (lf 1007699)) (node (lf 14966595743) (lf 101717107859607) (lf 53332555816989) (lf 140204578824415))) (node (node (node (lf 1368199) (lf 3260753) (lf 1368199) (lf 1368199)) (lf 125905424130211) (lf 106115557105825) (lf 468429893160960036)) (node (node (lf 1204243) (lf 10201194520) (lf 1204243) (lf 1204243)) (lf 58827831877675) (lf 1925327) (lf 7315693645)) (node (node (lf 972878685320454280) (lf 125356540198966) (lf 972878685320454280) (lf 972878685320454280)) (lf 11879686289) (lf 47834326425623) (lf 1126035161941164210)) (node (lf 53328528777241) (lf 101716973658265) (lf 53332690034775) (lf 3162371))) (node (node (node (lf 9887797112474236461060) (lf 3211631) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8412526037914533249156) (lf 1613893) (lf 61029808136231)) (node (node (lf 29139004465171) (lf 117658213859356) (lf 29139004465171) (lf 29139004465171)) (lf 486415151055323172) (lf 15906480325) (lf 13503584176538449985582)) (node (node (lf 144131132739452940) (lf 123158187999296) (lf 144131132739452940) (lf 144131132739452940)) (lf 12282405043) (lf 53332287348761) (lf 16577781943)) (node (lf 88521223381137) (lf 105565801316524) (lf 140202699612375) (lf 3244303)))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 1597573) (lf 1597573)) (lf 3615787041520735256611) (lf 96111964126363120197550110) (lf 123709890961617)) (node (node (lf 1302673) (lf 12214919222) (lf 1302673) (lf 1302673)) (lf 127005875364007) (lf 14564335815) (lf 128108608659625)) (node (node (lf 100615985504407) (lf 11543199788) (lf 100615985504407) (lf 100615985504407)) (lf 16040468655) (lf 15101206733) (lf 15638077617)) (node (node (lf 4228128799) (lf 17047347326) (lf 4228128799) (lf 4228128799)) (lf 1499191) (lf 6107586587) (lf 2089087))) (node (node (node (lf 13221568645) (lf 3227975) (lf 13221568645) (lf 13221568645)) (lf 55528357437477) (lf 35738289045536) (lf 15772459235)) (node (node (lf 5436219409) (lf 15435874311) (lf 5436219409) (lf 5436219409)) (lf 97318121824393) (lf 1044953874766004360) (lf 16040960235)) (node (node (lf 396334361072549908) (lf 117659824472116) (lf 396334361072549908) (lf 396334361072549908)) (lf 11215908654132681342992) (lf 14832836819) (lf 679987)) (node (lf 12819095703) (lf 9076653869361651925142) (lf 6510321693) (lf 140203773386943))) (node (node (node (lf 22541666230281) (lf 3277139) (lf 22541666230281) (lf 22541666230281)) (lf 99517413531813) (lf 141300197695649) (lf 130307497435301)) (node (node (lf 5570207763) (lf 125354526933016) (lf 5570207763) (lf 5570207763)) (lf 129204361732267) (lf 1053962173398220994) (lf 15906726117)) (node (node (lf 50031738707987) (lf 1597498) (lf 50031738707987) (lf 50031738707987)) (lf 12953460881) (lf 4353827965996922093590) (lf 974935)) (node (lf 53328528744465) (lf 833265998702641304) (lf 69825498701855) (lf 3252619))) (node (node (node (lf 95118293049477) (lf 3309935) (lf 95118293049477) (lf 95118293049477)) (lf 56627600613411) (lf 13758931077) (lf 4353927054535982366758)) (node (node (lf 29139004465157) (lf 139648446742556) (lf 29139004465157) (lf 29139004465157)) (lf 8707655931444491223180) (lf 15906480269) (lf 17114718439)) (node (node (lf 103914654638235) (lf 1597519) (lf 103914654638235) (lf 103914654638235)) (lf 12282388627) (lf 1777879) (lf 1040507)) (node (lf 123705863938193) (lf 35738356244535) (lf 9371950412022486253726) (lf 3178773)))) (node (node (node (node (lf 1597587) (lf 3211569) (lf 1597587) (lf 1597587)) (lf 15235063971) (lf 106115691372703) (lf 9445746397716005191840)) (node (node (lf 1433735) (lf 12886007872) (lf 1433735) (lf 1433735)) (lf 1384489) (lf 14564335813) (lf 1908965)) (node (node (lf 118209782145171) (lf 13892943916) (lf 118209782145171) (lf 118209782145171)) (lf 12819226791) (lf 1712273) (lf 1071986469257216176)) (node (node (lf 6375596059) (lf 139652339056726) (lf 6375596059) (lf 6375596059)) (lf 34638307581975) (lf 14832853147) (lf 572024230805094462))) (node (node (node (lf 882795696314450053) (lf 3195211) (lf 882795696314450053) (lf 882795696314450053)) (lf 29140078338053) (lf 106115691421873) (lf 15772442787)) (node (node (lf 14026940557) (lf 85772107743256) (lf 14026940557) (lf 14026940557)) (lf 8560118009301034123428) (lf 876623) (lf 16040943843)) (node (node (lf 88520954929289) (lf 139650057355316) (lf 88520954929289) (lf 88520954929289)) (lf 106114751783081) (lf 120960776290500) (lf 2023635)) (node (lf 1318945) (lf 106115288719541) (lf 123709890977949) (lf 9445881521099197104318))) (node (node (node (lf 10268778629) (lf 3211615) (lf 10268778629) (lf 10268778629)) (lf 125906229469349) (lf 9445602264933595545760) (lf 1062975421309026468)) (node (node (lf 5570256915) (lf 94568469331996) (lf 5570256915) (lf 5570256915)) (lf 128654538801323) (lf 6241755205) (lf 15906676909)) (node (node (lf 120407194837147) (lf 15033172026) (lf 120407194837147) (lf 120407194837147)) (lf 3959857203) (lf 9076798002144061571270) (lf 8523800631)) (node (lf 87046200935750735069642768) (lf 549473243359494170) (lf 105785658228184424664121374) (lf 3326211))) (node (node (node (lf 918828891648401540) (lf 3219847) (lf 918828891648401540) (lf 918828891648401540)) (lf 56628540137507) (lf 15369609413) (lf 9076870068535266394278)) (node (node (lf 30238247673875) (lf 11274764328) (lf 30238247673875) (lf 30238247673875)) (lf 3288719403) (lf 647239) (lf 140203773485231)) (node (node (lf 121508719730843) (lf 15302418532) (lf 121508719730843) (lf 121508719730843)) (lf 3557179428) (lf 14564384921) (lf 8523833451)) (node (lf 123708011454617) (lf 35738356211759) (lf 53332555800609) (lf 3211543))))) (node (node (node (node (node (lf 155653) (lf 3326235) (lf 155653) (lf 155653)) (lf 8265006124671624741008) (lf 34638576148527) (lf 436899747296051232)) (node (node (lf 253959) (lf 11274616839) (lf 253959) (lf 253959)) (lf 96218610196643) (lf 1468229558850871302) (lf 1908841)) (node (node (lf 47832446984211) (lf 117659019165736) (lf 47832446984211) (lf 47832446984211)) (lf 7449468971) (lf 1827023) (lf 17248936145)) (node (node (lf 990895282853224602) (lf 15033172047) (lf 990895282853224602) (lf 990895282853224602)) (lf 103915996995749) (lf 1794139) (lf 17114816731))) (node (node (node (lf 1409359877) (lf 3277119) (lf 1409359877) (lf 1409359877)) (lf 24741763391523) (lf 140200551833759) (lf 6913040483)) (node (node (lf 1187857) (lf 1695879) (lf 1187857) (lf 1187857)) (lf 26940786647049) (lf 15638143185) (lf 7449976939)) (node (node (lf 7896026205551422750854) (lf 139649520484396) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737416622125) (lf 6107586579) (lf 974947)) (node (node (lf 10805829787) (lf 139653278580836) (lf 10805829787) (lf 10805829787)) (lf 531458844581478422) (lf 9224371956933029675162) (lf 141304358985951))) (node (node (node (lf 581639) (lf 3178833) (lf 581639) (lf 581639)) (lf 88255274414894044026257412) (lf 141300197744825) (lf 59930162274341)) (node (node (lf 14027071633) (lf 10201022488) (lf 14027071633) (lf 14027071633)) (lf 1400875) (lf 1794253) (lf 7315742821)) (node (node (lf 972878685320454294) (lf 13893025846) (lf 972878685320454294) (lf 972878685320454294)) (lf 11879686313) (lf 1761367) (lf 1859795)) (node (lf 53330676293663) (lf 101717107875993) (lf 14832738461) (lf 141304358772929))) (node (node (node (lf 11342651529) (lf 3309923) (lf 11342651529) (lf 11342651529)) (lf 125906229436549) (lf 1630403) (lf 61029808365639)) (node (node (lf 945853788618670227) (lf 13087506460) (lf 945853788618670227) (lf 945853788618670227)) (lf 59926403964965) (lf 14832771277) (lf 69826438324327)) (node (node (lf 18143888236565) (lf 12885549120) (lf 18143888236565) (lf 18143888236565)) (lf 3691405331) (lf 9076798001593970114710) (lf 17114783959)) (node (lf 106113677910169) (lf 106115557138589) (lf 140202833862871) (lf 3195149)))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 1106053) (lf 1106053)) (lf 3422855203) (lf 69823216705567) (lf 123710025212065)) (node (node (lf 647215) (lf 12080021511) (lf 647215) (lf 647215)) (lf 127005338443943) (lf 14564253893) (lf 7047258153)) (node (node (lf 84023517546408279781031942) (lf 139649252048936) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11879702699) (lf 1513254010252525584) (lf 17248919761)) (node (node (lf 1302559) (lf 15435874383) (lf 1302559) (lf 1302559)) (lf 101167217918116) (lf 6241869851) (lf 999516))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (lf 55528894275619) (lf 35738356162593) (lf 6913024035)) (node (node (lf 5435957257) (lf 15033491552) (lf 5435957257) (lf 5435957257)) (lf 468400752277372936) (lf 1044949476048404616) (lf 8255299691)) (node (node (lf 48930482233367) (lf 13087703092) (lf 48930482233367) (lf 48930482233367)) (lf 35737416605713) (lf 1728659) (lf 1007667)) (node (lf 10671579287) (lf 105015642742935) (lf 6241869853) (lf 140204578824383))) (node (node (node (lf 1630343) (lf 3342673) (lf 1630343) (lf 1630343)) (lf 99517413499043) (lf 141300197728433) (lf 486445941139210276)) (node (node (lf 1543675923) (lf 13892780056) (lf 1543675923) (lf 1543675923)) (lf 10994736874783114616866) (lf 1794243) (lf 7315693613)) (node (node (lf 1269787) (lf 126456051843126) (lf 1269787) (lf 1269787)) (lf 106114751733905) (lf 52232641372183) (lf 2023543)) (node (lf 35736342732817) (lf 106115288604825) (lf 69825498701915) (lf 3187075))) (node (node (node (lf 86321394720901) (lf 3244399) (lf 86321394720901) (lf 86321394720901)) (lf 8412526040113556504708) (lf 178125984538628) (lf 4353927054535982596166)) (node (node (lf 15944596496389) (lf 123155772080156) (lf 15944596496389) (lf 15944596496389)) (lf 103915460010125) (lf 13758931085) (lf 16040943847)) (node (node (lf 414348759850500108) (lf 125357211287616) (lf 414348759850500108) (lf 414348759850500108)) (lf 12148170915) (lf 5973401625) (lf 16577650871)) (node (lf 106113677893785) (lf 105565801250972) (lf 140202699612319) (lf 3260687)))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 1204359) (lf 1204359)) (lf 11208532131) (lf 96114251527134608856825886) (lf 141302345474209)) (node (node (lf 1433745) (lf 475143) (lf 1433745) (lf 1433745)) (lf 6715398561535624495238) (lf 15638077639) (lf 1908967)) (node (node (lf 118208171548823) (lf 105564659515436) (lf 118208171548823) (lf 118208171548823)) (lf 11745452199) (lf 14027432081) (lf 17248690353)) (node (node (lf 6375612447) (lf 123159664394326) (lf 6375612447) (lf 6375612447)) (lf 34638307680295) (lf 14967087323) (lf 69827243663423))) (node (node (node (lf 11074117765) (lf 3293511) (lf 11074117765) (lf 11074117765)) (lf 29139809902597) (lf 35738289045536) (lf 15369789603)) (node (node (lf 9731940489) (lf 15436144742) (lf 9731940489) (lf 9731940489)) (lf 101716705222821) (lf 647245) (lf 15906726115)) (node (node (lf 396330512580509704) (lf 123157382692916) (lf 396330512580509704) (lf 396330512580509704)) (lf 97318524526761) (lf 14564352197) (lf 549504032302579762)) (node (lf 14966579351) (lf 9076626847213796245654) (lf 6241755165) (lf 9445881521099734106334))) (node (node (node (lf 9739988966106397196292) (lf 3342675) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 95119098552453) (lf 141300197630113) (lf 1062977070778040516)) (node (node (lf 1812127763) (lf 126454038577176) (lf 1812127763) (lf 1812127763)) (lf 129204227498147) (lf 1679437) (lf 15906726061)) (node (node (lf 10404368998033204142098) (lf 647226) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 7084346957107568115856) (lf 4353854988144777674774) (lf 974903)) (node (lf 53330676293657) (lf 864792845495894168) (lf 69825364451415) (lf 3260675))) (node (node (node (lf 112710479093893) (lf 3342703) (lf 112710479093893) (lf 112710479093893)) (lf 30239724216359) (lf 1876165) (lf 4353927053985891008550)) (node (node (lf 10182728842672787832836) (lf 94569274638376) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 8707709976289488486540) (lf 8707854109071898083468) (lf 16040911023)) (node (node (lf 121506840682651) (lf 1695939) (lf 121506840682651) (lf 121506840682651)) (lf 819754100241744018) (lf 14564384921) (lf 1007723)) (node (lf 123708011454621) (lf 35738356244527) (lf 1843297) (lf 3227925)))) (node (node (node (node (lf 1597603) (lf 3244337) (lf 1597603) (lf 1597603)) (lf 11476983971) (lf 140200686117047) (lf 9445746397716005126304)) (node (node (lf 1433759) (lf 1597447) (lf 1433759) (lf 1433759)) (lf 26940786663461) (lf 15638077637) (lf 15638241449)) (node (node (lf 118209782210711) (lf 117659287601196) (lf 118209782210711) (lf 118209782210711)) (lf 16040452263) (lf 15101206673) (lf 1153052362329948336)) (node (node (lf 4228112407) (lf 125359358771296) (lf 4228112407) (lf 4228112407)) (lf 279253416822489110) (lf 14967070931) (lf 572024230804963390))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (lf 55528894341157) (lf 106115691421857) (lf 8634112179769926238370)) (node (node (lf 10805715081) (lf 92369177608216) (lf 10805715081) (lf 10805715081)) (lf 8560081976655523119240) (lf 876635) (lf 16846282987)) (node (node (lf 119307817394327) (lf 12214288438) (lf 119307817394327) (lf 119307817394327)) (lf 11879702697) (lf 14765719762) (lf 2023603)) (node (lf 18144022470681) (lf 101717107974313) (lf 14832853149) (lf 9445881518900173848766))) (node (node (node (lf 11342520453) (lf 3244383) (lf 11342520453) (lf 11342520453)) (lf 125905424130181) (lf 9445602264933595480224) (lf 1062977070777794724)) (node (node (lf 10403111059) (lf 98966515908636) (lf 10403111059) (lf 10403111059)) (lf 128654538793122) (lf 7315497029) (lf 15906480301)) (node (node (lf 120407060603027) (lf 15301640250) (lf 120407060603027) (lf 120407060603027)) (lf 3557187619) (lf 8191327264458147414166) (lf 7986798679)) (node (lf 87046201075363972919820304) (lf 549473243359428634) (lf 105785658223678075989245982) (lf 3350935))) (node (node (node (lf 139271) (lf 10200743943) (lf 139271) (lf 139271)) (lf 56628540203047) (lf 13758931077) (lf 8781695141208057757862)) (node (node (lf 47830433718291) (lf 105564391079976) (lf 47830433718291) (lf 47830433718291)) (lf 3288719399) (lf 778319) (lf 140203773452463)) (node (node (lf 121508719763613) (lf 15436636262) (lf 121508719763613) (lf 121508719763613)) (lf 3557179412) (lf 1843417) (lf 8523833435)) (node (lf 123708011454609) (lf 35738356211743) (lf 436900847076180048) (lf 3227927))))) (node (node (node (node (node (lf 286725) (lf 3178785) (lf 286725) (lf 286725)) (lf 1335331) (lf 34638576148511) (lf 123710025212121)) (node (node (lf 385031) (lf 11275395112) (lf 385031) (lf 385031)) (lf 100616656707747) (lf 15503909063) (lf 7047274597)) (node (node (lf 47832447049751) (lf 123156577386536) (lf 47832447049751) (lf 47832447049751)) (lf 4228243495) (lf 1958095) (lf 17248936113)) (node (node (lf 8117414157133615939724) (lf 15034081376) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 103916265447589) (lf 6376104027) (lf 8255283293))) (node (node (node (lf 2483101701) (lf 3326271) (lf 2483101701) (lf 2483101701)) (lf 29139809902627) (lf 864796144030826654) (lf 7181475939)) (node (node (lf 3288473613) (lf 14362001415) (lf 3288473613) (lf 3288473613)) (lf 216195324652584968) (lf 15638143113) (lf 7315742819)) (node (node (lf 1253401) (lf 100067638165556) (lf 1253401) (lf 1253401)) (lf 35737416622121) (lf 1522266157846519826) (lf 974899)) (node (node (lf 10805829783) (lf 139653412798566) (lf 10805829783) (lf 10805829783)) (lf 105015777091751) (lf 1810525) (lf 141304358887615))) (node (node (node (lf 1122439) (lf 3211601) (lf 1122439) (lf 1122439)) (lf 95119098552483) (lf 141300197744801) (lf 486445941139456068)) (node (node (lf 14027202705) (lf 105563317338136) (lf 14027202705) (lf 14027202705)) (lf 32438747504683) (lf 1925325) (lf 59930565189677)) (node (node (lf 972878684850667656) (lf 117659958689846) (lf 972878684850667656) (lf 972878684850667656)) (lf 106114751766673) (lf 52232641470535) (lf 1859763)) (node (lf 18143888220177) (lf 106115288703145) (lf 1008927827197264028) (lf 17248821441))) (node (node (node (lf 6198790635083801870468) (lf 3342691) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 6641602578041397330052) (lf 1728707) (lf 61029808365607)) (node (node (lf 15944596496403) (lf 10469629980) (lf 15944596496403) (lf 15944596496403)) (lf 59926672416805) (lf 15906513101) (lf 69826438291503)) (node (node (lf 51129505521691) (lf 13893107776) (lf 51129505521691) (lf 51129505521691)) (lf 3959840803) (lf 1777753) (lf 17114783927)) (node (lf 123705863954585) (lf 106115557073053) (lf 123710025162911) (lf 3162383)))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1204357) (lf 1204357)) (lf 6644080675) (lf 69823216672815) (lf 123710025179297)) (node (node (lf 9961593105864873607174) (lf 12080701492) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 127005875314855) (lf 15637995717) (lf 15638257893)) (node (node (lf 100615582834835) (lf 98967589650476) (lf 100615582834835) (lf 100615582834835)) (lf 11879702695) (lf 15101206733) (lf 17248919729)) (node (node (lf 2214846491) (lf 15436734566) (lf 2214846491) (lf 2214846491)) (lf 103366241173668) (lf 6376087635) (lf 8188166236))) (node (node (node (lf 4630814725) (lf 3227973) (lf 4630814725) (lf 4630814725)) (lf 29140078370853) (lf 4362584112) (lf 13060772241828668530722)) (node (node (lf 3288604689) (lf 15301640199) (lf 3288604689) (lf 3288604689)) (lf 468400752277356552) (lf 1044953874094915720) (lf 7449960491)) (node (node (lf 48930482233365) (lf 12080242740) (lf 48930482233365) (lf 48930482233365)) (lf 35737416572945) (lf 14698602707) (lf 811091)) (node (lf 12819095707) (lf 7010591510958326464662) (lf 6510321741) (lf 140204578693311))) (node (node (node (lf 1122313) (lf 3195219) (lf 1122313) (lf 1122313)) (lf 125905692565667) (lf 106115288670369) (lf 125909316706469)) (node (node (lf 1812111379) (lf 117657945423896) (lf 1812111379) (lf 1812111379)) (lf 10994736881380318609451) (lf 1925315) (lf 7315497005)) (node (node (lf 32437539397651) (lf 139650191573046) (lf 32437539397651) (lf 32437539397651)) (lf 12953460905) (lf 4353854988144777773126) (lf 1040503)) (node (lf 53330676293661) (lf 864792845495992488) (lf 69825498701911) (lf 3195139))) (node (node (node (lf 95118293082253) (lf 3260783) (lf 95118293082253) (lf 95118293082253)) (lf 1368103) (lf 1679557) (lf 4353927054535982596134)) (node (node (lf 29139004497941) (lf 125354795368476) (lf 29139004497941) (lf 29139004497941)) (lf 6936768500368374268044) (lf 15906611405) (lf 17114718443)) (node (node (lf 414348759850450956) (lf 126456722931776) (lf 414348759850450956) (lf 414348759850450956)) (lf 12148170899) (lf 6510288921) (lf 1144050110474928310)) (node (lf 123705863938201) (lf 103915929829532) (lf 8265145767599913156766) (lf 3293455)))) (node (node (node (node (lf 1335431) (lf 3326251) (lf 1335431) (lf 1335431)) (lf 11476967587) (lf 96114251522628260181950494) (lf 9445746397716005191888)) (node (node (lf 1695889) (lf 1105978) (lf 1695889) (lf 1695889)) (lf 8486285992611741450374) (lf 14027382921) (lf 15638257833)) (node (node (lf 118209782161559) (lf 13087637548) (lf 118209782161559) (lf 118209782161559)) (lf 12819226795) (lf 1843409) (lf 1153052362330144976)) (node (node (lf 2080595991) (lf 125358687682646) (lf 2080595991) (lf 2080595991)) (lf 34638307680279) (lf 14832853203) (lf 69826438225983))) (node (node (node (lf 13221601413) (lf 3342663) (lf 13221601413) (lf 13221601413)) (lf 55528894308389) (lf 4362469408) (lf 15772475619)) (node (node (lf 10805715085) (lf 17046683655) (lf 10805715085) (lf 10805715085)) (lf 128105521160357) (lf 745549) (lf 16846266603)) (node (node (lf 396334361072549896) (lf 125356405981236) (lf 396334361072549896) (lf 396334361072549896)) (lf 106114751783085) (lf 14832787653) (lf 2056439)) (node (lf 14966841503) (lf 9076653869361651826838) (lf 12839366271999406604316) (lf 9445881521099734106302))) (node (node (node (lf 9740061023700435124228) (lf 3277149) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 125905692598437) (lf 7121298999747529801888) (lf 1062977070778040484)) (node (node (lf 3422740499) (lf 139648178307096) (lf 3422740499) (lf 3422740499)) (lf 129204361715875) (lf 6241787981) (lf 130307900350637)) (node (node (lf 10404369013426501148690) (lf 1695802) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1466419) (lf 122610110881991) (lf 8523800679)) (node (lf 53330676293649) (lf 864792845361676440) (lf 69825364418591) (lf 3285391))) (node (node (node (lf 112711552966797) (lf 3252619) (lf 112711552966797) (lf 112711552966797)) (lf 56628003282983) (lf 1613957) (lf 131407277777063)) (node (node (lf 10182836931262867980292) (lf 98967321215016) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 8707709976289488437388) (lf 1695823) (lf 17114718383)) (node (node (lf 103914386186381) (lf 14362894422) (lf 103914386186381) (lf 103914386186381)) (lf 1482805) (lf 15101272279) (lf 1007707)) (node (lf 106113677861009) (lf 35738356244511) (lf 53332690051153) (lf 3277077)))) (node (node (node (node (lf 873787397950718084) (lf 3309873) (lf 873787397950718084) (lf 873787397950718084)) (lf 15235080355) (lf 140200686117039) (lf 9445746397715736690848)) (node (node (lf 1695903) (lf 1597575) (lf 1695903) (lf 1695903)) (lf 22542605918217) (lf 14027366537) (lf 15638241449)) (node (node (lf 6715326495144419672198) (lf 123156845821996) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 16040583343) (lf 1728595) (lf 1153052362061512880)) (node (node (lf 6375596055) (lf 126458870415456) (lf 6375596055) (lf 6375596055)) (lf 531458844581576742) (lf 16846151899) (lf 572024230268092478))) (node (node (node (lf 73735) (lf 3260747) (lf 73735) (lf 73735)) (lf 55528357404677) (lf 141300197744829) (lf 1876069)) (node (node (lf 11879456905) (lf 94568200896536) (lf 11879456905) (lf 11879456905)) (lf 8560118005452542083208) (lf 1486246157188972620) (lf 15772442795)) (node (node (lf 119309428072601) (lf 105565330604086) (lf 119309428072601) (lf 119309428072601)) (lf 12953460911) (lf 14497235140) (lf 2056419)) (node (lf 35736342749213) (lf 101717107974297) (lf 15101305037) (lf 9408965512754617893054))) (node (node (node (lf 92919001391241) (lf 3277151) (lf 92919001391241) (lf 92919001391241)) (lf 99517413499013) (lf 9445602264933327044768) (lf 1892455)) (node (node (lf 14161207443) (lf 100066027552796) (lf 14161207443) (lf 14161207443)) (lf 1417261) (lf 7315628109) (lf 130307497500845)) (node (node (lf 119857371906203) (lf 15435874362) (lf 119857371906203) (lf 119857371906203)) (lf 3557187603) (lf 9076798002144061571222) (lf 7986798647)) (node (lf 88521357631641) (lf 549471593488007194) (lf 123710025195735) (lf 3178761))) (node (node (node (lf 253969) (lf 10201653272) (lf 253969) (lf 253969)) (lf 88858040197222780681601030) (lf 15369543813) (lf 9076843046387410583718)) (node (node (lf 30238650343447) (lf 13087604776) (lf 30238650343447) (lf 30238650343447)) (lf 4228259887) (lf 909391) (lf 9372022478413690945710)) (node (node (lf 121508719730829) (lf 17047249022) (lf 121508719730829) (lf 121508719730829)) (lf 29140413874196) (lf 15101272217) (lf 8523833403)) (node (lf 7084274890716363292816) (lf 69823350956087) (lf 436900847076180000) (lf 3277079))))) (node (node (node (node (node (lf 286739) (lf 3178789) (lf 286739) (lf 286739)) (lf 2617548835) (lf 69823216705591) (lf 123710025212113)) (node (node (lf 385055) (lf 11543085063) (lf 385055) (lf 385055)) (lf 127004935774371) (lf 8486466157489704943750) (lf 57731273498665)) (node (node (lf 84022336846697872777953286) (lf 125355600674856) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 7449468967) (lf 1712209) (lf 16040730801)) (node (node (lf 990895282651873420) (lf 15301640271) (lf 990895282651873420) (lf 990895282651873420)) (lf 846777897163571364) (lf 6241869907) (lf 8188166236))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (lf 55528088969251) (lf 1144019871287591070) (lf 6778806307)) (node (node (lf 2214731785) (lf 14362402902) (lf 2214731785) (lf 2214731785)) (lf 468400752277372964) (lf 1044953874766020804) (lf 7315742763)) (node (node (lf 48929945346069) (lf 12080070708) (lf 48929945346069) (lf 48929945346069)) (lf 35737416605737) (lf 1761491) (lf 1007715)) (node (lf 12819112095) (lf 105015777091735) (lf 6510321755) (lf 141304358756543))) (node (node (node (lf 1237127) (lf 3244369) (lf 1237127) (lf 1237127)) (lf 99517145063587) (lf 106115557171361) (lf 486445941139456036)) (node (node (lf 7674638256168252833928) (lf 13087473688) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32438613270563) (lf 1794255) (lf 7315742765)) (node (node (lf 7969822190145161576584) (lf 123157516910646) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12953460909) (lf 52232641470487) (lf 1728691)) (node (lf 35736342732825) (lf 106115288703129) (lf 1826911) (lf 141304291655872))) (node (node (node (lf 1155085) (lf 3178861) (lf 1155085) (lf 1155085)) (lf 8412490009117514285188) (lf 1859779) (lf 56631493189671)) (node (node (lf 29138736029715) (lf 13892812828) (lf 29138736029715) (lf 29138736029715)) (lf 216197523944275980) (lf 14832738501) (lf 13503516619794991923246)) (node (node (lf 51129505521685) (lf 117660629778496) (lf 51129505521685) (lf 51129505521685)) (lf 3959840787) (lf 6510288983) (lf 16577781975)) (node (lf 123708011454623) (lf 103915996946589) (lf 140202833862815) (lf 3211535)))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 1335429) (lf 1335429)) (lf 2886000675) (lf 69823216672799) (lf 123710025113761)) (node (node (lf 1187975) (lf 12214255623) (lf 1187975) (lf 1187975)) (lf 127005875298467) (lf 13356277897) (lf 15638257893)) (node (node (lf 118207768879251) (lf 100067101294636) (lf 118207768879251) (lf 118207768879251)) (lf 12819243183) (lf 1712333) (lf 17248886961)) (node (node (lf 2214846487) (lf 17046683727) (lf 2214846487) (lf 2214846487)) (lf 103366442524836) (lf 6376087579) (lf 884828))) (node (node (node (lf 11074084997) (lf 3211591) (lf 11074084997) (lf 11074084997)) (lf 24741763391493) (lf 4362584096) (lf 15504023779)) (node (node (lf 5436088337) (lf 15301927012) (lf 5436088337) (lf 5436088337)) (lf 97318121824421) (lf 1044953874766020744) (lf 4501501009324950700074)) (node (node (lf 144128933447761928) (lf 13893009460) (lf 144128933447761928) (lf 144128933447761928)) (lf 11215841098488869093392) (lf 14430134419) (lf 811059)) (node (lf 14966579355) (lf 9076653869361651925158) (lf 53332555702301) (lf 140204310388927))) (node (node (node (lf 22541666164741) (lf 3227987) (lf 22541666164741) (lf 22541666164741)) (lf 125906229436579) (lf 141300197695665) (lf 128108474179749)) (node (node (lf 3422724115) (lf 123155503644696) (lf 3422724115) (lf 3422724115)) (lf 96218878664867) (lf 1925339) (lf 13429720636300764741676)) (node (node (lf 50031738724379) (lf 12885426234) (lf 50031738724379) (lf 50031738724379)) (lf 11879653521) (lf 4353854988144777773078) (lf 974951)) (node (lf 35736342700049) (lf 864792845495992472) (lf 53332690001951) (lf 3227907))) (node (node (node (lf 112710479126669) (lf 3285391) (lf 112710479126669) (lf 112710479126669)) (lf 30239321546787) (lf 15369609413) (lf 4353900032388126785574)) (node (node (lf 29138736029701) (lf 126454307012636) (lf 29138736029701) (lf 29138736029701)) (lf 8707709976289488486564) (lf 14832738445) (lf 16040943791)) (node (node (lf 88521223397517) (lf 139650862661696) (lf 88521223397517) (lf 88521223397517)) (lf 12282388643) (lf 15101272279) (lf 2056315)) (node (lf 106113677893777) (lf 1564735) (lf 9371954918371161129118) (lf 3326223)))) (node (node (node (node (lf 1335443) (lf 3178801) (lf 1335443) (lf 1335443)) (lf 12013838499) (lf 106115691372719) (lf 8302034753247350751392)) (node (node (lf 1302663) (lf 12885426183) (lf 1302663) (lf 1302663)) (lf 8486322024707295297670) (lf 15638143175) (lf 15638257833)) (node (node (lf 100615985488019) (lf 11543371820) (lf 100615985488019) (lf 100615985488019)) (lf 16040452267) (lf 15101206673) (lf 1153052362330144944)) (node (node (lf 4228112411) (lf 126458199326806) (lf 4228112411) (lf 4228112411)) (lf 30239992635415) (lf 16846135515) (lf 572024230805094494))) (node (node (node (lf 13221798021) (lf 3162443) (lf 13221798021) (lf 13221798021)) (lf 55528088969221) (lf 106115691421881) (lf 15504007331)) (node (node (lf 11879456909) (lf 17046757502) (lf 11879456909) (lf 11879456909)) (lf 6789194545579406164104) (lf 745551) (lf 15906726059)) (node (node (lf 396334361072533512) (lf 126455917625396) (lf 396334361072533512) (lf 396334361072533512)) (lf 11879702701) (lf 14832836805) (lf 2023651)) (node (lf 8191210140627843104918) (lf 9076653868811560468630) (lf 15101305051) (lf 9445881521099733975230))) (node (node (node (lf 92919001325701) (lf 3342685) (lf 92919001325701) (lf 92919001325701)) (lf 99517145063557) (lf 9445602264933595545776) (lf 1044961022799544484)) (node (node (lf 5570224147) (lf 92369446043676) (lf 5570224147) (lf 5570224147)) (lf 95669055742114) (lf 7315529805) (lf 15906676941)) (node (node (lf 87421711769747) (lf 14362001466) (lf 87421711769747) (lf 87421711769747)) (lf 3691421747) (lf 122609976533143) (lf 8523800663)) (node (lf 87045020344130017658339344) (lf 549473243359494186) (lf 105784551419033653416149022) (lf 3293443))) (node (node (node (lf 918820095555379332) (lf 3187075) (lf 918820095555379332) (lf 918820095555379332)) (lf 56628540153895) (lf 15369543813) (lf 9076870068535266394310)) (node (node (lf 1237015) (lf 100066832859176) (lf 1237015) (lf 1237015)) (lf 1433647) (lf 663631) (lf 140203773485287)) (node (node (lf 121506572230797) (lf 15033983072) (lf 121506572230797) (lf 121506572230797)) (lf 29140480991253) (lf 123709622509721) (lf 1007675)) (node (lf 123705863905425) (lf 69823350956091) (lf 53332690051105) (lf 3326229)))) (node (node (node (node (lf 1089541) (lf 3326257) (lf 1089541) (lf 1089541)) (lf 8338730055520019054755) (lf 140200686117023) (lf 9445746396616225063072)) (node (node (lf 1695919) (lf 1695751) (lf 1695919) (lf 1695919)) (lf 26940786663433) (lf 15638143173) (lf 1908905)) (node (node (lf 7895918115861830975622) (lf 125355869110316) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1450033) (lf 6107619411) (lf 1153051262549885104)) (node (node (lf 6375858207) (lf 139653010145376) (lf 6375858207) (lf 6375858207)) (lf 531458844581576726) (lf 14967070875) (lf 572022031244836926))) (node (node (node (lf 188423) (lf 3293515) (lf 188423) (lf 188423)) (lf 55528894275589) (lf 106115691389105) (lf 59930162520101)) (node (node (lf 14026940553) (lf 98966247473176) (lf 14026940553) (lf 14026940553)) (lf 8560118009301034123400) (lf 1695949) (lf 9224444023324234498218)) (node (node (lf 828750302635278472) (lf 13087719478) (lf 828750302635278472) (lf 828750302635278472)) (lf 106114751766697) (lf 14765670596) (lf 2056403)) (node (lf 35736342749209) (lf 106115288719529) (lf 15101304989) (lf 17249067233))) (node (node (node (lf 10268844169) (lf 3318163) (lf 10268844169) (lf 10268844169)) (lf 125906229502117) (lf 9445602263833815416992) (lf 61029942616135)) (node (node (lf 12013756563) (lf 10469457948) (lf 12013756563) (lf 12013756563)) (lf 26941055131685) (lf 7315496973) (lf 1067481769849749676)) (node (node (lf 119857371898002) (lf 17046683706) (lf 119857371898002) (lf 119857371898002)) (lf 3959873587) (lf 9076770979996205891734) (lf 7986667575)) (node (lf 106113677910173) (lf 4501284809600976371738) (lf 140202833862875) (lf 3211529))) (node (node (node (lf 385041) (lf 10469212167) (lf 385041) (lf 385041)) (lf 88859811084653856798556166) (lf 1630279) (lf 9076870068535266164902)) (node (node (lf 47830836387863) (lf 11274936360) (lf 47830836387863) (lf 47830836387863)) (lf 7449485359) (lf 1712335) (lf 17248936173)) (node (node (lf 846764701413228684) (lf 14362001487) (lf 846764701413228684) (lf 846764701413228684)) (lf 3557064724) (lf 1777817) (lf 8255266875)) (node (lf 8264866511433774596240) (lf 69823350956079) (lf 436900847076114464) (lf 3195163))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23324d3c4730a71 0x17f24d4c5670ada 0xe7a2d4c5a90b92 0x15424d5c54f0e62) (w 0x26b63af81010ad2 0x9dc336872f0739 0x1336266801c935f 0x26c634a828d057d)) (q (w 0x26ce0f881e10141 0xcbc3f28877102d 0x1ddc3c449b5811a 0x243ed87d8936f) (w 0x146c1a7871c9373 0x26f618f842c9377 0xafc1608213052d 0x26fe3608788852f))) (q (q (w 0x12f43e788751075 0xd5c1bd49c18012 0x27161ac83789387 0x243e7c7d10f9d) (w 0x1f3443c87e68fa3 0x18ea4e3c009011a 0x5c13349c98432 0x8c432349cb801a)) (q (w 0x115a4e7c623139b 0x73421749d1878a 0x275628d861a93a7 0xb6a4ebc1d3085d) (w 0x276617a82f3042a 0xde24edc35906f5 0x1b6432a49dd846a 0x26be3ae89ae93bf)))) (q (q (q (w 0x278636c825f0ca9 0xd34050805d052d 0xb842164297883e 0xa5a4f1c3d70f12) (w 0x9dc1ce42978796 0x1694360878c93cb 0x79c0fd80a093cf 0x27ae2d2853a93d3)) (q (w 0x31a4f6c23b06f1 0x8b41bc49ef80da 0x27ce110837893e3 0x1fba4fac5b10bf9) (w 0xbd23f7c08d0fb6 0x16943c349f780da 0x27ee2d2878e93f3 0x1cbc1d049fd8d82))) (q (q (w 0x1f724ffc75d0cda 0x23402a87e510ee 0x280e02681349403 0x14ea14bc41b052d) (w 0x149c2ac4a058a56 0x282613b866c940f 0x1e5a505c5270ab9 0x71c21a4a0d8b8e)) (q (w 0x28462e685fc941f 0x284e31786910cf1 0xbd250ac14b07b1 0xdb41c4406780ce) (w 0x2866293855e942f 0x195a50dc5bf0a75 0x14f250ec7430a66 0x6c408f4a1f88d2))))) (q (q (q (q (w 0x1712510c3af0766 0x21e441c4a23899e 0x23425e87e7144b 0x28a6203879a944f) (w 0x1c72515c6390e91 0xf2447d4a2d869a 0x15fc0a24a2f878e 0x25ac0fc899a9463)) (q (w 0x254444a801c9467 0x28d629580e292a3 0x14e251bc5150c3d 0x1a143244a398e86) (w 0x14542574a3b8c46 0x204643c8810947b 0x28fe1a1834d1225 0xcfc12883c5056d))) (q (q (w 0x1ffe43c87fe9483 0x29160aa8a438ff2 0x1572523c4850cf9 0x1d0c29e4a498ec6) (w 0x29360fc81409497 0xe1a527c5290a75 0x91c1c34a5186d6 0x295619c80a094a7)) (q (w 0x295e19c8289057d 0x28252cc4170759 0x29761878a5b834e 0x297e142836f0759) (w 0x105c530c73b0769 0x298e1448a5994b2 0x1d4c532c3570739 0x118423184ac94cf)))) (q (q (q (w 0x1d943da4a69803a 0xd5c1be4a6b8836 0x29be51f82c094db 0x29c6142836f0765) (w 0x25aa539c4730cad 0x29de4b68a759476 0x14f253cc7770f15 0x1b2c3c44a7b8a56)) (q (w 0x157a53fc77114fb 0xaf2540c4850ece 0xd0c1604a83851a 0x6a40fe4a8584a2) (w 0x1e62543c6150c3e 0x92c1c64a8987fa 0x2a3612482bc9517 0x2a3e1a182550581))) (q (q (w 0xb02548c2890141 0x282549c2bf0426 0x187a54ac41d083e 0x187a54bc5150b02) (w 0x1d0c29d450d8a1a 0x2a6e2bf81409533 0x1e6a54ec6cb0f1d 0x1f6c4204a9f8b9a)) (q (w 0x2a860f681408fb7 0x25ba551c5270a75 0x9641c54aa5880e 0xd7c1f883d8954f) (w 0x2aae41c84bc9553 0x14fa556c4730ca5 0x1cac3c54aaf8b4a 0x2ace203839e9563)))))) (q (q (q (q (q (w 0xc4415f4ab58eb2 0xcec38e4ab78636 0x1cac3cd4ab98dea 0x1df41eb4abb8e4a) (w 0x1e7c390879c957b 0x1a8c35486448f3b 0xa74103827c8f3f 0x2b063b88788957f)) (q (w 0x191a561c697090d 0x12142af4ac58c46 0x20dc25e4ac7822a 0xc4405047cb8f96) (w 0x146405043118182 0xd4419e80a09593 0x2b3639e87b49597 0x2b3e378828d0cf1))) (q (q (w 0x2b4602c84750959 0x1b44569c6310ca5 0x2b5e19d80a095ab 0x10ba56cc3fd0859) (w 0x14b42ac4adb8372 0x11f432b4add8bba 0x1a3c32b4adf84b6 0x14e2570c62f08e6)) (q (w 0x21dc3f84ae388f2 0x2b9600480f30f92 0x208e3f5886f1045 0xa9a573c08d082a) (w 0x1e22574c68704ee 0xe82575c6470e4e 0x2792576c03f0082 0x1a3c33e49e58eba)))) (q (q (q (w 0x2bbe3178767090a 0x27c2578c1150765 0x1c9c3234af386b2 0x6ac0af4af58f1a) (w 0xc4c10d82da95ef 0x11b42b8853895f3 0x100c1ce4afb8e7e 0x9b43374afd84e6)) (q (w 0x12f43ea883c95ff 0xab241ec8550fab 0x11e432c4855845e 0x2c0e14283ae9603) (w 0x1952582c69f0e3d 0x57c0c14b078d22 0x2c2e3a789a49613 0xec2586c3ef075d))) (q (q (w 0x36c57b4b0f822a 0x2c46311864495ef 0x12f2589c1c7085d 0x1d4c4a6483b9076) (w 0x2c5e08c83b2962b 0x196258cc68d0ca9 0x97c1c64b1b89d6 0x9641e28386963b)) (q (w 0x2c860e68434963f 0x1f92591c28d075d 0x142c046884310ee 0x2c9e0d7815e964b) (w 0x19aa594c3270869 0x1f9c0464b2b8c46 0x2cb6370871a8fcf 0x2cbe1a283350141))))) (q (q (q (q (w 0x2cc6080875f073d 0x29b2599c2851441 0x3e44e34b35846a 0xd5c1bc4b3781fa) (w 0x18a431589c09673 0x2cf6395878c9677 0xe3a59fc735075d 0x1d1c29e4b4187c6)) (q (w 0x1d0c3404b438716 0x2d1e4db895e968b 0xe325a4c7770f0d 0x10ba5a5c53d0e8e) (w 0x29e44af4b4d87e2 0x2d463bb8a7c969f 0xecc1d8831914b5 0x16fc2bd854094b7))) (q (q (w 0x149c2b8853a96a7 0x2d5e39c853896ab 0x1e3a5acc3570741 0x1ac438e4b5b8d82) (w 0x2d7e076837a96bb 0xe3a420c8410979 0x16c43c54b61878a 0x17ba5b2c77716c7)) (q (w 0x2d9e2af85610a5a 0x1d22531c3bf14c5 0x19da5b4c7610c6e 0x1f825b5c7610de2) (w 0x18c15f47e190ea 0x2dbe1f7839c96db 0x22416c8751059 0x1e6a5b8c8770f92)))) (q (q (q (w 0x17242a64b738ee2 0x18415f45c98a3e 0x18c437e4b75869e 0x2ac41bd4b778c5e) (w 0x225644a80a096f3 0x2daa5bdc34d08b9 0x1dc43c54b7d8c5e 0x2e06392837a96ff)) (q (w 0x27c25c1c6990ca5 0x2ac41bc4b859562 0xa2c37d8678970f 0x2e2e2d28b869713) (w 0x2e3628284ff0e39 0x1ee25c7ca7911f1 0x51a3dcc7bb0e6a 0x108c05047bb822a))) (q (q (w 0xd2c52a4b918842 0x2e4e57988c294ab 0x129a5cac22d1671 0x1eca5cbc46108c6) (w 0x2b2c38d4b998e7e 0x2e6e3e186070bce 0x2e7611d822d120d 0x26343dc83ef13c9)) (q (w 0x141428189431202 0x106420b80a0973f 0x2e8e3708a0c9743 0x2c2a5d2c0f70a9d) (w 0x164c2ac4b0b8e9a 0x6c405045958b2a 0xfbc3708798974f 0x13b435884d09753))))))) (q (q (q (q (q (q (w 0x4fa5d5c71d0e3e 0x4445484bad821a 0x2dfa548c3b1075e 0x2dfc4b74baf8b4a) (w 0x2dbe1368b6e9763 0x2ce25d9c10f0ab9 0xcd422d4bb58442 0x277219aca950142)) (q (w 0xf2c22f4bb786ae 0x2a5437a87b89773 0x2eee30581fb13d2 0x2ef637686d30e35) (w 0x1c725dfc1b908b5 0x248a5e0c6930de2 0x2e5c5d54bc3975e 0x2eae36d871a972f))) (q (q (w 0x255a4f7c51913dd 0x25644af8bc58b9a 0x1d443a98944978f 0x2f2e1ab89e49793) (w 0x2c525e6c235123d 0x2b345b54b158e9a 0x152c3374bcf8de2 0x1fae43787ea97a3)) (q (w 0x104c411c8230119 0x1d9c242856097a7 0x156c39c856097ab 0x140c27f861c8ab7) (w 0x2f5e37b87b48ac3 0x196a5ecc6e10e2d 0x20125edc6d904aa 0x75c402c7e510ee)))) (q (q (q (w 0x9bc10841d7811a 0x2016402808c97bb 0x2f7e3e086f10e2d 0x1c6a5f0ca791275) (w 0x174c5134be38d82 0x2bdc0a04be58baa 0xd4428d871a97cf 0x2fae36c865a97d3)) (q (w 0x2fb627184ed0e35 0x2fbe45d823511a1 0x5225f8c6ed0f69 0x169453c4bf380c6) (w 0x22525fbc94f17eb 0x4542ad489592aa 0x22dc3b283b697f3 0x1e2a5fdc0470092))) (q (q (w 0x13bc1794bfd8b4a 0x164c3db4bff89da 0x46c1d84c018b2e 0x29e44884c038ed6) (w 0x301e02e8148980b 0x1f6e25e87db1029 0x1b9c41c887910d1 0x1f3c4004839897a)) (q (w 0x27ba3e7c1530012 0x209c43249ef80be 0x1f66004862d0fb2 0x282604c15307b9) (w 0x1ee2605c349066e 0x179c30d8c0d8e0e 0x14542ba8614981f 0x219c3674c118bc6))))) (q (q (q (q (w 0x1b3e25e883710ee 0x9043e48877100d 0x4641d847c98012 0x219e3b88786906f) (w 0x87a609c72f0c8d 0x30452e4c158c66 0x305e50a818294bb 0xbba60cc5c70f79)) (q (w 0x1b0417742d385a6 0x30764db89589837 0x21623e6c7cd0011 0x1962512c4bd144a) (w 0x4041d04c1f8e6e 0x208e41184109843 0xd741ad82330fa1 0x1fae3f5808c9847))) (q (q (w 0x30963b384850ced 0x282613c6230cd9 0x141437e4c298a2e 0x121e23184868dfb) (w 0x17c22f6c5030bd9 0x119c31d45f18a06 0x272623389c88c77 0xa4a2f7c5030bdd)) (q (w 0x12414a42938092 0x4860238120852b 0x48a08ec0470239 0x11c08f4123808e) (w 0x1960228064823f 0x2dda188c5050621 0xfc0844b778a0a 0x42e01f810a8213)))) (q (q (q (w 0x120a240c0430901 0xf402944838086 0x15601e805480a7 0x175a2ecc4fb0bb1) (w 0x13ec2ed45d789f6 0x1b9e27e86e68bb7 0x1ba2285c4f70a15 0x10413f46e989fa)) (q (w 0x41e01f810684ff 0xa0213ec04104f9 0xefc52b42818082 0x2a3e34d8a8e94af) (w 0x2b0a55ac35f1569 0x1a145624ac388c6 0x2afe01e8abe958b 0x2e22568c57f15a1))) (q (q (w 0x1a7c5ba4b898ec2 0x280601e8a0096eb 0x20e24e7c687139d 0x1f145dd483989fa) (w 0x2cde01f8b369777 0x2a425c6cb8d172d 0x140c5cd4a918786 0x1f4e3e98008972f)) (q (w 0x232004c7d70011 0x1f9404647d78fd2 0x2363f6808c8fcb 0x149225ec83f0979) (w 0x214429247e9909a 0x20fe42985248fdb 0x18b2292c84f0a49 0x218c316484d90ca)))))) (q (q (q (q (q (w 0x1f9643b87e48c5b 0x20aa3f1c8790fc5 0x21e43e6482b90f2 0x213e43c8aaa8f9b) (w 0x20c23f4c8790fd1 0x21d43f9483190ea 0x1fee43a87fa8fe7 0x1492405c8751015)) (q (w 0x21bc424452590ea 0x2146437886c9093 0x20ca3e9c86f0fa5 0x217c004483390be) (w 0x23642f808c8013 0x1fda25ec85f0979 0x209c40147f7904e 0x203e413880e9007))) (q (q (w 0x207a40ac8271029 0x209c412481f904e 0x119e233801c904b 0x72230c4610039) (w 0x119400e44c18982 0x118e231801c88cb 0x72265c4cb0039 0x25c400e48279136)) (q (w 0x217e4b9801c90a7 0x72431c9150039 0x25f400e486591fa 0x21be4bc801c90db) (w 0x7243ac8e30039 0x25d400e487792f6 0x226e495801c90f3 0x72471c9610039)))) (q (q (q (w 0x231c00e48fd927e 0x764bb801c918f 0x134200cc01909a1 0x6c26840118022) (w 0x134644e84d08037 0x120a240c4f90901 0x228c42f448389f2 0x121e280848690bf)) (q (w 0x209a231c04b08c5 0x228442948278076 0x134645184d090a7 0x218a44ec5011585) (w 0x221443248639112 0x21b645b886c90cb 0x21d2437c8af10dd 0x22cc43b48759102))) (q (q (w 0x21e6453887890ef 0x238a440c88d1135 0x224447e489b9132 0x231e43e88c69147) (w 0xa5a00ec8ab0039 0x1b241204297883a 0x2dc43e888071076 0x238e01a80768483)) (q (w 0x19fa47ec4610a7d 0xe7a33dc67b0e6e 0x8d4476491586ae 0x1d1c29f492b91ae) (w 0x258639f853c927f 0x16ac2d987731075 0x1cca4b8c78f0f12 0x1fb44dc89738c4e))))) (q (q (q (q (w 0x172c2e688410faa 0x13b4274853e92eb 0xd6c1ae87d092ef 0x17c28c80c692f3) (w 0x25f6318874892f7 0x2662555c5671301 0x233a561c99f0ace 0x2e6e4d489930ad6)) (q (w 0x30ae00e856d118d 0x30b64a3856d1181 0x30be463856b10f1 0x116a555caab1309) (w 0x271a618c3470f8a 0x18d435f4c3390a6 0x1fbc4304c358dee 0x64c2c285d7015a))) (q (q (w 0x2dcc217842d0f16 0x1efc38f4c378ee2 0x1efc30f4c398a36 0x22a44e34c3b8a36) (w 0x1cfc29d4c3d9306 0x6ac06d8122987f 0x266c34589049883 0x1d8437b86769887)) (q (w 0xe7439083d6988b 0x311e1af8273058a 0xaa2624c7590739 0x2cda625c26f0446) (w 0x20040a94c4d84de 0x311e2018c46989f 0x21d2626c2731899 0x2542628c01b0032)))) (q (q (q (w 0x10b2629c01b0032 0x1d0c2ac4c55864e 0x6400d886298af 0x2440982ca98b3) (w 0x156a62ec6ad18b7 0x92c1c34c5f88fe 0x21c43734c6186d6 0x31963568c63811a)) (q (w 0x226a430c80310c1 0x319e00d80190022 0x6c00c80111101 0x31660088c5898d3) (w 0x158a635c04f0551 0x74409b4b45968a 0x17445134c6d80a2 0x446294c6f8b96))) (q (q (w 0x31c610c874898a7 0x9dc34386230cdd 0x20c42414c738eba 0x1d5c54f4c758fae) (w 0xa5263bc77d153f 0x17bc2ac4c798632 0x644514c7b8236 0x31f64a1801b0022)) (q (w 0x31fe0e981c711d5 0x2a7a634c92f18d1 0x210a640c77d07ee 0x1f5a641c50b0f96) (w 0x157a642c3ff0802 0xf40994c7b98f6 0x8b45e64c87807e 0x31460088c50979b)))))))) (q (q (q (q (q (q (q (w 0x319a644c6811319 0xfdc5894c6792ca 0x188413686789917 0x194a646c647054e) (w 0x2e0a647c46f0d1e 0x102c3cd4b8388de 0xecc22183b69923 0x325628586009927)) (q (w 0x219264bc4191595 0x3266008801b0032 0xe3a64dc3f70f35 0x1b8433c4c9d84ba) (w 0x32664808c98993f 0x32463be85d11921 0x328627e84fb0f2d 0x1e6a0edc80503b5))) (q (q (w 0x175a651c1910326 0xfcc2164ca590b2 0xfd42174ca7864a 0xa9a655c1bf1953) (w 0x13ec3004cad863e 0x119c3a44caf89ee 0xda41e94cb188ca 0xe22659c38d071e)) (q (w 0x4d265ac3690772 0x19ba65bc03f007a 0xfdc62a4cb98c56 0xa9c01282aa9977) (w 0x32fe0cd8130997b 0xee41c34cc18382 0x25e441d4cc386d2 0x103c20687e6998b)))) (q (q (q (w 0x33261f787b4998f 0x10d2665c7531249 0x3dc1d84ccd83a6 0x71409b4ccf8a9e) (w 0xca41564cd180a2 0xee420d83b099a7 0xeba66ac76506d2 0x1d941b483b90836)) (q (w 0x3366202839e99af 0xab266dc1bf085d 0x1cca66ec04f046e 0x18cc32c4cdf86ca) (w 0x338e0e787d699c3 0xe7a121c8070485 0xa9a403c39d189a 0x2b2a672c22304de))) (q (q (w 0x2152607c45b181e 0x33943e88855809e 0x117c64b845899cf 0x14b43a44c978772) (w 0x245c4438a2699d3 0x33b6576888e99d7 0x228a677c25f121d 0x13ec2fd4cf186da)) (q (w 0x6541ec4cf389ee 0xf8c1f088d899eb 0x20f641e85b499ef 0x33e60e080fd0269) (w 0x33ee4cd87bf1345 0x33f647583e71239 0x33fe19681cf0869 0x289a680c8a9144d))))) (q (q (q (q (w 0x2b409b4d03916a 0x341e40e83309a0b 0x1e62684c40707bd 0xfdc5b94d0b880e) (w 0x2792687c74d1a1b 0x1bdc3de4d1186be 0x345608581349a27 0x1f9c68bc2250f99)) (q (w 0x346e3518ac09a33 0x1f9c07380ef1a2d 0x32ac67f89db06f2 0x342268bc359194e) (w 0xa3c33c4d1d86be 0x1a4c68fc7690c6e 0x348e40887e69a43 0x349619283ff0859))) (q (q (w 0xaaa693c3271999 0x21fc5134d298732 0x20ec31387d09a57 0x1bb43c087b29a5b) (w 0x90e5b882429a5f 0x33661af80fd19b1 0x20e257ec35f15f9 0x6341ec4d3185fe)) (q (w 0xc1c17f82a6831b 0x25ce1b289729a67 0x175c373885110b9 0x204443486e69a6b) (w 0xfd40c6842e9a6f 0x34e60368188831b 0x27da69dc6251399 0x18bc4f04345868a)))) (q (q (q (w 0x14542ba861e93c3 0x34024fbc99f1332 0x1b843cb4d019306 0x34fe1f787b89a7b) (w 0x26926a0cb7f1345 0x1e40c44d4396fe 0x351e2038c769a8b 0xe326a4c6a90e65)) (q (w 0x14bc5404d4b87ce 0x98c4314d4d8232 0x236c1f2890c9a9f 0x24741f288ea9aa3) (w 0x54c40188409aa7 0x35561eb83d90d4e 0x2faa6abc3d901a6 0x1b2c4e64d5984be))) (q (q (w 0xd1c1f0845e939b 0x1d5c2e687969ab7 0xd1c1f2845a9abb 0xff43ac879a9abf) (w 0x358e1f188de9ac3 0x281a6b2c3e508bd 0x292c32b4d678bc6 0x144c5d54d6988e6)) (q (w 0x4041d145138692 0xd841b187cc9757 0x3fc07d89c69ad7 0xdbc1b884609adb) (w 0x147c29089c09adf 0xda41de83b29ae3 0x34ee3628d3a9ae7 0x4da6bac72b0f31)))))) (q (q (q (q (q (w 0x30fa6bbc04f01d6 0x18626bcc96109ce 0x30a26bdc5b70bbe 0x30a630c861f0bce) (w 0x20ea286c5bd0a19 0x34626bec4811062 0xd3c56b4d198466 0x35fe11f837c95af)) (q (w 0x36063e6882f0901 0x4226c1c1b90291 0xe743e9819b0ffa 0x70c2174d858742) (w 0x24ea6c4c3fb1b0f 0x11f42304d8b8eee 0x363e2bf853c9b1b 0x14ea6c8c25916c1))) (q (q (w 0x18bc33e4d938e8e 0xdb41b58d8c9b2b 0x13326c6c38b1686 0x2cca6cbc24d04c2) (w 0x289a599c36b0776 0x74c2194d9989ae 0x2cc4398854e9b37 0x14f26cec1010ad2)) (q (w 0x1dec3cb4d9f88ea 0x14f401881449b43 0x369631a87489b47 0x156a6d3c72d0cd5) (w 0x149c29c4da981ee 0x1d1c0da8c029b57 0x2d9e2ad855f16ce 0x1a026d6cb2f08ad)))) (q (q (q (w 0x1d8437887bf159a 0x36be110838c959b 0x36c6126826112a1 0x2b926d9c3e11985) (w 0x1c9c3c34db58056 0x36e606581069b6f 0x27d26d8cdb11221 0x1adc16d4dbb8392)) (q (w 0x1c46dec2f505da 0xdc15e4dbf84a6 0x308c1bd40318062 0x11a429f4c2386fe) (w 0xffc2008a269b83 0x371623985409b87 0x19126e3c6c31075 0x2e846d64dc99b6e))) (q (q (w 0xde26d6c1ef03be 0x39c1bd4c139826 0x1f9c3eb87cd12f2 0x373608f83b69b97) (w 0xde46e7c0ef12f1 0x3b41bf4dd186fe 0x375639386449ba7 0x375e19681d50869)) (q (w 0x36241fc81d5144d 0x11526ecc42d086a 0x1e2a6edc3ef0372 0xa6c1bc4ddd8bee) (w 0x169c41d4ddf873a 0x37863c5878909ba 0x169c6f1c7750f15 0x379e39c853c9bcb))))) (q (q (q (q (w 0x60a6f4c1eb0285 0xf9c1c74deb9882 0x37be6f18dd89bdb 0x377e1ab8ddf0859) (w 0x37c61fe875914c9 0x35ac1d04df384ee 0x34a669481349beb 0x15426fbc1010269)) (q (w 0xc641494df98e62 0x2f3c5b5867f0c6e 0x35ac3f34dfb8de2 0xdac1b689509bfb) (w 0x3dc23f855e9bff 0x1e2a700c3a10cde 0xa740994e0393d6 0x38162d28dc0853b))) (q (q (w 0x381e139826f138d 0x38262d385ad109d 0xcba705c1c10269 0x1dcc3ba8a270d9a) (w 0x1f9440b878b0f1e 0x1dcc36387889c1b 0x16b4420832f1c1f 0x1f9440b8e0d0b4e)) (q (w 0x205e1fc83fb0fde 0x1c5a706c20706f1 0x5642d14e118686 0x2ac05386009c27) (w 0x1ecc0da87b49c2b 0x376270bc6f10ec2 0x37ba70cc5a70b5a 0x1e2c3c787730d9a)))) (q (q (q (w 0x1eca6f7ce0f1c32 0x1e2270cc5e30f7e 0x1a345be4dd59baa 0x386e0f58bb896fb) (w 0x2b265e08e171591 0x60c0bf84ef00f1 0x2a263b88a889c3b 0x255a70fc1df0141)) (q (w 0x18d433c4e2195de 0xf1415c4e238dd6 0x18d46124e25869a 0x7bc70f4e278dd6) (w 0x278634689e09c3f 0x1f42714c23b065d 0x8d47144e2b8456 0xde439786489c53))) (q (q (w 0x38be074837a9c5b 0x8ac11f89790f9a 0x38ce39789dc9c63 0x38d617f82fb0cd9) (w 0x17f4058819f0fad 0x51271bc2fd0c06 0x51a71cc149034a 0x180271dc3c30222)) (q (w 0xf0c5414e3d833e 0x1bec20e87b49507 0x38fe414846a8df7 0x1bb45354e4196e2) (w 0xde439587889c87 0x8ec723c6cb1c8b 0x16ac2d98dc69c93 0x2ac43e88dc78f12))))))) (q (q (q (q (q (q (w 0x3a4078872b06b6 0x371a725c37f06f2 0x371e3958ab112f2 0x20ec6f1c5ab1bc5) (w 0x1f444b886c90d86 0x8fc6e3837b01d2 0x224c4a98e4b0456 0x1bee3b086fa9b8f)) (q (w 0x39362d880ed16f1 0x8ac11f80e90481 0x15cc50c4e4f96f2 0x28c2728c1150ed6) (w 0x4441da4e53821a 0xd2c19c8ba10142 0x189469643b58796 0x39561ab89ec9a5b))) (q (q (w 0x1b2c72bc23b1825 0x1dcc36187889cb3 0xd74073837c9cb7 0xa741d04e5d846a) (w 0xe2c1f083d2853b 0xd1c17a4e5f871a 0x11d45a54e619966 0xb4e36982d29cc7)) (q (w 0x32c251bc57b146d 0x6400884d106e6 0x243c11688f686e7 0xdce00d83729ccb) (w 0x399e4f28b3111a5 0xdb4734c3c70711 0x29461278a509cd7 0x158a58dc4f11635)))) (q (q (q (w 0x140c28287631732 0x1d8c6744b998a02 0xc6410f4ce98f06 0x121433f4e6d862a) (w 0xeb233fc7670d2e 0x239c62843ad94c2 0x924231867c91cf 0x2c5a530c62f04b6)) (q (w 0x1dc45b14b1786e2 0x3400b826898a3 0x39c61b784629cdf 0x39ce1b7828f0765) (w 0x1a0273ac57f0a81 0x47a24bc679092e 0xbe44e34e778356 0x75421583d70412))) (q (q (w 0x39ee03082c09cf3 0xec273ec0630581 0x1ac437e4e7f822e 0x141428187b28dfb) (w 0x39fe73f80a09d03 0x39fa741c36d1135 0x1ed273fc3711742 0xafa742c41d0dea)) (q (w 0x12b2743c0450092 0x207c4204e89890a 0x3a361f18cb49d17 0x21b2529c36b14a5) (w 0x1c7a747c24704ae 0x96c16044e989d2 0x1e62749c05b1d23 0x1d563aa83ff0dca))))) (q (q (q (q (w 0xebc15f80611741 0x36c73b4e879d0e 0x3a5614683b29cef 0x14fa74bc52b0a7d) (w 0x3a6e56f8e998e86 0xafa581c36f1605 0xeba74ec2b9005e 0x180a74fc2890842)) (q (w 0xe2a750c1c90b62 0x1241d94ea386da 0x16ec0084ea5808e 0x11f474d86310b86) (w 0x95c2324e9b95be 0x1d1c1c54ea7848e 0x17b2754c52b1d4e 0x3aae3da87b3036a))) (q (q (w 0x3ab646e83e5121d 0x117c22b841d1c3d 0x3ac63b887969d5f 0x3ace1d981b1075d) (w 0x24fa75ace5b1bc1 0xb243574eb7806e 0x18dc14386788d5f 0x3aee3a385589d73)) (q (w 0x3af65d08c030141 0x3af2510cea51441 0x1a446ca4ebd8e8a 0x11cc34e8ad29b2b) (w 0xa3434b8e8695a7 0x2202743c7450e6e 0x35f275fc36f06e2 0x291a6bec5cd0b96)))) (q (q (q (w 0x291e14686971d0e 0x19f41a583391d79 0x1da41468485148e 0xd2c73d4a478d2e) (w 0x3af639b86549d0f 0x21b26d3cda70aa1 0x3b064c8801b0032 0x3b0e2db85bd0035)) (q (w 0x3442762c7290f11 0x11cc29e4d1187e2 0x3b2671c81229d8f 0x37f2765c2570715) (w 0x3b026fec051009e 0x1f5a760c9910022 0x10b421a83f303aa 0xc5418e86be9d9b))) (q (q (w 0xbca767c7350e6e 0x52c0bb83df0586 0x121e02584869da3 0x238a44ec04b1139) (w 0x255462948e389d6 0x316648c8c5898a7 0x30d2622c6351889 0x33dc6a84c358f02)) (q (w 0x389e3498e269aa3 0xd1258bc76b162d 0x1b5c5c1434587ca 0x323e3178c8e9707) (w 0x2c62769c36d1a95 0x1d8c70c4b198c5e 0x3a7e3b28e9e9c33 0x3a4a742c7c11d09)))))) (q (q (q (q (q (w 0xd645af4e938d3a 0x2f3e3b08bce9dab 0x2b1a530c69114c1 0x3a9452d4ac78af2) (w 0x31ee3b58c7a94b7 0x340a695c8e51a55 0x5c5994d03931e 0x36fe0078dbe9667)) (q (w 0x39fa6fdc7611bf5 0x13ec6be4e7f8026 0x291e1df8a469afb 0x31ba3adc75b1b4d) (w 0x209c6194c6f89f6 0x30ce2b68cc0904f 0x2f922b0c5611851 0xfc6b64be589f6))) (q (q (w 0x2eae3af8baa9853 0x381a660c75f1b39 0x1d7c4d54d6d8082 0x36761f28dac9357) (w 0x303a6d3c03d1bf9 0x32bc71b4c0f8f8a 0x25d627d89749b5b 0x37f6024804b0cf5)) (q (w 0x381e3c0878318a5 0x2cca563c76b158d 0x15fc5254b33802a 0x3b5e5568e3788e6) (w 0x194a525ca4b0ca5 0x9b464f4ed98e86 0x3b6e13b83a0993f 0x3b7e1ab8edd8eba)))) (q (q (q (w 0x762770cabb13c9 0xf041d841d9900a 0x29ac37d8292900b 0x19ec33b873d0c6e) (w 0x8943e846fb8ec2 0x373c75a4ee38466 0x289a6e7c37f06f2 0x2b043c586c90b4e)) (q (w 0x1e3a772c7711cb6 0x2732773c6c90b5a 0x23dc4878ee98d0e 0x32c0854eeb8c46) (w 0x902776c135026e 0x14bc5d94eef846a 0x2e9a778c5e31767 0x117c22c830f017a))) (q (q (w 0x11d449f430f808a 0x1e1c2d28d4b174f 0x219a779c90f04ba 0x1ac0c44ef58b4a) (w 0x16ec63e406b83de 0x1b4432a4ef78b86 0x3bee34f87169df3 0x27b25f0c5a517c1)) (q (w 0x1e045f84efd86b2 0x11641a88a9497e3 0x2344384eff88be 0x3c0e02881349e03) (w 0xc243cb4f0583a2 0x33bc4a44f078f36 0x33c2677c6c30d8e 0x1c417a4cf186d6))))) (q (q (q (q (w 0x3bfc0ef8aca9e13 0x1ee2785c7c11d5e 0xe32786c7c10dda 0x2bcc4924f0f927e) (w 0x3c3e47b893b1e1e 0x3c46487845b069a 0x196c4928bcd1389 0x1c3438788f7071e)) (q (w 0x1f42386c34d089e 0x169c41d83dd058e 0xdec5bf80e70b5a 0xf2c49288c106b2) (w 0x1c3422a8f0f078a 0x1df478887c5128e 0x31f43508f0d129a 0x6bc0ac81ad1276))) (q (q (w 0x52c4878941111e 0xd4019801f0306 0x57a386cbe10312 0x2f840068183099e) (w 0x31f42d0853e9e1f 0x62401a81831e1e 0x1b3441d403597c2 0x1c3401a4f0f8fa2)) (q (w 0xd65f0818900f2 0x3860af80e10a7d 0x1d0c53f8b831291 0x1c363e0894d0a7e) (w 0x2524788c24f0719 0x1d1c5798a7f124a 0x2522789c94d0a7e 0x252c775853f1db2)))) (q (q (q (w 0x3c4c3dc87010de2 0x116c1a688f7121e 0x55c0d688a30e1a 0x60c48780e1035e) (w 0x13c403984eb0986 0x24ec5f08189006a 0x1b44376871a806b 0x3863608ac080e7)) (q (w 0x116c2e383ef16e5 0x13ae1a887c513aa 0xf741bc82e30f11 0xb141ed44f186b2) (w 0x169c2d68a270812 0x1dc46488b7f1c1e 0x25044478b151276 0x52c01a80a3121e))) (q (q (w 0x251c3c88be10306 0xb1458a84ea858b 0xb163c8803517c2 0x2522275c4f1121d) (w 0x2da4127894b1dd6 0x24941e28cf1071a 0x362c785814b09d6 0x1e0c4a188911276)) (q (w 0x1ac0ad88a30b42 0x253401a8be10306 0x99c1c644eb858a 0x252477e8925078a) (w 0x31f400b80df00e6 0x3c2c49d84eb02be 0x2e4162894d0f82 0x1ac0c4818300de))))))))) (q (q (q (q (q (q (q (q (w 0x243c01a809106a2 0xd65f088911286 0xb2c2c284dd0fb5 0x1e245bf8e5b06ca) (w 0x1ae1ec83db1576 0x2524037c25f1a95 0x624038806b19e2 0xcd4050894d05ee)) (q (w 0x250422181ad1a72 0x24ec16e88911286 0x37e01a8be11b16 0x1e644a4830300d5) (w 0x33c46a5825f07b6 0x6244a68b1500e2 0xb744a08d5f0f82 0xd45f08d8b1276))) (q (q (w 0x1ac06f818280d7 0x33c41c4406b97c2 0xd4035818900e2 0x2f840c1406b97c2) (w 0xac51d828081bf 0x32407a82a9000a 0x1fcc4058c6d00a2 0x3784513868b1146)) (q (w 0x33bc36782210496 0x1c467887891a96 0x10240c485a70b5a 0x30b447b8b7f0816) (w 0xf1c1e2894d1182 0x357c22a89470f82 0x223c03583ef1862 0xd1c16e81611282)))) (q (q (q (w 0xd41ba8d8b1276 0x1ae06f814b17c2 0x1e2416182211835 0x362c1a383dd06f2) (w 0x24ec035892506b2 0x2f840c1814b006a 0x1ae379894a806b 0x37e29f86991db1)) (q (w 0x1c5c24d84a30a81 0x139438b42818e36 0x1a6c4a442c58e3a 0xdd472c83d105ef) (w 0xbdc15c43358d06 0x3b8c3e888f70456 0xc4c1ee81531002 0x8841ac888f0586))) (q (q (w 0x8a43e88de085ef 0xbdc177890f1c1e 0xde456082210d82 0x3bc07385a71922) (w 0x223c1ac837b16fe 0xbde3be88c11282 0x2d041c48eb719e1 0x2c5417b892517c2)) (q (w 0x251c49d8f0b129a 0x387c0ef8acb03e6 0xd40f588911286 0x11f449f42f782c2) (w 0x29fc1c6894919e2 0x13963a08e848937 0x126c4a6838d0e76 0x22444a18e1f17c2))))) (q (q (q (q (w 0x1b04779449b806a 0x397c67880711cc2 0x126c4878d8b03d6 0x126e01a82f7078a) (w 0x3bea275c7831d09 0xf444df82ef062e 0x77c5658e1f1b16 0x11440f589431122)) (q (w 0x168624d803505ee 0x383c39985251075 0x3bc0738b3b1aba 0x2dfc1bd85a70b5a) (w 0x1bcc4a68b151296 0xcd438b86e10dea 0x23044a0888f1b16 0x26da19ac93b06b2))) (q (q (w 0x251c19a87018d82 0x1684487893b124a 0x77c5658e1f0936 0x7cc0f589431122) (w 0xcd601a82f708a2 0x252224dc47301bd 0x16866c5849b14fa 0x16843608d8b0f11)) (q (w 0x1ac14045a197c2 0x1e2423486c11476 0x2524451852b0a7e 0x88412e825f0496) (w 0x8844e2893a80d7 0xcd46c5806b124a 0x77c56582f708a2 0xd444889431c3e)))) (q (q (q (w 0xd65f085a1121e 0x25e2035c0a9026d 0x3bdc29f428181e2 0x131451142f78a56) (w 0x16862038c48866b 0x14e2386c7210f11 0x6a3edc46d0b86 0x92c6a54a238dba)) (q (w 0x2f861ab8b3096d3 0x2a7a511c6d51445 0x1b745804c1b8ee2 0x8843234b01849a) (w 0x1cbc391839c985b 0x30c605e80648e47 0xe6e1d187250735 0x25521d1cac11321))) (q (q (w 0xd7c2d04c498e02 0x26142d888e68b43 0x132425f81f903d6 0x1d0c2b14cef898e) (w 0x2d163b38b449cb3 0xe82730c7611d01 0x3bae1b18eb781f2 0x3a02779c3ef0859)) (q (w 0xeec1c34efb8eca 0x1a6c12c8e24870f 0x26144eb88ca9c4b 0x3c4e3bb8c529e17) (w 0xfbc1f88e070f79 0x101c63b89809e2b 0x3c661958a269e2f 0x281a78dc0cb0741)))))) (q (q (q (q (q (w 0x1ee278ec9810ed6 0x12fc7894f1f8836 0xaa2790c4c70992 0xa541db4f23846a) (w 0x2aae5fc8aaa9e4b 0x16825fcc4250f79 0x16846294f2784ee 0x140c2828f1e9e53)) (q (w 0x2e7c1af89549e57 0x3ca44c84b9f9286 0x12fc4c68277173e 0x1a02796c4c70992) (w 0x3cbe1ce873d04da 0x3cc612e852b10bd 0x2e6439e83ab0d01 0x250c4c087b91df6))) (q (q (w 0x1d4c3a88991131a 0x14143a5874d0e9e 0x239a5ccc5010a06 0x12fc2d88efb9d1a) (w 0x2aaa799c4c70992 0x2aae28085030aca 0x173454f8ddb0bf9 0x3cd62808e509bb7)) (q (w 0xfbc6ed8cef08a9 0x2552677c771153e 0xf9448c8f3795e6 0x16c479988e7125e) (w 0x3cd44c08cef16fe 0x12fc38787c11322 0x26141e084c70992 0x3cdc4974cef9556)))) (q (q (q (w 0x26444c28b7f1e66 0x1c6c1a389191e56 0x312427f850519de 0x186c5d7899099df) (w 0x33bc3e281f91e56 0x2622677c4ff0a06 0x2b043658f338d32 0xd1c48c8f2b1322)) (q (w 0x14143e2871b0f8a 0x3c72795c4ff1892 0x140428185650ad6 0x169c2d68cc49e3b) (w 0x13d45c289f11c1e 0x15c45034cc5913e 0x3cd63b585010a06 0x140c28287c11e3d))) (q (q (w 0x12fc6dd8efa9e3f 0x173478e84c70992 0xdfa77dcf1f1322 0x3cde1168cc501de) (w 0x31b44ed8c331045 0x208a619c89f09ea 0x213a79cc89f09ea 0x1a4c422898d0dc6)) (q (w 0x18042d385ad0a16 0x13d479c81c10bfa 0x3b8c1564f398b9a 0x104430088210162) (w 0x3ce403e805103a2 0x10462e68683113e 0xde43518ee31bc1 0x39c20883591582))))) (q (q (q (q (w 0x306c7588f071866 0x173477d892f1e42 0x26043a88f1f1322 0x3c7479589851e6a) (w 0x13d41c88cef1196 0x2632208c965113e 0x9b407b8981168a 0x168455a8c7713ca)) (q (w 0x14042818505080e 0xfbc7974b4586be 0x1ee45cf87611d02 0xd7c5a289910f82) (w 0xa6428085030a0a 0x19ba5a2c9430ea6 0x1b2c5624b9f8a92 0x12fc5a28c529867))) (q (q (w 0x10444b284c70992 0x132425f8f28968b 0x1a347964cef898e 0x3a063e289430532) (w 0x2ba44c68e610745 0x3a044c486cb0462 0x246418f87c51286 0x9dc64443a3868e)) (q (w 0x1cf4280850504da 0xd7c1ce4c898e6a 0x1ee470383ef1cc3 0xe8c6448cef1322) (w 0x1d4c28184bf0a0a 0x1f1438d87c51286 0x14142088b45130a 0xe8e4b28c4909fe)))) (q (q (q (w 0x3c22208c25116c1 0x1a7c4804b4584a6 0x3b921d1c3a31913 0x10d469281d50386) (w 0xd0c480889f09ea 0x3ccc18f8a7f1232 0x3a0613b839a99df 0x1e443e38cef0e35)) (q (w 0x10a462484ff0a0a 0x1e2a677c5f30746 0x132425f8efb9e26 0x127c29d4f09898e) (w 0x1cfc5fc4f1f8a7e 0x140c2828f1f0e72 0x2fe6214809f013a 0x12fc5fc85a51df5))) (q (q (w 0x33bc4c884c70992 0x7543f74bf98746 0x1e2c2d28f1e9df7 0x239a794c73f1e42) (w 0x31544e9891907ce 0xfbc78583bd0712 0xda43b28f290f7a 0x264434f890117f2)) (q (w 0x12fc28285f319de 0xe8c26384c90a06 0x33be18f8ef297f3 0x14143df871b0f72) (w 0x3bce62484ff0a06 0x10b4785c3f718a5 0x3ca626384c9097e 0x1e6461b86a317c9))))))) (q (q (q (q (q (q (w 0x137444f84f50f36 0x1b0c7994f2b8f16 0x2da47988f1e9e5b 0x3cb45134f2f9a96) (w 0x100479788e71bc6 0xc9c19689191e56 0x131c26484bf1e52 0x16941b4889f09ea)) (q (w 0x3c843c4878b09ba 0x261477989911a4a 0x2e643df89909e53 0x9441c54b998e9a) (w 0xeec4c48a7d1232 0x2e6479489010d36 0xe8c7908369130a 0x2b45134f2997f2))) (q (q (w 0xbfc26e85851946 0x2b045bf842f0d46 0xff456c879b0f32 0x13d477989910ee2) (w 0x315c3404f2b913e 0x3ca4795894298af 0xe8c5fc89851732 0x3ca6390878a97f3)) (q (w 0xde2797c2351b9d 0xac4bc4f3192f2 0x8d41bc837f1476 0x263434c89891d6a) (w 0x261444f84f50d26 0x3c4c6448bf9125e 0x322626384c9097e 0x2702789cf2d1079)))) (q (q (q (w 0x1b3c0748f358456 0x227c27a8f2d107a 0x3cb441d4f3989ba 0x13d479c837912f2) (w 0x2dca796c4dd113e 0x12fc79685851e16 0x17cc16e84c70992 0x3c2e77989911582)) (q (w 0x12fc78589db18a5 0xdfa785c4c70992 0x3cb60778137004a 0x6e40f688cb1e3a) (w 0x3c742bd86169e3b 0x140c25f8de311ce 0x169426384c909fe 0x262434d89009e3b))) (q (q (w 0x3c4a79cc23f0466 0x3c7479c837f01e2 0x250c56084dd1e16 0x2e647798f2b1322) (w 0x13d47848c890be6 0xe8e1d18bf9125e 0xe8c48c8e491e65 0x1f5a1d1cbf9125e)) (q (w 0x289a3f0c0530fc2 0x1dac5874b998162 0xda41de8388961f 0x1e2c2d2818297f3) (w 0x6e40e6814b11ce 0x24644aa843509e2 0x12fc1a6834312ca 0x261418f84c70992))))) (q (q (q (q (w 0x7c6a24c899e42 0x24641a98cc508a6 0x240404f8095097e 0x57c0648ee2998b) (w 0x25540c18ecd138a 0x259421a81b90386 0x16c44738cc5068e 0x132425f878b0b4a)) (q (w 0x227c27a84c7013a 0x24047908985063e 0x19dc08a8e58998b 0x1d3c3a8898d1302) (w 0x140428185050e96 0x32266448cc49a8b 0x32266448bf9125d 0x12fc1f38b2111cd))) (q (q (w 0x331618f84c70992 0xabc42f810d0765 0xef41b48257048e 0xef466283530716) (w 0x259404f809506d2 0x3442a740958896 0x1fec77185f71b72 0x3b341bc878b1302)) (q (w 0xdec48081c31ca2 0xfa41ac8343086a 0x1d944aa8095125e 0x322422589650f8e) (w 0xe447908aab1a8a 0xc7c44f850109ea 0x3c5204ac985024a 0x27e28184bf0a0a)))) (q (q (q (w 0x2ce44c482211d79 0xd4e216809f176e 0x1a246628daf054d 0x1cec3b0898d04ee) (w 0xd0c4808985063e 0xfa64a1834712ca 0x27c1a389bd12c9 0x24041a9892f07d2)) (q (w 0xd1c1a189650f8e 0x1c5404a8943063e 0x312427f85050e32 0x13d46f7409f8746) (w 0x24644c2831f113e 0x14042818a0686a7 0x239c6f58de887d3 0xfa45bf85a50b62))) (q (q (w 0xfa626384c9097e 0x260460d840718a5 0x131c26484bf0ae6 0x26141f484bf9286) (w 0x131e4f58b7e87d3 0x26441f48739097e 0x112c229844f0f82 0x250c04f835312ca)) (q (w 0x1c5438c8985012a 0x141427f8c490746 0xda41de838a812b 0x16940dc8616813f) (w 0x13fc2818b7f086a 0x26444b2831f06a7 0x2543e287bf0afa 0x31241d187150e32)))))) (q (q (q (q (q (w 0xd4a04ac50509fe 0x1f144b2831f0af6 0x1c6438a87bf1322 0x312427f85050746) (w 0xfa618f8ccc86a7 0x2552229c3690711 0x1cec3a385631e2e 0x114c08e89430712)) (q (w 0x140404e8503142e 0x24044c88f37125e 0xd34225844f0f82 0x232c48c83e912ca) (w 0x33344b2409d930a 0x2614465831f068e 0x1c5438c8353013a 0x141427f8c490746))) (q (q (w 0x3dc2a94095812a 0x4762c2878a813b 0x84210dc21b0525 0x14ac23242118c4e) (w 0x14f21a9c24f04c6 0xa041bf43a38a4e 0xfa60f584548503 0x1e3a227cd6d0741)) (q (w 0xf9c5fc44538b66 0x13260388186897f 0x26e227ac207138d 0xe3a27fc0e701de) (w 0x20c4240450184ae 0x19e033816a8a07 0x10ba282c3f10859 0x1354300462787ee)))) (q (q (q (w 0x290c08544d58bfa 0x269a42fc0d302a6 0x39c4dc489f8ae2 0x2fc06282be9197) (w 0x240623d8540818b 0x5fc0c4859902bd 0x16c2388e888b33 0x18bc36c8aac88e3)) (q (w 0x24be04a89b29233 0xa5a050c0950141 0x2544f44297812a 0x255604a8aca9287) (w 0x302a4b2c09514b5 0x2545484981812a 0x262604a8bba930b 0x2e424c6c0951529))) (q (q (w 0x25452e4991812a 0x26f604a8ba09367 0x2cba00dc0950035 0x25400c49c7812a) (w 0x4604a80108033 0x303a4f4c095192d 0x25456b4a43812a 0x297604a8e1e94b7)) (q (w 0x2b22548c09516cd 0x2546ce4a95812a 0x2b2604a8e9a9557 0xdca565c0951cfd) (w 0x2541da4373812a 0x2b5e04a8ec2876b 0x3aba597c0951dfd 0x2545114b67812a))))) (q (q (q (q (w 0x295604a8a549447 0xc3a523c095148d 0x149c44f4095812a 0x227e3908b62861f) (w 0x277e12a862f13bd 0x95432a86c10e19 0x16142ed4b918e7a 0x2f344794ba18c06)) (q (w 0xe9433d4bbb973a 0x380a5e7cbcf0de2 0x16942a04c0b8e42 0x31263788678981f) (w 0x372a644c15b0b45 0xfbc2174c9785fa 0x35160cd8134998b 0x367602380490759))) (q (q (w 0x2822b0c92f0ac1 0x12c2af4de98dea 0x3cbc4d14deb808e 0x281c63d8593134e) (w 0x22d4390874b0a4e 0x12144cf8b15131e 0x1d343a889991616 0x1d442b8899898f7)) (q (w 0x302a63dcc7b0e9a 0x26646f7c5270ade 0x242c3a68c7b0ea2 0x26fc5564c7b8e9a) (w 0x387e390868f0c5e 0x149c72cc5710a79 0x11cc70f89971cff 0x2c62744c7510e9e)))) (q (q (q (w 0xde438682210d82 0x25fc79789949d37 0x15c46054eaf914a 0x1c847578ebd8a4e) (w 0x1a4c5b54eaf8ea2 0x3b0e07b813496d7 0x3abc779c9dd1335 0x3a6a744ce890e4a)) (q (w 0x1d3c4848e9b8e4a 0x373c7158eb49d5f 0xdec07780e71dff 0x241475789071e13) (w 0x1c9474488ff1106 0x1a4c38a4e898e42 0xbc6184eaf8de2 0x121a618cae11782))) (q (q (w 0x12c42538c310746 0x15ec23985150d32 0x3c2e4ee89949863 0x1d443df87251862) (w 0x15d45fe86149863 0x1efc28a8c310bc6 0x3a2463d81250e42 0x146c2de86149863)) (q (w 0x1e043c189911932 0x1efc3788e190f72 0x1d2c293856f1bd6 0x1d4c47b874f1212) (w 0x1d4461889030bc6 0x3862618ce8918f6 0x170c4804c7b8de2 0x1bc434986fa9203)))))))) (q (q (q (q (q (q (q (w 0x196a70cc7c1090a 0x21da744c4790dba 0x3c4e00c801b0022 0x3c563e086f114d5) (w 0x3c5e00c801b08c1 0x3c7623e847909a2 0x17ea790cf151791 0x39344774f2b8a16)) (q (w 0x3cce00882649e5f 0x3cde39f8aaf14f1 0x268479cc72513b9 0x3cf649583789e77) (w 0x64008801b0039 0x6400d88789e7f 0x15d430e4f418022 0x3d1623e853c9e87))) (q (q (w 0x4400c8463140d 0x2b5e2de856f15ae 0xb62738c3711ce1 0x118c530821f062e) (w 0x19e435d81191722 0x1a4456f8e710e92 0x2c54618828d1b2a 0x149c3a58b0b0c5e)) (q (w 0x1aee3a687511332 0x39c435d8cc5076d 0x36544b781d315be 0x30c458a828d0d22) (w 0x1d34585862f0e96 0x149c2b887da8d77 0x1c843928f088fb7 0x1aec4d1898f116a)))) (q (q (q (w 0x1aee3a6899f0e9a 0x1d444cc88b7148d 0x2c5435d8c311616 0xa2405046bb8e9a) (w 0x1e0437687bc948f 0x331635383dc9723 0x3c2629d848b0a7d 0x3c242dd85c31e81)) (q (w 0x388c33d86790e86 0x393447486950de2 0x1d2c5e48993051a 0x3d1e3a886bb1862) (w 0x18dc65884710021 0x31142f487a90e8a 0x19fc6f585590cfa 0x15c46a684850d2e))) (q (q (w 0x3d1c3a5828d0a4e 0x30d2238c6bb1862 0x322261ac6d105ae 0x14ec78e85550f06) (w 0x228c61a8ef705ee 0x2b245c48679050e 0x149c3178b7d13be 0x3bfc4a486f10d2a)) (q (w 0x23745c080ef01ce 0x251c44789411c9a 0x1c843a58f4708e2 0xbde3a986bb1862) (w 0x11c629385711d8d 0x1d443a78ebd132d 0x1aee3c0897c8aab 0x39c217bc2f70aa9))))) (q (q (q (q (w 0x1d14146867d1d3a 0x1d3c3a889968aab 0x217e0ca885e93bf 0x2b2637b86350d01) (w 0x26645c0c5271815 0x266417b856f0ea2 0x2825c4c74d0ea2 0x145470b89bb1572)) (q (w 0x37f433c873d0f7e 0x26ee37886970e96 0x1a54605c6f10cf5 0x2b5e2db8ad6986b) (w 0x30c414689bb05ed 0x227433c49bb9712 0x37bc5e4489d8d02 0x2e324ddc9bb05ee))) (q (q (w 0x296c30a8b898b6e 0x46c3df869f0a2a 0x15bc2938deb0aba 0x277c2f18c310e96) (w 0x1d4c4a582f71616 0x34c217bc9bb0e9e 0x15c0a249bb8d46 0x15544d9813e9617)) (q (w 0xf0c14683ad0766 0x1d6449e4c3180ae 0x7a40a44c8992de 0x37be02f80a09a9b) (w 0x353273cc1c31cf1 0xa14546405f80be 0x3a944c88984951b 0x3af63c18f1c9a9b)))) (q (q (q (w 0x27be1a481e913dd 0x157277bca5b1361 0x1d0439f83b10f5a 0x2600488709dff) (w 0x21ba7a3c5bb1e39 0x3d2600880190036 0x427a5c0cd15c9 0x7a40504f4d8dee)) (q (w 0x44c02e80a09e9f 0x231a089c1430292 0x1a547084f518032 0x3d4e05b81809c23) (w 0x3d560fa81e30141 0x3d5e23e82610cb1 0x3d663c185e90f79 0x2f5a7adc3510e3d))) (q (q (w 0x300478e4bd78f02 0xed27aec53d0a76 0x39c41d943b5851a 0xdbc4364d959b2a) (w 0x36527afcb170766 0x36561e1828d1862 0x1d3474d8f391345 0x1a546188f5e9e73)) (q (w 0x45445b83c3051a 0x30c479c890a9863 0xbdc46a8b150e96 0x30c63a687511332) (w 0xf047aa829114b1 0x1d247a28e7094b3 0x30c43a58eff1432 0x149c31787531182)))))) (q (q (q (q (q (w 0x3bfe17b8751119a 0xeac3de847d1e6d 0x347c33c8557118e 0x464378868d16fa) (w 0x30c43a588c31dfe 0x1d4c4608751119a 0xdd41ea82f70c5e 0x1c941bc45578532)) (q (w 0x155c77fcbef16fb 0x3d722abc29905ee 0x1d243c087a30f5a 0x454728855d1ce2) (w 0x1e8e2938f450c5e 0x256a3d6c5a50bf9 0x2b9436780cd198a 0x169c2d68987115a))) (q (q (w 0x1e2c11a8233044a 0xdec1bc89f10f12 0x58417b87210e4a 0x33145b18f3c998b) (w 0x3bcc14c87210e4a 0x27744a44cc58e4a 0x331670f8cc49de7 0x1d443928e1f1e15)) (q (w 0x1d2c61887a31c3f 0x1e043c1801a8f47 0x228c5808c7b1e17 0x30c477885271e8a) (w 0x2df4732862f0e96 0x387c3d182990ea6 0x31ea3d1c557198a 0x178c08a8a490e7e)))) (q (q (q (w 0x1e8c7798c311c3e 0x33142ab87530e4a 0xbdc466857f0aaf 0xbdc77f47a38ea2) (w 0x155c74d85730532 0x6c7a845578f46 0x3c5446047a38022 0xbdc61885570ea6)) (q (w 0x1e0478e8f369147 0xbdc61888c30f06 0x29245f783789493 0xa6417b87251146) (w 0x4542b981429147 0x155c7908c309493 0x1d4479b89569603 0x43414784c108f6))) (q (q (w 0x1e0c40283af1e82 0x1d2c58087410f02 0x228c1e08d9d0ea2 0x11ee61885570836) (w 0x11ec08a8a591491 0x30c420d83c11b3a 0x237223dc8a30aae 0x15cc5c04557806a)) (q (w 0xd252ccbc91493 0x2962580c8dd1d5a 0x39e223dc8a308f6 0x8844e248a3819a) (w 0x255c03186971506 0x11ec48182f7119a 0x149c5634a598ea2 0x296423d82f71176))))) (q (q (q (q (w 0x30c4378867e88f7 0x11ee23d828d14b2 0x2f2417b8a491181 0x3b1a23dc75308f6) (w 0x277c2b9867f8a4e 0x1d3c23d82f711a6 0x11ec3a789091e76 0x296603181449493)) (q (w 0x2df61e181150ae6 0x234c3a9894b1492 0x1d3c23d89df05ee 0xbc01b84aa85ef) (w 0x16ec2e18c6888f7 0x292667a8d5693bf 0x4f609e81e912c9 0x1df41ac83f707b1))) (q (q (w 0x3c1c41c87969703 0x30c63b48e7297df 0x244263dcc811261 0x2fba662c91b1902) (w 0x35742d385ad0d46 0x40794cf58b9a 0x2b0467a89028003 0x2dca67ac77116fe)) (q (w 0x355e1fb86270bee 0x387e2d385ad17dd 0x39964748c8111bd 0x31d2140c28106f1) (w 0x3541bd4c7589f2 0x361a06acdb9020e 0x20cc40641078802 0x361e1ae8e2e9067)))) (q (q (q (w 0x1f5a6dccee30501 0x3212717c1bd0396 0x38bc21a842f065a 0x4ee09d813c9c5f) (w 0xde4119822515c9 0x4f6398852106f6 0x1ff43f587711e0d 0x314447040d581aa)) (q (w 0x10b41aa8b0c9ce7 0xafc110831f06f2 0x1da403186971506 0x3d2a586c3c3051a) (w 0x1d1444e4e798052 0x1e5c1f786e1075e 0x17341468769153e 0xfcc69182ca9d37))) (q (q (w 0x1ccc1ec83dd0c4a 0x3ab66e3895a9a47 0x259c4a7877d1d35 0x3bc63b887989d37) (w 0x33f4779ccbb12b1 0x256a77fc1610712 0x331453f89951902 0x3c864e98874998b)) (q (w 0x3662732cc511cc9 0x72c3f74d998ee6 0x383c5948841037a 0x97400e4f379bc6) (w 0x14fa79dc24b1e73 0x98c44d4f3d806e 0xc7444e4f45849e 0x16640d6817e863b))))))) (q (q (q (q (q (q (w 0x22044e28950835b 0x37be0228dee9e97 0x154a7a8c32b0869 0x10b27aec03f0086) (w 0x6340ec83f7015a 0x1df41ac8627194e 0x10bc19681d89ebf 0x3d7c4ac4f61885a)) (q (w 0x328c05781d69ec7 0x3d9678385fd0bf6 0x10ba7b3c98105e9 0x31e46b94f698bee) (w 0x98c127801c98f3 0x367452383ac9ed7 0x3d3e0ee8f4e948f 0x3db602e81e9027d))) (q (q (w 0x249a47ec46511f9 0x228c2164c7b98f6 0xfdc3be83d90c4e 0xdec1bc802906b2) (w 0xfbc52348a386b2 0x21e27b7c1dd16e6 0x226a7b8c24704ae 0x39e27b9c24704ae)) (q (w 0xf644ed83d70412 0x1df41fb8359138a 0x1f34404827c9cf3 0x30f61038c3c9eeb) (w 0x7627bbca5b1d25 0x10bc21680ad0646 0x91c12b801c9ef3 0x3df614482b69ef7)))) (q (q (q (w 0xadc19983410141 0x296c15b4f7f848a 0x3e0e43486e89f03 0x249a7c2c2131961) (w 0xcb43eb4f878c4e 0x131e39c84c69f13 0x18027c5c4751ce9 0x75421a8f8d8162)) (q (w 0x3ac408386e3144e 0x2dfc2d685a70eaa 0x3e3e3b885cd0ace 0x123c2f781a90281) (w 0x157429d853d0b26 0x3e463b58a190a4e 0x255a7c9c2351389 0x32846ab88931f1e))) (q (q (w 0x3e427c7c77116fe 0x15fc7c78f91822a 0x3e5626d8e409f1f 0x25aa7cbc6991dad) (w 0x169411a854108e6 0x253c1ac8a7906f2 0x23ec1de89290afe 0x2ec4b24f999f1e)) (q (w 0x4547cdc1450286 0x32044934f9d8ed6 0x3e8662888e89f3f 0x1a642534fa38ace) (w 0x188c7744fa588e6 0x1b8c11a86ce9dd3 0xde457985ad0b4e 0xd6453c8eb11582))))) (q (q (q (q (w 0x3e9e4a789631252 0x93c2398a7b1135 0x1ce46674fa984c6 0xfbc234853d0a3a) (w 0x3ea44b58c771476 0x3e9c1b4838b0442 0x3e444b385cd0ace 0x23ec7cc857f129e)) (q (w 0x34947174ccf9f1e 0x36e66c38db89c5f 0x17547b04e2f9c5e 0xfdc3be87550f36) (w 0x3e3e09289831152 0xcb45bf85b31a01 0x10b42e985d50dc6 0x3e3c3aa879b0f32))) (q (q (w 0x264c4ac877d07ee 0x333c4b489051f22 0x38cc3244ccf8afe 0x2dfc2d28aa29f1f) (w 0x153a7d3c57f1f33 0x159c09e8dd701aa 0x355c4498bc712ae 0x41c3b88b7f1942)) (q (w 0xe440928fa718f6 0x249c6dc87d681ab 0xfdc19689531126 0x274c21a81071a4a) (w 0x23f206ac0d5039a 0x14ac6628ea5049e 0x14ec1f380370e72 0x16941c485410716)))) (q (q (q (w 0x3e74732836916fe 0x15fc06a8369077a 0x333c7d38cf481ab 0x66c2a740d581aa) (w 0xa3c161821e827b 0x3346b7889b07ba 0x2b944b5847d0192 0x89411a8a990a82)) (q (w 0xde401485a50442 0xd6462889db14f2 0x494494894f0efa 0x25b447d88970afe) (w 0x2f1e06a8899199e 0x31ee1de83691f39 0x1dc47b28e0f1c3d 0x33d41f3891299eb))) (q (q (w 0x159c1c48c5111c2 0xef463d89670b9a 0x258c44b8bc706d2 0x333c2bf812501aa) (w 0x4947178f6281ab 0x24cc48288a91306 0x725e3c0d512d2 0x14ac01b891d0496)) (q (w 0x16cc29d85411e6e 0x34945bf88eb0b4a 0xe2c45489831dfe 0x25a45e38369077a) (w 0x3562bf80d5120a 0x12ba548c1151521 0x2cc03c4bc78a32 0x31ee08681448167)))))) (q (q (q (q (q (w 0x25c04c84271b39 0x29a471c8f76999f 0x18c63d869d151a 0x30c4b24cf58786) (w 0x29a46b7810d028e 0x2a3425784ad08ee 0x355e03183c30d3a 0x2f1a70fca9314d1)) (q (w 0x1140a24bc78d3e 0x11cc34e84ac9ccb 0x2b4470f4eff80c6 0x387e031869f14b6) (w 0x2c5c5388b0b08c5 0x1da41e181151522 0x18dc18e4a71851a 0x1a445308a82863b))) (q (q (w 0x3dba530c28d0ed2 0x1734031814703d2 0x15fc7c84a838786 0x1d1c6b7853c9523) (w 0x50c7b6805712ca 0x3d2a585c3c3028a 0xccc15b822104a6 0xa2467a8cc51efe)) (q (w 0xf0c0a481e90142 0x18c5858111021a 0x3541e1857f199e 0x131e2bf84c71522) (w 0x2c92585c3c30289 0x80430084d50146 0x154c27c81490372 0xf0c58580f70222)))) (q (q (q (w 0x3d745b983ff0802 0x3e8c0318fa10b9a 0x3542bf8a91098e 0x2276370889c898f) (w 0x2a0c08681111c3d 0x15fc7c8848712ce 0x39cc44c80d50786 0x2a0c5388e9a9507)) (q (w 0x3541e1857f098e 0x2a0e56d8146898f 0x387a548c0631615 0x4540868111090e) (w 0x3541e1857f1522 0x38e470f4a919156 0x3e44243806318f6 0x2a462638a9095b7))) (q (q (w 0x30c41d983710039 0xc745814b0b8ed2 0x434088801d0142 0xf0c02b805d1616) (w 0xc7614687691156 0xf0c6c1862712b1 0x2a44538831d12d2 0xc7606a857f098e)) (q (w 0x91c75384610a79 0x5141c58ecb008e 0xf0c0318c7b098f 0x35418e8a7186d2) (w 0x70c65440d58afe 0x2a46086886c863b 0x3462585c76f0f15 0x16945a74b17994e))))) (q (q (q (q (w 0x36d2592c4731cea 0xde41bf835b06ba 0x268c11a8a3b18f7 0x26940928161164a) (w 0x3252592c0d5116a 0x211c3eb85af0b9e 0x36e46eb83251b5a 0x23c40e68435085e)) (q (w 0x267c4c788b5164a 0x2b0c4cc80d512de 0x354485857f1f22 0x211e2c9853a8b5f) (w 0x1a3c6e289fd1dad 0xd740158f948d1f 0xdfc324864706b6 0x2b0e11a8e3306f2))) (q (q (w 0x15fc34789a30d16 0x242c2d780d5116a 0x16be06a893901aa 0x1e2c347ce090fcd) (w 0x70c6538b259c1e 0x1ddc1938dd7086a 0x22d425f895f1246 0x2d944af4c95931e)) (q (w 0x267c64a88f11953 0x3544b7890b0b5e 0xf0c45b8ada8b5f 0x16bc5388939161a) (w 0x35606a896f0afe 0x16be3f5832d1979 0x24ea56dcf450719 0x2192586c3fd07ee)))) (q (q (q (w 0x19b264ac263049e 0x318a3c9c7330f26 0x9b433d4c6389fa 0x2b47c64cc58dc2) (w 0x1ff42d787cc999f 0x67437281090ff2 0x3a044d7836106c6 0xff413b89e51dc2)) (q (w 0x67662a8cfc8213 0x3b84740872317a1 0x192a2d7c2770d12 0x1614696472389ba) (w 0x320449d4bd189ba 0x101c4a74cf5928a 0x3d8268cc9671836 0x360e2ea895915fa))) (q (q (w 0x36d601f80410735 0x3aea704c1c31df5 0x1b8462b4e1f8e76 0x1cac55d87990b8e) (w 0x1d9c1cd839f04da 0x39ce183839c98af 0x3a6e127826310ed 0x315a75dc25d0719)) (q (w 0x12145ea8c5781ee 0x3b5e62a886297ab 0x36a2613c277184d 0x1a2433889ff08fe) (w 0xff46ef4da984ee 0x2dfc7b48d609bbf 0x315a77dc77107fa 0x1fba62bca81090a)))))))))) (q (q (q (q (q (w 0x1b9c41c88730a12 0x3e9c77d8cf48a13 0x3e6468c4cf581aa 0x35467a893d0afe) (w 0x3466234864a99eb 0x42277dc5490741 0x4261fe86890b5e 0x251a2d7cf390719)) (q (w 0x25a448280d51bbe 0x360c4c94ddf99ea 0x22a4084899d17aa 0x2dcc2e381251306) (w 0x13746984bd587fa 0x1e242168b7f1cb6 0x266c3cc8bd51bc6 0x1dc41fe891d13c2))) (q (q (w 0x22a44828109133a 0xff462a81251306 0x25a46ef8933120a 0x3542bf8cf5128e) (w 0x25e411483788213 0xf240878a5897ab 0x285c280889a94b3 0x2c4301450194a6)) (q (w 0x2caa219c1d50866 0x38c41404b2b8d0a 0x2fca140c7e70fae 0x18c2634d838792) (w 0x37ac23044c78792 0x285c52982570e76 0x149c29e838f0712 0x387c6cf84629bbf)))) (q (q (q (w 0x164c52c84c706d6 0x139c6ef817b0b8a 0x149c29e853b1b06 0x30f2263c3c90ae6) (w 0x2ce401482fb015a 0x4141bd842d085e 0x264c48a8df10206 0x4161ab83fd0ae6)) (q (w 0x1ccc6f886650f31 0x2272273c35707fa 0xff46f8879904da 0x22763a2838a8ccb) (w 0x2dcc3aa8547186d 0x1dc41fe84e7122a 0x2a02273c8a91306 0x1ce47014a598a4e))) (q (q (w 0x151c39986210cca 0x2dcc07b8a591326 0xd5c3b883fd122a 0x42408284e7133a) (w 0x33d44b480d5128e 0x13743518d00820b 0x10bc56080ad05fe 0x174c1fe8b7f15b2)) (q (w 0xff45b987990baa 0x131c4c98771128e 0x33d44b481051266 0x3e22082c0d50212) (w 0x13d2084c4351b72 0x10bc53280ad05f6 0xd4c29e44c7885a 0x139e2398b4b06a7))))) (q (q (q (q (w 0xd4e239835315c1 0x13d650b8e8f071d 0x98c1c746658792 0x340a52cca5110da) (w 0x32c2634a65864a 0x3762263c029122a 0x30de6c48e0f1e32 0x2ce426383f112bd)) (q (w 0x263c45a837b1b12 0x21b261ec357133e 0x30f44a64cf588ea 0x30f6082896f01aa) (w 0x37646c1c323186d 0x37c66eb8a649bbf 0x376270fc105169d 0x21b2718ce0f064e))) (q (q (w 0x3b4c1b5893f08fa 0x38c4491825f163a 0x263c45a86651216 0x248c6c185049c63) (w 0x22d471883e712be 0x360c4914e31931e 0x37c4485866507ce 0x268c6c48e5b1bb2)) (q (w 0x16b42d388f11c62 0x24e470f85a50b62 0x25344c788b5187a 0x4144cf896f01aa) (w 0x4161968a6481ab 0x1e6a391c4d90e45 0x372a3bdc77b0b96 0x152532c0a9004a)))) (q (q (q (w 0x195261ec7cd0fbe 0x8b43674d838c62 0x385409a4df1846a 0x387e7078f189c2b) (w 0x3caa718c3050cd9 0x212e3f78c6f1096 0x31be1b483bb0711 0x3e0278cc36d10c5)) (q (w 0x9cc6d34eb39d66 0x2fb418b89d89e57 0x1e1a277cbff09de 0x327c3cc4bed8d86) (w 0x73c3f34bff8b42 0x3cde66c8d54993f 0x219270fc3231c3d 0x3ce6479825d0496))) (w 0x944123825710c5 0xf399e72 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,10182728842672787832839),(4,1652839756150652932),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(24,8560176560494236450949),(26,869298094390616118),(41,1188963496839159812),(42,1188972292932182020),(47,972878685119127697),(50,756688309946753156),(51,4787114185115684898169019137499162),(53,3246847650948486168593),(55,1031423832416952477),(57,9445881512852255801520),(70,14942214005766452543494),(74,77378373745326614822183049),(78,5571448186699267104838),(79,100617461989529),(80,95668115996806),(89,918828891447042180),(98,8560230603689764896913),(106,1144037463540572278),(111,129757741809860),(112,1941631),(130,5152044032257279179542126351687710),(131,69825498456095),(132,1582188897309901787517419251802118),(133,10256777044239291965458),(137,534855083523274103454310801542),(142,8188059739),(143,963857191877664914),(144,963870386419859607),(145,963870386419851410),(157,74356944617484283339317401),(158,35666780062882019517390879),(198,549474892626935839),(206,554654266022980890368686759964),(214,7047503000858461880460),(235,1582186419313723367543556622385158),(236,1947304454500553425822304321011718),(237,1947304459941199242945950717706246),(264,3726467505962992566307),(269,819750801170038951),(288,148380726074083316479786083700633338167300),(289,247603725516211175524654956548),(318,10846928735012546469922),(319,10847144907794660253730),(320,250087463944691354689222082566),(329,819750800968704162),(330,1035923583082487970),(331,631419546219453162339865665670),(334,2393542227302386215730607370190868),(354,1153052362061488304),(361,8670816488142069334179),(379,974901),(391,15369732311),(392,1076457628526428294),(398,53330676506655),(410,129207650459804),(418,8707732492637753811089),(425,1040457422500962438),(441,75566940577960761782354100),(451,6936800029964349284516),(461,34088551759894),(465,14497276100),(470,855785096552431766),(474,609136321915757308587025834118),(500,58337681405931764137042073),(520,869298094323638441),(537,3579082729848245305361),(551,19607695101965111362529369257163227140),(553,7248388125),(560,887298196832829572),(561,109412279795844),(562,950348591616016516),(563,1022406185653944452),(568,1876183),(573,1044949476048150661),(576,21878194247),(577,21878325319),(579,15436792007),(587,9076870067985174962342),(589,15839568092),(606,1824016129241759820),(607,824258249222234265),(608,923326993851793540),(611,19607695126727539442308243745109352454),(612,8117414164280441520261),(613,986377388634980484),(614,1058434982672908420),(616,128657491853447),(618,436900846807654432),(626,1148553157863170223),(627,1031443074541592710),(628,9445777915215808602288),(629,1148553159608115375),(631,633896635371543598595938058413),(632,549471593689358362),(634,9371792767341615718526),(639,15089675361768039424006),(640,7084396502201631318080),(641,26642923591),(642,35738087776304),(644,18445188629502782599727259928511102982),(645,184723389906960),(646,1153045214162165920),(649,1153052360249286801),(658,1787978535861379090),(682,609136625549169268745078964393),(683,869298094389772316),(685,999917878962077846),(688,633902377437140877204492886150),(714,9076793500193768792262),(716,6936696434527126569100),(720,69822948237350),(724,3579078226250094084125),(727,554653963791895341261177110624),(740,4353868500592994476102),(747,12913153249393756520478),(748,12913288357932669026334),(749,12913288357382577635358),(758,1008928926708973726),(759,1144037465621479582),(760,1144036915530088606),(787,69823350923296),(790,14905446649199623692322),(797,1053968771944571042),(818,9371792765691542839422),(829,1071984270166769830),(831,15369699543),(839,262472608211071976807793295366),(855,36876296268389996135145517),(861,9408947492308190380210),(871,32947139744651717431099436),(883,1648378493627318318),(884,1648386740300103726),(893,633902377916810274564417790120),(894,1144045712898310318),(896,1941563),(902,974956),(913,468429892825489444),(938,572024229798092847),(941,33249297426088779860983830),(957,572022030372397118),(969,2576158204948905274243567503949862),(974,69826371108926),(975,499958389490360388),(977,1053962173263577112),(982,995348850271780896),(988,1153061708313116862),(989,65289927187904618030112904),(996,247601307516997993676629131268),(997,1751958535203831884),(998,1769933346462285828),(999,222839484047765933886581817348),(1000,1787947744971767812),(1001,1805962143481249796),(1002,1806001730732277836),(1003,14610172612439680614406),(1004,262474119626695481120495026180),(1005,14430085277),(1008,193132549882357630730099539972),(1009,3219725),(1010,14351918195407746891782),(1011,14462598659850004201478),(1012,1769964137351897106),(1013,14794640053176776130566),(1014,1801489334743490578),(1015,15089787958356128956422),(1017,3252501),(1019,3350805),(1021,3252503),(1023,3219739),(1025,3350811),(1026,74356059205296692592320662),(1027,2393517470617405200426043208499204),(1029,3252519),(1031,3350823),(1032,3219755),(1034,3350827),(1035,1967586869847709656661699355344902),(1039,3350833),(1041,1582186424452580546205703156662278),(1042,3350847),(1043,3286111874179291240596150509764612),(1045,3219781),(1046,3252549),(1048,3252551),(1049,2679079),(1051,74356870862036485904154771),(1052,4095654622005155168302),(1053,1783483732595425356),(1054,32040076413534073967443996),(1055,1837518131762454546),(1056,1837526928123871308),(1059,122610245107922),(1060,3285329),(1061,172881056634402428695396883008554774167558),(1062,15053020601789300105250),(1063,1769972933713313868),(1064,3285359),(1065,89070240825423),(1066,3837138964855463813125),(1071,3320801272524366372887),(1072,2875675),(1073,774708206148550700),(1074,756693807639068712),(1075,8523710556),(1078,1144003375592931454),(1079,1026909785281298532),(1082,729668911339962396),(1083,1035916984536039526),(1084,963859390498111574),(1088,810737003167514676),(1098,95668115996730),(1101,864780198695960640),(1102,124806919266468),(1103,7986749469),(1105,38386973792431284972593158),(1123,729666712316706840),(1125,123614620563603778961457156),(1137,108312365498509),(1139,1053962173263609884),(1150,990880988262350980),(1152,118761014403205),(1162,531458844581601302),(1164,127558852845741),(1173,8412471988114417819676),(1175,1013405584475791494),(1183,14765555891),(1185,1013416030708703366),(1192,89070240825402),(1194,106114751643782),(1200,16846094532),(1202,74355727132375418508853392),(1208,217710550695965),(1209,4501537034272000925731),(1210,1416263397510015110796392331513835558891732996),(1211,15906521293),(1212,1787958192546824196),(1213,792721505616273548),(1214,9224480051571094864050),(1216,97318390186118),(1218,609123930057148854766536884358),(1220,9408852909017017884806),(1222,1148524020670529670),(1224,1148522920622030982),(1235,125908847100114),(1236,117657945514073),(1237,3468384250457521315862),(1238,3579060208551909056537),(1239,4058752127206357917737),(1240,8523224525002375504008),(1241,105015240040582),(1242,193133457167108237248782532614),(1243,884795),(1244,1841990940500213764),(1245,4095668132804037279793),(1246,869299743725060230),(1247,1941626),(1248,262470492037476315198321115140),(1249,3691421716),(1250,3959857188),(1251,869292046472691846),(1252,1053968771944571045),(1253,1026915284316102803),(1254,468429893160771625),(1255,486445391383207977),(1256,77378373754336014509670569),(1257,53330676531229),(1258,9445746397716004733073),(1259,53330676531225),(1260,71335257280263116025077900),(1261,3959857172),(1262,55528894382121),(1263,1053963820920447028),(1264,127008962420909),(1265,4501298322049729970221),(1266,463904850171019305),(1267,15906611322),(1268,77378373745326066475729030),(1269,14497235037),(1270,55528894382125),(1271,95118293147793),(1272,29140413947945),(1273,11073396786),(1274,436900846807285789),(1275,77380624392205599041650774),(1276,14832058476),(1277,1810540),(1278,1941725),(1279,4058752127205888016406),(1280,23575750763100529028571140),(1281,617041529609068566),(1282,14765719699),(1283,1108007568621101254),(1284,35667370430758769427669033),(1285,1108007568621101206),(1286,1004372544080232558),(1287,35737349365785),(1288,4685909894469522219040),(1289,9076870067985375895718),(1290,698125016612954162),(1291,103366442524819),(1292,1108004270018969750),(1293,123709555359901),(1294,1044961022195687588),(1295,14497235013),(1296,609131183648982553635815882898),(1297,1067479020399337635),(1298,1580821749363753036),(1299,262470492037476321796196270086),(1300,4686022498754260066359),(1301,9224480051569819533475),(1302,9445804950007913652393),(1303,833265447134036008),(1304,101165338640520),(1305,8412440461270913384512),(1306,97866870866067),(1307,140752589652128),(1308,124809335472324),(1309,56631627382820),(1310,1044958823105216648),(1311,97318120980524),(1312,7121258459103539544200),(1313,631417430230333954716138209414),(1314,10293688548984243838994),(1315,57430765657765662059315344),(1316,20272937941219549022894557490112069655),(1317,1062977070777958596),(1318,8302007716801951219848),(1319,14765744344),(1320,1031427681110368419),(1321,846777897163497635),(1322,869292046204256390),(1323,8560158545546373832840),(1324,76775239001092608731791486),(1325,97318121750662),(1326,869290396399935622),(1327,7010591510957722460310),(1328,69823915515782244624121992),(1329,869295345141883030),(1330,12961048047943951161449623553864441862),(1331,34088551882790),(1332,70125667260751747770007684),(1333,9445881521099196866743),(1334,30240126828564),(1335,70124486700666123354374188),(1336,972878136974057625),(1337,127558718603428),(1338,8412580045369423429668),(1339,8486529200179114410020),(1340,753723),(1341,14497120403),(1342,8188108845),(1343,8523653165),(1344,1040450275608510614),(1345,65288783350142316036235326),(1346,8560118012050081652872),(1347,5192853998051396058752934149816464),(1348,572022031244599351),(1349,846776247694762147),(1350,70126146975197199200444552),(1351,1031425481348817032),(1352,76773541783527192697798782),(1353,8560118009301034098824),(1354,77380661420840771300737158),(1355,1153045214430232729),(1356,15235514584),(1357,87971199107208),(1358,6778748973),(1359,572024229395619902),(1360,8302007697010741919880),(1361,14765719767),(1362,9371810715761507786807),(1363,1031425481885761705),(1364,549474892626976794),(1365,633883637574137179581516587142),(1366,129757943210210),(1367,14094467165),(1368,753715),(1369,4686004451917540245526),(1370,69822948237334),(1371,8818588603513530818696),(1372,9445881511201578803369),(1373,69825297104947),(1374,571991241496346666),(1375,10846928735012479344649),(1376,1040492),(1377,468429890140839942),(1378,59380540940324),(1379,1040449725516931225),(1380,9408947492308324499622),(1381,74356059178275094559613072),(1382,9408879932814141145254),(1383,77078097843478997297979561),(1384,127556637630597),(1385,129758144536745),(1386,129208187396292),(1387,9076852050287862194391),(1388,69823350890544),(1389,69218087569438072414289984),(1390,9076811514592278274246),(1391,1044961022799323269),(1392,15504023716),(1393,1031445275444134093),(1394,10276902592490412856885252),(1395,2555776747748960717202868393869318),(1396,3800484172986323378212),(1397,59380608049188),(1398,64874877435911),(1399,127008962699430),(1400,74356870835014338048475289),(1401,32439150157865),(1402,486445941139406884),(1403,14631002263),(1404,15704875175),(1405,138003474997453),(1406,531457195314110505),(1407,6161744002556537618502),(1408,869294787264872476),(1409,9076653869361651851427),(1410,1153051260939010217),(1411,8707903660214080315556),(1412,66498963705985443453706386),(1413,2056284),(1414,100064081485887),(1415,7932955736791659724953),(1416,486445941273698372),(1417,35738288889881),(1418,17047142519),(1419,12961291461620111534974105408006914054),(1420,129757876101284),(1421,1031448573240443021),(1422,1031427680909017261),(1423,8449478083853298319529),(1424,53330676416541),(1425,74357461157846844609806505),(1426,302086688914657707655447052294),(1427,122610177499282),(1428,35737148137504),(1429,531485236082286662),(1430,1153051260939010159),(1431,77380661164111953577377926),(1432,391847256133091353),(1433,74356833937021490886369432),(1434,454893802491289620),(1435,193135270555792614949463916548),(1436,3691421732),(1437,255045572327589054522597621764),(1438,7248511027),(1439,9261121310098747441318),(1440,869295895300309149),(1441,972885284001063076),(1442,71333560125763489614766213),(1443,17046683756),(1444,7248511035),(1445,972885284269498532),(1446,35738087776288),(1447,17046683740),(1448,6778478637),(1449,15101100189),(1450,1802455),(1451,135804451750084),(1452,531454996156563478),(1453,1941596),(1454,9445800448059164459184),(1455,29140413816857),(1456,869298094323605668),(1457,8188076061),(1458,6510043165),(1459,633902376256405123706953900166),(1460,815249400700100765),(1461,140203236540614),(1462,8560118009301034123417),(1463,860279345967980594),(1464,1751918947952803844),(1465,69826907979838),(1466,101166412513425),(1467,1144045712361414830),(1468,6174449684),(1469,9445602264933326987424),(1470,118209782292633),(1471,1040476),(1472,571992890763812890),(1473,15369781453),(1474,50581092016169),(1475,6174449700),(1476,77379812758017895103594672),(1477,14831493156),(1478,77379812740001847326671024),(1479,11275042856),(1480,1148553160682094782),(1481,684576283438686232),(1482,30240126902313),(1483,631421359829687645951894233222),(1484,2150158271677774314960142758821894),(1485,123159664853081),(1486,1026913077574344741),(1487,292185285143130405016711774231),(1488,7099155351487940967603626408411166),(1489,1076482915011870838),(1490,5571448186699267104850),(1491,14765416581),(1492,1076465322825826422),(1493,391847256132993049),(1494,6789226065828122878088),(1495,1810559),(1496,139650862383168),(1497,9076798002144061104275),(1498,11073413173),(1499,55529028624425),(1500,77378373745322217379725465),(1501,1026915284315185189),(1502,9445881512850846253229),(1503,9445602264933595480097),(1504,1153061707843240112),(1505,139652809195564),(1506,963840145755988026),(1507,972886382505762952),(1508,14362787959),(1509,463904850171043881),(1510,1026915276597567525),(1511,77380661339775979484553399),(1512,2211032740610387058739504409001988),(1513,2555776748051376657561661292544006),(1514,14646953510046995103748),(1515,9445881518899972595902),(1516,1153051262549622895),(1517,1044961020786090153),(1518,29620711947609596695445539),(1519,9408902454662783312048),(1520,391847256133115929),(1521,1153052360450637933),(1522,314468810017979606454432301062),(1523,8043753281628209881224),(1524,9445804952208077758609),(1525,1044961020786090148),(1526,67077390770268),(1527,314473646569893875051563532364),(1528,1153061708850094270),(1529,972878685924491417),(1530,1810491),(1531,14832631872),(1532,103366375415961),(1533,855784546460819582),(1534,1810554),(1535,40878466961410817424006835169797824567),(1536,9445881518899032973502),(1537,7932955736791659724959),(1538,11543478316),(1539,7969822195093433688209),(1540,5719941592802364574673127533150226),(1541,1148545463832068262),(1542,9445881505704087896241),(1543,14497120349),(1544,1153061707440685271),(1545,486445941139087396),(1546,8449410519962276364451),(1547,544750442702754444329750061106),(1548,9408965512754617630815),(1549,69825498636350),(1550,15033270368),(1551,1112518865702125732),(1552,4353823444802960932889),(1553,1787958191875850246),(1554,1071984270166999255),(1555,35667370430758769628995625),(1556,215425142586392244015402713092),(1557,8264871011734195830873),(1558,743153319124181090),(1559,7895936130260004798553),(1560,1040432681274597526),(1561,56631627194404),(1562,1148544911861424294),(1563,1967616584338141079921053411942406),(1564,9408902454662380519569),(1565,9408852908468805566609),(1566,12090512655816893986291716),(1567,16846127320),(1568,117659959255191),(1569,1026943871617933408),(1570,1148547113166889158),(1571,265742617739108393),(1572,9408947490659057287334),(1573,3837170490052855488520),(1574,193135270371347692210505252868),(1575,14610226646838981910546),(1576,8523620381),(1577,128657491853370),(1578,35738289020969),(1579,571993588077150654422592241719),(1580,1053962173263740972),(1581,262457192598933338477446610948),(1582,274836592991787141226437853188),(1583,999917878961684551),(1584,846777897163530403),(1585,33551602663442038795665414),(1586,274853519207653858794623074310),(1587,1053962173263904832),(1588,1053962173263806516),(1589,3837107435809445978117),(1590,3579064689608527872017),(1591,103366375415977),(1592,9224480037823776596131),(1593,463926291654434857),(1594,3763455571901072670726),(1595,572010484828979259),(1596,4990042272649342409390900605296790),(1597,2545889392745257304070),(1598,1053962173263822902),(1599,1008892082800304153),(1600,572010484829003835),(1601,3911115112128344326160),(1602,119688341966159519812812806),(1603,48380189507591),(1604,1144019870683160640),(1605,571992890763616281),(1606,40878588658345829868817308748528033828),(1607,129757876101325),(1608,572022030372134943),(1609,77682560577619534917451926),(1610,8449424029661579591720),(1611,12961250881944414576103134607301459972),(1612,1053962173263708200),(1613,4686022498754260115515),(1614,846777897163530373),(1615,970568567251504534098876243974),(1616,69827176611919),(1617,572024230804463647),(1618,14462679751585358856222),(1619,35738087710761),(1620,139646433239069),(1621,35738087579673),(1622,797194311400996900),(1623,53332220174368),(1624,75566940325728392431321220),(1625,7084396500551491420312),(1626,106115490046133),(1627,48380659310599),(1628,4353900032386247475235),(1629,571992890763747369),(1630,468400752277372933),(1631,3246910701343672049684),(1632,3579091736497542848537),(1633,869298094457921700),(1634,1044962120431427623),(1635,118479416146543790589607942),(1636,9445881521099734106175),(1637,100067638698036),(1638,53330676416537),(1639,436900846807425041),(1640,3246811620502199762961),(1641,3837125451857222836232),(1642,1148524020133961878),(1643,1148524020133961894),(1644,531457195313979417),(1645,35738288906265),(1646,3837377657284981891077),(1647,4501537032622733484067),(1648,1062975419295498403),(1649,980472087565787576298069237766),(1650,3837170491702391414819),(1651,8052374120802385627220989945462790),(1652,1148542164492017842),(1653,425883413369146834369548369936),(1654,100063477383175),(1655,12819243073),(1656,819754649997312054),(1657,53332488683599),(1658,1144022618120274046),(1659,869298644078395420),(1660,3579064697305511960584),(1661,1157550457016320096),(1662,8264992624863697272860),(1663,35736879570961),(1664,554629177676250378731163729936),(1665,628911625031406149845175746576),(1666,3246847647099859902472),(1667,14905257468874591666192),(1668,38387896044061079367925786),(1669,4686022498755333808183),(1670,572022030170857531),(1671,69825297129531),(1672,463906499706937385),(1673,77078245480484181116698814),(1674,5638727773255976118991888419274760),(1675,23576451824956368973144070),(1676,887268507200036900),(1677,8523735147),(1678,4686022466316049661978),(1679,1071984270166646947),(1680,130857387352227),(1681,91302017975112093395134719649205896043386088930279430),(1682,69823350825001),(1683,436884901003075609),(1684,2109588495269298967992738181750792),(1685,386269332112014665571836854288),(1686,250093812170447533423001124868),(1687,1153061708850094302),(1688,4095654622005155168305),(1689,499956736397221924),(1690,2251609940124814520603068091187230),(1691,1346637318593495086),(1692,8117414164280642871441),(1693,481942341511651369),(1694,1076430138118160478),(1695,1153061708313116735),(1696,139653278367836),(1697,139653412601948),(1698,3246910701343672049672),(1699,572010484828954679),(1700,4501537039771236974642),(1701,815249400700108957),(1702,631423775762676315617599103120),(1703,69217681669002059599462444),(1704,869298635421351964),(1705,8265010643660253265948),(1706,166075907614470545595552214958998208872466),(1707,609135718301465285956023296134),(1708,1044961020786155693),(1709,9445602261634590810272),(1710,572024230268117079),(1711,9445602264932588716189),(1712,572024229194113079),(1713,869298644078510108),(1714,77378373727307819138678941),(1715,9408947486809759867078),(1716,127558718521508),(1717,1769944893548969988),(1718,193135270371347694958948777988),(1719,887309743919513732),(1720,262469585527588075253608267780),(1721,9076622342513851834518),(1722,572022031244574771),(1723,3246811622151735681029),(1724,16846094541),(1725,9445881507354026639520),(1726,4685950429615417294919),(1727,454892702778163205),(1728,3173159754944491864068),(1729,1062978720246833316),(1730,19607857361241940465230311890937233412),(1731,3557007379),(1732,53330676473887),(1733,12214820918),(1734,8449581664445704470662),(1735,14094467225),(1736,1031430430157873321),(1737,14765719731),(1738,4990047236500454856520821634154630),(1739,8671001134076987064454),(1740,2495006279381539340220599011246086),(1741,436884902143983641),(1742,104465954168967),(1743,14497235077),(1744,572022031244836955),(1745,7969939296929612742789),(1746,9224480051571229081778),(1747,193135270740314107678650736649),(1748,549710667369599468961834393641),(1749,120960776331460),(1750,980477830959744093445263982598),(1751,103366241173541),(1752,1031415034175504428),(1753,869295345544568996),(1754,4161200135),(1755,7248568412),(1756,1787958191875923974),(1757,436900846807261209),(1758,56826007559522970898808972),(1759,56826007559522971234312325),(1760,14765670469),(1761,2576128490155799620173544684650502),(1762,15369732312),(1763,55529229951005),(1764,486445941139406916),(1765,1582159184632895982664006456360964),(1766,4990002658265853808806547877462162),(1767,302087898541597716672109813766),(1768,1787958191540346886),(1769,29139474292761),(1770,59380608049220),(1771,53330676359185),(1772,2150175605558407404425703686799366),(1773,32071438946931713826949519468323864663),(1774,67076719632417),(1775,2150175605558407404425703686774790),(1776,1783492529762345038),(1777,745501),(1778,794715),(1779,16577659076),(1780,1148549307223376006),(1781,1108004270019068039),(1782,828761848849662109),(1783,95668116070537),(1784,269902968419197943424791945253),(1785,4685936901221664596009),(1786,118781315456457583571812356),(1787,3247018800379179769864),(1788,4353827965996116631574),(1789,77380661339775979484528808),(1790,130857454854279),(1791,99517815881786),(1792,334873742567327676045287082691137768931366),(1793,14497235066),(1794,14093623365),(1795,140204578537530),(1796,123616244075262640916799494),(1797,3579064684110969749512),(1798,29140413898787),(1799,876589),(1800,9445804952208480247977),(1801,75566055071195379098968221),(1802,29319919509874975954878481),(1803,1153061709118496927),(1804,1148544913002471592),(1805,77378373745322217379700889),(1806,56825859922511189674950788),(1807,222852783929048794871435083782),(1808,1040457419144740922),(1809,1108014716520554662),(1810,1031430429688012966),(1811,15772475607),(1812,91882088771732427979923472),(1813,119989614077765957342773252),(1814,468429891147571236),(1815,38386272757603090575892486),(1816,35667370430758769427734575),(1817,55531981414441),(1818,4353900032388126613551),(1819,15369789593),(1820,972878685253345416),(1821,65288746528717261757423752),(1822,3579064711051554848799),(1823,213310356627460),(1824,2804215866271046090756),(1825,9445881521098995540151),(1826,7248191524),(1827,55528894341156),(1828,6778429485),(1829,3726593612799738617862),(1830,53329870954521),(1831,1215534909826863090443087046186440995236978694),(1832,118210789040281),(1833,828762947018973320),(1834,55529028624429),(1835,486445941139087405),(1836,14430126276),(1837,876645),(1838,454892702174224403),(1839,55012803315556163010199704),(1840,531458844850053158),(1841,972880885753086085),(1842,972878684850667655),(1843,69518842829886841382387753),(1844,869298094323679385),(1845,869298094323474579),(1846,8338788606713825362083),(1847,1026919682362613907),(1848,109413689352324),(1849,4353931535042644164655),(1850,14765555865),(1851,117658147291287),(1852,38385793115235575490871302),(1853,8560118009301034107025),(1854,8560118009301034107033),(1855,1761476),(1856,463904850170945558),(1857,7084364974254185283648),(1858,1148555360443310255),(1859,8560158546095726952593),(1860,1044961021390069924),(1861,1373656166504710220),(1862,106115154485405),(1863,9371761233896812986494),(1864,70126146975193350909526149),(1865,1031425481550143621),(1866,74357461130824696754151574),(1867,14765555859),(1868,15235514564),(1869,8486533697737938059366),(1870,8560118009301034123397),(1871,9408668240540568248489),(1872,436897547735506969),(1873,101167217803411),(1874,1107986675685277831),(1875,7785341243557791547526),(1876,950360688593019014),(1877,633902378359595186578265948374),(1878,125348218314781),(1879,1153061708178972880),(1880,69826908110942),(1881,4989928379747691993691319534944390),(1882,1783492529426800718),(1883,4353679326865300594707),(1884,9076870068535265927331),(1885,846776247694762117),(1886,1148555909394112709),(1887,824257699868868660),(1888,1144042962843959422),(1889,680091924392255496),(1890,884819),(1891,15369699538),(1892,534854781291855219797339029640),(1893,828761849185247365),(1894,980477830443131674390876635142),(1895,1112518866104737967),(1896,321263278110278280482591764741350387834930),(1897,815246651317002387),(1898,32439150026777),(1899,51989787646107054133198889),(1900,1062977070777917636),(1901,4353895502396998885398),(1902,463901001544704022),(1903,463901001746030614),(1904,4685936917165052977193),(1905,14646953507848106164230),(1906,314467298934451515572407631878),(1907,6778789965),(1908,56631627194409),(1909,531454995149824019),(1910,688321261383786147337877004296),(1911,1215534909826822495905762681550953246839848964),(1912,69826908110910),(1913,8264713354955475755049),(1914,14832099436),(1915,69822255308815611099938950),(1916,1058473471150669988),(1917,35666521785938191541747750),(1918,55529297059885),(1919,1031443075212583065),(1920,13540261456164526620678),(1921,3246811622151467221009),(1922,3579064689608527888401),(1923,572024230804963375),(1924,14765670599),(1925,140204578537635),(1926,1148547112495489214),(1927,2211045117290069412913860262805508),(1928,1031427680909017251),(1929,1053968771273293926),(1930,1148555359436677303),(1931,8634058123378244501636),(1932,6678527593585029709868),(1933,4353679326865300561939),(1934,128658230165701),(1935,15638167762),(1936,48967251736141598829322302),(1937,3837377660033761067016),(1938,4990042272347110940979743367118998),(1939,572013781484757033),(1940,974940),(1941,193135270740291588581002256393),(1942,396345906414428165),(1943,8486204891529866551321),(1944,1787958191540191236),(1945,579421832369809290518511001762),(1946,17614319690372888063683007298119188484),(1947,11145265876992915432766332541770079370473810108434),(1948,815242252061605928),(1949,8264956591673263145056),(1950,120960373268613),(1951,1053965472738410592),(1952,1053962173935091798),(1953,9445746397715669581984),(1955,1053968221718749341),(1956,1053967671761666148),(1958,9408915964911037284485),(1959,783714856385847430),(1960,35737148063761),(1961,8117364617537714864273),(1962,869290396399902854),(1963,1062975421308838021),(1964,9408947493956786774206),(1965,9445795942808658911377),(1966,531476438982516743),(1967,21103441737545783392751210646271623174),(1968,15952318138319020459727333958613139462),(1971,71333560112247742191992966),(1973,8449617691592382103648),(1974,6789163013784072274065),(1976,7896021708000048857174),(1977,7084364968756828586048),(1978,133711428365661822899751796740),(1980,1947304460244021047703162245545990),(1981,8264956589474239889504),(1982,55617340003333672759754888),(1983,455614226734465457947457683590),(1985,1765480330611736622),(1986,619044375148389519241686073476),(1987,810717756277555232),(1989,14765203589),(1991,3837377668280903606308),(1993,55529297059881),(1994,4021700975135876497412),(1995,15839568025),(1997,74356907728502485467472022),(1998,7969961814929763090585),(1999,6641399877020267585588),(2002,125908578599110),(2003,14429659263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2463300,get4 s2463300 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2463300 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3252591c7691645 0x95c43a4c9584b2 0x9446f64f4591ae 0x50c0868f389e97) (w 0x28f634f8a3c9ec7 0x1a7c52d8e7b0141 0x45c0ab80e29cf7 0x39ec14482b89ecb)) (q (w 0x9fa7b4c69f14b6 0x338a7b7c3d7041e 0x64c0ec4ce3837e 0x3dde614854e83b3) (w 0x1c5264fc1bf193d 0x1acc31d4f818d82 0x2bc63b58af09f13 0xe7a7a5c3c91e95))) (q (q (w 0x72c21a4f8d9ad6 0x3e661ae837a9f23 0x33c27d0c01908c1 0xc4c10d4cf186d2) (w 0xc4e1b58b688437 0x10425b4c3c71681 0x1d84564441187c2 0x2f5e3b08bd69593)) (q (w 0x24527acc7631eb1 0x1f145f4491585ee 0xd61f1803497d3 0x132248cc68d1231) (w 0x1845e344c987ce 0x3e8e2bf8d9e978f 0x3d9263ac04318e9 0x1f045974f6586e2)))) (q (q (q (w 0x2d6617b8b58965f 0xed22aac73b0aa9 0xf0c6a643b58ed2 0x3dfe00a8f7e9a9b) (w 0x1402613c687184d 0x1a446ca45018792 0x382e07f8e0a9b2b 0x1422759cea51d65)) (q (w 0x5e4768450989fa 0x212e679884a82f3 0x309a6a6c7651a99 0x1da46ca4c278eba) (w 0x382e2b48e0a9b2b 0x2f42278c77709e1 0x1d746d44bd189f6 0x10b405681d89b53))) (q (q (w 0x2aec1cf41d9885e 0x16820cac199032a 0x3b461af877d1ede 0x256a7b7cf39071d) (w 0x32c2710c95d1c42 0x2cc27d4c0110036 0x3a526bac7591aea 0x2c8a74ac3bb0ed2)) (q (w 0x203c4394fab8776 0xc1c3568ed10dce 0xd7c2d08abd0f32 0x10c020866e9da3) (w 0x3ebe131838a9f5b 0x289a6aac4dd1aa9 0x16cc3c54fb18b0a 0x3ed62d988389f67))))) (q (q (q (q (w 0x11827dbc2291381 0xcb47c84fb9806e 0x3eee34e8d689f23 0x3be27dec5b30d9d) (w 0x33141cd4ef98c62 0x370a662c1011aea 0x1ce429d4d758d92 0x37e66fc8b309f7f)) (q (w 0x396c6f1835d0481 0x8fc11d837b1582 0x170c64c4fc18456 0x3b8c0738c229f87) (w 0x1d645ff4c239ba2 0x37e60808df897ff 0x175e2eb87e910b1 0x1fa60a98803107d))) (q (q (w 0x20fe35186290cd5 0x194a0cec19d0719 0x1b1c4204ee38dae 0x137441e4fc58d9a) (w 0x2b045bf8e0f1f8f 0x1be1b4806e9f93 0x14fa7e5c5a71f89 0x16144dd4fcd8b86)) (q (w 0x26ee5608b7f09ba 0xdfa7e7c6d70cb5 0xd7c5984fd18442 0x235c1f388f29fa7) (w 0x2a1e5c48a869fab 0x35a25c4c6c91a01 0x129c05f8065005e 0x33027ebc473095a)))) (q (q (q (w 0x9441e94fd98b9a 0x15a62b48a109fb7 0x28461b483bd161d 0x2fba7c7c2351f1d) (w 0x3f76650884f194a 0x231a542c0631509 0x1c727efc0130016 0x1a7c5424fe18d3e)) (q (w 0x11bc7e74a858792 0x2f565ea87d088df 0x3d9a7e7c23906fd 0x3d9e005807104ba) (w 0x28ea7f1c98105e5 0xeec7b44fe58442 0x3fa603080c69fcf 0xb1e1b282c71579))) (q (q (w 0x1922650c7711941 0x3a2c1974feb9a5a 0x1ae03584349d17 0x1e3a108c2cd0421) (w 0x1b343c742cd8d92 0x3fbe4528a269fdb 0x32ba7f8c2630719 0x296c7f44ff383a6)) (q (w 0x1ed42f38de89fd3 0x47a6f4c7bf0f6e 0x29f44834ff58136 0x25fc7f74ff791e6) (w 0x32fe0c88cbe9fdf 0x3ea27fcc19f0279 0x1d227fdc4d10032 0x3f6c1c4463b8c76)))))) (q (q (q (q (q (w 0xfc44a34fdb871a 0xeec4424ffd92b2 0xe1a7ffc3691d4a 0x17621c3c36904a2) (w 0x308c4da500190ba 0x1bb47fd50038fae 0x14542f18f42a00b 0x127c38f4f438f7e)) (q (w 0x30463df8c10a00f 0x37e2804c0610955 0xd6449d4df98ebe 0x26446f4500b86ae) (w 0x14645824de98eca 0x30ee61d8de8960b 0x3a02806c24f1961 0x2d40c1500f8202))) (q (q (w 0x17ac7094187830e 0x276403680a09c27 0x38ae11f8e2aa023 0x17622b0cab90ac1) (w 0x16362a885530b1a 0x404e59c82391b95 0x404a6b3c56f1acd 0x2702809cb390452)) (q (w 0x2f5280ac7750b5a 0x275280bc37b01ce 0x169c3c550198f62 0xde46e8872b1076) (w 0x405e4bc9016a037 0x407641d87751bc1 0x407e2e185bb1e7d 0xae2810c7390a7d)))) (q (q (q (w 0x3c7477150238492 0x409607689c29dc7 0x954813c47317d5 0x16fc2b050298d3e) (w 0x158634f85150af6 0x40ae104858b0f9d 0x1fec2c2885b0bb5 0x49c0858ccf0c06)) (q (w 0xd046df41278162 0xd060d182030126 0x1ef241bc371106d 0x1b546c14dbf8e82) (w 0x14f47a3853a9b07 0x60459386189e8f 0x40be50b8f38a05b 0x10d4195881713ad))) (q (q (w 0x32ac592503183a6 0x162c366883c964b 0x13c453c8ed50f12 0x3eda819ce0f0eee) (w 0x406c07780e70b4e 0x67c65f84d50bfa 0x3bc4ed44d583a6 0x13543eb8ae7202e)) (q (w 0xcac19189d71c1e 0x13562b681d3086a 0x1d8c6978ad71821 0x40042a74ad78bc6) (w 0x2394080856b0fd6 0x4742a74fb791d2 0x4042b587750a3e 0x280208ec8e91a56))))) (q (q (q (q (w 0x4c409a83fb0046 0x10d41958323085e 0x255c4a981010ad6 0x3b147db50019276) (w 0x383c08e84b50d9a 0xc8c216411d90fe 0x474762c3f9096b 0x1dd42ec854e823b)) (q (w 0x16142a74fb78e52 0x1e2c3c48fc50a3e 0x1fac3f7885d1f6e 0x4742df8a369f6f) (w 0x73c49d85f30f22 0x40040dc81c7037e 0x3c7432d411d9792 0x160c12c869b1df2))) (q (q (w 0x1b043658fc51292 0xc8c65587890fde 0x223c4a084350656 0x278a800c777169a) (w 0x278e3bb835f07e2 0x278c448856111b9 0x47608e9001038e 0x2a41fc83fb1369)) (q (w 0x400609a8435085e 0x406e1af83f11661 0x474487891b1222 0xfec809411d95ae) (w 0x10d41958323085e 0x40d6452897f1262 0x3edc27c84fb0aa5 0x10bc65b83fb1f6f)))) (q (q (q (w 0x15ac21a832b0646 0x17cc3c890350202 0x3b1480950359792 0x404e452897f1262) (w 0x3edc445835715d9 0x404c080856b1d8a 0x1e4481a81bf039e 0x37420dfcbc90be6)) (q (w 0x24ea7dbd0170472 0x6fc4a089252066 0x73c80041bf8be6 0xfe41fd82071b96) (w 0x3bc5f083a11672 0xd5c080856b06f6 0x245c487890d1236 0x2f2408e81bf110e))) (q (q (w 0x254c818411d95ae 0x34439941bf92b2 0x10bc1f881be9793 0x278c4ac5001996e) (w 0x400680081d32027 0x24744eb83f11221 0x6fa800d001202f 0x15b448e88a913c6)) (q (w 0x24524f1c11d2002 0x3d42095c42f0256 0xfec66d4f51839e 0x24ec6c58b2499b7) (w 0xc8c1958941111e 0x243c592c947199a 0x1ba208ec11d13c6 0x6fa4f1c4fd1e02))))))) (q (q (q (q (q (q (w 0x6fe1f887bf196e 0x1efc0df81d31ff9 0x6fc4eb9012837f 0x15b480941bf8f7e) (w 0x6fe08e87bf037e 0x4740df87bf202d 0x243c3df8b24837f 0x286a08ec11d037e)) (q (w 0x315a0dfc5270ade 0x3512592c5270ae2 0xee41d74c578322 0x3d5406a4d4586d2) (w 0x85c1d74f0183ee 0x15f40a442178426 0xbe417089b4a003 0x1e241eb818d085a))) (q (q (w 0x162c7e350138eee 0x1674267863a9f8f 0x1e0c2d1459d8bda 0x2e465c880188c77) (w 0xeac146859d0c76 0x2ec24f846d057e 0x3d9408c82030182 0x14ec29f88fd146a)) (q (w 0x24bc7548257048e 0xe2c0b8817b1e9e 0xeec6378e9f1ffe 0x3a343b283690532) (w 0x5ec79e8266925f 0x3cf61c4838b07ce 0x1e043a486b90f79 0xda451a8019074e)))) (q (q (q (w 0x3ba443143a78eca 0x3d3e43b886f10ca 0x3d942ce863b074d 0x11d43b283691e9e) (w 0x11827a7c53f08da 0x14fc31d83a709a2 0x28d41d48c0aa02f 0x80c04784611817)) (q (w 0x3d3c62290170352 0x3c2423a849f08da 0x5c40bd853b0a7e 0x3cf41de8e8d07ce) (w 0x36920b8c369125e 0x16ec7e14da58f02 0x61c0ad84609f87 0x3fec7098203011e))) (q (q (w 0x61c39e8b6a830f 0x14fc784803708da 0x2c2c7fd50179b4a 0x16942dd85c32067) (w 0x3cf41de8e8d202e 0x36940b8838d125e 0x1c6280bc3690eca 0x1ae453b8435063e)) (q (w 0xda43a481871f12 0x11a411081b90eca 0x13447d04187806e 0x11b40c387830f02) (w 0x14fc01b8499093e 0x3cf41de8e8d0a76 0x5c480b838d125e 0x3d94230418786d2))))) (q (q (q (q (w 0xe9c2304f89812e 0x3e24101859d011e 0xef47468765006e 0x5c41c6892f1e7a) (w 0x16ec0b9901706d2 0x2c2c6584fa18b86 0x23c048859d074e 0x5cc2d28765202e)) (q (w 0x3cf40c385c30b76 0x3c92585c92f06d2 0x1d9404d8423034a 0x24144e6891c9e4b) (w 0x20ac422850b0c06 0x192432384db08d6 0x33ec4eb896a908b 0xfbc310884511a2))) (q (q (w 0x1e0469783b70e92 0x974008811f0d06 0x2c2c1d384ab003e 0x5cc2dd85c31f42) (w 0x6e43c881870b4a 0x121c5cd838d0442 0x28c3b2859d02e2 0x24c14a80c30176)) (q (w 0xef47468f250406 0x24bc80b83691e7a 0x1ef44808f4c82e3 0x108c0d48f2508ca) (w 0x14ac39f8765012e 0x344c14a41738a52 0x25aa0c3c765074a 0x244c1d2c94f16a2)))) (q (q (q (w 0x47a480c42f108b 0xf9c75d4b0b834a 0x14fa689c31308c6 0x16ec31d4f258b26) (w 0x170c8024f3d8a52 0x5dc7f14f4d8f7a 0xe3463783a704ce 0x5c009800d142e)) (q (w 0x1e043a486bd0d66 0x643b2852b06d2 0x31c21d3c5c30b76 0xdc73f4c719e16) (w 0x1ef273fc369071a 0x5fc0af81ad035e 0xda43a481710d72 0x1e042dd85bf0eca))) (q (q (w 0x6bc0c383b69f43 0x108c0b9817f15ee 0x5ce3c087650136 0x24020c3c5bb1e99) (w 0x61c1f785990372 0x3e8429881730bda 0x440198e7f0f02 0x1d94746800d04ba)) (q (w 0xe342e185bb0b7e 0x5ce1b4838918de 0x5cc298ca7912a1 0x2d6c35f41738b4a) (w 0x5cc10a82190dda 0x3fec1c685a5074e 0x16ec2df85ed0b86 0x325210ac3690eca)))))) (q (q (q (q (q (w 0x25f42958adb1dae 0x8540378ff1049e 0x3a347fd818707de 0xda41c685c30eca) (w 0x8562dd85bf0bda 0x10d4037832718b1 0x319c3d1817303a6 0x3c2c00c8fc31e7e)) (q (w 0x170c2dd8e8d0f02 0x5ce2df8bf918de 0x28d41db80331f09 0x6a40d781b302fe) (w 0x85404b8423030e 0xda41c6876502e6 0x169473f853082e7 0xe340b9852718e2))) (q (q (w 0x61e1b487650b86 0x5dc35986bd1fc5 0x25f451a874904ce 0x3d9400c81190f02) (w 0x31c40c3800d0026 0xe3463781730a4e 0x170c2dd876506d2 0x244454e895a8233)) (q (w 0xf9c0b9c78b0eee 0x21ba0bbc5a50232 0x3b2a0c3c8770d0a 0x40ca10ac3690776) (w 0x1d941b481770d76 0x5de2e185bb0b4a 0x3a940b982632019 0x4641f385a50716)))) (q (q (q (w 0xda40bb873f0a56 0x1b4432c42198eca 0x8641c28173074f 0x1d0c39f85351ff6) (w 0x170c08c83e702ee 0x1d941b485a50b76 0x265453e891a8233 0x23320bbc7210ea2)) (q (w 0x8664c9891b1a4e 0x15442a784f91f61 0x9b418283b701ee 0xa9c01e83ef0322) (w 0xab421680a70e46 0x1a2c1938b290462 0x169c6538cea8a6b 0x24446558cff0b5a))) (q (q (w 0x266a2ccc8bd123a 0x166429a88d11a4e 0x1ddc7fb42198432 0x383c48f453591f2) (w 0x5cc10c85999cb6 0x5de42281770a6a 0xeec74683691a96 0x5da10cc3bd1736)) (q (w 0xef45cd83bb06d2 0x80c58446b38eca 0x3aec658808f012e 0x8641c286b30626) (w 0x147439f852b0a52 0x4643b28e8d06d2 0x26443de4203877a 0x57c7fd80130d72))))) (q (q (q (q (w 0x37f210cc7650bda 0x56c4e484cb0de2 0xda43a48219099e 0x640af46b38eca) (w 0x1acc35ec7830f02 0x3e240c1818900da 0xc4c6a583e702e2 0x1ace08c853f06d2)) (q (w 0x744638d2710c5 0x31c67787bc8e47 0x17b47fd82190d72 0x5d435e815b0e92) (w 0x302c7a742198eca 0x211429a87230432 0xda41338171071a 0x128424c8f090776))) (q (q (w 0x11d4236849f0d66 0x80c08c853f0a76 0x22f20b8ce8d077a 0x10bc0ce832703a6) (w 0x21141f78535085a 0x47c3a4821d076e 0x5c400b8f0b18e2 0x1acc1dd836902c2)) (q (w 0x14ec23a846d093e 0xef410181190a7e 0x3fea0b8ce8d0eca 0x3c2c3a48e130c72) (w 0x11b40b887651f12 0xda4101853f08ea 0x2d4447c41718232 0x80e57b8180833b)))) (q (q (q (w 0x5c608c8b5502e1 0x1a2c1188d1916a5 0x8664b588fb0d96 0x2ca40dc87bf146d) (w 0x1ddc1dd81191fee 0x14d63658aea843b 0x1ae634586b38462 0xeec10e895b11f2)) (q (w 0x3a340b883bb0432 0x19242348b528433 0x348c614872f046e 0x16142c589730a9e) (w 0x329c6558cff0a3e 0x1e2436186c9107a 0x15ac345877702e6 0x247c47989110ea2))) (q (q (w 0x22f44898887122e 0x3a340b082191236 0x6fc2f983bd0776 0x28ec43b421982e2) (w 0x344c0248ac910de 0x14ac2948cb11ff6 0x15ec2348a1b187e 0x88412e8b5308da)) (q (w 0xda410c83131a96 0x5c60b881190eca 0xe210cc24f08c9 0xe9c2528ffb1636) (w 0x150423e86570eca 0x14a4658847d04c6 0xda43a1873f0a56 0x14fa10ec1190eca)))))))) (q (q (q (q (q (q (q (w 0x46410e84a588e6 0x218c1f78c54843b 0x2c7ff8bfb1132 0xda43c8821d0026) (w 0x3a340b8806f0eca 0x1aec75e874880df 0x1b5c32c421d8a7e 0x14a439f8f1d1ff6)) (q (w 0xda43b28119043a 0x147c23983a68a3f 0x5c40378633049e 0x5c61f38d3880df) (w 0x47a1d3c57b0a75 0xecc293853300be 0x84c63884231322 0x3a941c58017042e))) (q (q (w 0x11b43b2836900de 0xafc73b8f5280bf 0xeac5c8451f8766 0x31c0ba8a350c76) (w 0x147c14682af0b3a 0x15fc250857b0932 0x14ec78f80a10ae2 0x3a7c4978ea91eca)) (q (w 0x11b402f82671f72 0xf9c3b28ea50232 0x1bc1c580370712 0x14ac10e403786d2) (w 0xdc127864d1f72 0x1bc752838b0232 0x86201bc76506d2 0x80c09f405f84c6)))) (q (q (q (w 0x2d4c0bb40c78276 0x99c0178033018e 0x14741c483e71d1a 0x159475485290a4e) (w 0x14fc295805f0a82 0x1d947528119006e 0x31e1b4806f0716 0x31c1098e751441)) (q (w 0xdc29f85270a56 0x1d9408c806f0716 0xfc462a403786d2 0x1bc434040c792b6) (w 0x244c11888fa8233 0x11c732413b92d6 0x5de764814482eb 0x230a101c2990239))) (q (q (w 0x286a10cc8d116a2 0x35d43c4421d8afa 0xabe3b88f911bc6 0x2e621d5d02f1985) (w 0x32bc26b8773033e 0x1e3c3c58dbb0c06 0x333417e8cb71bc6 0x12860e9856d0b62)) (q (w 0x180c3c78d990f15 0x17f40cf8caf196e 0x1cca28fc1d30ada 0x8c07a80d1019e) (w 0x2b3a067c131026a 0x3dfa299c7650d2a 0x383c6f0459d850a 0x130c26786de8c77))))) (q (q (q (q (w 0x1af63658b488c9b 0x1a5436fc7611891 0xf5c18187988e47 0xc5416b48458812) (w 0xebc5ba89909203 0x18fc5e4492f8eca 0x1e2411f822b15ca 0x1ddc4e289db16ca)) (q (w 0x230c4b9c2f706b2 0x68c0c44a2190f6 0xf9c7b380710992 0x6241a08cb28347) (w 0xd0603884c904ba 0x2a9e1b483bb154d 0x20ea567ce990cb1 0x2b6e707878f0b5a))) (q (q (w 0x102c1ec81990f35 0x102e2f38f0c8333 0x1e2c26e883f0d9d 0x17342a9483f8f12) (w 0x1e644dd842c9613 0x26ee3b8874d16e6 0x26ea58dc3f71185 0x146438e4b9187ee)) (q (w 0x2fb63b98bec9733 0x2a2a5fdcc8901a9 0xc246d34a8b86d6 0x9dc7408c270742) (w 0x1bc4613896c9817 0x33642274c498dc2 0x18bc36f444f86be 0x31c6136827712da)))) (q (q (q (w 0x253a644cbfd0a7d 0x30642a94cb186be 0x19ec33c847f0e7a 0x25b462487610d26) (w 0x9b413b83ef12de 0x1d4c1d08b31156a 0x25ba60cc1010ad6 0x1a641d08ab518e2)) (q (w 0x4043a98c1912d6 0x312635c896a9833 0x30666588c19129d 0x1cb43238f950c91) (w 0x1f3441784830aa2 0x3bc1d0826f04ee 0x1a2c11a8b3501ce 0x31c6080856b0ea6))) (q (q (w 0x24f2658cef50a7d 0x27144a74c199832 0x88411d8a6e9a33 0x348e3bb873294df) (w 0x34e636e86d518cd 0x372a685c77d1a15 0x3f4432c4d758052 0x11b478b4d9988e6)) (q (w 0x402c1bc4dbb88ea 0x263480c8be89c27 0x81c62e4be98f86 0x168455e87990196) (w 0x21140148407156a 0x8240668c5a98bb 0x2af41ec87990d5a 0x117a62dc8450052)))))) (q (q (q (q (q (w 0x255422e4e6583ea 0x284620d8a109cef 0x157e297810f0abd 0x1a5634a85551645) (w 0x2702591c59f164d 0x352593c223045e 0x14b42ac8add0bd2 0xdac515452d85ee)) (q (w 0x14f4246855f08c2 0x3c2c2938fa30ae6 0x157c2f4889b1b76 0x3e8c44c8763140e) (w 0x15cc29e846d091a 0x12362d28bb10a4e 0x1e2c3b98de31c9d 0x2c1a515c78f0d96))) (q (q (w 0x161c3994add8c5e 0x137441e863f160f 0xbdc53c8e5b0f12 0xaf25d8c77706b2) (w 0x3462727c0630d2e 0x1a648134e7f846a 0x884116891312d6 0x3e6274cce7f1a32)) (q (w 0x11cc5a94ebd81ce 0x159c33f896696a7 0x1a943994ec98aca 0x2a0451d896c9d97) (w 0x226c769810f0442 0x14f42348fa30626 0x31145fd410f8a4e 0x28ea563c485158e)))) (q (q (q (w 0x2b1c4b6810f0276 0x16ec24684691b76 0x25ac293853b0a7a 0x159c76488c512ce) (w 0xa6444c85650ada 0x43e74c89290be6 0x3692246cbf70a75 0x352c09d4ac78ec2)) (q (w 0x1afa53bca770442 0x2b24755821b0e12 0x1e0431a86f7188a 0x123210dc76118ce) (w 0x1b2c325448d8afe 0x170c2368e7497ef 0x1a2c3658af497f7 0x344c4b5813b1226))) (q (q (w 0xa6444c821b06a6 0xdc29585290e8e 0x3a6449485f301aa 0x123429389670ea2) (w 0x226a10dcbfb0afe 0x1d1c1f383131d76 0x2d6c32c4d138a56 0x25b4774896b00be)) (q (w 0x226473a85a50436 0x344c489852b0e86 0x86e74c8929091a 0x25ac09d868b17ed) (w 0x244c10d846908e6 0x24a414c848d1a26 0x1a2c29a421b9d32 0xf4c037896e891b))))) (q (q (q (q (w 0x19641c586c11582 0x2264624847300be 0x1d1c3a18e991252 0x312614c821b0a56) (w 0x1b2c57a8e050c95 0x4ee16e896b0276 0x1d4c4b780371279 0x1a645564ebb8e9a)) (q (w 0x3062764c6c1155b 0x3b24433896f006e 0x16ec4b38c670c62 0x14fc2b885a50b86) (w 0x3a6449484730a7a 0x1a2c09d4c19918a 0x86c6248c1912d6 0x3814433413b8532))) (q (q (w 0x12648034c198c96 0x1c5a624c53b0a7e 0x212a76bc6930dd6 0x2a7c2b4840903a2) (w 0x29dc2348e5912ce 0x170c2dd8c671dae 0x324444b8c490b4a 0x1b0c36489811d76)) (q (w 0x25bc3e38c190d82 0xdb41e9806f1eca 0x25ac44d868b142e 0x88412f825d0eee) (w 0xc4c6898cb3129e 0x231409d891307ce 0xa6444c810f0436 0x43e2f98e991252)))) (q (q (q (w 0x14430180b10559 0x91c1c6413b83a2 0x2a421a421b86d6 0x71c035828094ef) (w 0x38ac6e7428181da 0x3af43b88c199d6a 0x373e7158dd09a27 0x39664dd83f712b9)) (q (w 0xd6c1bf8a65026d 0xdec21a840107fe 0x29960e380ed1626 0x1efc0dc85a5146d) (w 0x26ec4d2842f0f16 0x3e4c4ae4e998eee 0x3bd64d089371d77 0xfc41af821d1ccd))) (q (q (w 0xdc47e894b0a56 0x2e4436089a50346 0x25744cb87770f12 0x22cc47781bf0626) (w 0x289c1fa8e988347 0x1ddc65387890d92 0x268472d898b1162 0x68c7c88de312ba)) (q (w 0x1ddc4ae41a39dea 0x1694733c78b043b 0x25720d1c1a31d33 0x68c4ce8f1796ca) (w 0x68c35989208347 0x1e220d1c9a10d16 0x338278fc78b1f96 0x1b5c0084a239446))))))) (q (q (q (q (q (q (w 0x38143c54f4d8da2 0x1a2c3b7873f1f1e 0x11cc32c4e059342 0x1e2436082211e9f) (w 0x381639e8e050ede 0xde47a9c35912b9 0x1dbc4df4e059c0a 0x3d944f986549ecb)) (q (w 0x3814484869b0e7a 0x1e047894f6586b2 0x3d944ae4f678f06 0x350e2d28d429ecb) (w 0xb2a7bfc0710311 0xf7c3cc86ad1a6e 0xd7c3b885a104de 0x21da69bc4070eb2))) (q (q (w 0xdea7c2c25d0496 0xd7c0c68b39098e 0x162c0b28d549f13 0x10bc3c4878b01a6) (w 0x1d4c1cf83d9031a 0x5963bb83f106be 0x1bfc3db4d559316 0x1b6c78985e91eb2)) (q (w 0x131a37fc7630da6 0x3d6617b83f11b12 0x4341b88f6d1a99 0x31e41d84f6d8786) (w 0xef41b48017021a 0x1ae474d89a098f3 0x285a7cacf851242 0x91c12b887707d6)))) (q (q (q (w 0x3e861dd803704a2 0x234c250c4a113a5 0xeec7d0838a9f63 0xe2a7e1c3691f43) (w 0xef47d84fcb86d2 0x3ec601b88ef1f96 0x93c4698c7910ed 0x3ec40d184a104c6)) (q (w 0xdc4778fc31212 0x39644d2876512da 0x39644d24fb192da 0x15744cb4fc392da) (w 0x3c727e8c5650ad6 0x3f8e29d853d0b6e 0x1d942bd86bb8d76 0x19643768f1c9fef))) (q (q (w 0xfbc3df86d90f6a 0x71c594842f1242 0x17c1c583bd11a6 0x1d0c39f85290a56) (w 0xda445989091fee 0x23bc3b28fb1133a 0x2a9c4b68fc3006e 0x68c7d089089f63)) (q (w 0xda401b88ef1f62 0x37520d1cfc312da 0x29f44d04dd58d96 0xee450b8f949f43) (w 0x1b2c4904f958346 0xda458f82511342 0x3e544844fb18346 0x3e563bb87891f62))))) (q (q (q (q (w 0x268474d852b074d 0x2d942d286cb133a 0x23bc3bb878b0f12 0x3e541f0892107c6) (w 0xee47e54f958346 0x68e7ca81a31f63 0x92c1278fa11241 0x106452a4f958eee)) (q (w 0x25727d0c45f08b2 0x1f144ce41a38346 0x14fc2d286bc9f87 0x26844908fb912ba) (w 0x3a6c7c2874706d6 0x22cc50b838f0712 0x3f2e3b187b49f0b 0x3fde0f987c508bd))) (q (q (w 0x3ffe490821d14f9 0x3ffa802c9b712b9 0x3042803cf8507c2 0x1ee24c4cf431312) (w 0x1bb435f8b971202 0x3f8c39b87350da2 0x93c295853b0d76 0x22cc6c683831d36)) (q (w 0xe0e3e28f8507c2 0x3c4c786843900e5 0x16f42db86050c22 0x177c78940738f8a) (w 0x2fa44ea86d70da2 0x1f14459843b131a 0x18342f38e768c0b 0x1c1c30d46118f8a)))) (q (q (q (w 0x1ee437a894308ba 0x22cc03986050c22 0x1ce7c283830f8a 0x146c4c68c0d08b9) (w 0x26821c1c7c50c3a 0x1ce4ce900700e6 0x2cc466c8e0f1fb9 0xd7c5bf85b30b56)) (q (w 0x269420387530eee 0x25740d1894b00e6 0xf8449083e311de 0xf8c4778b631f0a) (w 0x1ce7c2895d0eee 0xf8c28dcf1711dd 0x16cc5bf46059f0a 0x2af442282c91072))) (q (q (w 0x2dcc2e987770f32 0x2484203875306be 0x25741f188ef07c2 0x18460d1894b1f0a) (w 0x117420e8def0291 0x16041c185e712aa 0x18144ce87c503f2 0x2694459807311a6)) (q (w 0x178c1c145818c22 0xb240a78d348707 0x21141ec8b730f32 0x101c3bb8abd0332) (w 0x265c2bb8383134a 0x26740fc87530b02 0x22cc03988d30c0a 0xf8449083e311de)))))) (q (q (q (q (q (w 0x25740d1894b06be 0x71478140739f0a 0xe0e203895c8593 0x26244d281a31296) (w 0xf1c469856b132e 0x3ed22c0c8b300e6 0x1e646f1878b0d5a 0x1d4c2d08273157a)) (q (w 0x24244ae860586be 0x16040df88ef078a 0x8744598989134a 0xf1c469856b132e) (w 0x160603981a31296 0x242430281bf11dd 0x1cc0d1894b078a 0x26920dfc95d043a))) (q (q (w 0x22cc0df86119312 0x6fc2038610837f 0x68c4a588b312ba 0x2cc41af895c837f) (w 0x15ec7d2461187de 0x102c78946bb8a2a 0x290c4aa85b90b82 0x22cc1f181f308b6)) (q (w 0x6fc4cb86110f8a 0x252c03983c711a6 0x21742c6440b8346 0x23ba2c6c7eb18ea) (w 0x40448482c90816 0x234c2c081bf132e 0x252c03983c5078e 0x100c202858d0346)))) (q (q (q (w 0x1d4c4c588b11fa6 0x265c08085810be6 0x1cc1e388d3037e 0x25744d281a31296) (w 0x102c55a895c8817 0x234c0df89970202 0x68c4a58073078e 0x102e3609004837f)) (q (w 0x16060df851b1339 0x357c179831513b1 0x13142058075068e 0x16022c6c58107c6) (w 0x26742e689970fb6 0x18022dcc9a5037e 0x17062838711177e 0x1d4c2dc838316e5))) (q (q (w 0xe0e4d281a31296 0x16944d0847901bd 0x24243bb878b0d72 0x16e62058073078a) (w 0x1c6c2e0c5c70b81 0x110418b87b9058a 0xd1c2c689d905e6 0x25742dc892100ea)) (q (w 0x13142c083e30706 0x234c0df899d0ada 0xe0e2058073078e 0x357c1c68f9505ad) (w 0x17b435f809b03be 0x1ed47e587370e76 0xf8c20581bf1e1a 0x3c4c3768f6712ba))))) (q (q (q (q (w 0x146438d42d78706 0x1bb416b843f131a 0xe0c20588b31e26 0x3c7c49042d780e6) (w 0x107405190110fde 0x22c421f898d083e 0x25743bb898b1166 0x1c6c2e087b88707)) (q (w 0x116c52e86f50e2e 0x5642f58f3c8b03 0x133c1c1858112aa 0xf8c20588b305ae) (w 0x15b44ae8afd19b2 0xf1c46981bf133a 0x252c3a983c51212 0x156a0acc0730346))) (q (q (w 0x1c5c38d84930946 0x255450a81b685af 0x1ddc45982d7089a 0x6dc21f82d6836f) (w 0x3dc4cb85c70dc2 0x2ad463b8b730f32 0x26740ac89a5080e 0x102c0398753037e)) (q (w 0x1ddc0d1894b06be 0x6fc4ce851b12ba 0x1b2c1188af482b3 0x180c0e887ee836f) (w 0x174428488390b5a 0xb5e37388730b96 0x1e1a1c1c77d1451 0xf7a205c7750b4e)))) (q (q (q (w 0x1aa435687330fd2 0x1e6407c85cb05ae 0x101c55a8c770706 0xd7c66c8afd16ca) (w 0x1f044d2877112ba 0x6fc4ce856d02b2 0xf1446989090ea6 0x262c4588073078e)) (q (w 0x28d2039c1a31296 0x35544ae415986da 0x25b40d1894b037f 0xfbc1cf407380e6) (w 0x27c42fc8ab08347 0xf7e03989371652 0x1bfc4b98f971341 0x27bc7b3899112ba))) (q (q (w 0x24dc45988b117f6 0x24241ef892100e6 0x252c2b688d316fa 0xf7e2b38997037e) (w 0xc9408483f512b9 0x23bc59081cd13a6 0x24dc4c588b107be 0x234c5be890900e6)) (q (w 0x265c0df894b0ada 0x9464b43df8ace 0x10bc21a819b0152 0xdfc0e98131026e) (w 0x2002249c37b06b6 0x3440a980f30fe6 0x1a94353873307ba 0x16b42d382e50d9e))))))))) (q (q (q (q (q (q (q (q (w 0x1ddc3c5878912e6 0x49417b898b1162 0xa41ac851b02c2 0x1cc49b89db138a) (w 0x128e21783f505cb 0x257425181c305c9 0x1ccc352862c85cb 0x3443bb878912e6)) (q (w 0x2343f980f3000e 0x70c0ea83f31d9a 0xa41728435085a 0x25741ac89db138a) (w 0x24dc17b898b1162 0x146c0b0812500e6 0x1a945e886ce85cb 0x4d409385470e66))) (q (q (w 0x169c8018ccf0152 0x135453c87890b5a 0x25741ac8cab0eee 0x10bc21a80ef05fa) (w 0x234c0e98ebd0926 0x22c44d283df05ca 0x1cc49b82f71316 0x228c4ae4127837e)) (q (w 0x1cc49b88b11316 0x375c58b4127824e 0x1cc7268936837f 0xf7e2bf8d6885cb) (w 0x1f041a383e50b01 0x2424579895c8947 0x128c2c08921069a 0x25b403989371166)))) (q (q (q (w 0x3cdc3c444d5824e 0x8744a5900b12ba 0x262c26a83ef0836 0x23bc093896d05ee) (w 0x135603989371d7a 0x3f3a284c30f132d 0x3edc31d451b81de 0x1a8c6ae85088b1b)) (q (w 0x1dc4560858d0d9e 0x22c426a8509934a 0x169403989371316 0x15b473385a70b5a) (w 0x13564d08f1711a6 0x257449087770b19 0x24dc4c588b107ca 0xd641ee45b980e6))) (q (q (w 0x13543e085088b83 0x16b42d2898b1162 0x24dc2dc8e670b4e 0x23bc4d088d300e6) (w 0x1356093896d1e2e 0x1b644908fb715b5 0x399c2d384d50d82 0x1cc49b898b1162)) (q (w 0x252a26ac8d31342 0x306c768899716fa 0xfbc14b821d134a 0xbdc459845d12ba) (w 0xa640f58073126e 0x49c4b683cb069a 0x169c68d8838852f 0x35745bf83090b5a))))) (q (q (q (q (w 0x3be2284c771153e 0x2df47a3894b176a 0x14244cb85270ae6 0x24dc14b87c1134a) (w 0x49c4b6869b00e6 0xd144c68d5e852f 0x1e2449082210d82 0xd643bb8af306f2)) (q (w 0x24dc45987c112ba 0x15cc29d434580e6 0x14244cb85b98a4e 0x399c2d28345134a) (w 0x13540f582971212 0x23bc4d0812712da 0xa1481142979e2e 0x135602b8e90868b))) (q (q (w 0x9ae175803304d5 0x25ec050857f1c75 0x295c7aa845504d6 0x18c34f82c11526) (w 0xd3414b863d00e6 0x22cc093896d077e 0x664632879884d7 0x262c45883d7108a)) (q (w 0x26f405183ef05ee 0x1cc49b83591166 0x106c4d2895d0efa 0x9ae093896d04d6) (w 0x1a7c38e86fd1609 0x24da175c5190126 0x1cc13588d31e5e 0x257477e89208a13)))) (q (q (q (w 0x1cc49b88b31556 0xb9446945f9877e 0x17e428442e584d6 0x1426093896d052e) (w 0x23bc11d83e51241 0x25741ac82e506f2 0x1cc49b850908be 0x25b41df834d052e)) (q (w 0x3af460c42e5824e 0x1f0468989a48a13 0x22c413588d305ca 0x1cc49b82971316) (w 0x3b42135c12712da 0x26943b8895d080e 0x49c4b682f70f82 0x24dc135894b0532))) (q (q (w 0xf947ff42e580e6 0x25b41a682971c36 0x3c5c47782e5024e 0x396c80a8e66824f) (w 0x8ac07387d11d6a 0x234c1bc837b047e 0xa5c4c588b1024e 0x252c039893706ae)) (q (w 0x2cf44f8412784d6 0xb9611a8e4684d7 0xa5c0938ebb1211 0x3eea093c073126e) (w 0x15e43dd42978afe 0x1846715883a8bf3 0x18ee03183cb0581 0x17443b89911605)))))) (q (q (q (q (q (w 0x1d941e188b300ae 0x1bf62bf8efe8d7f 0xfd41f9868f14f1 0x1afc1b88d4c8d1f) (w 0x14dc0a446bf80ba 0x1bfe3be8c5a8a6f 0x30ea388c77d18b9 0x3f0a3ddcde903e2)) (q (w 0x3d4c49b47db824e 0x17947e847e980e6 0x1dac093899d0236 0x21ce469856b132e) (w 0x1cc49b87e906f5 0x13c47e387888fd3 0x2574707877714f2 0x262c49087e901da))) (q (q (w 0x1cc49b88d3024e 0x21de0f98d648fd3 0xcfc43b8ed511dd 0x49c4ce87db0fd2) (w 0x2574039893711a6 0x3b42b088ee8fb7 0x234c45987bf06f6 0x26745c889a506b2)) (q (w 0x25b40398937024e 0x26fc61c45618fb6 0x39644d28de9069e 0x26744598f650d36) (w 0x1f6e0398937024e 0x8fc4e085ab16f1 0x3af41bd837f06b6 0x1fa607686c30d92)))) (q (q (q (w 0x24222b0c56112b9 0xd1c43b48a39dea 0x24dc4ae8af31242 0x1f142b0890900e6) (w 0x257243bc127133a 0x250e47789019daa 0x1cc49b88d310ee 0x329c65587d690ef)) (q (w 0x25b46118cff12ba 0x234c4c588b110ee 0x1cc49b85611212 0x26743e28a368ac3) (w 0x1a0c72b4877824e 0x1b4c38e89a11242 0xf4452a86c10da2 0x29ac30385e7172e))) (q (q (w 0x3d9c78986ed1e1a 0x24dc45985bd0b6e 0x26743e2856100e6 0x7cc4a14989824e) (w 0x24dc469898910ee 0x250e093899d00e6 0x252c56b8b31132d 0x250c1f7841b2016)) (q (w 0x1f14039893711a6 0x250e6a18127133a 0x1cc49b890111a5 0x250c43b81f311de) (w 0xde243bc127133a 0x262c480c3591762 0x5840398937024e 0x8743ed494392ba))))) (q (q (q (q (w 0xf3c1ea89431342 0x1cc43b896d0ac2 0x1f6c395837a843b 0x25b42b083cf07aa) (w 0x87447780ed10ee 0x1f6e039893711a6 0xbf43988ff90501 0x15ac507837b1626)) (q (w 0x2a1a140c0ed05ee 0x296c28a869f05d6 0x2b5c4d28a6510e6 0x15841e783d51166) (w 0x149c093899d0ade 0x1f6c4d08281132e 0x21dc4b6821d11de 0x262c039893711a6))) (q (q (w 0x3f041bf42819162 0xa043df89a501da 0x87447787db1342 0x49c4ce898b1162) (w 0xf5414c893711a6 0x876039856110ee 0x1bb434d86d10e2d 0x24244d087bf069e)) (q (w 0x49c4ce8c5513da 0x2702140c073126e 0x3a4515822b0b66 0x378c4e18b3901e2) (w 0x1b2c13542eb9cb6 0x1bb4664828084d7 0x7dc2868d7b1e26 0x15f47b287bf1bd2)))) (q (q (q (w 0x22cc6aa894b0eca 0xd6410e8127133a 0x26944ae8073126e 0x3bf44d042819cb2) (w 0x257403989370502 0x18f403988a28503 0x2df42438a3c87ab 0xf540318d551296)) (q (w 0x49c4ce857d12ba 0x2a3c49043d5843a 0x35544a583c30502 0x8744ae83d51342) (w 0x1afc5c889a48503 0x8746aa894b0502 0x1eec4d2428192ba 0x22cc45888ef1ebe))) (q (q (w 0x494093899d1316 0xa044848e05043a 0x35544a58073126e 0x59c08443d592ba) (w 0x329c4ed818d07aa 0x1ddc1ac898b1162 0x24dc140890912ba 0x257453c85a500e6)) (q (w 0x874093899d0afa 0x1f1474c8a9680e7 0x2674039896d03f2 0xb6a039c21d024e) (w 0x26444a41278036 0x2a0a10ec097011e 0xa0602280470afa 0x721eacc1b0039))))))) (q (q (q (q (q (q (w 0x109c6b380371e42 0x3a941f783b91136 0x11c0098cf1076e 0x12c02480150016) (w 0x15864488099012e 0x33341f98ccf2005 0x16341ac818d13ae 0x1afe3bb88a10076)) (q (w 0xd1c35082db05dd 0x1afc44c83e50d9e 0x218c36084dd0b4e 0x16343c4878b0a12) (w 0x171c726822110ea 0x3f7c2b1801d06f2 0x394429385650ade 0x2c02380131432))) (q (q (w 0x12c450803b002a 0xd643bb88910132 0x142610e8561111a 0x634653810910e9) (w 0x4c0a081b903da 0xec00a800b008e 0x15861ac80451142 0x158235fc5a51b89)) (q (w 0xa022b0c57d0eee 0x22141e183ad07de 0x11c6b9888d0ac2 0xa0610e80491122) (w 0x329c51380d11d95 0x228401d8dd7037e 0xd640c6837b05ee 0xadc67783ac837f)))) (q (q (q (w 0x169c0df88850786 0x1e243c5822109ba 0x4c140801d138a 0x1ddc02280150016) (w 0x11c6b9888d043a 0x345a0dfc0491122 0x22ba140c8a10076 0x22842f98bb116a6)) (q (w 0x5410e8ed510ea 0xaea2b0c00b0026 0x74666831f0d3e 0x271444282210ac2) (w 0x2c02480450502 0x87400a8fdf0026 0x1bc58988748503 0xedc75283ef084e))) (q (q (w 0x3f7c140888d19e2 0x11c0098429037e 0x25c02480150016 0x3a92037c8910132) (w 0x22440058cf10772 0x169460b8874837f 0x3f7c1bd8b7f01da 0x10dc20d83c1116e)) (q (w 0xedc75283ef0882 0x5400580470026 0xd643bb88910092 0x1bc44c81bf111a) (w 0x12944574281843a 0x1e2c2b0c2350b4a 0x22441df8885138a 0x1eee3a3821d0eee))))) (q (q (q (q (w 0xf640cc902b1389 0x3b407780e707ae 0x547ef837b16fe 0xd6417b87770076) (w 0x2a7c0fc88aa8fb7 0x21ce0228047027e 0x2c00981f907a9 0x15f445543d5802a)) (q (w 0x1f6c1ea81471836 0x22dc4538045008e 0x1eec1d683ef0836 0x224402480470502) (w 0x22640df888d0a12 0x1342037c21d00de 0xb7c62d41bf8a52 0xdec55e842d138a))) (q (q (w 0x1d341fb877d0076 0x223476a8fde8503 0x87400a83b90782 0x2d7c7ef42df9122) (w 0x21cc10e8359002a 0x22dc3be876b114e 0xfbc10e806f0eca 0x11c02482df075a)) (q (w 0x29fc44443d59122 0x1bc3b288b71b66 0x15ec5ab45099122 0x28ec45585a508d2) (w 0x22dc3be8b630f16 0x1da4039821d0eca 0x22bc28482211122 0x21d403783d5111a)))) (q (q (q (w 0x14260058013002a 0x1b8438b864f0715 0x1694360853f0f32 0x10f421c878b0f12) (w 0x1df43a58739196a 0xfbc10e8765116e 0x22440238049075a 0xf54446806f0e76)) (q (w 0x5443a850905be 0x2dfa16fc00b0026 0x22141ac83790ac2 0x1ce41dc83bf111a) (w 0x1bc3b288b7043a 0x3f2444443d59122 0x22847fb83470873 0x2a7c45585d302c2))) (q (q (w 0x1d2c5b9876b114e 0xf541d683ef05be 0x22dc3be80470092 0x2244037821d0eca) (w 0x14241f284388a13 0xfbc5b98a9f0ba6 0xb7c0b083d5075a 0x1d2c02488a1008e)) (q (w 0x22dc3be876b114e 0x874448806f0eca 0x226c1ac828085bf 0x54009800b05be) (w 0x1bc3b288b7043a 0x15ec50d42819122 0xef47ef8b1310ea 0x32044558281111a)))))) (q (q (q (q (q (w 0xfdc3b588a70e72 0x54009800b1136 0xb7c2138d9d116e 0x8740378765012e) (w 0x5d2037c8910132 0x11c52642818792 0x5d216fc565008a 0x1bc2b28391079a)) (q (w 0x3bfc45742df85be 0x5040f6887505d6 0x4c44682df0532 0xec00a800b008e) (w 0x1bc02580451142 0xfc444a42df8aca 0x26404b808f085e 0xf1c44d81b900de))) (q (q (w 0x159416f814102ea 0x4c00a8045008e 0xe0c44a42df8016 0x1d8c2e383cd916e) (w 0x30bc50c83d58ab6 0x2c023801305be 0x25c047804b002a 0x159403787530132)) (q (w 0x17bc2c985b885bf 0x109e50c855b0ec6 0x746158567114e 0x11c009856505be) (w 0x25c02580150016 0x12c023842685bf 0x32c2a74427812e 0x142629488468873)))) (q (q (q (w 0x7ac44d8f591129 0x25c04788a10076 0x2c009801d0132 0x1140238141002a) (w 0x1bc446835706f2 0x55436080668ac3 0x2d942d889710b9e 0x36e4431880113ea)) (q (w 0x111c226888513e2 0x8046c385a90796 0xde4110856110ea 0x25c04788a10076) (w 0x540058013003a 0x22341ab8427114e 0x6e40ba806f05be 0xdec02280470282))) (q (q (w 0x19e037888d06ae 0x22ca213cb291111 0x2c744578a3b0232 0x12c024838d0442) (w 0x1d1c39c842707ce 0x2a642a0853b08d2 0x344444a4119910a 0x16ec2688ac900e6)) (q (w 0x35410081190b86 0x22141e381b91136 0x19c14081750282 0x5400580470026) (w 0x23c0258049008a 0x1bc3a98099012e 0x153c28e853a80cf 0x1d4c08081310bee))))) (q (q (q (q (w 0xf3208cc5a500de 0x25c0478a190ec6 0x156c2e3806f0132 0x1eda0bac04b008e) (w 0x2ad444c886d0f82 0x2c009895107e2 0x17b41f7806f002a 0x5d44538101012e)) (q (w 0x1bc0338fdf0ea6 0xa062d28a4f002a 0x3d21e6c5a5187d 0x8c3e987f50b62) (w 0xd841b185f7026a 0xec5988cc117c2 0x74453806f0202 0x109e00a800b0026))) (q (q (w 0xf342138fbf0501 0x16940ba88a70232 0x3f7c0058013003a 0x1d4c16f801500ce) (w 0x9dc442406780de 0x1d841c48073078a 0x21d208cc06f0e76 0x4c1f1895116ca)) (q (w 0x35fa0bac0150016 0x8c3e8428181de 0x7444108131026a 0x228401d8bd30826) (w 0x19c53c821c879b 0x22dc6a3895080cf 0x5400580130f02 0x3f3443a442780de)))) (q (q (q (w 0x25442688b6508da 0x5400580130f06 0x19a41d0444d8e7e 0x153c24b873100e6) (w 0x35742e68b090dc2 0x1dbc213844d116e 0x404024873d0e6a 0x1a5c442442780de)) (q (w 0x22cc63a8dfd1e0a 0xe846ae86690dc2 0x103420787310e52 0x17347ec8b090a9e) (w 0x3c92226c06f0202 0x1ef46fe85ed093e 0x125e3788761012e 0x127e1f780671166))) (q (q (w 0xb6562802d0c89 0x30f2268c1d11c29 0xec65f8c570046 0x22640ba8d908ab7) (w 0x19240e9888d115e 0x9c0988a6d02eb 0x1bc16f8023004a 0xa401581748ac3)) (q (w 0x1584099813501de 0x2214268855b104e 0x127c330827704f2 0x113443685430aa6) (w 0x4c00e8067084e 0x1cb428e80150016 0x4041d083050a42 0x1d4c16f87311662)))))))) (q (q (q (q (q (q (w 0x35b402a417580de 0x377409881350046 0x228401d87e50fba 0x156182806f05be) (w 0x35c224bc49700cd 0x22bc3cf864509ba 0x1d6c29f846908e6 0x1cb428e88a10076)) (q (w 0x12940c3449f8b4a 0x125c0398279093e 0x8c05586030b4a 0x1540e88131026a) (w 0xfbc0ba85cf0a8a 0x1ca42908b310742 0x4042a1851d0e62 0x19c213844d10da))) (q (q (w 0x540058013003a 0x156037875305be 0x2234712811d1135 0x11cc1d08bdb06ae) (w 0x1a240c38661110a 0x5400580130d06 0x1bc3a983910092 0x1c2453941758cba)) (q (w 0x369c64a8737183e 0xc2444687bd0f72 0xe844ff83570dc2 0x21b403787531142) (w 0xfbc00a800b0026 0x143c0df418788e6 0x169406f853f0da2 0x12ac0e880ab0c06)))) (q (q (q (w 0x22142b0869d1402 0x61c182866704ee 0x12c02288a108e6 0x153c2e785c7084e) (w 0x21b402a89ad02ea 0x2c009801d089a 0x1d4c16f810100ce 0x61e00a8fdf00de)) (q (w 0x40843db87030f79 0x6fe02580450956 0x6fc23487850c89 0x2ac30185a50d3e) (w 0xe4c500873303a2 0xfbc03788a1060a 0x29da0dfc8850c46 0xc2441383cd193e))) (q (q (w 0xd841b1835f1ad6 0x15840df83a113fe 0x22bc6058623110a 0x228401d8175030e) (w 0x26b4213844d10da 0x1542a785cf0b8e 0xb7c7ef810100ce 0x4c00e806f0ea6)) (q (w 0x1ef20c3c0150016 0x61c45987610de2 0x109c226886d07de 0x19c02a854f0b8e) (w 0x1d4c16f8fdf0202 0x2c009801d00de 0x22847954187802a 0x30d445941bf80de))))) (q (q (q (q (w 0x1bc025804904f6 0x120c419827e8727 0x180c2d880ce879b 0x1f4c0e880ab0fea) (w 0xf340ba8561104e 0xd8c0df88850726 0xe6c395872f06c2 0xec0c38b3117c2)) (q (w 0x173c4d6844d10da 0x3f7c08080550a9e 0x74037875305be 0x2ae00a800b0026) (w 0x5d60378ab11661 0xc146ee877717a5 0xec0ba8ab10742 0x1bc08087531142))) (q (q (w 0x74c2fb81d10b9e 0xc1413b8c748077 0x4043a98b310742 0x2ac01d813482eb) (w 0x113408080550a9e 0x1d4c16f801d1fbe 0x54005801300de 0x229c2b880668077)) (q (w 0x15fc033403b8076 0x2a4154403b8076 0xf546f54055854e 0x12c02385270ade) (w 0x25c01d806f0ea6 0xea033c08f0132 0xf1c80040ab874e 0x2b34459418783f2)))) (q (q (q (w 0x2cc41f7804b0092 0x11401d81871fbe 0x229c037835f002a 0x1694055404b80ce) (w 0x147410e87770f16 0x61c7ef81010a9e 0x1d4c00a80450076 0x19c45382df00de)) (q (w 0x17642d98a24837f 0x33647078de30f16 0x222443a8ab50eee 0x4c1f083e312a2) (w 0x1bc45080150016 0x290458f859885bf 0x2ac442884f0e8e 0x16942d9827710b2))) (q (q (w 0x378c3c5804b0bb2 0x1ddc66c83a110da 0x2c009835f156a 0x6fc16f80491142) (w 0x3f7c03388a70202 0x17cc00a8045030e 0x225403787530076 0x21d404b808f0132)) (q (w 0x22640058013002a 0x4643e187b68093 0xe84436878307de 0xd7c55a815f1662) (w 0x16fc0f98183043a 0x6fc2e382df0092 0x17cc3a9800b0026 0x22640c38fdf0202)))))) (q (q (w 0x54022803b012e 0x12603388a700de 0x26404b901b1129 0x12403388a7011e) (w 0x2d344a8404b80de 0x21f42be81410372 0x11c00980490096 0x1bc02280150016)) (w 0x498076 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10182728842672787832839),(4,1652839756150652932),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(22,3984965150914137309189),(24,8560176560494236450949),(26,869294795788623926),(27,140200014946461),(29,1835143),(36,1482887),(41,1188963496839159812),(42,468396903785332753),(47,8449559144797226287238),(50,756688309946753156),(53,3246919708542524096529),(55,1105974),(57,1884262),(70,14942214005766452543494),(74,77378373745326614822183049),(78,5571448186699267104838),(79,100617461989529),(80,95668115996806),(89,918828891447042180),(98,8560230603689764896913),(99,8412165693312111845417),(103,45860840600734714319764530182872047638),(106,1144037463540572278),(111,129757741809860),(112,1941631),(130,5152044032257279179542126351687710),(131,69825498456095),(132,1582188897309901787517419251802118),(133,10256777044239291965458),(135,864777446627999785),(137,534855083523274103454310801542),(142,77075736389987489166983193),(143,963857191877664914),(144,963870386419859607),(145,963870386419851410),(147,1053962173263757483),(149,3283813213184631152665),(157,257520848017082000808675057681),(158,35666780062882019517390879),(172,99516138307731),(178,42885316042807),(184,8117382639083251277969),(185,15302230108),(186,215423027298321378131719692304),(187,65289890294415920385376392),(188,39216708723984610932953954258514305074),(198,549474892626935839),(202,4686004453566807531547),(204,4686022498751911182367),(206,92365755097128),(209,860252403705200662),(214,7047503000858461880460),(219,468429892758118441),(235,1582186419313723367543556622385158),(236,1947346554134476421414485649195014),(237,1947304459941199242945950717706246),(257,9408659227293394673689),(264,49515893028487522547644576202355933219),(266,100617462030469),(267,9076653869361651818659),(268,125354526482456),(269,103366241099939),(288,148380726074083316479786083700633338167300),(289,247603725516211175524654956548),(309,454914143456436265),(318,10846928735012546469922),(319,10847144907794660253730),(320,454892702778204165),(329,819750800968704162),(330,1035923583082487970),(331,125905424122009),(334,2393542227302386215730607370190868),(343,2576128493480345574573078026100742),(354,1153052362061488304),(355,571991241496305699),(356,3246811620502199779345),(358,6778749005),(361,8670816488142069334179),(363,172881887584466242222178526801201249591302),(370,55528894341161),(373,30528254885072004599488518),(379,974901),(391,15369732311),(392,1076457628526428294),(393,99517413482653),(398,53330676506655),(410,129207650459804),(416,4543804502870635874805705927229573),(418,70126146975197199670255779),(425,1040457422500962438),(441,75566940577960761782354100),(449,572022030170808375),(451,846777347407716521),(461,34088551759894),(465,14497276100),(466,125357210992685),(469,58337607600940521368158248),(470,855785096552431766),(474,69822587350213336656715910),(495,127558718095513),(500,58337681405931764137042073),(517,7248552027),(520,106115020202153),(537,3579082729848245305361),(540,35666780062882019517046803),(551,19607695111870142834064411744687751172),(553,7248388125),(560,887298196832829572),(561,109412279795844),(562,950348591616016516),(563,1022406185653944452),(567,127558718431396),(568,1876183),(573,1044949476048150661),(576,21878194247),(577,21878325319),(579,15436792007),(582,55528357437476),(585,240186966867380133785478791174),(589,15839568092),(592,53330676260889),(593,5172598814967399995959224965013592),(594,15369732306),(602,35738289037357),(606,1824016129241759820),(607,824258249222234265),(608,923326993851793540),(611,19607695126727539442308243745109352454),(612,8117382639083049926789),(613,986377388634980484),(614,1058434982672908420),(616,3579091737044815364113),(618,70126146975193350909665413),(626,1148553157863170223),(627,1031443074541592710),(628,9445777915215808602288),(629,1148553159608115375),(631,633896635371543598595938058413),(632,32439150157850),(634,9371792767341615718526),(639,15089675361768039424006),(640,7084396500551558438976),(641,26642923591),(642,35738087776304),(644,14967070936),(645,184723389906960),(646,1153045214162165920),(649,1153052360249286801),(653,29140078239749),(655,240188176235921611682650202128),(658,1787978535861379090),(662,609132695986992818824632541237),(664,89070240825436),(665,1148544913740587177),(666,57181383008292),(667,8154348190872022229128),(682,70126220762173494709846185),(683,869298094389772316),(687,9076770979995400216723),(692,4685909894469454659609),(704,348491517656533199527815983884295113285720),(710,36875816517906400494690310),(714,9076793500193768792262),(716,15302230123),(718,55617339989819574940057736),(720,69822948237350),(727,554653963791895341261177110624),(732,14765711513),(736,549471593689333786),(740,4353868500592994476102),(747,29017724957496356041375762),(749,12913288357382577635358),(758,1008928926708973726),(759,1144037465621479582),(760,1144036915530088606),(764,7932928714642595979400),(770,314473645979399882667135934493),(776,2150185509078721687461304601821190),(787,69823350923296),(790,14905446649199623692322),(797,8560158541697680441497),(806,130307430506668),(818,9371792765691542839422),(829,1071984270166769830),(831,15369699543),(839,262472607657611117149145923590),(842,8523251547150365360297),(855,36876296268389996135145517),(857,57181383008297),(860,6778363945),(861,15369773254),(862,55531511701549),(863,15369699421),(871,32947139744651717431099436),(879,1148545463832297638),(883,1648378493627318318),(884,1648386740300103726),(893,633902377916810274564417790120),(894,125907370320025),(895,2576158192253560638617800149213190),(896,1941563),(902,974956),(904,2576158191346718699954238591770630),(913,1148544913740472486),(938,572024229798092847),(957,572022030372397118),(969,2576158204948905274243567503949862),(974,69826371108926),(975,499958389490360388),(977,1053962173263577112),(982,995348850271780896),(988,1153061708313116862),(996,247601307516997993676629131268),(997,1751958535203831884),(998,1769933346462285828),(999,222839484047765933886581817348),(1000,1787947744971767812),(1002,1806001730732277836),(1003,14610172612439680614406),(1004,262474119626695481120495026180),(1008,193132549882357630730099539972),(1009,3219725),(1010,14351918195407746891782),(1011,14462598659850004201478),(1012,32946955178111444279566342),(1013,14794640053176776130566),(1014,1801489334743490578),(1015,15089787958356128956422),(1017,3252501),(1019,3350805),(1021,3252503),(1023,3219739),(1025,3350811),(1026,74356059205296692592320662),(1027,2393517470617405200426043208499204),(1029,3252519),(1031,3350823),(1032,3219755),(1034,3350827),(1035,1967586869847709656661699355344902),(1039,3350833),(1041,1582186424452580546205703156662278),(1042,3350847),(1045,3219781),(1046,3252549),(1048,3252551),(1051,9076766462650938220691),(1052,4095654622005155168302),(1053,1783483732595425356),(1054,32040076413534073967443996),(1055,2474746156930646931135429555568684),(1056,1837526928123871308),(1058,4686022498751911182383),(1060,3285329),(1061,21103644608691702721597041127377207302),(1062,15053020601789300105250),(1063,1769972933713313868),(1064,3285359),(1065,89070240825423),(1066,3837138964855463813125),(1071,3320801272524366372887),(1072,2875675),(1073,774708206148550700),(1074,756693807639068712),(1075,8523710556),(1078,1144003375592931454),(1079,1026909785281298532),(1082,729668911339962396),(1084,963859390498111574),(1088,810737003167514676),(1101,864780198695960640),(1102,124806919266468),(1103,7986749469),(1123,729666712316706840),(1125,123614620563603778961457156),(1137,108312365498509),(1139,1053962173263609884),(1150,990880988262350980),(1152,3726674691338470334492),(1162,34088551882774),(1164,15504023725),(1173,8412471988114417819676),(1175,77075810226508334688944262),(1183,14765555891),(1192,89070240825402),(1194,106114751643782),(1200,16846094532),(1202,74355727132375418508853392),(1208,217710550695965),(1209,3726679184492334350342),(1210,1416263397510015110796392331513835558891732996),(1211,15906521293),(1212,1787958192546824196),(1213,792721505616273548),(1214,9224480051571094864050),(1216,97318390186118),(1218,609123930057148854766536884358),(1222,1148524020670529670),(1224,1148522920622030982),(1235,125908847100114),(1236,117657945514073),(1237,3468384250457521315862),(1238,3579060208551909056537),(1239,4058752127206357917737),(1240,8523224525002375504008),(1241,105015240040582),(1242,193133457167108237248782532614),(1243,884795),(1244,1841990940500213764),(1245,69825834000446),(1246,869299743725060230),(1247,1941626),(1248,262470492037476315198321115140),(1249,3691421716),(1250,3959857188),(1251,869292046472691846),(1252,1053968771944571045),(1253,1026915284316102803),(1254,468429893160771625),(1255,486445391383207977),(1256,77378373754336014509670569),(1257,53330676531229),(1259,53330676531225),(1261,3959857172),(1262,55528894382121),(1263,1053963820920447028),(1264,127008962420909),(1265,38085258972452033805811718),(1266,463904850171019305),(1267,15906611322),(1268,77378373745326066475729030),(1269,14497235037),(1270,55528894382125),(1272,29140413947945),(1273,11073396786),(1274,436900846807285789),(1275,77380624392205599041650774),(1276,14832058476),(1277,1810540),(1278,1941725),(1279,4058752127205888016406),(1280,23575750763100529028571140),(1281,617041529609068566),(1282,14765719699),(1283,1108007568621101254),(1284,35667370430758769427669033),(1285,1108007568621101206),(1286,1004372544080232558),(1287,35737349365785),(1288,9408807857626910466201),(1289,9076870067985375895718),(1290,698125016612954162),(1291,103366442524819),(1294,1044961022195687588),(1295,14497235013),(1296,684602675207512088),(1297,8449590678241492107427),(1299,262470492037476321796196270086),(1302,9445804950007913652393),(1303,833265447134036008),(1304,101165338640520),(1305,8412440461270913384512),(1306,97866870866067),(1308,124809335472324),(1309,56631627382820),(1311,97318120980524),(1312,7121258459103539544200),(1314,10293688548984243838994),(1315,57430765657765662059315344),(1316,20272937941219549022894557490112069655),(1317,1062977070777958596),(1319,14765744344),(1320,1031427681110368419),(1321,846777897163497635),(1322,869292046204256390),(1323,8560158545546373832840),(1324,76775239001092608731791486),(1325,97318121750662),(1326,869290396399935622),(1327,7010591510957722460310),(1328,69823915515782244624121992),(1329,869295345141883030),(1330,314463369224502950279694721030),(1331,34088551882790),(1332,70125667260751747770007684),(1334,30240126828564),(1335,574459795051730762488013561893),(1336,972878136974057625),(1337,127558718603428),(1338,8412580045369423429668),(1340,753723),(1341,14497120403),(1342,8188108845),(1343,8523653165),(1344,1040450275608510614),(1346,99517413531801),(1348,572022031244599351),(1349,103366241132707),(1350,70126146975197199200444552),(1351,1031425481348817032),(1352,76773541783527192697798782),(1353,8560118009301034098824),(1354,77380661420840771300737158),(1356,15235514584),(1357,87971199107208),(1358,6778748973),(1359,572024229395619902),(1360,8302007697010741919880),(1361,14765719767),(1362,9371810715761507786807),(1363,125906363785385),(1364,549474892626976794),(1366,15839568098),(1367,14094467165),(1368,753715),(1369,4686004451917540245526),(1370,69822948237334),(1371,8818588603513530818696),(1372,9445881511201578803369),(1373,69825297104947),(1374,571991241496346666),(1375,10846928735012479344649),(1376,1040492),(1377,468429890140839942),(1378,59380540940324),(1379,1148547113099608242),(1381,74356059178275094559613072),(1383,1062975420906373284),(1384,127556637630597),(1385,129758144536745),(1386,129208187396292),(1388,69823350890544),(1389,14610307748470075277357),(1390,1062976521021759652),(1391,1044961022799323269),(1392,15504023716),(1393,1031445275444134093),(1394,10276902592490412856885252),(1395,2555776747748960717202868393869318),(1396,3800484172986323378212),(1397,59380608049188),(1398,64874877435911),(1399,127008962699430),(1400,7932928714643804045465),(1401,32439150157865),(1402,486445941139406884),(1403,14631002263),(1404,15704875175),(1405,138003474997453),(1406,531457195314110505),(1407,6161744002556537618502),(1408,869294787264872476),(1409,9076653869361651851427),(1410,1153051258791469201),(1411,4501537032623471943730),(1412,38387748641263419956707350),(1413,963858841145106578),(1414,100064081485887),(1415,7932955736791659724953),(1416,486445941273698372),(1417,35738288889881),(1418,17047142519),(1420,129757876101284),(1421,684616966711271448),(1422,1031427680909017261),(1424,53330676416541),(1425,14966546578),(1426,8523364105800605220919),(1427,2150158270771006023656888940511238),(1428,35737148137504),(1429,531485236082286662),(1430,1153051260939010159),(1431,9408708775686396182662),(1432,391847256133091353),(1433,74356833937021490886369432),(1434,454893802491289620),(1435,193135270555792614949463916548),(1436,3691421732),(1437,255045572327589054522597621764),(1439,9261121310098747441318),(1440,869295895300309149),(1441,972885284001063076),(1442,71333560125763489614766213),(1443,17046683756),(1444,7248511035),(1445,972885284269498532),(1446,35738087776288),(1447,17046683740),(1448,6778478637),(1450,1802455),(1451,135804451750084),(1452,30240126844950),(1453,1941596),(1454,9445800448059164459184),(1455,29140413816857),(1456,869298094323605668),(1457,8188076061),(1458,6510043165),(1459,633902376256405123706953900166),(1460,869294244891959449),(1461,140203236540614),(1462,8560118009301034123417),(1463,860279345967980594),(1464,1751918947952803844),(1465,69826907979838),(1466,101166412513425),(1467,1144045712361414830),(1468,6174449684),(1469,9445602264933326987424),(1470,118209782292633),(1471,1040476),(1472,571992890763812890),(1473,15369781453),(1474,50581092016169),(1475,6174449700),(1476,4543529654186799282349720094359568),(1477,14831493156),(1478,77379812740001847326671024),(1479,11275042856),(1480,69825834000443),(1481,684576283438686232),(1482,30240126902313),(1484,1153052362061250705),(1485,123159664853081),(1486,1026913077574344741),(1487,292185285143130405016711774231),(1488,7099155351487940967603626408411166),(1489,1076482915011870838),(1490,5571448186699267104850),(1491,14765416581),(1492,1076465322825826422),(1493,391847256132993049),(1494,6789226065828122878088),(1495,1810559),(1496,30528919071444748980232220),(1497,9076798002144061104275),(1498,11073413173),(1499,55529028624425),(1500,77378373745322217379725465),(1501,1026915284315185189),(1502,9445881512850846253229),(1504,1153061707843240112),(1505,139652809195564),(1506,963840145755988026),(1507,118760544739473),(1508,4501537032620585689107),(1509,463904850171043881),(1510,1026915276597567525),(1511,77380661339775979484553399),(1513,2555776748051376657561661292544006),(1514,14646953510045854253060),(1515,1153061708111863998),(1516,1153051262549622895),(1518,29620711947609596695445539),(1519,9408902454662783312048),(1521,1153052360450637933),(1522,314468810017979606454432301062),(1523,8043753281628209881224),(1525,1044961020786090148),(1526,7181475932),(1527,314473646569893875051563532364),(1528,1153061708850094270),(1529,972878685924491417),(1530,1810491),(1531,468429891147505700),(1532,103366375415961),(1533,13758603417),(1534,1810554),(1535,4990047236500343923828955613192247),(1536,9445881518899032973502),(1537,7932955736791659724959),(1538,11543478316),(1539,7969822195093433688209),(1540,5719941592802364574673127533150226),(1541,19608202276104149265840633691672592393),(1543,14497120349),(1545,486445941139087396),(1546,8449410519962276364451),(1550,15033270368),(1552,4353823444802960932889),(1553,1787958191875891206),(1554,1071984270166999255),(1555,495452590638030889),(1556,215425142586392244015402713092),(1558,743153319124181090),(1560,1040432681274597526),(1561,56631627194404),(1563,1967616584338141079921053411942406),(1567,16846127320),(1568,117659959255191),(1569,1026943871617933408),(1570,1148547113166889158),(1571,265742617739108393),(1572,1153051261744595120),(1573,3837170490052855488520),(1574,193135270371347692210505252868),(1575,14610226646838981910546),(1576,8523620381),(1577,128657491853370),(1578,35738289020969),(1579,396351403905458184),(1580,1053962173263740972),(1583,999917878961684551),(1584,846777897163530403),(1585,33551602663442038795665414),(1587,1053962173263904832),(1588,1053962173263806516),(1589,3837107435809445978117),(1590,3579064689608527872017),(1591,103366375415977),(1592,250090184101604000093016629254),(1593,463926291654434857),(1594,459406197741830160),(1595,572010484828979259),(1596,74357424232831849524830355),(1597,2545889392745257304070),(1598,1053962173263822902),(1599,1008892082800304153),(1600,572010484829003835),(1601,3911115112128344326160),(1602,119688341966159519812812806),(1603,48380189507591),(1604,14094467194),(1605,571992890763616281),(1606,40878588658345829868817308748528033828),(1607,129757876101325),(1608,572022030372134943),(1609,77682560577619534917451926),(1610,1031423831544315944),(1612,1053962173263708200),(1613,4686022498754260115515),(1614,846777897163530373),(1616,8523792463),(1617,572024230804463647),(1618,14462679751585358856222),(1619,35738087710761),(1620,139646433239069),(1621,35738087579673),(1622,797194311400996900),(1623,53332220174368),(1624,115461875294316),(1625,7084396500551491420312),(1626,106115490046133),(1627,48380659310599),(1628,4353900032386247475235),(1629,571992890763747369),(1630,468400752277372933),(1631,396351403905458196),(1633,869298094457921700),(1634,574474000999981850562608422937),(1635,118479416146543790589607942),(1637,100067638698036),(1638,53330676416537),(1639,436900846807425041),(1640,3246811620502199762961),(1641,3837125451857222836232),(1642,1148524020133961878),(1643,1148524020133961894),(1644,531457195313979417),(1645,35737819144217),(1646,3837377657284981891077),(1647,4501537032622733484067),(1648,1062975419295498403),(1649,119686534126683053747281926),(1650,3837170491702391414819),(1651,8052374120802385627220989945462790),(1652,1148542164492017842),(1653,425883413369146834369548369936),(1654,100063477383175),(1656,99517815881782),(1657,53332488683599),(1658,1144022618120274046),(1659,869298644078395420),(1660,3579064697305511960584),(1661,1157550457016320096),(1662,8264992624863697272860),(1663,35736879570961),(1664,554629177676250378731163729936),(1665,628911625031406149845175746576),(1666,3246847647099859902472),(1667,14905257468874591666192),(1668,38387896044061079367925786),(1669,572022031244550199),(1670,572022030170857531),(1671,69825297129531),(1672,463906499706937385),(1674,5638727773255976118991888419274760),(1676,105557411668004),(1678,4686022466316049661978),(1679,1071984270166646947),(1680,130857387352227),(1681,531478637602889778),(1682,69823350825001),(1683,436884901003075609),(1684,2109588495269298967992738181750792),(1685,386269332112014665571836854288),(1686,250093812170447533423001124868),(1687,1153061708850094302),(1688,4095654622005155168305),(1689,499956736397221924),(1691,314467599763850286837285593114),(1692,8744788135112649056320),(1693,481942341511651369),(1694,1076430138118160478),(1695,1153061708313116735),(1696,139653278367836),(1698,9076667383459068944550),(1700,4501537039771236974642),(1701,815249400700108957),(1702,9408663734191557648528),(1703,69217681669002059599462444),(1704,869298635421351964),(1705,8265010643660253265948),(1707,609135718301465285956023296134),(1708,1044961020786155693),(1709,9445602261634590810272),(1710,572024230268117079),(1711,9445602264932588716189),(1712,572024229194113079),(1713,869298644078510108),(1716,127558718521508),(1717,1769944893548969988),(1718,193135270371347694958948777988),(1719,887309743919513732),(1721,9076622342513851834518),(1722,12961048040513590731944727399012368390),(1723,3246811622151735681029),(1724,16846094541),(1725,9445881507354026639520),(1726,4685950429615417294919),(1728,3173159754944491864068),(1729,1058473471150235812),(1730,19607857361241940465230311890937233412),(1731,3557007379),(1732,53330676473887),(1733,12214820918),(1734,8449581664445704470662),(1735,14094467225),(1736,1031430430157873321),(1737,14765719731),(1738,69823915515782244624154758),(1739,8671001134076987064454),(1740,1062975421307854868),(1741,436884902143983641),(1743,14497235077),(1744,572022031244836955),(1745,7969939296929612742789),(1746,9408947492308324597938),(1747,193135270740314107678650736649),(1748,67103352950386161659338793),(1749,120960776331460),(1750,980477830959744093445263982598),(1751,103366241173541),(1752,1031415034175504428),(1753,869295345544568996),(1754,4161200135),(1755,7248568412),(1756,1787958191875923974),(1757,128657491796102),(1758,56826007559522970898808972),(1759,9408947493956987895987),(1760,14765670469),(1761,2576128490155799620173544684650502),(1762,15369732312),(1763,55529229951005),(1764,486445941139406916),(1765,1582159184632895982664006456360964),(1766,4990002658265853808806547877462162),(1767,14647169687226484408326),(1768,1787958191540346886),(1769,29139474292761),(1770,57181383196717),(1771,53330676359185),(1772,2150175605558407404425703686799366),(1773,32071438946931713826949519468323864663),(1775,2150175605558407404425703686774790),(1776,1783492529762345038),(1777,745501),(1778,794715),(1779,16577659076),(1782,828761848849662109),(1783,95668116070537),(1784,269902968419197943424791945253),(1785,4685936901221664596009),(1786,118781315456457583571812356),(1787,3247018800379179769864),(1788,3247018808627530489881),(1789,77380661339775979484528808),(1791,99517815881786),(1792,334873742567327676045287082691137768931366),(1793,14497235066),(1795,140204578537530),(1796,123616244075262640916799494),(1797,436896994691325960),(1798,29140413898787),(1799,876589),(1800,9445804952208480247977),(1801,12214247460),(1803,1153061709118496927),(1804,1148544913002471592),(1805,77378373745322217379700889),(1806,56825859922511189674950788),(1807,222852783929048794871435083782),(1808,747653619948109882),(1809,1108014716520554662),(1810,1031430429688012966),(1811,15772475607),(1812,91882088771732427979923472),(1813,14647169687227289714694),(1814,468429891147571236),(1815,38386272757603090575892486),(1816,35667370430758769427734575),(1817,55531981414441),(1818,4353900032388126613551),(1819,15369789593),(1820,972878685253345416),(1821,65288746528717261757423752),(1822,3579064711051554848799),(1823,213310356627460),(1824,2804215866271046090756),(1825,9445881521098995540151),(1826,7248191524),(1828,6778429485),(1829,3726593612799738617862),(1830,53329870954521),(1831,8523224517305122979993),(1832,118210789040281),(1833,828762947018973320),(1834,55529028624429),(1837,876645),(1838,454892702174224403),(1839,55012803315556163010199704),(1840,531458844850053158),(1841,972880885753086085),(1842,77378373745326615895941265),(1844,869298094323679385),(1845,869298094323474579),(1846,8338788606713825362083),(1847,1026919682362613907),(1848,109413689352324),(1849,4353931535042644164655),(1850,14765555865),(1852,38385793115235575490871302),(1853,6789185538380017156230),(1854,8560118009301034107033),(1855,864746658087739433),(1856,463904850170945558),(1857,7084364974254185283648),(1858,1148555360443310255),(1859,8560158546095726952593),(1860,1044961021390069924),(1861,2150158270771006041674036699004944),(1862,106115154485405),(1863,9371761233896812986494),(1865,1031425481550143621),(1866,8523220020303370723478),(1867,14765555859),(1870,8560118009301034123397),(1871,9408668240540568248489),(1872,436897547735506969),(1873,101167217803411),(1875,7785341243557791547526),(1876,950360688593019014),(1877,633902378359595186578265948374),(1878,125348218314781),(1879,1153061708178972880),(1880,69826908110942),(1881,609122116668419432823647404168),(1882,1783492529426800718),(1883,4353679326865300594707),(1884,9076870068535265927331),(1886,3556974611),(1887,824257699868868660),(1888,1144042962843959422),(1889,680091924392255496),(1890,35737819275309),(1891,15369699538),(1892,15369781357),(1895,1112518866104737967),(1897,815246651317002387),(1898,32439150026777),(1899,1153051262751400112),(1900,1062977070777917636),(1901,4353895502396998885398),(1902,463901001544704022),(1903,463901001746030614),(1904,4685936917165052977193),(1905,8634121187518869881037),(1906,314467298934451515572407631878),(1907,6778789965),(1908,56631627194409),(1909,531454995149824019),(1910,688321261383786147337877004296),(1911,1215534909826822495905762681550953246839848964),(1912,69826908110910),(1913,8264713354955475755049),(1915,69822255308815611099938950),(1916,129208187396260),(1917,35666521785938191541747750),(1920,76773209737630265895862390),(1922,3579064689608527888401),(1923,572024230804963375),(1924,14765670599),(1925,140204578537635),(1927,2211045117290069412913860262805508),(1928,1031427680909017251),(1930,1148555359436677303),(1932,6678527593585029709868),(1933,4353679326865300561939),(1934,128658230165701),(1935,1837535724686655533),(1937,3837377660033761067016),(1939,572013781484757033),(1940,974940),(1942,396345906414428165),(1944,1787958191540191236),(1945,579421832369809290518511001762),(1946,17614319690372888063683007298119188484),(1948,815242252061605928),(1949,8264956591673263145056),(1951,1053965472738410592),(1952,1053962173935091798),(1954,54709981492775205646696476),(1956,1053967671761666148),(1957,815246651652546713),(1958,130307497607301),(1959,129757741858980),(1960,35737148006417),(1962,869290396399902854),(1963,1062975421308838021),(1965,9445795942808658911377),(1966,531476438982516743),(1968,15952318138319020459727333958613139462),(1969,4381456091638252543419646470357032),(1972,6789226070776663490694),(1973,8449617691592382103648),(1974,9408663729242950017171),(1975,6936804533561828147240),(1976,7896021708000048857174),(1977,7084364968756828586048),(1978,133711428365661822899751796740),(1979,160628897400700898990259289275616456736772),(1980,1947304460244021047703162245545990),(1981,8264956589474239889504),(1982,55617340003333672759754888),(1983,8117414164280642871429),(1984,1153052362061512813),(1985,1765480330611736622),(1987,810717756277555232),(1988,2474746149071226979936908180103174),(1989,14765203589),(1990,118781315487992126812241924),(1991,468429891147571241),(1992,35736879603729),(1993,55529297059881),(1995,15839568025),(1996,3556933651),(1997,74356907728502485467472022),(1998,7969961814929763090585),(1999,6641399877020267585588),(2000,633883637721715641268915404934),(2001,14094114949),(2002,125908578599110),(2003,14429659263),(2004,619044377214654560520776073350),(2005,8523251546600475345065),(2006,531481937547378695),(2007,1031425481885761669),(2008,106115154485412),(2009,8187912221),(2011,1787958192144326662),(2012,887299847174111366),(2014,269902968788200386591652675613),(2015,16577691864),(2018,1837528577391312941),(2020,4685905389769711788060),(2025,391847256401567769),(2026,6973684503756694421532),(2027,8560320693276444524696),(2029,58035376137028565107843224),(2030,21103969179243074555277377280701726750),(2031,89070643503128),(2032,1153052360450637993),(2034,90716622331972),(2035,6752323575429989646470),(2036,62870378340120442442973318),(2037,17282012691426659095524608977703845892),(2038,6174646317),(2039,529870376669163829950157144080),(2040,1031427680909017221),(2041,436897547668693017),(2042,963866537726501010),(2045,9224480051020600803506),(2046,1008906378532102207),(2049,1582159185540033132285891532947462),(2052,8560226107788530884753),(2053,12214247475),(2055,3800421126440300650521),(2057,193138293460750065616826793990),(2061,391848905669009433),(2062,1783483733065187404),(2063,1053965472939352160),(2066,30240126771225),(2068,15369347241),(2070,5192853998051469881740433888002188),(2071,6936804533563103215656),(2072,240183944073170710902780141574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2463300 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6e40fc8b4d1135 0x3b5443e857d0282 0x5400580470026 0x124446803b008a) (w 0x11c550404980de 0xf9403c4045808a 0x35ec591902d0306 0x7cc3e186190a1a)) (q (w 0x406c55a889910da 0x229c0228fdf0202 0x16fc037808f1546 0x544a8804910ea) (w 0x2e01d800b0026 0x2e005857b0075 0x1db2009c18f085d 0x1a3403940158cba))) (q (q (w 0x1164d880728077 0x1ca023c65d090d 0x18d403940498c5e 0x19e32e89c88097) (w 0x1ca037c6f100e5 0x19f4039408f8cee 0x26633c8072812f 0x1ca055c67b00e5)) (q (w 0x197414a41198d02 0x63e3498072830f 0x1ca0dfc76900e5 0x1a44039421d8d2e) (w 0xb7e3b38072852b 0x1ca1c9c76100e5 0x18dc039428d851a 0xf363758072874f)))) (q (q (q (w 0x1ca1eac6f700e5 0x1bcc03944278cea 0x12162428072889b 0x1ca147c28f00e5) (w 0xa2c0394287850e 0xa4614880728517 0x1ca243ca8100e5 0x2b84039449795de)) (q (w 0x14365e08072893f 0x1ca2adcc4500e5 0x347c0394561991a 0x16a669080728adf) (w 0x1ca2eccbdf00e5 0x385c039462f991e 0x18de58c80728c6b 0x1ca324ce2300e5))) (q (q (w 0x37ec039464f9c4e 0x199e61280728cc3 0x1ca33aca9500e5 0x1bec039467793c2) (w 0x19ee48c80728cf3 0x1ca33ecd9500e5 0x3c540394681979e 0x1a4670c80728d1b)) (q (w 0x1ca349cb6b00e5 0x2f5c03946979d5e 0x1bc677b80728dd7 0x1ca379ce1100e5) (w 0x284c03945558aaa 0xed61da80728def 0x1ca37dcc3100e5 0xd4c039470394c2))))) (q (q (q (q (w 0x1c267d5807286a7 0x1ca39ace9500e5 0x3314039475b9d72 0x1d9e5ff80728ec3) (w 0x1ca36fc6df00e5 0x1c8c03947699b4a 0x14ce29980728e47 0x1ca34ac69500e5)) (q (w 0x2b1c039476d9c9e 0x1f4e56e80728f77 0x1ca3edcb2500e5 0x197463c40739dae) (w 0x1bd420e87b88cbb 0x16363b8858c8fbb 0x158c37085c70f41 0x9b407b811910f2))) (q (q (w 0x168455a89e51662 0xd7c232846708c6 0x466005877d080e 0x1e8634f85192011) (w 0x3bba400c5a511f9 0xde414087750456 0x3924558878b0f1e 0x2002413ce5b1d7a)) (q (w 0x1562298c5310016 0x328c2fe48018ae2 0x155c49e48338ba2 0x35d41f984b48aaf) (w 0xde4114837b1956 0x162c7e244b586b2 0x1ddc3c48a7909e2 0x12d67a884b4908f)))) (q (q (q (w 0x50a439c4811971 0x1e3a43bc1150782 0x2216360887d8b62 0x2552050c00b0141) (w 0x2c18848898016 0x223600589808623 0x2632448c00b1309 0x2c4c848958016)) (q (w 0x228600589b29133 0x1302451c00b1379 0x2c23244c18016 0x133600584cc88cb) (w 0x132a453c00b14d1 0x2c23344cb8016 0x1186005846088cf 0x27a2455c00b138d))) (q (q (w 0x2c6c648af8016 0x22ce0058a5a9163 0x35ba45bc00b1b2d 0x2c52e48d38016) (w 0x19d6005867491df 0x2cba484c00b1d4d 0x2c5b349198016 0x24de0058a549243)) (q (w 0x1bc233ec00b0cf9 0x2c08946f18016 0x250e0058f548227 0x23f21dac00b0769) (w 0x2c6ab48fd8016 0x25560058ea89297 0xd4a273c00b09cd 0x2c7b443538016)))))) (q (q (q (q (q (w 0x25b60058e7a92bb 0x3fa24c0c00b1fcd 0x2c7d449858016 0x262e0058fb89313) (w 0x36ea497c00b125d 0x2c02f498d8016 0x26460058f0080bf 0x128a2c0c00b0b01)) (q (w 0x2c7d044a38016 0x149c16f87488017 0xbf405487e0932f 0x2f2c0cd8ae91e46) (w 0x9dc1ab82f70742 0x69406080a08fc3 0x282060c459061a 0x2ea41d7499d8516))) (q (q (w 0x2ad2147c28f0ade 0x4c26349a18202 0x131e08880a08027 0x1db61e1828d0ed9) (w 0x14c03487e30fbd 0x117c1a888a280a7 0x1f7e1e0806988b2 0x1f8e34a805d1145)) (q (w 0x1f7c22b84171285 0x26c60de842e934b 0x71459b49b387ea 0xe3a0e2c1370266) (w 0x121a4deca171ef6 0x87405549c78ae2 0x275603787b29393 0x3e724eccc7f1651)))) (q (q (q (w 0xda47d749e18ae6 0x1d9432e49e9877a 0x157e242855e8cbb 0x26940f1c1e31111) (w 0xdac1b6801c93df 0x14ac02f8a1c9427 0x286e08881429433 0x28961c9806f0f69)) (q (w 0x11cc6b48a1d0a7d 0xec02486de943b 0x28ae1e58b6c9453 0x1ba251bc3a3008d) (w 0x228c34a4a3d8612 0xa341df834d16ea 0x293618282a49487 0x201252ac9c512b1))) (q (q (w 0x8a47874a5b8e82 0x26dc066858b0472 0x29e44ed89c51c1e 0x260c454895909e2) (w 0x18c3784a5d923a 0xb8c1ee4a618786 0x29a62bf814285c7 0xe22535c77712b1)) (q (w 0x16942dc4a7787c6 0x2a0e34d8ade9503 0x1e2a543c5b31fd9 0x3e5c4cd4a6b94d6) (w 0x247460e86c10d96 0x18d44448674952b 0x15fc1a946359d0a 0x115c0fa88948ceb))))) (q (q (q (q (w 0x7d460349199232 0x2a861af8d22952f 0x2aae4cd86cb1839 0x287253bc3c514ed) (w 0x2b7c5094ac78d32 0x1a6c1e2838b0e8a 0x2b2652e893304b2 0x1cfc29385291d55)) (q (w 0xe9c1438722959b 0x2b5e34c8a728e47 0x24743658ac91335 0x1f045ec89fe9593) (w 0x264c4cf831f0202 0x16942b88b7f054e 0x196c110853f0a7a 0x9dc23986991db2))) (q (q (w 0x266c3608a95119e 0x2414344891d0d96 0xeba56ecc1d1592 0x267c742841b030e) (w 0x1cdc39e85a516fe 0x1b042398aad0a7e 0x251c1dc83691592 0x3dac295824f15ba)) (q (w 0x247460e86cb1336 0xee41c58a5d1266 0x24cc56e894706d2 0x1245564ac994ba) (w 0x1b2c4cd8ac915bb 0x2b2648e8c1d0d82 0x1f5a4dec3c51379 0x2b8667382ab00a2)))) (q (q (q (w 0x472574c3fd1375 0x2b244b48905154e 0x29744998a95119e 0xda41dd838a823b) (w 0x47614c811c95df 0x1b0458bc4730cb5 0x1a6c08e899f1582 0x2aac52e893304b2)) (q (w 0x3ff462a411d923a 0x25a448e811d120a 0x3bcc4cf4aab9592 0x24144ec8aab006e) (w 0x2974499891d023a 0x2a544678ac912d2 0x23ac7fe8b12823b 0x247608e825115de))) (q (q (w 0xdec39587e90f11 0x40a408e49d981da 0x276454ac99b14bb 0x247449988a91306) (w 0x1adc80f491d91d6 0x1c41a08b4505da 0x4741f38d4b1426 0x276648089588683)) (q (w 0x29744cd81611306 0x4741a183411266 0xd062148125123a 0xd0412889d91265) (w 0x24740b08a5d1336 0x24ca1a0c11d1306 0x4741108251138a 0x2be4178491d92b2))))))) (q (q (q (q (q (q (w 0x1745f582b911c6 0xd0c547869b1df2 0x297634f8e7c93b3 0x247408e8aab8686) (w 0x398248ec341119e 0x2b264ac89471ffa 0x251c1b481150e69 0x1d443a989331326)) (q (w 0x3e2258cc2f70e9e 0xf0c49989471ffa 0x22a458c891d0792 0x1ddc1a088cf1306) (w 0x24374434192b2 0x19b472d83f90196 0xa41158a670742 0x1a143118b3906f6))) (q (q (w 0x2b92004c35705ee 0x2ce4115802905d6 0xdec009839e85d7 0x4e1ab82f71672) (w 0x2a540b089831201 0x24742088932923b 0x256408e834112d2 0x27146f18f34923b)) (q (w 0x1b2436180f101d2 0xd643bb878906f6 0xb741f083aa952b 0x260c4548a948757) (w 0x24cc4ac891d11d6 0x4741f089bc952b 0x2a544dec34112d2 0x233c1e589d8952b)))) (q (q (q (w 0x95436c837b01da 0x24cc54a83591336 0xd044b4811d137a 0xd0648e88eb12b2) (w 0x247619f83e113a1 0xe22022c7e30089 0x4743f1c36907c2 0x1f0448c49bd92d2)) (q (w 0x256248cc347078e 0xf1c64e49d19e4e 0x24fc4f3865893b3 0x267a4f3c74508fa) (w 0x23ac6a9892113a2 0xd1c1a0890505ba 0xd5c1e88b5f023a 0x233c4a3834106ea))) (q (q (w 0xe2412e8a1293a3 0x284a54ac11d071e 0x2c665a5838d08ea 0x171c3ca87b9133d) (w 0xfbc39886e10a9e 0x40474083a113fe 0x1d3c34389931736 0x233c1a0890504ee)) (q (w 0x284c7f28e5e963f 0x47429e846908ea 0x2c7c2b885270682 0x2258fc99b128e) (w 0x24cc4e889691be6 0x9dc4cd88a9163e 0x261a08905128e 0x28ec536802b0fc1))))) (q (q (q (q (w 0x22a4343c2350d0e 0x4941a089051306 0x2b241f0896893a3 0x47451d82211632) (w 0x24144a382770e9e 0x309a564c57f0682 0xd044828acd0dc2 0xf841e38a949633)) (q (w 0x14f458c80d5163f 0x24cc56484691bce 0x251c004857f13a2 0x264cd874f023a) (w 0x354c4e8c2351c95 0xf044de89a51266 0x22a406a8429068e 0x241408e82dd1306))) (q (q (w 0x2e2c2a040d58682 0x269611a8a3b08d2 0xda432e8f3b0715 0x3544d28933077a) (w 0xd04482811d0afe 0x2e243c440d58e9e 0x3e443bb89bd9366 0xd044828e5b1bc6)) (q (w 0x10d419289591633 0x241401b88eb18fe 0x8dc7bb4b258682 0x2e6c51d820b17ca) (w 0x149c23487331326 0x169429d85410a3a 0x396c67f8b7f0d92 0x188c4c188a91582)))) (q (q (q (w 0x24143b88755119e 0x2c944cf874f0682 0xd0448289a51266 0x3432105c969119e) (w 0x2c94427899f0ba6 0x1e2449987e70d92 0x1ddc7c98ca71956 0x33fc72d89831152)) (q (w 0x25643a78341120a 0x25a410585711326 0x8d46e9420b919e 0xd047c98904934b) (w 0xee43f14b2592b2 0x1f8c59289328fc7 0x47400480d50416 0x8d452a40099336))) (q (q (w 0x88452a40d59266 0x11cc6ac8beb1266 0x2cbe08e8b258d32 0x11cc52540098012) (w 0x292e08e86d90d32 0x8d44998db30415 0x14f42348a3b0442 0x2414525899b023a)) (q (w 0x35ac75b420b8682 0x2cf611b82270f9a 0xaa426d804f08d5 0x20ac59e8a3b158a) (w 0x9dc6398481105e 0x22a4467820b128e 0x149c2a186890e9e 0x24142b88a4b1336)))))) (q (q (q (q (q (w 0x35cc06a420b8682 0x9b44a3876b022a 0x1a243a7866f18e6 0x15c4525899b0c46) (w 0x20ae1058341120a 0x24cc29e84691591 0x11fc72889470d0e 0x266c10581251056)) (q (w 0x260c45485711496 0x82e2938341120a 0x1a1e4b487c1133d 0x1d14509847d0cb1) (w 0x20ae08e825f0db2 0x2b440d8ce30661 0x266c36c8f969497 0x126e2d2849a9593))) (q (q (w 0x8d4592cb251335 0xd04482811d14aa 0x1e2c7de878894ab 0x2cf66f187270c52) (w 0xc24372842d0d0d 0x1d3c13a8e350cda 0x241a089050d12 0x4741f08b1c8d0f)) (q (w 0x2d1652a89331056 0x2b9a564cac90239 0x1524614877319be 0x4d462b89e30202) (w 0xa6c151866d0cde 0x31fc5078d77085e 0x1e4456488cf1736 0x2d144b487c71f22)))) (q (q (q (w 0x22a44cd8b3d0d0e 0x1d3c08e82dd1306 0x58410589930d12 0xa6e0048341120a) (w 0x251c1b181031db5 0x25a42d98db31382 0x22a43bb8b190f16 0x264c3a7811d1306)) (q (w 0x378c52a89330416 0x396c11382370442 0x188c3438341120a 0x251a081c9590536) (w 0x1f046d9899f1e4e 0x4744ac8b1912d2 0x24cc0048341120a 0x1d944a3400994aa))) (q (q (w 0x1ba43b78c270e92 0x2dfc3c58067133e 0x14ac29f85a5066a 0x92c12e801d1426) (w 0x136c42788690012 0x2b1472d868708d2 0x260c31e86231476 0x58452a8933023a)) (q (w 0x40c1a089051bc6 0x19e24d878a8013 0x260048b250239 0x14fc081c5a514d5) (w 0x28ec00e84690a56 0x23ac189822104ba 0x2954499811d0012 0x9dc77d8c728537))))) (q (q (q (q (w 0xda43bb8733128e 0xa6c1c6895906aa 0xd04482874f0c46 0xb7467e820b1326) (w 0x29544998009023a 0x266c4158b1c8417 0x24cc0048cfd0416 0x2608e82dd14aa)) (q (w 0x26f2105c4070ecd 0x3e444ac8777194e 0x396c1a089051bc6 0x35214dcb2f1336) (w 0x47416e829b19fa 0x2cbc4cd8341120a 0x251c0b289588537 0xcd614d898317f2))) (q (q (w 0xac1ad835d1c81 0x1b24716837906fe 0x122429e449b9c8a 0x198634086608913) (w 0x2b3433081031e11 0x63c1a0806f0726 0x25a414d8a950012 0x2562081ca551266)) (q (w 0x25a4081899f1722 0x2cc44c941038012 0x25641af84070fb6 0x251c3a98009133e) (w 0x2a541e388cf0fc6 0x2954499811d07c2 0x124424446818206 0x2b34330850d0913)))) (q (q (q (w 0x2a54340806f0726 0x24cc081834707c2 0xd0408e818f14aa 0xc6416d41038012) (w 0x164c47187bd05e6 0x47429d853d203e 0xb6e004839300de 0xf4c2c988990f79)) (q (w 0xb6c24c857f0a7e 0x156c055873d1e7e 0x146428784890d26 0xe4c03783410e16) (w 0x2a2c54a8009031e 0x40c3e08a551266 0x30b41c642db823a 0x198634986210e8a))) (q (q (w 0x1984340c9fb1e11 0x266c16d87190d82 0x1bc1a08b2f1886 0x29544998009031e) (w 0xd0419a8cb285b7 0xc14680433592d2 0x23ac6f18f91085a 0x15843dd86c9203e)) (q (w 0xcd41108381054e 0x241478485a517da 0xd045978c431336 0x240c7839300de) (w 0x25a452a8933152a 0x62c18f81030f82 0xcd608e82db111a 0x1ef400e81af02b1)))))))) (q (q (q (q (q (q (q (w 0xe3444c83a908f6 0x2ac39e87450526 0x223438983350d26 0xd0416d8349066e) (w 0x240c7839300de 0x29544998a8b152a 0x16ba00ec11d0206 0x2a2c00e87470a56)) (q (w 0xa6c52a8933023a 0x7608187c112d2 0x241406a8b1f0239 0x7408187c71336) (w 0x46206ac341165e 0x264c0ac801f05be 0x3e40a5858f0f9e 0x9bc3028b3101ee))) (q (q (w 0x101c55a83831a6e 0xd7c66c8afd0b42 0x2448282dd1152 0xd044cf874d0ee2) (w 0xf8454580d5119e 0x295449987e3128e 0x474081801d0f8e 0x1844367400992b2)) (q (w 0x16b40838e1e803b 0x366206acb7f0b4e 0x8d472241038c62 0xbf43ba851e8233) (w 0x275c6eb84350f16 0x152c2ed411d83a6 0x2a46678673026a 0x81c19786e900fa)))) (q (q (q (w 0x374442e881d10e2 0x12f44e08b3b1f6e 0x16b42d3901d0faa 0x3af421a89d705fa) (w 0x32dc657849301de 0x6be0e9856d05ee 0x1dd426b8fb70d9d 0x1e2c3018dad104e)) (q (w 0x10d44eb81af0f1e 0x15b40e98caf196e 0x13e427e866a835f 0xb6e17b86890537) (w 0x11cc35d857b146d 0xcde1a68a2a866b 0x8841e18b391281 0xafe03182bb057e))) (q (q (w 0x2502159c2b307bd 0x96c59c88531eda 0xacc15e82210492 0xafc18f8b2111ca) (w 0x1a6c031833712c6 0xaf62b68ff28567 0x26dc23986c101bd 0x2467985a512a6)) (q (w 0x2415988c90ada 0x9b46508335131e 0x13f427c82f70ce6 0xa6a06fc2db11fe) (w 0xbdc06f89870d0a 0x13e42b3854c81bf 0x27cc56b42b389f6 0x188c4c3872f0c42))))) (q (q (q (q (w 0x32844c740df81be 0xb6e12a87d2857f 0x25e16f8485012d 0x214a19ac34d08b5) (w 0xcde00d80190022 0x221a0c57b0011 0x1f0c00441f383e6 0xea62be80088693)) (q (w 0x221efc7c50011 0x7b400441f183e2 0x11ee2df800883db 0x222a5c7bf0011) (w 0x1444004457b8b7a 0x15f630480088a23 0x222d7c5e30011 0x178400445bd8bbe))) (q (q (w 0x177e2f380088b7f 0x222f0c5e50011 0x182c00445e38c0e 0x145628a80088bcb) (w 0x2228bc5170011 0x15d400445e78c1e 0x15de2bb80088aeb 0x22302c60d0011)) (q (w 0x16dc00441f983f2 0x181e30980088b6f 0x222eec5dd0011 0x79400441e783ce) (w 0x7860f0800883cb 0x220fdc1fb0011 0x187c00441f783ee 0x182e30a80088c13)))) (q (q (q (w 0x22306c6190011 0x185c004460f8c36 0x2630e80088c23 0x17ba2f6c5f30bd9) (w 0x17cc2e245ef8be6 0x8062f982008b8b 0x1f1a0ffc5f303fd 0x24c4c845f38be6)) (q (w 0x18563e087dc8c27 0xe0a005c3bf0015 0x1d6468543838eb2 0x157e2bc855e8c2f) (w 0xeaa30cc3cb152d 0x2444c243ab8772 0x18763ab8b088c37 0x11230fc3c113dd))) (q (q (w 0x1d640ca40458796 0x130e2618ee2832b 0x662330c0411ee9 0x1df442241998efa) (w 0x1a1e3ae8c0a8ce7 0x182235dc7590e21 0x1c72385c3a903f2 0x1c4e0508889089a)) (q (w 0x149c2ad898d0a79 0x1384008455b890a 0x3fba256c4af095a 0x145438f47578b5e) (w 0x1d8c2d78d2e8ecf 0x1834061860a8f77 0x1efe24288008187 0x182a1a9c34106a5)))))) (q (q (q (q (q (w 0xafa3e1c5110af6 0x22844bf87b90ea2 0xcdc5c6864f079a 0x145430580090b6e) (w 0x1f161a087c3031e 0x1a14311874f0535 0x32823e2c9870f8a 0x16dc19b47c78e9a)) (q (w 0x11cc34c860b15aa 0x1f141a087c30a2a 0x1f6e2db853a8f8b 0x1d5c4c747dd8a52) (w 0x224040874d0ea2 0x12e425b84b30116 0x164c2cd85388eaf 0x15ec51c8b828b37))) (q (q (w 0x1a6456a859b066e 0x209e3e2834108e6 0x6cc2db88891719 0xf1c0fc81430c12) (w 0x33544a0482b8a2a 0x328407b8101131e 0x15ac27d84f90aa6 0xa6e311829a908b)) (q (w 0x23fc48b82310ac1 0xc7c459888d0d82 0x143434b839300de 0x263c2ef829b031e) (w 0x209c4c385151942 0x50a2b0c7c50eae 0x2634253469783f2 0xd042ee84850c9e)))) (q (q (q (w 0xac405548a98a2a 0x16fc19b42b18e3a 0xac422683cd0142 0x2f1c25384af08da) (w 0xac628a83410f8a 0x6a419b857b0c11 0x18424780a10b36 0x263219bc3410f8a)) (q (w 0x113419b84b10a12 0xac428a83410f8a 0xcdc4c684b0891f 0x1c74459833b0b7e) (w 0x14541a087c5091e 0x177c15f42b18562 0xac41e6871d1166 0x1a2c34288ff0a2a))) (q (q (w 0x209c4c385610d06 0x263a158c7c50eae 0xac615887c70a96 0x1474293854d12fd) (w 0x13dc2fd85a50a7e 0xafe15884fb09f2 0x15942b383a31fdd 0x12cc04580890102)) (q (w 0xafc15884b9096e 0x39d219bc473057f 0x1a1414d433b8b4a 0x14ec28e82b28537) (w 0x1a4c333848b12fe 0x263c2d2806f031e 0x13dc14d8eb10bf6 0x261c15884fb09fa))))) (q (q (q (q (w 0x3e3a159c2bf066e 0x16544c643a38d16 0x122e16f84850c9e 0xcdc4c3853b0536) (w 0x3fbc29382bf0aca 0x12dc15882b30ace 0x20404580890966 0x122c54c42b38972)) (q (w 0x261c14d848f8ae2 0x13de15f82b3066e 0x15fc50285a519e5 0x27451a44fd8562) (w 0x232472688e502b6 0x12c429898d09fa 0x13ec27c80df074e 0x25fc2b382b30e8a))) (q (q (w 0xafc23a82b109ee 0xaf442289628097 0xe9c42984fd1192 0x11d4025892d0536) (w 0x13dc4bf8567057e 0xacc19b89870562 0xdc5b18d2a8097 0x1d4c496898f1282)) (q (w 0x12c39082f70e9a 0x12cc04580890102 0x12e15884b9096e 0x2222040c2591d45) (w 0x22044c0090bbe 0x2ad2045c51703f6 0x1064455409d81ee 0x19ba06fc45908be)))) (q (q (q (w 0x1f7a14dc72f072e 0x6c79942b18c3e 0xaf60fd88a28567 0x99215fc28d0ded) (w 0x1822132c00d002e 0x84c0c343378a22 0xe5e0258a00830f 0x2cda259c04b15cd)) (q (w 0x12c4b844b78096 0x90602582408973 0x20ea27bc04b0fad 0x12c62644f98096) (w 0x13f602587e489f7 0x1f9a046c04b0119 0x12c3f545098096 0x166e02587ee8ac3))) (q (q (w 0x213a2dfc04b1081 0x12c3ea461f8096 0x1bde02587ca8d27 0x20f225ec04b0979) (w 0x12c36747578096 0x1f160258a268d9f 0x32123e3c04b198d 0x12c40347cb8096)) (q (w 0x76e02581da8fab 0x29223ebc04b17a5 0x12c40b47df8096 0x1f9e0258dd88fcb) (w 0x35b23f5c04b1b95 0x12c6f047ef8096 0x205e0258e4a900f 0x3b92413c04b1d69))))))) (q (q (q (q (q (q (w 0x12c6d3483b8096 0x75e02581d6907b 0x3d82411c04b1045 0x12c70448418096) (w 0x213e0258d2c908b 0x3de2429c04b1c5d 0x12c08448c98096 0x233e0258c368213)) (q (w 0x377a472c04b1be1 0x12c4da48eb8096 0x24160258e1e91ff 0x338a0ecc04b03b1) (w 0x12c6e149178096 0x24ce0258fea925b 0x3a2a4a0c04b1f91 0x12c4e049478096))) (q (q (w 0x25660258fc492a7 0x2c9a4b1c04b2061 0x12c15749698096 0x25c60259012855f) (w 0x2ec24bfc04b1905 0x12c22749838096 0x1a1e0258686889f 0x2b6a41fc04b107d)) (q (w 0x12c24949858096 0x1a3e025868e8927 0x163225ac04b0969 0x12c423458d8096) (w 0x5960258164908f 0x400a4c3c04b14c9 0x12c3f4498f8096 0xb5e02582d68fd3)))) (q (q (q (w 0x1f824c8c04b1e3d 0x12c0e247e18096 0x264e0258ae0838b 0xbaa480c04b1201) (w 0x12c00942eb8096 0x266e0258a4a8027 0x724cfc04b13a1 0x12c06a401d8096)) (q (w 0x12e025901c81ab 0x26d62dc8a0502ed 0x26f62bd85b718f9 0x223421685df1a7d) (w 0x1f124e0c54b063e 0x10bc2c28193065a 0x13e20c9cb73085a 0x27be23589d1905a))) (q (q (w 0x149c3df49f38b5a 0x101c1ec47bf85be 0x2440d28e1c9403 0x27561c989d4834b) (w 0x284e1b481bf0e91 0x22a2513c3e3142d 0xb7c2428801031e 0x287c51d48018a4e)) (q (w 0x15ec2db8ec09153 0x11cc1878ad5143f 0x14a42db89a69457 0x7ec0f38712946f) (w 0xf1c0a1471387be 0x11cc23d8e749473 0x2e0c56a82b29493 0x28dc24f83530cf6))))) (q (q (q (q (w 0x2642525c04908e6 0x396c1574a558b36 0x5c60f7817094cb 0x29ae26e86a30d9d) (w 0x2f2254ac86b0dcd 0x18b625e89530c5a 0xdea15fc1bf057d 0x18fc1ae873301a2)) (q (w 0x1c6254bc2f71c56 0x1f3a3d2c71f0f4a 0x17041eb8197019a 0xa411288e50d4e) (w 0x151e2a3885e832f 0x17063b185af0f6d 0x282353c69f0ecd 0x2b44b84767862a))) (q (q (w 0x1c6a42fc505085e 0x7cc22d4ac98a2e 0x2b6e28b8008959b 0x4aa570c515095d) (w 0x7ec050412b87fa 0x223438d4ae783ce 0x2c663a68b729613 0x9dc344810113fd)) (q (w 0x2c965328b12963f 0xbbc05a81a70ecd 0x1bc38d476785ea 0xfbc44a89e50a2e) (w 0x2cbe03786f2964f 0xae259bc5af0ab1 0xeec146821d0686 0x272c0d64b3b84a2)))) (q (q (q (w 0x107c44a8937016e 0x7ac5b4892108b2 0xd345c640b7878e 0x169454e41ad8d3e) (w 0x2ae634f8ab89243 0x2259ec1b90869 0x339a5a2c1e70bc2 0x31b41948f050196)) (q (w 0x27525a5c7c509f2 0xc6c5bb4b4d8b7a 0x1c5232ac6550e2e 0x2c225a9c65309c2) (w 0x2d7e3768d2f0bbe 0x2d9e3da85171131 0x19f633e810d0e05 0x82448b80290fa1))) (q (q (w 0x27144ed8ebd05f2 0xd641eb842d085e 0xe841fd883c87af 0xf2404047038736) (w 0x5f45b288f08103 0x11f402b893f0072 0xea41b5895f10da 0x20433288b10716)) (q (w 0x23c201cc3c904b2 0x3e8c436408196c6 0xe2c4aa8ea306d6 0xfc41ce417d8792) (w 0x15fc4908a048ccb 0x5f412889231d1e 0x3e0a01cc0391346 0xa34324417d8c3e)))))) (q (q (q (q (q (w 0x184c4b2483d843a 0x12c22fcc5f9022a 0x2d02458c69f0a2a 0x24861e28a271d1e) (w 0x23c24b2c3df1ab5 0x73c4b84a2788f6 0x22d41af83f1085e 0x25bc0e7c95f11aa)) (q (w 0x2dae4a680390532 0x19525b6c2591df1 0x268c12c8e250d36 0xd345a386c10d96) (w 0xf1427a83e11246 0xa640e744f596d6 0xf7a01cc94d0072 0x2484478895f16ca))) (q (q (w 0x2bbc27a803912de 0x248c3658b468073 0xe412c89a304a2 0x73e1a0853a8073) (w 0x268a27ac69d14e5 0x270c074902905d6 0xbae4918299116a 0x2a3c11088171345)) (q (w 0xbac4a683c30582 0x1a7c45a812500c6 0x1e22160c9230686 0x40a439589a30fd2) (w 0xb0446a80ed06f6 0x242c16e8923116a 0x72160ce45046a 0x1b243618de31b0e)))) (q (q (q (w 0x392449182c1102e 0x287c30442c1916a 0xea430442eb8682 0x21b232ac51503da) (w 0x1fa650b8c9d18c2 0x2f72490c23718d5 0x1f44427822706c2 0x3e413787cc951f)) (q (w 0x2dae6b58f8d073a 0x39409a81bb0fdd 0x6ee13781c509f6 0x285c43682631681) (w 0x20c443941c594a2 0x40407e84f7096e 0x249401a88dc89f7 0x285c64e8874806b))) (q (q (w 0xff4009487398c2 0x2dd62e68cce9683 0x2dde1ef81f908b9 0x2a525c4c6a30f11) (w 0x1de42a684831062 0x159c54f879d0e52 0x2bc2fd47798b9a 0x15343348778815f)) (q (w 0x2aec1ce83070e52 0x1d4c2b38a9f0f3a 0x15fc0a447798b9a 0x198c6ae479d80c6) (w 0x2e7c3c946638e4e 0x1cb4331854c8f27 0x1e4c1d0454d8b9a 0x1cc41ca854e8f27))))) (q (q (q (q (w 0x8bc62587cc872b 0x1b9a54ac2a30662 0x2bc2fe4abb8d46 0x23141e288ba815f) (w 0x101c4934b8b945e 0x358c4a74b978ef2 0xfa61e383e89737 0x1e4a5cfc34d08a9)) (q (w 0x31d42a6865f0cd2 0x17341ca840d081e 0x142c26b88668a9b 0x2bc27e88430bf6) (w 0x17343a98f5d081a 0x16c43bc840f0ace 0x13442a685528cbf 0x187a3c9c5cd0202))) (q (q (w 0x19a4241882f1712 0x20c427c46698742 0x1ccc33186a90906 0x16b42d386690a92) (w 0xe543b8854d015e 0x17342b38eb10ef2 0x43c47044838ea6 0x43c1e388c2821f)) (q (w 0x1d4c75887931716 0x101c5cb865f0ace 0x15262e6877907fa 0x15fc3a38d9f1bfd) (w 0x18722a6cb9b0712 0x153446181010906 0x101c1fe85670a92 0x120e32f8b970ef2)))) (q (q (q (w 0x173475887930ef1 0x230a2a4c7530ace 0x15262a48779080e 0x153605781d70bf9) (w 0x1fdc07980d10871 0x2b0401486a30b7e 0x16b42d3837906f6 0x4947588c510a9a)) (q (w 0x120c1ab8ced0a92 0x1de41fe840f081a 0x1d4c1c885670b9a 0x10e628a8714881b) (w 0x15361d485151f49 0x2ad41c185d30fbd 0x137446f840706be 0x18763b88b7f1582))) (q (q (w 0x254a32fc3a917e5 0xf7c19a466386c2 0xd0428a8608866b 0x1aa62e3860c8cd3) (w 0xa1e1d38287012d 0x1e4e295847508c9 0x11925cbc5170141 0x11c33e4ba98a56)) (q (w 0x1bf60318b7d0dfa 0x2ec60fb81e50141 0x2cda50ec69d1439 0x2cde2ba85270ec6) (w 0x1125dfc3411b89 0x164c2f64045876a 0x2f0634d8934876b 0xf0c5318943027d))))))))) (q (q (q (q (q (q (q (q (w 0xea40a44bc9821a 0x29fc48d4bcf83f2 0x2b6c4514bd1932a 0x2f4e0fc8b7707be) (w 0x38ec45389371525 0x250c1e1857f15a2 0x2df40238bc914ae 0x1822022c69f008a)) (q (w 0x164c4518a578a2e 0x18c0224bc98be2 0xd0c77c82d8808b 0x92460a83450616) (w 0xb661e1836f050a 0x794185c3a90285 0x1bfc4ed43458222 0xdbc6a646ff938a))) (q (q (w 0xcce1998f7c97af 0x15c02e8bd710f1 0x2e040b189da97af 0x26644ab81638c4e) (w 0xea25c0c04512ce 0xb845624bd998a2 0x1df41fb83db0862 0x28d439a814b12ae)) (q (w 0x3dc40e6891b021a 0xe2c1d4822104a2 0xda4553899514e2 0x26641e18b811262) (w 0x2f42170c04512ce 0x23a44cc8f4b154e 0x39e44ab43db85c2 0x4941ed8931114a)))) (q (q (q (w 0xb8402289671332 0xf6e4e2893085c3 0xec44b686510f49 0x3a7c0868091069e) (w 0x234c24c88791a9a 0xf0c34e8a8d08ee 0x18c33e80471296 0x21e2218c2e10eca)) (q (w 0x35343a283711506 0x2a3402384310f42 0xf0c031869d0cfa 0x3e8c43c443185c2) (w 0x11de3a3837106de 0x1e8424cc0470519 0xf0c23b8d4d125e 0xd544f6447785c2))) (q (q (w 0x1502328c3691262 0xf0c555467d8752 0x1cd623b898b1236 0xdc46a6805d1ca5) (w 0xb841e187350f4b 0xb841e187a48e6b 0x262c1e1895c8f4b 0x353404884770f4a)) (q (w 0x10c44ca865105c2 0x3dc41ed40918e6a 0x2f5c4ab8eb30442 0x24400b836f050a) (w 0x2df417087650786 0xb867cf89388123 0x17451843db8122 0xf6e1e183db1132))))) (q (q (q (q (w 0x10c61e180571461 0xdc41d8876505c1 0xf0c52f84311102 0x35321edc09107b6) (w 0x10c63b288991b7e 0x12bc44082850189 0x1741e1857f15a2 0xf6c0868543008e)) (q (w 0xf6c0888a610122 0xed421840c58d3e 0x15c0188ab70a7e 0xa2458187471102) (w 0x31405088991a9a 0x150c1e187650d3e 0xf6c088810d0122 0x2202018c09105c2))) (q (q (w 0xf0c45982d909aa 0x18c1d48ae0818b 0xb862db815c850b 0x50c29d81ed03ca) (w 0xdc41d4852b146a 0xf0c5e082d91102 0x3120f2c63d0062 0x79408681111782)) (q (w 0xd1406241e58c7a 0x18f401883c31782 0x2242062c1e5001a 0x24e20f2c7470e72) (w 0x179421882d994fe 0x228418881e50a76 0x24d419982b7121a 0x7dc0508289018a)))) (q (q (q (w 0xc41d48e390292 0x1af449341e58786 0x94c2a0890d0b4a 0x24d400781e51316) (w 0xea40a2810d018a 0x2432007c3c30062 0xdbc2ce8d4d05b2 0x4340fb800f1102)) (q (w 0xf0c0a28e390292 0xc41d480c5126a 0x203c2df400f80c6 0x3160fb8c068063) (w 0xeb41d88187037d 0x4441de8a68828b 0x5141c54187834e 0x26c1de8369030e))) (q (q (w 0xda47cd41878222 0x375c3e241a7877a 0x806309820083cb 0xef41b485771f39) (w 0x268c35c892284a7 0xda41c5824f0496 0x2a441d642b7877a 0xa9c4d1826d13d2)) (q (w 0x268a16cc3bd0d66 0xc4634586890cea 0xc9c62a83ef05b1 0xd1636487c485b3) (w 0x378c7c88ca71366 0x23c44af8e5b15d6 0x248c12f84bf1346 0xc4411088b505b2)))))) (q (q (q (q (q (w 0xda4485838b056e 0x63c36f42b7877a 0xa1634f828485b3 0x168a188c5751545) (w 0x171c00441ab8356 0x149c58583b087b7 0x10c63a387390a56 0x117223bc5190c35)) (q (w 0x13561ef84bf95ce 0x12c62588571008d 0x149225fc349097d 0x2b6a292c0d70202) (w 0x2b9c26a88950f62 0x2da2d1c3df0dea 0xea434b40b787c6 0xc640da8dee8c27))) (q (q (w 0x39c45878af10bf2 0x1dac2938da30aba 0xc6608a85731ca2 0x17e6420816107d5) (w 0xe24214803707d5 0x17e230dc3bd06d2 0x10bc54f8ca31a4a 0x186c491877d07ee)) (q (w 0xe244f0891b0ea2 0xef42148125110e 0x6cc2f745f986d2 0x15042348a3a8c37) (w 0x121c30d8a068ca3 0x14ec2dd8487890a 0x289230dc2df0ae2 0x17e448846978a96)))) (q (q (q (w 0x24342bf8a7111e6 0xd4c0238fa48bf3 0x187a35ec5150682 0x14242c284dd0dc6) (w 0x2b045bf87990f36 0x2e446538cab19fe 0x244c443891107ee 0x1cd649187710e9a)) (q (w 0x17e445e890d006e 0x187a3d2c8f31226 0x20fc28485b30d86 0xfcc1968de30f16) (w 0x1e24217843507ea 0x11fc242874f0d12 0x221c29385af0ab2 0x21063bb83411226))) (q (q (w 0x16cc3e286bd0b31 0xc9419683f50b56 0x21045078b130f16 0x244439a87770eca) (w 0x1e9446c84a1038e 0x22f4486888711e6 0x73a39ac9130bf2 0x25541fb89d708f6)) (q (w 0x24441f580371246 0x244c1dd85f9117a 0x17e6486873518de 0xa1a39ac63309e9) (w 0x93c6a74287843a 0x1e4e3c985408f4b 0xda41dd89090715 0x16642df48418a56))))) (q (q (q (q (w 0x1e2c27f85ad0b4e 0x234e1bc822b06f6 0x1e2a497ced51201 0xd04497891f0d7e) (w 0x247a497c9110eee 0x1e2c2d28a1d11a6 0x1ddc49783790442 0x24441ac88f3110e)) (q (w 0x8844ae48d38bf2 0x18c2bf8e39138a 0x22f448883c30bf2 0x3832469c8f311a6) (w 0x24be75e866106b6 0x14e24a5c30704f9 0x19ba4b6c98d0af6 0x12044a5c66b1296))) (q (q (w 0x1f34417880913c3 0x28ec11f822b1d7a 0x188c342856b05ee 0xc2417f842c94bf) (w 0x29a62a5850c94c3 0x126a541c5751b55 0x234c3458235110e 0x33fc3f54a8d8bf2)) (q (w 0x308c192899a8fd7 0x266e443842f085a 0xfcc67f8c2309ed 0x2444443899b07ea) (w 0x17e646985f91226 0x1e2445e86c11f2d 0x17e448f89110eee 0x26dc48845f9951a)))) (q (q (q (w 0x14a462448d38d82 0x1edc2f588891802 0x17e420d87c10f06 0x722f5c8d30eca) (w 0x3444e28a790b0e 0xdec3c486c30e66 0x1ddc1ac82f7110e 0x188c269891111a7)) (q (w 0x1f043c08e429337 0x23cc71988d2951b 0x1a3439e89110a66 0x134e26985f91336) (w 0x29e411085a5159d 0x1b5c4888533938a 0x3164269891f1e3a 0x1c6a269c5f9151a))) (q (q (w 0x1f043d485df1112 0x1854573860e8d1b 0x17ac26947a98f82 0x134c560892289a7) (w 0x234e4e289108bd7 0x19e360877100cd 0xf7c0f9847b0cd1 0x149c2b884869337)) (q (w 0x19c5dd88d2890f 0x19e2f584d31246 0x169c0e88ca319d5 0x141c2fd860109ba) (w 0x1b8435186e50e32 0x1b043b88d5d0b9a 0xf7c35345fb8ad6 0x16c537891e91a7))))))) (q (q (q (q (q (q (w 0x244443189c51d26 0x246c3b588371606 0xbdc34f88d30bf6 0x1a5402288bd0d82) (w 0x17e42148a3f077e 0x134c49185eb00ce 0xbdc44386fe80b7 0x24441f7892306b2)) (q (w 0x183a02dc4d300b6 0x1e2c5b285a50a2e 0x1e6c2e3843b087a 0x19e1f7874d0efa) (w 0x2d9457383df115d 0x248c4888067082e 0x3a3446c88a30836 0x19e02d890d0bf2))) (q (q (w 0x3a3446c8b6511a5 0x24443bb87890d82 0x28fc2fc805b121a 0x38fa21dc5f90852) (w 0x2b1413a84db09fa 0x6fc1648cdd1476 0x1a2c153826d1a8a 0x22f43d2856b123e)) (q (w 0x51407b8111022e 0x3a3446c88870442 0xcf418f843b11e6 0x2224601891b0316) (w 0x24341b485f90772 0x24347d8806700b6 0x27e208bc5f900b6 0x2444360853b0eee)))) (q (q (q (w 0xc6c22e871b0862 0x13541ef83410a2a 0x16c48685f90772 0x62e092811700ce) (w 0x62c218cb651221 0x16c4868e8d11b2 0x434431418b8bf2 0x2d8c5e78613005e)) (q (w 0x62c45e8fb10426 0x1ddc74688d90772 0x17e402d890d1222 0x2ddc7fa84d4805f) (w 0x12920c5c77116c6 0x62c4e58b7f0b4a 0xeb408b8e8d11b2 0x1ce466b89230772))) (q (q (w 0xbc6a2876b0876 0x16c48685f900ce 0x17e402d890d1f62 0x16e0f38888805f) (w 0x115a033c0c108ad 0x16e1ef845900b6 0x3063a986891411 0x244208bc5c70c21)) (q (w 0xd8c78d418b8eee 0x8c01482a88427 0x1dcc3ba84f88053 0x10ee35d89c4875b) (w 0x243c4868357110e 0x80c45e443d805e 0xbc4cd86551226 0x2eea269c54b08f6))))) (q (q (q (q (w 0x11ec1a084d31b8a 0x136e2db8c5889a7 0x244227ec06f0f79 0x6d42f645eb82ca) (w 0x17c1c645f98f6a 0x19561b58f188bf7 0x1aee024803b0cad 0x14ce3bb89bf0a65)) (q (w 0x20de39985870f15 0x27e61f78fd31221 0x17ae01785eb121d 0xe840ed80eb0375) (w 0x4cc1af8cd915fa 0x1b242df41bb826a 0x24520edcbed0f0e 0x301209fc13f01ee))) (q (q (w 0x11b405949158b4a 0x24542a0818108ea 0x50c0a4802f1882 0x24542dc81eb0afe) (w 0x2f34345849a8167 0x16942a08473123e 0xf1c479890d180a 0x221c2bf80b30796)) (q (w 0x1cb42fb80ce8167 0x26b42a987f503b6 0x5d42b0859b0b92 0x3ce43d28f05123e) (w 0x33643bb890d110e 0x4041af839f0806 0x100e017890f0ea6 0x23cc4e582771451)))) (q (q (q (w 0x584201836d14ee 0xd7c1d0826d121a 0x246c2a489230202 0x2cc45e85650ae2) (w 0xbc48787530682 0x1fbc29089ac8b73 0x218c782801f02ea 0x2d841b5836d11e6)) (q (w 0x33641d085b9071a 0x246c080890d06be 0x22f42b287530ae2 0xd04017890f0166) (w 0x26a4201401f9222 0x244c059899b117a 0x584017890f02ca 0x380a059c91b1222))) (q (q (w 0x24443bb80b30a56 0x156c2ca853a8167 0x200424282df0c36 0x5d60c780b30a4e) (w 0x2cc0ba85271151 0x2434273891f0442 0x396c6f183448167 0x220bacf910f1e)) (q (w 0xf243ce43458a2a 0x148645080088807 0x11ac0158027026d 0x6542e881a0804f) (w 0x38ac108419581fa 0x142427b88110f9a 0xd5c5ac8a670336 0x8461fc8e728343)))))) (q (q (q (q (q (w 0x28da2adc6ab1a91 0x152c3dd45b98682 0x1f0c26d860a8b93 0x136e2a585af0b92) (w 0x184630487a70c21 0x2a5c31f8b0709f1 0x1b0c364837916fe 0x244230dc7711582)) (q (w 0x243c1ba89c3087a 0xb7c243443d805e 0x134c0c58806890f 0x3b407388d91c56) (w 0x28fc34f863b117a 0x221c48f85991776 0x10f449185eb1226 0xd5c1bc822106f6))) (q (q (w 0x196a0c5c02f121e 0x11cc34c8ac713fa 0xd5c1bc82210316 0x2e5a0c5c02f121e) (w 0x2b9c30686090bbe 0x33dc00f84e6887b 0x24342f5891311b2 0xbc4fc890e89a7)) (q (w 0x1d1c6cf86548b33 0x1dcc26b86ce8c77 0x16c45b1887d0c06 0x62c31e84d30392) (w 0x15fc45e85651bca 0x33dc00f44d38682 0x134c0b985b111b2 0x62c48685eb1226)))) (q (q (q (w 0x2cc1c6401f8682 0x5ca059c90d0c76 0x2cc46c85b109ce 0x2ce0c5890d003e) (w 0x244c05984311aa1 0x13ea059c18b0bd6 0xc2411383a100aa 0x20bc5b587cd1ad6)) (q (w 0x309c6398eeb0902 0x10c6345875304ee 0x121c16f859516a9 0x2e32243c691090a) (w 0x14542dc830f0d32 0x145426d8bc289a7 0x1c6a2cac01f0166 0x177462c86ef01c2))) (q (q (w 0x36ac3058ae708da 0x248c44485950cd2 0xf7c00f84db168a 0x2cc28a85eb1226) (w 0xe561ca83a081c3 0x23cc13b84db9756 0xf7c3a98ab90a1a 0x15ac28a85eb1226)) (q (w 0x1656017890f0202 0x22242ca8a4f0be1 0x182c0f38ae70b8e 0x17ac48983df0cd2) (w 0xe522cac91b0a2a 0x1ee413b8e810b8e 0x1e043768599144a 0x31644798b7f1246))))) (q (q (q (q (w 0x16942bd85b7035a 0x246c2b581010b2a 0xbc487875301c2 0x17ac48983df003e) (w 0x63a070c0b30a2a 0x23cc415835f1dba 0x197c00480f71222 0x22f41e381f90c26)) (q (w 0x2cc1ef851501c2 0x244c017890f003e 0x7e0c5890d0bd6 0x652017c7df1569) (w 0x2252059c1c1081e 0x15d42d785c10116 0x3863be820a8117 0x62e49284831261))) (q (q (w 0x34c2c782390f9d 0xb1c3cd8c9106f2 0xd5c17b8ab507b2 0x273c47a40d38efa) (w 0x82e2a488cc832b 0x2802124c2490e69 0xde2163c3590efa 0x1e245ea872b0472)) (q (w 0x17e4697440f930a 0xc1413e45498dda 0x16561848e308b1f 0x16660e181d50a11) (w 0x36822f5c5850c01 0x17ac30145f98b96 0x18ee2ad861e8bd7 0x281a32ac5751199)))) (q (q (q (w 0x3b54756465f8aea 0x117c20f89368d57 0x3d141c746ef88b2 0x1cd614c8a53142e) (w 0x250c20e833908ad 0x13da19cc3cb0dde 0x3c1c42545038a06 0x1b4c5af46ef815e)) (q (w 0x7a3d2c6ed16ce 0x396c3e247a7868e 0x20465f5801e8f77 0x20ae78380af0a11) (w 0x1b8430f8ca50f2d 0xc7c20087191bc6 0x10bc36086c30d92 0x145434f8789086a))) (q (q (w 0x1d342b5856d038e 0x1724634484b8ee2 0x159455185b70af6 0x218e2b589310ada) (w 0x221e4318baf1271 0x212c47a8a65085d 0x71c443830f126a 0x24e42b589311116)) (q (w 0xfdc493484b90c6 0x1b24692878b0326 0x222c47a8ac10d86 0x218c49c87710e9a) (w 0x236c23d830f126a 0x15ac498856d1096 0x221e34288008327 0x1d5c38c85851a79)))))))) (q (q (q (q (q (q (q (w 0x1e2c28a83430d3e 0x2b0436086c30d92 0x1dc40c98a7f003e 0x236c23d830f126a) (w 0x15b42b589311096 0x64e43189390e9a 0x15b42b588011261 0x171c3b585589097)) (q (w 0x19ac3cb892508fe 0x1c6c47a86e1184e 0x222456086c111a6 0x188c1ef8515168a) (w 0x15b42b288871096 0x24a42b589310a4e 0x15663b8874d0326 0x156449a8baf134d))) (q (q (w 0x15ac49885270aca 0x31a42bd8afa8ab3 0xd2404587810f06 0x64c49485591272) (w 0x22e2b589310ada 0x15661af84071579 0x14ec23485a51b91 0x16b47f6484b8a7a)) (q (w 0x218e6f28ec5119e 0x249a443cbb10011 0x22f649488a982ca 0x233e28a854b0c15) (w 0x45a46cc9b7124d 0x114c2df41178372 0x23242cd8de312b2 0x114e216832b1c1e)))) (q (q (q (w 0x180209ec5cf0279 0xc420c8c5cf0322 0xfdc5bf89d70b4a 0xd2428a80889193) (w 0x95612a801e8113 0x14a479c75d1c01 0xb9c174802109be 0x3cc4011837e8043)) (q (w 0x70c6eb822d09ee 0x8e01e8327086a 0x2c84180822d0041 0xc9c6668dd7085a) (w 0x10425940218046 0x8b40108b95054a 0x70c6eb842d15e6 0x119a011c327086a))) (q (q (w 0x125c4d14053874e 0x1bc05541c39332 0x1a0c5148995090a 0x4400c846285cf) (w 0x13b44c442e98036 0x37143a3852b0a52 0x93400f43019d8e 0xe9e1a08a4a849b)) (q (w 0x388224bc5150e15 0x1a2c55686c1136e 0x137e13b826d0092 0xb9c0e186171c41) (w 0x265424280ab0dc2 0x1a0c13b84df0d16 0x1b045a341c384da 0xa641d3840d15ba))))) (q (q (q (q (w 0x9b434186df0386 0x10b2173c2770092 0x13f21d3c2a10732 0x15442e387310346) (w 0x70c3a983a70aa6 0x11fc36f873d0726 0x1a0c13b806f0156 0x15ec00c41a384da)) (q (w 0x14c45086110b7a 0x3e8c2868a2513aa 0x159c46885150a96 0x1a2c0d185650ad6) (w 0x1cf41c986490386 0x9dc34186df0e86 0x18d2029c2e704da 0x25aa0d1c3930f82))) (q (q (w 0x1b7c39e81a300a6 0x1a2c341827704da 0x25b47a4405385ce 0xa8456c43a78682) (w 0x1a2c17380531346 0x13b61ef86688543 0x2d244ad44fd881a 0x3d241e687150d82)) (q (w 0x13f42d2857b0b6e 0xa844b583df0e26 0x14c4d1840d0a2a 0x1a0c34581c305ce) (w 0x3794017405384ee 0x101c1af8777136e 0xbc2d68b7e805f 0x70e0078924805f)))) (q (q (q (w 0x2caa150c515110d 0x293c63442e78e9e 0x7a27ecbfb13be 0x2c6c3cc45538db2) (w 0x16143ab46118e9a 0x19260b288c28c6b 0x58c73c46d99182 0x1b7e195897082c7)) (q (w 0x1842385c341134d 0x6f40e587c50d46 0x16ac56084dd10f6 0x10ba0e5c7710f16) (w 0x72e0e586119636 0x1dc43aa83ff1375 0x1d340ec879a87ff 0x21ec1ff81cb1636))) (q (q (w 0x211421a41cb8ee2 0xffc3b880d51322 0x24b43518eb081ab 0x10b421a81d50bee) (w 0x1e6a0eac5ad0e9a 0x18443a6842b0bee 0x37943c58ac103aa 0x72e3b881cb10f6)) (q (w 0x16ba0eac25f003d 0x1d44466872116c6 0x1f0a0ecc74d11aa 0x7645b1854b0caa) (w 0x1da467487a30e42 0x149c3a583690e9e 0xdc45c8751119a 0x1d3446a82f7117e)))))) (q (q (q (q (q (w 0x97e0c7866683b3 0x235401b889f1171 0x184617b88bf0e9a 0x19562a585af13a9) (w 0x1d3c0ec873d0c22 0x1d44466874d11aa 0x144e289801e83b3 0x184601d86d716a5)) (q (w 0x23fa0cbc5ad032d 0xfc442f42f985f2 0x15d4290466786be 0x1c4a290c5af0b82) (w 0x115a389c515031e 0xdc43a447219146 0x72c462474b9752 0x1dec33988388ed3))) (q (q (w 0x28346d446738f32 0xdac788485f8ee2 0x14fc49f85fa910f 0x3b246db489f8b4a) (w 0x227e2398621113e 0x1c9c44f852b1911 0x2d8c45c489f88e6 0x309c468889f07c6)) (q (w 0x361244fc0c10e4e 0x1a647eb490d8426 0x11fc44f8341121f 0x1d4c61388d10ce2) (w 0x227e13b86890532 0x192644f86491189 0xa444fc21315c9 0xa43158ae49223)))) (q (q (q (w 0x3b7c1bd80cb0182 0x244e1ab82770d12 0x245632488bf10f6 0x18a425c8fb30d9d) (w 0x27c46dc8de30e4e 0x22fc1ab887b0182 0x12e648a86490c7a 0x12e625c8c2711a1)) (q (w 0x268a324ccbd1b01 0x169c2c28b370f2e 0x137431487270d9e 0x24541948502922b) (w 0x1e244ca864905fa 0x40407e847f0f16 0x19c4393862b115a 0x30461389af13fe))) (q (q (w 0x9dc34487531dd6 0xa463645038972 0x20bc41a87cd0b36 0x246e0468d06922b) (w 0x166c02780291a09 0x120441788350f9a 0xfc32482fd01fa 0x243a48fc68904ee)) (q (w 0x18ac23f891f0aca 0x27fc0608671135e 0x1a2414c87531dd6 0x2c7c25c850304ee) (w 0x13743e244b98972 0x1e246f2878b1bae 0x66c01f83f90a07 0x18a4393827713fe))))) (q (q (q (q (w 0x19c634489af0182 0x2da41f482211959 0x23b449a83e987c6 0x19c44b58b631226) (w 0xfc61384b9024a 0x304393827713fe 0x19c634489af07de 0x12e43c584730675)) (q (w 0xcee33880c10e4e 0x26ba338cba10c01 0x17c29e490f8d12 0x7a48fc3c71686) (w 0xa43f049239446 0x2ef47a44029846a 0x125c1a385b70af6 0x256a1a3c51512d6))) (q (q (w 0x12e41a389a31e4e 0x59c08443478676 0xdec1fc878b1226 0x4261ab84b9024a) (w 0x4244b583df068d 0x304613819b0e4e 0x3e945ac8bcb19da 0x1d4c1c883a90a2a)) (q (w 0xd5c19d84b904ee 0x4245ca801e8213 0x270c119890c8213 0x304315835706f2) (w 0x426023810882cf 0xf1c1a3c965003d 0x2f8c3c647e183f2 0x14541ef80890b46)))) (q (q (q (w 0xea424b85a51a82 0xf1c0608c270e4e 0xcec1ef84b903f2 0x22461389348113) (w 0xcec25c854d0212 0x153425c4089808e 0x256a060c0470676 0x309c4b5810982ca)) (q (w 0xc02044c0890182 0x19646f389610daa 0x30623983790442 0x1d4c1c88ced02cd) (w 0x2242a1812504ee 0x249a0b3c3570972 0xf7a2a6c1671a22 0x1d4c42f45a38676))) (q (q (w 0x12e419d80890aee 0x1e0c2718c68921b 0x170430680090f02 0xfbc48689390b5e) (w 0x59c0448577121e 0x168c25c833b03f2 0x59e0b3854d1252 0x1340a380f713fd)) (q (w 0xfbc22e831f0556 0x15dc13b8689121e 0xf1c19d81f90112 0x2a920a3c4b902ce) (w 0x51c487816787e2 0x15dc3a9885f12be 0x51e25c833b0112 0x12e4271c5771b51))))))) (q (q (q (q (w 0xcec04481470b5e 0xcec2718088828f 0xc4404444b98972 0x51c19d84b90afa) (w 0x22e408088e8828f 0x12e41f28acc8973 0x1ee42d785df1156 0x16bc2ae44e38692)) (q (w 0x259c29385750ec6 0x1a8c2d9817c8a9b 0x1ddc6f187890f16 0x116c1f188be8afb) (w 0x22e400f81f315e6 0x1ee42ef888909c6 0x278a2d1c8c50692 0x383c4c9885f8652))) (q (q (w 0x4042a684e3003e 0x1b842be85a31dd6 0x33b42d08afd1a22 0x3dc4f2840507de) (w 0xe4413b835f0742 0x4041ef89f68a9b 0x23c22d1c47b03e6 0x23540b385a30afa)) (q (w 0x2bf40a386890a9a 0x279413b83a10b42 0x227a2a6c75306be 0x276c4e28233044a) (w 0x23c41f489390b47 0x168457e81670afa 0xfbc1af839119da 0x33b42d1489f824a)))) (q (q (q (w 0x5022d1c35f0722 0x11ec3048541093a 0x28e446d490d8752 0xd240fc83a9121a) (w 0x7b42a5890c921f 0x3dc2d1890f11c2 0x2436092835f0742 0x1a242a6889f0afa)) (q (w 0x168457e8d11028e 0xd7c3a9827713ca 0x23f22becb650a9b 0x227e7bf83131da6) (w 0x243e0288ccf1a51 0x15f468887c1021d 0x1ab460449138a9a 0x278c3ff84bb0efe))) (q (q (w 0x10141af890f0a12 0xaa440e8a948977 0x4a404685090556 0x171c25d812983a2) (w 0x3bac2b689130f72 0x2bf468881470dc2 0xe4467683a10b42 0xd7c4f2840507de)) (w 0x1d4c34482770a9a 0x7ff8afa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,10182728842672787832839),(4,9445732883617782431840),(5,9445602263833748250784),(7,6752319071829623316532),(8,128657491853445),(9,292768064330964998),(10,1144050109400924263),(12,128657491853459),(13,128657491853475),(14,2211045117289995661971861276868614),(15,1409068),(16,3578961113415510466569),(17,38084742278974234580852777),(19,11953886518317070680089),(20,17282053283473595091009215321568616454),(22,3984965150914137309189),(23,572010482949873692),(24,162185079373900),(26,869294787264938012),(27,140200014946461),(28,139650124816510),(29,15638241382),(34,106115154387097),(35,14362927207),(36,15369789542),(37,217710416633932),(41,57728051781671),(42,468396903785332753),(45,869299194305118304),(47,1031440325292630162),(50,756688309946753156),(51,77378373754336014710923415),(52,9445602263833815474336),(53,3246919708542524096529),(55,17114718310),(57,1153051262750949478),(64,1144000075715788897),(68,963830800309477417),(69,98962019614745),(70,1823983139865886726),(71,9076870068534930620518),(72,100616656592982),(74,77378373745326614822183049),(75,1044959372793659494),(76,9076870068534930358374),(78,83021651206199),(79,100617461989529),(80,11678236816),(85,1071984267951915110),(87,436900847076179985),(89,572010482681241625),(91,633902377547699725215223488665),(96,8449626718033626439730),(97,9445732885817342435424),(98,7969822195092963860576),(99,8412165693312111845417),(103,45860840600734714319764530182872047638),(105,2576106198771910675169200862101510),(106,572010483352444934),(111,77378373745326616365867168),(112,74357498213433237096063031),(129,1062978720044064788),(130,5152044032257279179542126351687710),(131,69825498456095),(132,125351036985399),(133,10256777044239291965458),(135,864744459064385564),(137,65289927187899670831825049),(139,8117540284307367256097),(140,59380406329385),(142,436899745752227865),(143,963857191877664914),(144,963870386419859607),(145,963870386419851410),(147,1053962173263757483),(148,9500842315914423010869948175453323503060228653062),(149,4685873850826881409049),(157,257520848017082000808675057681),(158,35666890743346461774700575),(159,55616491349502043032576053),(162,470472832268456844783858786454),(163,60480052191273),(172,99516138307731),(177,4685765761137155178502),(178,4362559543),(179,1144019862696714295),(184,8117436686677698650257),(185,15302230108),(186,250091695627781869707743961094),(187,65289890294415920385376392),(188,39216708723984610932953954258514305074),(190,4649079464413601824814),(195,824258248886706329),(197,7896026217644439642164),(198,549474892626935839),(199,1908838),(200,3579064714900986650655),(201,810696865556627481),(202,54407860475112470654386221),(203,11145165507306467136602391290317353798006185566214),(204,572022027821924383),(206,92365755097128),(208,1182076979236377718845021626878186423802970116),(209,140204511338598),(210,56825859918007590047637636),(211,9076770962402073321622),(213,75566055071195379098968215),(214,77379406898120326785802409),(215,311992930234601781033416589337),(219,468429892758118441),(221,1315874649765010579662834501224707134830215174),(223,16577388646),(225,6641589058989466239028),(226,628942758081436107518057357438),(229,83571407069208),(231,14765670496),(234,125906229436460),(235,158470228893074475671022075910),(236,100615515463704),(237,1837535724955205722),(240,88521357631584),(241,106114751668377),(242,2150175605558333567899366647382022),(243,106113677910112),(246,88521223381088),(248,88521223315552),(249,106113677893728),(251,88520954880096),(252,106113677860960),(253,106113677795424),(255,5940563246247708852321),(256,628931574336877928096916750433),(257,9408659227293394673689),(261,7895891080516546781208),(264,4353931536691911606319),(265,531454995149791251),(266,100617462030469),(267,9076653869361651818659),(268,125354526482456),(269,103366241099939),(270,15637749862),(288,18112881600829972576669697783602659332),(289,247603725516211175524654956548),(292,15369314467),(294,125905155678252),(297,968374537346556000),(298,125905424130092),(303,130857052069990),(306,810742502202318995),(309,454914143456436265),(318,10846928735012546469922),(319,10847144907794660253730),(320,454892702778204165),(322,108862993801312),(323,118208842719334),(325,96218610196582),(326,100616656707686),(327,40878466845031459660372780120577851494),(328,100617059360870),(329,819750800968704162),(330,128108473950310),(331,125905424122009),(333,35667149065308140458106903),(334,2393542227302386215730607370190868),(336,9445732883615500673120),(343,314468810239241448999983751174),(344,1153027620096893081),(345,70730204146705235658997925),(347,76773541869103832089215041),(350,869299743725199456),(351,1071982617677865062),(352,1143983581363085341),(354,1153052362061488304),(355,571989591960494106),(356,3246811620502199779345),(358,6778749005),(361,8670816488142069334179),(363,21103746043025664333762027195264606214),(364,140202900504678),(365,1062975417752035430),(367,16577650790),(368,995382389537726560),(369,36876259154194127336546330),(370,55528894341161),(371,60480052568134),(372,128657491853511),(373,77380624455282384385851488),(379,974901),(380,14810964797434470053576710),(384,9224480052670942191832),(389,828750302635278432),(391,15369732311),(392,14765711456),(393,99517413482653),(396,9371914364531688808566),(398,53330676506655),(409,55617339998828973620756616),(410,7121298999746523037792),(411,9445723876418326364256),(412,9445881489759759835289),(413,495452590369595433),(416,1777760),(418,1153043564894355552),(419,7121271974299863613484),(420,141304358510688),(425,125906228920416),(441,75566940577960761782354100),(449,69825297080375),(451,846777347407716521),(457,17114783846),(458,292182262275129493440568803350),(459,1697280615260121800708),(461,34088551759894),(465,55529901039657),(466,125357210992685),(467,8634103167071971737696),(468,14563876960),(469,869295345544568872),(470,26576117836),(474,1004424227301081185),(486,16040943718),(490,140203773485158),(491,36874635854231388117213190),(493,9445705857618749947999),(495,17248559200),(500,477902285819016984940834529318),(511,8523358255),(513,99517145022617),(517,7248552027),(518,69825498636343),(519,32644576203298393911607302),(520,106115020202153),(531,131407277252710),(536,255046176642821307215095316484),(537,3579082729848245305361),(540,1153052362330144864),(541,314454603663706471983749439494),(542,77380661285724537283264608),(550,16040452198),(551,2393470426779775550215495604109316),(553,237704134874965205968589357062),(560,108312768168068),(561,109412279795844),(562,116009349562500),(563,124805442584708),(567,127558718431396),(568,1876183),(571,92919471153292),(573,14832345184),(576,21878194247),(577,572010484828921908),(578,14430036070),(579,7969961819876558159969),(580,14094573767),(581,995414279334699110),(582,55528357437476),(583,124808999772262),(585,29319698045374844882812934),(587,1153042463839166560),(588,963879733946556583),(589,468429890140798982),(591,15369273446),(592,53330676260889),(593,631420753780200194819241025624),(594,15369732306),(598,70730720718609487263498373),(600,8560226108338286428263),(601,311979932621640291905047756806),(602,2398342471100334809094),(603,16624427273292065200537604),(604,7895909108656132816919),(605,6327999055120819251126638225087525447937977147961318685425670),(606,222658218901580),(607,77076142299430157857177696),(608,112710814679172),(609,1053969871523299533),(611,824254399589310608),(612,8117382639083049926789),(613,120407396073604),(614,129203489095812),(616,3579091737044815364113),(617,9445764408815643918432),(618,7121298997547969658976),(621,292182262275129489041381335062),(623,8449081711002539860007),(625,42373970057032148070216279916217073687),(626,1148553157863170223),(627,125908578435253),(628,9445777915215808602288),(629,1148553159608115375),(630,120959232376928),(631,633896635371543598595938058413),(632,32439150157850),(634,125909249368228),(635,1783450743219552262),(636,217710416576588),(637,160630559239852535145553000416857603227652),(638,8634049102982166028340),(639,15089675361768039424006),(640,7084396500551558438976),(641,302089409698813684315467268102),(642,35738087776304),(644,1765436344710070278),(645,184723389906960),(646,1153061706299474022),(648,14027432032),(649,1153052360249057324),(650,1712224),(651,14026940512),(653,29140078239749),(655,240188176235921611682650202128),(656,77380661420831977355223136),(658,14647120164125271072791),(662,609132695986992818824632541237),(664,10872832132),(665,125907235201077),(666,57181383008292),(667,8154348190872022229128),(675,28715309003609168383533079),(676,633902378359595184928595820641),(677,17249067104),(678,463923542137167913),(681,15906676780),(682,70124486763724767159984230),(683,846776789799190556),(684,69822948237354),(685,531485786106380338),(687,1108003716101988454),(688,1805968741356404742),(692,4685909894469454659609),(695,1071984266945257574),(698,14564384864),(699,119311441272928),(701,14832738400),(702,463903200903503901),(704,42540468463932275332985349595250565208),(710,4685909873026159288326),(711,10846969271807239315490),(714,4353900032388126728239),(716,14462684238689358585862),(717,1841997538375368710),(718,55617339989819574940057736),(720,69822948237350),(721,292171682956569622087360282648),(724,130854165962854),(727,140202699579488),(731,14832853088),(732,15369724000),(734,140202699612256),(735,224307486343244),(736,9445881521097653338208),(738,995415378107793505),(740,140203504885856),(747,29017724957496356041375762),(748,9408902454660233035878),(749,12913288357382577635358),(750,122610245099616),(751,140202699120736),(752,122609976205408),(753,122610379268192),(754,122610378874976),(755,122609573568608),(757,436899197540237344),(758,1004422578033639521),(759,1144036915529629793),(760,1144036915530088606),(761,141304291393633),(764,572022031244861531),(765,8449559148646590988434),(770,122610110439520),(771,141302076547168),(772,9445723876418527690848),(773,9445732885817342951520),(774,9445732885817342558304),(775,9445732885816805687392),(776,9445804948359854268518),(777,869295893421146208),(778,140202632290479),(779,69826370822199),(780,972883633726759057),(781,4686004475007150211078),(782,702631366697082908),(783,216061149134924),(787,69823350923296),(790,1360506088001894692133352805952626029389463556),(791,129757741686886),(794,3911142141423696576540),(795,129757741351014),(797,118781315708687754033987634),(804,2109583545926735179757018476068870),(806,130307430506668),(807,15772344422),(808,990910672190349348),(810,1148555358362189920),(814,77075773324007489383063655),(815,1108007568553853024),(816,16322195845417702990692356),(817,262470491963594772657156964356),(818,4353724367810517680166),(819,292766415063416838),(820,140752253616224),(824,866596112242148767599620784158),(825,21103969179243074555281873182136950834),(826,125906229338214),(827,125906229502054),(828,633902377916810256422140182630),(829,15369347174),(830,120959433646176),(831,15369699543),(832,14094491756),(835,255046175499060118203006107657),(838,77078282328929733648588896),(839,32040113180906587137638406),(840,1148536115432849510),(841,220459195646028),(842,7010591510958192271462),(843,1148555356684468320),(851,1153051258791469152),(852,9445723876415305941087),(853,125347882573849),(855,36876296268389996135145517),(857,57181383008297),(860,6778363945),(861,125907236061286),(862,125908444160096),(863,15369699421),(871,4021867644610805334060),(876,100065759207448),(879,160950945634244470109244817414),(883,1648378493627318318),(884,1648386740300103726),(885,1153061708111528038),(887,172883715516359265245601222197226005315590),(888,6789226070776260657254),(889,9445804952204587901030),(891,213862125879372),(893,828762947690086502),(894,125906363687065),(895,314472435577827228043444584454),(896,1941563),(897,2393485282060431514285922089877513),(900,7010587006259187490918),(901,125908847050848),(902,974956),(904,2576158191346718699954238591770630),(905,106113677443168),(912,77378373745326616365891728),(913,140199075274854),(922,6936804533563372568604),(933,75566940541912720491044996),(938,572024229798092847),(939,3911142140323983622172),(941,9076870068531105128550),(944,574464024742419781414476505113),(947,71333670860272776936456353),(948,105563317854232),(950,824251651548455014),(956,572010484828979255),(957,572022030372397118),(969,120960776298658),(974,101166412464281),(975,499958389490360388),(976,108864805871761),(977,1053962173263577112),(978,633902378359595184926246674528),(979,12953460780),(980,9408839397669386854496),(982,995348850271780896),(988,1153061708313116862),(989,30528697701501516841615366),(991,14899929190),(993,1153043564894724192),(994,32039854976019803309998086),(995,14462819345579271913478),(996,247601307516997993676629131268),(997,14610393299268996825094),(998,1769933346462285828),(999,222839484047765933886581817348),(1000,1787947744971767812),(1001,1062975417483559014),(1002,292172589650920822259486687236),(1003,311980235037580650697946431494),(1004,262474119626695481120495026180),(1005,120411020476512),(1006,14698610784),(1007,2474723869777703130305468794372119),(1008,869294244153262124),(1009,106115154485421),(1010,240180014990469989262147321862),(1011,262472608100382515613319692294),(1012,9371792767341615751294),(1013,1318487859785682539586872015896580),(1014,1801489334743490578),(1015,16624242828372074685399044),(1017,3252501),(1019,3350805),(1021,3252503),(1023,9408303380792774828057),(1024,14429241440),(1025,3350811),(1026,74356059205296692592320662),(1027,217711490449505),(1029,3252519),(1031,3350823),(1032,1044961020786016300),(1034,3350827),(1035,454892701838712838),(1039,3350833),(1041,158475367750253137817556353030),(1042,3350847),(1043,217711490408545),(1045,65134747961573578010833545138756894726),(1046,3252549),(1048,3252551),(1049,38387896309796549945917471),(1051,549504032302653490),(1052,4095654622005155168302),(1053,38387121451941820262121478),(1054,1108014713231712358),(1055,302093036734698111710867800108),(1056,116010759135401),(1058,15089873537195483340806),(1059,224304331923501),(1060,3285329),(1061,972892975481552997),(1062,15053020601789300105250),(1063,30529029805961730265759748),(1064,3285359),(1065,4685765757837815029766),(1066,3837138964855463813125),(1071,2555858464787174035735602555764742),(1072,2875675),(1073,436884901674196998),(1074,756693807639068712),(1075,8523710556),(1078,1144003375592931454),(1079,1026909785281298532),(1081,6936804533563641004060),(1082,729668911339962396),(1083,7969961819877565268121),(1084,963859390498111574),(1086,7248551965),(1088,810737003167514676),(1090,15905595421),(1091,125906699329699),(1092,12953460894),(1094,11879686302),(1096,74355948493304303560368272),(1098,140200686117008),(1100,140200551833744),(1101,864780198695960640),(1102,124806919266468),(1103,66497856869822970717274269),(1104,12819243169),(1105,106115691372688),(1107,8560262116790984835204),(1108,98960409026612),(1109,106114751766686),(1111,9445602263833748349088),(1112,972885282994061408),(1113,11879653534),(1115,1058471818124632210),(1118,105565196312628),(1123,729666712316706840),(1124,968343743235579929),(1125,123614620563603778961457156),(1127,1148539965535879264),(1129,1062955626744062048),(1132,12080480308),(1137,108312365498509),(1138,32947139699608022897991717),(1139,1053962173263609884),(1141,262472608100382515613319667718),(1143,106114550341789),(1145,40878142403238241188233617921160921126),(1150,120957151887492),(1151,14811038588914364519153670),(1152,454916342882410524),(1154,27203635139189277116841990),(1156,950359038520238226),(1158,42372245866496418006853194004428013596),(1159,17281931571694786638001101998943051793),(1160,19608222444612086112203812225243324422),(1162,3646313413543070408881993513382390409185083398),(1163,14610114065644726198278),(1164,9408708775686194962585),(1165,19344621101943064459608070),(1166,9445602264933125693609),(1167,69218973049189004762882194),(1168,3837377653436489867269),(1169,8449590678240888119340),(1173,8412471988114417819676),(1174,314468809833462620075262607366),(1175,16322454126856882780053508),(1177,2109620689871344523598971118075908),(1179,106114751733918),(1183,14765555891),(1184,572009935274352668),(1185,106114550341785),(1187,262470491963567748312358780944),(1189,5963320608758734235036160794886178),(1192,89070240825402),(1193,32039854976013205434843140),(1194,116010826244265),(1196,224307687669805),(1198,828762948092854430),(1200,16846094532),(1201,29318849450107060929896454),(1204,262470491963549731164600287238),(1208,19647332230742732563415046),(1209,3726679184492334350342),(1210,1416263397510015110796392331513835558891732996),(1211,15906521293),(1212,1787958192546824196),(1213,792721505616273548),(1214,9224480051571094864050),(1215,477431043960963088),(1216,824258248953856158),(1217,3726674680892707086364),(1219,38386641692484563961585670),(1221,108312969625746),(1222,15705260229),(1223,131236455202839218005932638214),(1224,224308560142381),(1225,141566604055250987158212760531816375533574),(1227,1126024166086426726),(1230,761200156850913382),(1231,454892702174257158),(1232,572004985391734809),(1234,454892702174257177),(1235,125908847100114),(1236,117657945514073),(1237,3468384250457521315862),(1240,35738288906269),(1241,35738087579677),(1242,8117540271118999560328),(1243,884795),(1244,1841990940500213764),(1245,69825834000446),(1246,1053963821054165046),(1247,1941626),(1248,9408911431621575180353),(1249,3691421716),(1250,3959857188),(1251,118211594076262),(1252,1071965574308085862),(1253,1026915284316102803),(1254,468429893160771625),(1255,486445391383207977),(1256,178677753790540),(1257,53330676531229),(1258,1153061709118423142),(1259,53330676531225),(1260,7121289988699245977733),(1261,3959857172),(1262,55528894382121),(1264,54172004148844080555065182663311949858),(1265,38085258972452033805811718),(1266,463904850171019305),(1267,1031422731965472890),(1268,1031424932129742981),(1269,14497235037),(1270,55528894382125),(1271,477431043625361412),(1273,3911146643923610935300),(1274,436900846807285789),(1277,1810540),(1278,1941725),(1281,617041529609068566),(1282,14765719699),(1285,1108007568621101206),(1287,35737349365785),(1288,9408807857626910466201),(1289,9224389965831564861542),(1290,698125016612954162),(1291,103366442524819),(1292,1044961022195687605),(1293,7969822202790015131801),(1294,125908846715044),(1295,1144042963044647008),(1296,684602675207512088),(1298,1153061709118160998),(1299,1144035809843478556),(1301,9371990950466512994400),(1302,9445804950007913652393),(1303,833265447134036008),(1304,101165338640520),(1305,8412440461270913384512),(1306,97866870866067),(1308,7969862734087149789334),(1309,56631627382820),(1310,1648386740300103743),(1311,97318120980524),(1312,7121258459103539544200),(1313,106115154387046),(1314,10293688548984243838994),(1315,57430765657765662059315344),(1316,125904618725472),(1318,2324505951910792298504),(1319,14765744344),(1320,1031427681110368419),(1322,36875816373786813365616646),(1323,9445723876415306342496),(1324,76775239001092608731791486),(1325,75869171848201439781527702),(1326,828759099802157209),(1327,2089338279965166187325139762487302),(1328,7449616431),(1329,869295345141883030),(1332,1148532266000760928),(1333,4095668131704727093292),(1334,30240126828564),(1336,972878136974057625),(1337,127558718603428),(1338,8412580045369423429668),(1340,753723),(1341,14497120403),(1342,8188108845),(1343,8523653165),(1344,14429659229),(1345,120960709066848),(1346,99517413531801),(1347,5167751197),(1348,572022031244599351),(1349,103366241132707),(1350,140203504705719),(1351,65964988037048597702836393308550381572),(1353,8560118009301034098824),(1355,119990389093253818997841926),(1356,15235514584),(1357,87971199107208),(1358,6778748973),(1360,531478637602889783),(1363,125906363785385),(1364,549474892626976794),(1365,828757450534715545),(1366,15839568098),(1367,14094467165),(1368,753715),(1369,4686004451917540245526),(1370,69822948237334),(1372,1153061706299465897),(1373,1648378493828644910),(1374,571991241496346666),(1375,10846928735012479344649),(1376,1040492),(1377,468429890140839942),(1378,59380540940324),(1379,15369732260),(1380,9445804952204789031008),(1381,74356059178275094559613072),(1385,129758144536745),(1386,129208187396292),(1387,15369781412),(1389,9445732883614561083488),(1390,15839567974),(1391,1044961022799323269),(1393,1031445275444134093),(1394,10276902592490412856885252),(1395,106114550341728),(1396,69825834000439),(1398,64874877435911),(1399,100617462030500),(1401,32439150157865),(1402,486445941139406884),(1403,14631002263),(1404,15704875175),(1405,138003474997453),(1406,531457195314110505),(1407,6161744002556537618502),(1408,869294787264872476),(1410,1153051258791469201),(1411,4501537032623471943730),(1412,9445804952206936744094),(1414,100064081485887),(1416,486445941273698372),(1417,35738288889881),(1418,17047142519),(1419,129757943210148),(1420,8523595838),(1422,1031427680909017261),(1425,14966546578),(1426,38387121307823883340161030),(1427,42540468463932275369824750559830622249),(1428,35737148137504),(1430,1153051260939010159),(1431,9445881513398253199462),(1432,391847256133091353),(1433,74356833937021490886369432),(1434,454893802491289620),(1435,140202162569312),(1436,3691421732),(1437,824258249222332518),(1438,10805059632),(1439,9261121310098747441318),(1440,571992890495377414),(1441,972885284001063076),(1442,77379222417164391754752096),(1443,17046683756),(1444,7248511035),(1445,9683608118112069390819704633200766182573528522758),(1446,9445881521097921052768),(1447,17046683740),(1448,6778478637),(1450,1802455),(1451,135804451750084),(1452,30240126844950),(1453,1941596),(1454,9445800448059164459184),(1456,869298094323605668),(1457,8188076061),(1458,6510043165),(1462,1058473471150301353),(1463,860279345967980594),(1464,1751918947952803844),(1465,69826907979838),(1466,4685909892270431543313),(1467,7121298997547969486944),(1468,6174449684),(1469,9445602264933326987424),(1470,118209782292633),(1471,1040476),(1473,15369781453),(1474,50581092016169),(1475,6174449700),(1476,8188190827),(1477,833265441161150488),(1478,77379812740001847326671024),(1479,11275042856),(1480,69825834000443),(1481,684576283438686232),(1482,30240126902313),(1484,1153052362061250705),(1485,851279839670779932),(1486,1026913077574344741),(1487,7121298999747529744544),(1489,1076482915011870838),(1490,5571448186699267104850),(1491,14765416581),(1492,14161297540),(1494,6789226065828122878088),(1495,1810559),(1496,95668317397088),(1497,9076798002144061104275),(1498,11073413173),(1499,55529028624425),(1500,77378373745322217379725465),(1503,15369732192),(1506,963840145755988026),(1507,118760544739473),(1508,348491351239419354061406735586545622040672),(1511,869295893421031520),(1513,549710666558240007431094739040),(1514,14646953510045854253060),(1516,119307280310301),(1523,8043753281628209881224),(1526,7181475932),(1527,314473646569893875051563532364),(1528,1153061708850094270),(1529,972878685924491417),(1530,1810491),(1531,468429891147505700),(1532,103366375415961),(1534,1810554),(1539,7969822195093433688209),(1543,14497120349),(1545,486445941139087396),(1552,4353823444802960932889),(1553,1787958191875891206),(1561,56631627194404),(1567,16846127320),(1568,117659959255191),(1571,265742617739108393),(1572,1153051261744595120),(1575,14610226646838981910546),(1576,8523620381),(1577,128657491853370),(1578,35738289020969),(1579,396351403905458184),(1583,999917878961684551),(1584,846777897163530403),(1585,33551602663442038795665414),(1587,1053962173263904832),(1588,1053962173263806516),(1592,250090184101604000093016629254),(1593,463926291654434857),(1595,572010484828979259),(1597,2545889392745257304070),(1598,1053962173263822902),(1600,572010484829003835),(1603,48380189507591),(1604,14094467194),(1605,571992890763616281),(1608,572022030372134943),(1609,77682560577619534917451926),(1610,1031423831544315944),(1612,1053962173263708200),(1613,4686022498754260115515),(1619,35738087710761),(1620,139646433239069),(1621,35738087579673),(1624,115461875294316),(1625,7084396500551491420312),(1626,106115490046133),(1627,48380659310599),(1629,571992890763747369),(1630,468400752277372933),(1631,396351403905458196),(1633,869298094457921700),(1637,100067638698036),(1638,53330676416537),(1639,436900846807425041),(1640,3246811620502199762961),(1641,3837125451857222836232),(1644,531457195313979417),(1645,35737819144217),(1646,3837377657284981891077),(1648,1062975419295498403),(1650,3837170491702391414819),(1651,8052374120802385627220989945462790),(1654,100063477383175),(1656,99517815881782),(1658,1144022618120274046),(1660,3579064697305511960584),(1661,1157550457016320096),(1663,35736879570961),(1665,628911625031406149845175746576),(1668,38387896044061079367925786),(1671,69825297129531),(1672,463906499706937385),(1674,5638727773255976118991888419274760),(1676,105557411668004),(1678,4686022466316049661978),(1682,69823350825001),(1683,436884901003075609),(1684,2109588495269298967992738181750792),(1685,386269332112014665571836854288),(1688,4095654622005155168305),(1689,499956736397221924),(1691,314467599763850286837285593114),(1692,8744788135112649056320),(1693,481942341511651369),(1698,9076667383459068944550),(1704,869298635421351964),(1709,9445602261634590810272),(1710,572024230268117079),(1711,9445602264932588716189),(1712,572024229194113079),(1723,3246811622151735681029),(1724,16846094541),(1726,4685950429615417294919),(1729,1058473471150235812),(1732,53330676473887),(1733,12214820918),(1735,14094467225),(1736,1031430430157873321),(1737,14765719731),(1741,436884902143983641),(1743,14497235077),(1750,980477830959744093445263982598),(1751,103366241173541),(1752,1031415034175504428),(1753,869295345544568996),(1754,4161200135),(1756,1787958191875923974),(1758,56826007559522970898808972),(1760,14765670469),(1762,15369732312),(1763,55529229951005),(1766,4990002658265853808806547877462162),(1767,14647169687226484408326),(1768,1787958191540346886),(1769,29139474292761),(1770,57181383196717),(1771,53330676359185),(1773,32071438946931713826949519468323864663),(1777,745501),(1778,794715),(1779,16577659076),(1782,828761848849662109),(1783,95668116070537),(1786,118781315456457583571812356),(1787,3247018800379179769864),(1788,3247018808627530489881),(1791,99517815881786),(1793,14497235066),(1795,140204578537530),(1797,436896994691325960),(1799,876589),(1801,12214247460),(1805,77378373745322217379700889),(1810,1031430429688012966),(1812,91882088771732427979923472),(1813,14647169687227289714694),(1814,468429891147571236),(1818,4353900032388126613551),(1819,15369789593),(1822,3579064711051554848799),(1826,7248191524),(1828,6778429485),(1830,53329870954521),(1833,828762947018973320),(1834,55529028624429),(1837,876645),(1838,454892702174224403),(1839,55012803315556163010199704),(1841,972880885753086085),(1842,77378373745326615895941265),(1844,869298094323679385),(1845,869298094323474579),(1846,8338788606713825362083),(1847,1026919682362613907),(1848,109413689352324),(1855,864746658087739433),(1856,463904850170945558),(1857,7084364974254185283648),(1858,1148555360443310255),(1859,8560158546095726952593),(1860,1044961021390069924),(1862,106115154485405),(1865,1031425481550143621),(1867,14765555859),(1870,8560118009301034123397),(1871,9408668240540568248489),(1872,436897547735506969),(1873,101167217803411),(1880,69826908110942),(1886,3556974611),(1887,824257699868868660),(1888,1144042962843959422),(1889,680091924392255496),(1890,35737819275309),(1891,15369699538),(1895,1112518866104737967),(1898,32439150026777),(1900,1062977070777917636),(1903,463901001746030614),(1904,4685936917165052977193),(1907,6778789965),(1908,56631627194409),(1909,531454995149824019),(1910,688321261383786147337877004296),(1912,69826908110910),(1922,3579064689608527888401),(1923,572024230804963375),(1924,14765670599),(1925,140204578537635),(1934,128658230165701),(1937,3837377660033761067016),(1939,572013781484757033),(1940,974940),(1942,396345906414428165),(1948,815242252061605928),(1952,1053962173935091798),(1956,1053967671761666148),(1958,130307497607301),(1959,129757741858980),(1963,1062975421308838021),(1965,9445795942808658911377),(1969,4381456091638252543419646470357032),(1975,6936804533561828147240),(1977,7084364968756828586048),(1984,1153052362061512813),(1987,810717756277555232),(1989,14765203589),(1992,35736879603729),(1993,55529297059881),(1995,15839568025),(1996,3556933651),(2001,14094114949),(2002,125908578599110),(2003,14429659263),(2006,531481937547378695),(2008,106115154485412),(2011,1787958192144326662),(2015,16577691864),(2025,391847256401567769),(2026,6973684503756694421532),(2027,8560320693276444524696),(2029,58035376137028565107843224),(2030,21103969179243074555277377280701726750),(2032,1153052360450637993),(2039,529870376669163829950157144080),(2040,1031427680909017221),(2045,9224480051020600803506),(2053,12214247475),(2055,3800421126440300650521),(2066,30240126771225),(2068,15369347241),(2071,6936804533563103215656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2463300 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75c05380ad0555 0x1d043e087b4814f 0x22fc1f1838d0e76 0x231445c82210b46) (w 0x51c37083ef1a22 0xaa41af89e50ea6 0x15f43ff868904ee 0x1ddc4c8891a83af)) (q (w 0x10142a680a90b36 0xd7c1c88ced13ca 0x75c688875315fa 0x188c76388d083af) (w 0x26a43b1852711e6 0x1a2413b835f0aca 0x171c3d68182903b 0x1ed43de8b2308a2))) (q (q (w 0xe3c39d874106da 0x168c45f83e3071a 0x20743a986e11172 0x29c0eb82a70442) (w 0x34440a387ff118a 0xfbc1c88ced15fa 0x15341af89e5080a 0x15f43a9868904ee)) (q (w 0x9dc3448128814f 0x16b4292863a8253 0x180c2f5885b10b2 0x34a20ebc1010ce2) (w 0x1a8c4f180510162 0x12ec0eb85f50f0e 0x3bac2b687770252 0x51c2be80a711aa)))) (q (q (q (w 0xe842d08afd1a22 0x2794202839119da 0x1a2413b854d06be 0xfa449c40a78ea6) (w 0x16845b285a311e2 0x1a2413b854d07de 0x59c05381250ea6 0x43a094c35f13ca)) (q (w 0x59e2be854d1a22 0x3a8c1c5836b10e9 0x13402c82a90442 0x168c46d83c71462) (w 0x9dc1af83a101ee 0x75e09287530d12 0x217c6a887c108b5 0x15fc0f584fd0d42))) (q (q (w 0x4942d144bb863e 0x2a6c02682ab0976 0x33b420280f70b42 0xfa40f58afd0722) (w 0xd7c1d089e507de 0x1a240a381d704ee 0x4a42be81670ea6 0x22c45f40a7814e)) (q (w 0x4a6127898a8117 0x7a0b3c4610a79 0x223c4cf41d785da 0x9dc0148b3485db) (w 0xa61ab82f715da 0x126a079c7f701e5 0xd5c17b868515da 0x1dd40be82e687d3))))) (q (q (q (q (w 0x20c454b827b0902 0x2b9430d804b0426 0xd5c57685670d92 0xfa472d823f0456) (w 0x27ca025c2f70ada 0x12c3c786450816 0x8fc34286231cb6 0x1ba4173404b87d2)) (q (w 0x217441888510902 0x1fc03e85db10b6 0xa0c16a821e80ff 0x101c069417d8c72) (w 0x87e44a845a81a7 0x211c11482391195 0x103a141c37913b6 0x8a407384ff12b2))) (q (q (w 0xd5c1bc8de506f6 0xa0e1ac828285ab 0xfa63668bd50759 0x10166fc847f0ec1) (w 0xa6a25dc05119a5 0x279474080f718be 0xf861f0801e89fb 0x7a1f3c3e7003d)) (q (w 0x94400f43e587ca 0xd0e1a1801e84a3 0x7a130c261003d 0x92c00f425d84ba) (w 0x916122801e8497 0x7a2a6c6db003d 0xb741f6457d8da6 0xfae16e83ea87db)))) (q (q (q (w 0x7a17ac2f5003d 0x1b7400f42ef85de 0x1d603a801e8b47 0x7a179c2f3003d) (w 0xb7403c42f185e2 0x99e16e826680f3 0x7a19fc33f003d 0x1b5400f407180e2)) (q (w 0xb3e167801e8bd7 0x7a168c2d1003d 0x290400f406d80da 0x18e6446801e8beb) (w 0x7a31dc8ab003d 0x357c00f46a39ab6 0x1b5645b801e8da7 0x7a36dcded003d))) (q (q (w 0x36cc00f46dd9b7a 0xb4e169801e8dd3 0x7a0bcc179003d 0x2c7400f43138626) (w 0x1326264801e8ec3 0x7a208c411003d 0x2a1400f47ad9d12 0x1ffe814801e8fef)) (q (w 0x7a40ecd83003d 0x3f6c00f4387870e 0x216e545801e90a3 0x7a101c2dd0405) (w 0xb740b9459d8b3a 0x217e69c801e82e7 0x1932446c2dd1395 0x128c00f464d85ba)))))) (q (q (q (q (q (w 0x1bce379801e8947 0x7a33dc67b003d 0x318400f46778cee 0xb6e16d801e9157) (w 0xaca132c2dd04c9 0x247400f42b385ba 0x232e48c801e916f 0x7a1d5c3ab003d)) (q (w 0x276400f40df81be 0x1f8e3f1801e91e7 0x7a489ce5f003d 0x2cbc00f47678ece) (w 0x24764e0801e9233 0x7a4b2cb3b003d 0x3d5c00f417182e2 0x1fa63f4801e92db))) (q (q (w 0x7a439c873003d 0xb740d249859612 0x13be277801e834b 0x7a05bc2dd016d) (w 0xccc00f42dd9556 0x1e963d2801e8667 0x7a060c0c1003d 0x227c00f44e389c6)) (q (w 0x22364468ea2803f 0x2ea244fc24b1315 0x1e4c29d498984ba 0x6400885308f27) (w 0x216c4c4838c9323 0x2ea24cdc3e71313 0x398a4d6c25d0496 0x262429f49af84ba)))) (q (q (q (w 0xf844a749c1927e 0x27666ff83889397 0x23ce4a783c711e6 0x2b44b880131275) (w 0xfbc216842f2016 0x1bb43c087b50f4a 0x264600d899092e3 0x1a143118fad0935)) (q (w 0x163c33649df85ee 0x2b471449f1947a 0x27ce216842f1c6a 0x206c435880913e2) (w 0x3eb41ae89790f9a 0x8fc311868505ee 0x27ca4fbc2350456 0x27ce17b86850c46))) (q (q (w 0x1e3c3c484d90759 0x27e634286230c8a 0x1522068c0d10fd9 0x87a267c4cf0f02) (w 0x87e47783e500da 0x22245bb8bc917a5 0x32622a4c1f91436 0x3b9c1d647ed8a9a)) (q (w 0x8b46e94827904e 0x3af46e7882693ff 0x29e40cb89b69403 0x281e3bb89c513b6) (w 0x1e22504cde506b2 0xdec52f872b0c86 0x28ac4d189df1386 0x200445a890b0d3e))))) (q (q (q (q (w 0x28362b6856b1332 0x169411a870b1345 0x15b45068b7906fe 0x1c2e2b589990a4e) (w 0x268c4ef898312bd 0x159438580ed1d8e 0x2664293856d1002 0x1b5c317470b8ad6)) (q (w 0x28ac56a8ec1008e 0x1a642398fa50b72 0xaea317c3410a2a 0x242c1a184af0932) (w 0x88411a823b009a 0x270c4a6837f026e 0x24044af44998e16 0x145424c80ed095f))) (q (q (w 0x126631789a30682 0x1a0c34f8ac31215 0xf7c1e74983916a 0x9b41c8871d0572) (w 0x19ac337894b0dc2 0xd0c41788090902 0x8fc11d890b0f9a 0x126c11082350456)) (q (w 0x200434286231d7a 0x268c4c184990a86 0x22d409285150c5e 0x257a24cc2f706ea) (w 0x65c4e2466b93b6 0xd644db877714f2 0x2f541f48806832f 0x257a207c40f1c1e)))) (q (q (q (w 0x19ae45a866b032e 0x1264417cde51c9a 0x1b0c3ff89a29307 0x29e44e285ad003a) (w 0x22d4207895f136e 0x242c75e8f2d1bca 0x126638584991306 0x364c4d186b91335)) (q (w 0x11ec1a0862f0a76 0x126449c80391216 0x5d42d98d028e17 0x32ac4af4175916a) (w 0x18bc4d18e5b02ea 0x10d41928cff1bc6 0xe4485870b11e2 0x257a0bac4991272))) (q (q (w 0x5d44b7498382ca 0x5d41f0885a82eb 0x63a4cdc4991272 0x2e3411084691476) (w 0xdb42db89130a7a 0x26bc5d4886d0a76 0x283601c85150682 0xf841ef81251346)) (q (w 0x266c1c881750f4e 0x266e31784991272 0xf844cd8cb51299 0x5d624c893902ea) (w 0x2a0c4cc856b004d 0x192c27c8469105a 0x16ac34582311a76 0x1b2c3c685a50b66))))))) (q (q (q (q (q (q (w 0x23c43bb862f1346 0xe448581750e16 0x5d64af84991272 0x24e401c86b91215) (w 0x394098470b8932 0x88432d499b81f6 0x142c34c84730976 0x1c2c4d18add0d12)) (q (w 0x378c37b88430d82 0x15b475084d71c1e 0xe448585b10f1e 0x210e0ba84991272) (w 0xa7c77586630741 0x340c07e8cf9009e 0x1b1c5a340fd916a 0x288e3668b468cc7))) (q (q (w 0xca41908de501f9 0x33644af40fd8ada 0x253458a88b50b36 0xd841d04a298b7e) (w 0x13c33889530202 0x3bac4b482a512fe 0x22d4514808704e6 0x2c542b680391216)) (q (w 0x21e349885d129a 0x25a467384df0549 0x144782810101f2 0x15b445a84f9010e) (w 0x2c544a6866301fa 0x25bc1f181c50772 0x379401c890b1652 0x268c42188f11446)))) (q (q (q (w 0x5d424c89390e16 0x10c413b8920810f 0x37940ba40fd8d16 0x17f403f897e854b) (w 0x14f42d2848b0c06 0x2664293857116aa 0x1fe0ba856d054a 0x8840828cdd1265)) (q (w 0xda43f1838d12de 0x40407d80ff129a 0x3ee01c890b116a 0x11a407d8f0512fd) (w 0x23c42d283e71382 0x242c30089f50bfa 0x33d44e040fb8072 0x16941f383130192))) (q (q (w 0x3a8430188f101ea 0x3c1409a804f12fe 0x1fcc01c890b0262 0x333207fc93909f2) (w 0x41601c890b020a 0x253408287e312dd 0x1fc07d85cf0202 0x21c15280ff0d16)) (q (w 0xe448581750ada 0x1d8203fc4991272 0x1d143b040fb86da 0x216c43640ff92da) (w 0x126449c80fb01fe 0x23c207dc0870aa6 0x3ec1f3878f0b62 0xa9403f89a30d9e))))) (q (q (q (q (w 0x126449c8175010e 0x3ec1f3808080ff 0x21c0ba84991272 0x20472d89a28103) (w 0x135c3c740818ee6 0x5d42b685ad0c06 0x289a03fc08100fe 0x260c4b74081838e)) (q (w 0x3ee1268922810f 0x1a7c38e86b105d5 0xf7c1a685150d4e 0x12ba07fc07f0372) (w 0x24e407f896f038e 0x18bc4d1807f0072 0x7c4d681ce81ff 0x12bc49c86b907ce))) (q (q (w 0x6e40e3808111e2 0x6e4334401f9346 0x242c00f896f07be 0x20603f862f01fe) (w 0x1a2c1dc81b7068d 0x283412582d2820b 0x4140db87a707c2 0x1a2c0dc8125143e)) (q (w 0x7c4b783df1346 0x1fc31780ff1216 0x257a00fc0810b4a 0x24e411a8081938a) (w 0x268c07f890b003e 0x2bf44a6401f8c5e 0x340c4af8e8d162a 0x24e46f28e5b1dce)))) (q (q (q (w 0x25bc0e488f1105e 0x1fc0e081d103a6 0x38ac04040ff803e 0xe449c8ebd104e) (w 0x7c45a80ff1216 0x1ffc141895e8103 0x268c45a80391272 0x311c52a40ff8102)) (q (w 0x70445a895f0eee 0x7141dc894d03a2 0x23c41f180811346 0x242c41789390392) (w 0x7c0e9896f01fe 0x29c4af410580fe 0xee44a681050cee 0x20bc49c83e3038a))) (q (q (w 0x2044d180ff1216 0x74c0e4896f11e2 0x1c5a00fc07f003e 0x1f043d3807f8d32) (w 0x128446f40818aa6 0x2041e9894f0db6 0x75419d80a70dc2 0xe4414c81250cee)) (q (w 0x278c3b987888103 0x336c6eb8a6114d6 0x74c65b8de5023a 0x24a207fc63d0ada) (w 0xcea082c10f1c9a 0x4142a9863701fe 0x1c0a07fc01f0102 0x154027811d89f6)))))) (q (q (q (q (q (w 0x1a2413b8d330552 0x88456e87530676 0x4140e98cb701fe 0x7c04085530ada) (w 0x3fe01d85d88103 0x3fc19d86e100fd 0x154c04087c10f4e 0x31c407e407f803e)) (q (w 0x249c449895b2016 0x37d440c40818722 0xf4027833109f6 0x34cc1548055054e) (w 0x15634482770ea6 0x153c740819f0d0d 0xa8c12186490202 0xd843988eeb009e))) (q (q (w 0x3fe13b872f0cde 0x246c24081011e09 0x33e415582ff122a 0x1cbc1b0866f01fe) (w 0x243a07fc2771dd6 0x1ee43eb81b90b8e 0xfbc0cd830908b6 0x10a407f89e50742)) (q (w 0x22b207fc6e104ee 0x3fa082c04318e6 0x1f04040837507c2 0x1a2419d87a7003e) (w 0x15b43a98105014e 0x156214833b00aa 0x12540088019114d 0x133c3c18f0b0922)))) (q (q (q (w 0x68c2868679058a 0x1bc3e0818f0d22 0x333c48d40818726 0x1e9c02a808081ff) (w 0x15603f8299003e 0x1e3c3b988e506f1 0x14f203fc78b1562 0x3c1c4114081935a)) (q (w 0x20aa082c77b0b96 0x15b4419861f12ea 0x5d627c897905ee 0x21c40d082790dcd) (w 0x2bc04687cd1046 0x172c2fc83091056 0x15b441981750ef6 0x16f4473417585ee))) (q (q (w 0x68e1ef84968343 0x1a9a0e0c3bd1759 0x14444c241c58686 0x1e0c47385df0a9a) (w 0x1bc51286eb0f72 0x157c45342438a96 0x9e610e8063050e 0xa1e46e866711bd)) (q (w 0xa9614c887f12ca 0xa92155c527138d 0xa96470873507d6 0xb4e1b483eb0711) (w 0x23720d0c1a113a9 0x237c62a83f105a6 0xb4e15288d711c2 0x90c0f2cde503c9))))) (q (q (q (q (w 0x329c43f83ef07ea 0x1ddc3c589b709ba 0x34aa175cb9111e2 0x26dc26e831d1bca) (w 0x261217fc7770f16 0x152c21188990a2e 0x10b419682ff0486 0x1bc4768e5b05d6)) (q (w 0x26dc3608ca70cee 0x2e44478816511ba 0x235c16982eb91be 0x23c2152c8e1054a) (w 0x22e446e820315d2 0x237a101c3c90776 0x123447642d387e2 0x22e411081d306a6))) (q (q (w 0x23741b483bd071a 0xfac62a8b2905a6 0x2384152820311ae 0x21c437387968407) (w 0x1004496808d0b0a 0x1dc43a683ff16fe 0x80c17588e0811b 0x235c1dd82868407)) (q (w 0xa94470887f0406 0x23c443f8b408407 0xfdc1eb42878e46 0x22e446f82a58efa) (w 0x23c443f809105a7 0x236c14388dd0e46 0x2502175c8e10406 0x35743cb82ff8ba6)))) (q (q (q (w 0xb4a198c2f70ee2 0xbac19882450eda 0xa1c46e856f0dc2 0x21fc10e872311e2) (w 0x916470820311b6 0x18da143c2a502c5 0x23b411082a58aa6 0x237c5798f93138a)) (q (w 0x80c46d824511ae 0xa64152892a848b 0xb4e110820311b6 0x1b04175c9b711bd) (w 0x9fc10942db85b6 0x2402198c80b1c56 0xf0c45c88df1402 0xd0c15282b911da))) (q (q (w 0x236c43f828d043a 0xb4c46b82210406 0x90c19888268677 0x23b41f783f90456) (w 0x2ba416d801311e2 0xb4c46b82f710fe 0x80c46d88e11386 0x237a121c33b11ba)) (q (w 0x236c12182d3938a 0xb4c46d42438406 0x26e442388de85a7 0xa5456f88750192) (w 0x23b4024822d11ae 0x8a443f82390476 0x236c121824505a6 0x3edc27b42038406)))))))) (q (q (q (q (q (q (q (w 0x91629988de8487 0xc4435e42d388e6 0x236c5bf82db8b4a 0x3c74557433185a6) (w 0x1dbc3c187810f16 0x1484269433b8e7e 0x152c35e85750a2a 0xcc619888f10676)) (q (w 0x8021ddc2d311b6 0x70632e81c1030e 0x13dc3f880f5197d 0x366c42a87d116e2) (w 0x70445c856d0976 0x9d4138804d0192 0x98c15382ad10ea 0x1d3c43f8221049e))) (q (q (w 0x1a2416988db0776 0x238446b83270406 0x27c69388b88383 0xeec55388d70382) (w 0x70616988db11c2 0x80643f829912c5 0x34a402883090239 0x51c13b8d9b10aa)) (q (w 0x80446b8689064e 0x1d3c43f81d30ada 0x237447083bb0406 0x383c4f140518382) (w 0x10b46c483fd07f2 0x21fc19381471bae 0x237447083bb0406 0xfac1c7411d8382)))) (q (q (q (w 0x47446b82590792 0xb4c46d80511172 0x12da08ec7ff00a3 0x894119891119fe) (w 0x9dc0098edf07f2 0x1a243a789c31672 0x329c65587ea8383 0x8064e28233044a)) (q (w 0x258432c85eb0601 0x22e42398e370afe 0x88447887650402 0x237446f89c5050e) (w 0x144101887f0382 0x476470811d11ae 0x1e2c2d287430949 0x1b047a788df0eee))) (q (q (w 0x236c0ea88df136e 0x29aa028c051023a 0x1dc43cc8b190b0a 0x245c035411d9582) (w 0x190c11a8a5f00d7 0x27cc3e583ff0f12 0x21fc1ae8e2b1036 0xdec72d872b13ee)) (q (w 0x23b447089c306fe 0x22e20e0c20300a2 0x252c23f81c1050a 0x38ac3e688071012) (w 0xd744958235047e 0xdfc72d872b06b6 0x1d3c43f89c306f6 0x23b410186230d0a))))) (q (q (q (q (w 0xddc24d41c180a2 0x1dd43c585870e66 0x188c342874f10fe 0x70402888ed0406) (w 0x235c2a581c4844b 0x1d5c5bf807f11e2 0x23b472d86c10d92 0x1fe46d822500a2)) (q (w 0x19143c784d90ead 0x188c342822500fe 0x23b446d8e5b0406 0x27bc322407f80a2) (w 0x188c342802d044b 0x1444768e5b0406 0x9c654b849a8467 0x80c34282330f0a))) (q (q (w 0x23b47738de5104e 0x1f92119c87f00a2 0x1f9c02586030162 0x27cc2ca89f1108a) (w 0x2ac41bc82350456 0x207c434823316fe 0x3b9c40585bf0c3e 0x396c03f88271bca)) (q (w 0x238443f88db0382 0x80c31186850e9e 0x237a03fc05111da 0x2bba0e0c78b0eee) (w 0x2aa446e423384a2 0x32c577815311be 0x235c0548251026e 0x16540cd850311fe)))) (q (q (q (w 0x74c4eb8ccd019e 0x1a143a7887f0ada 0x1fcc1ba82030c46 0x200c1758785104e) (w 0x238403f8e5b0b7e 0x7042d6805111da 0x237c0b288dc8197 0x33e03f88e1013e)) (q (w 0x8844d68dc11475 0x169406588b9019e 0x14447682030382 0x2e92065cde500fe) (w 0x33e47483b70ad6 0x33a0cdc54b0cd1 0x11fc13688b9166e 0x1bd4173866d1762))) (q (q (w 0x239c288871b0dc2 0x10d41f7831f17e2 0x1d940cd81b9085e 0x160c64d88f10a96) (w 0x16943ab85850b0e 0x1b2446e878b06d2 0x26dc0b287770d82 0x1fc0658e5b11be)) (q (w 0x188c342874f11c2 0x1fe02888ed0406 0x1fc02886cb11d9 0x33e2c487890197) (w 0x27ba0cdc57f14e1 0x191411e84d91c1e 0x80c31186850c8e 0x32c03f805111da)))))) (q (q (q (q (q (w 0x2a7447640cb819e 0x146065807f00a2 0x363a03fc6bf1709 0x27a45a1824f1752) (w 0x15fc46b807f11b6 0x11cc02883c1008a 0x14f4295805e80ff 0x1c045cd40cb9f62)) (q (w 0x33e1278a5119c2 0x98c3bb8ba91911 0x33c65a8fb11736 0x33e02884290772) (w 0x80e75e851b081d 0x1fc45c80cf11b6 0x1fe2398de510fe 0x22e4110829711ad))) (q (q (w 0x21fc16a8b39172a 0x15fc53d891e819f 0xc1420942a788e6 0xe842a78825033e) (w 0x1ca43bb89591662 0x67e3c5878f1562 0x2b747408a3d028d 0x9b471242ad8d82)) (q (w 0xd7c15683a111ae 0x12f443888df136e 0x22e425c819f0b5a 0x187406788db054e) (w 0x144214807f11ba 0x1fe2a18e0f1bca 0x1fe03f847111d1 0x15942b3867f11d1)))) (q (q (q (w 0x16940e0407f80fe 0x168c2f588e6819f 0x14ac07d887512da 0x14fa0cfc7430a52) (w 0x33e239819f019e 0xcec509407f80fe 0x12447488dd0a4e 0x1d443a988db11e2)) (q (w 0x67e17b874d0e9e 0x706239824511b5 0x2e6c3bb82db0f15 0x1fc02884290382) (w 0x1fc19841c1833e 0x5444dc4245833e 0x13c411c82290eae 0x5464e28a79108e))) (q (q (w 0x1b1c12288db11be 0x67c03f887f0d9a 0x15ec307407f85d6 0x1fe03f80ce833f) (w 0x177c3dc8ee900dd 0x1e9c1a6888911ae 0x106c3e0807f11da 0x24ac4e240cf80a2)) (q (w 0xefc1dc88df11b6 0x106c03f8615097e 0x19a2114c0cf00a2 0x239c2bd87c115ce) (w 0x8a40288a8d0b7a 0x273c14882d8848b 0x1cf434686c10a9a 0x1fc47682451d0a))))) (q (q (q (q (w 0x16f447385110eca 0x8a60288a8d0452 0xefc26a84e51d3d 0x235a122c7650836) (w 0x14406782450452 0x1a5c5b782d8819f 0x1d4c4e68ee90c42 0x23b434580cf11ba)) (q (w 0x15f40d0422980fe 0xfbc59389e50a9a 0x33c46e80510f82 0x138c1d041a18452) (w 0x22413b86e1121a 0x8a40d085c10d2e 0x1443e0842906be 0x22606788dd0ea6))) (q (q (w 0x15ec3d489770d19 0x1e0c3c088e70a22 0x14446f80890e7e 0x177c03787b88113) (w 0xd444448ee9112a 0x1fc47680890f4e 0xd12044c0510f82 0x1f0430a8ae70682)) (q (w 0x6b421e40cf80a2 0x1f041a085151572 0x22446b80cf0b7a 0x15446b408980a2) (w 0x232c43988b9078a 0x1e4402888db1aa2 0x1fc476808916a2 0x1e2454b8826819f)))) (q (q (q (w 0x237c0d0c9c50eee 0x22403f88ed10fe 0x35441dc88728113 0x1440678b5111ba) (w 0x237c46d807f11da 0xd6430d40898112 0xb0c2ac40cf8e9a 0x354437482ef11ba)) (q (w 0x1e2453f86c10f4e 0x33c46d877d00a2 0x1fc476808911e2 0xd7c33941ad90fe) (w 0x235c46e8f27080e 0x354443982510772 0x396c7738a7f035a 0x236c3be874d00a2))) (q (q (w 0x23b404488f1019e 0x23720d6c87f00fe 0x21cc2c283b90706 0x29fc26e87571aa2) (w 0x1445bf87891cb6 0x23b406788db0efa 0x23c40d6887f00fe 0x23d2028c8df0112)) (q (w 0x1fe21483cb145e 0x1ba044cf931b8d 0xf1449341ad8d0a 0x249a114cdc711f2) (w 0x7c46a42458706 0xadc4c1894c854f 0xb0e15382ad8072 0x7c46a83c70fd1))))))) (q (q (q (q (q (q (w 0x7cc02842d387c2 0x1acc169896e83e7 0x242c4d1868b0586 0x285c52c42c38072) (w 0xf9c65942d38586 0x349c16cc05103aa 0x10a415688d50942 0xab601c890b0586)) (q (w 0xb0c1f18ca90381 0xb4a0e0c2ad12de 0x704156896f078e 0x281402f41c1854e) (w 0x16941d486370a76 0x29c4db8a790d82 0x70401c890b0586 0x434094405f92be))) (q (q (w 0xea430980cb013e 0xb0c1e3805f129a 0x21c02fc2a70382 0x253415b82a6810f) (w 0xe402f896f010e 0x13dc4d9895e8073 0x24e47c888b51b72 0x329c4af405f8072)) (q (w 0xc642a4405f80be 0x2d3c2d883df0752 0x235402f896f0782 0xe449c82f7003e) (w 0xe8c4d1405f929a 0xea42a084691492 0x21e01c893908f6 0x379401c866b1271)))) (q (q (q (w 0x14400f88d5010e 0x31ec716405f80be 0x142043c2350d16 0x17426340cb81da) (w 0x4a65d881490286 0xe449c82c11201 0x70437e89a28383 0x7064a6805f1216)) (q (w 0x257a156c47b00a1 0x257a0e0c2a70382 0x22d437e89a312e6 0x235401c89390382) (w 0x17c485894d003e 0xde41108296803f 0x24e400f83571346 0x260c00f405f8072))) (q (q (w 0xf2c0f5879c8383 0xb0402881c112de 0x17e01c893900be 0x9e202ec05d027d) (w 0x38dc060413f85be 0x268c5ca83570afe 0x17c485801f176e 0x7e15380391272)) (q (w 0x14ea01cc3e500a1 0x15c231405f9752 0x25604a814280af 0x12b2060c1ed00a1) (w 0xb7c242813f0a5a 0x15e4031869f0c9e 0x50e5a6801e827f 0x10bc58981bd08a5))))) (q (q (q (q (w 0x145453441c19d8a 0x9e62db8c9883db 0x23da14bc88916ed 0x1b7c28242a78cce) (w 0x23dc15bc35f07e2 0x23e47ea8883006e 0xb0602883e311f6 0x35445d825311ed)) (q (w 0xb0400f88c9056e 0x23ec47c8fd51106 0x2c62129c05107c6 0x7c64083f705fe) (w 0x220c15b88f7006e 0xf8c47d88f91faa 0x94e129890300a2 0x43450282e11469))) (q (q (w 0xda40c3809f1e72 0x15ac45d866711ee 0x5841f585651106 0xc42160c42904a6) (w 0x16e407d42c397ea 0xb0c48140fb88e6 0xb061298b650582 0x1502169cb6504a5)) (q (w 0xbc447182db8682 0xec41db838515f2 0x28c054813501ee 0x71c507831f11fe) (w 0xda4214816107d6 0x1b043bb878b0b4a 0x23dc3b28bf1136e 0xb042a583ef07e2)))) (q (q (q (w 0x220c12983f507e6 0xb061fb801f05a6 0xea45028f39013d 0x1e2c2d282c11176) (w 0x94c0b083eb05a6 0xfc447b87770852 0xef47b1809e8583 0x22ec0dc83a9054e)) (q (w 0xfac1608b13085e 0x10a412981611106 0x100448242a785a6 0x378c54389048583) (w 0x7060e083fb086a 0x16cc11e87270449 0x1b2c54e85350f12 0x23e2169cde31c1e))) (q (q (w 0x2d941d442a7854e 0xbae5b288f885c3 0xbc61a0825384a6 0x23e43bb8a7d07c1) (w 0x134a17fc2a711f6 0x241c35e8b451112 0x23ec1ef851505fe 0x94e12982f1054e)) (q (w 0x12841e9803700a1 0x14fa01bc8bb0852 0x139c34c84731432 0x1e2c36585a5120e) (w 0x94c47c8777136e 0x22540bc8170854f 0x1b0425187a707de 0x13ac47741798eee)))))) (q (q (q (q (q (w 0x2fc42a686d31932 0x5c444a84a30f82 0x15b40bc87870b4a 0x2d94028835f0eee) (w 0x23ec1dc88f711f2 0x5fa0b8c8bb006e 0x1e9c220841d043e 0x5e636084a30f82)) (q (w 0x17c0ac85710241 0x60c26481df10ca 0x5e43c385a50626 0x1443bb856d04a6) (w 0xdc47d83b916ca 0xa9c47c81711176 0x1f04444858082e3 0xd7c1ec86c107de))) (q (q (w 0x55c47c8777136e 0x69409041578296 0x221c432815701c6 0x15b41298ff10ec2) (w 0xdc47d83b911ee 0x3f4c47c41579176 0x1b2c251817987de 0x36bc2b68ac50d82)) (q (w 0x23dc1298157120e 0x22ec01b88fb0772 0xbac02840379206 0x1ce43b18393006e) (w 0x219201bc1710e76 0xe34443836d13ce 0x23ea0abc77104a6 0xbc47b80d5196a)))) (q (q (q (w 0x23e462882531106 0x55e0ab81d502e3 0x76a0b8c171003d 0x204c40a84bd0b5a) (w 0x342410786ad0596 0xc1c29780e30296 0x168448180f70ef6 0xd7c55a84070c2e)) (q (w 0x1dc43a683750906 0x23ec1fb89d681c7 0x23e407188f7196a 0x94c1c081711e72) (w 0xda41c640e3803e 0x94c1c6417184a6 0x15742b88902834b 0x2ad41c180f70b8e))) (q (q (w 0x69439d874711f2 0x5c447b84831206 0x7c0ab890701c6 0xde45d8375006e) (w 0x262071c10f11f5 0x1cec3a2828b043a 0x5c617b8cca82af 0x55a0d2c8bd1249)) (q (w 0x22b44314157889a 0x3b5447c420f9292 0xa2e0fc8bb8843f 0xa9e3428689120d) (w 0x44e5d885770225 0x1c72178c4090f89 0x65449a42ff8a2a 0x26544d08948832b))))) (q (q (q (q (w 0x25b443c430592b6 0xc3c07d87430a56 0x15ec57140fb934e 0xd5c21d89da8627) (w 0xcfc57c81d68633 0x2b547a043318bea 0xcee2398b830a52 0x35721a2c5bb00a1)) (q (w 0x227c04043818ee2 0x37945358ac08103 0x26542b88486870b 0x25b21dbc949081a) (w 0x3a3402843bb8bd6 0xf961e3888c87af 0x93e319824f14e5 0x3d6a1f9c4b10955))) (q (q (w 0xaf402d44138a32 0xaf61dc83df115e 0x1f12211c6c50d5d 0x142218c7e7064a) (w 0x39b421241898312 0x10ee3a0838c884b 0x10f629483a90fb5 0x113629d8d931311)) (q (w 0x75a229c7471311 0x1b72231c3e1067e 0x2e5449a426984d2 0x12163a08b3e8907) (w 0x7c4ca8a111291 0x1d343a88753126a 0x2d94028448785ee 0xce205bc01f016e)))) (q (q (q (w 0x265219cc01f0f82 0xfbc1ef87791f4e 0xf2c1a68b9f1c36 0xce40f580451292) (w 0xd341ef828a8917 0xce4245805118a2 0xce63bb895a8517 0x1d5a245c5af003d)) (q (w 0x1e24364863f160e 0x3fba246ce5b0f16 0x3eb432a84918aa2 0x10c03d8083010a) (w 0x1b243208241007e 0x1256115823505ee 0x1a140d6891d03d9 0x1e3c3ab84d90c8a))) (q (q (w 0x1dc43ba801f092a 0x12343b787270e52 0x3af40b083790502 0x6b617b8e5b1c92) (w 0x247438d85111931 0xe4c037891912e2 0x39243c8854b13ee 0x8d436083571cb6)) (q (w 0x1f2a140c72b0f12 0x7c1ff8b1900d6 0x9042c185850502 0x8fc1bb8c871b9e) (w 0x396c7248ebd046a 0x1cac3c48ab106b6 0x2aec342849a80d7 0xffc75e8dcf10d6))))))))) (q (q (q (q (q (q (q (q (w 0x10415442419126 0x9043cb4281807a 0x402a120c2f70f12 0x144470389910f4a) (w 0xe4c037891d0e36 0x90400f89df0a96 0x3b43ab85830b0a 0x1b04364806b06fe)) (q (w 0x1cac1ac8ab10f12 0x32a035ce5b1c92 0x1ae035837b035a 0x19842c2866d1fb9) (w 0x1e645bf87970802 0x7c3b883ff0256 0x71438c854b0dc2 0x8ec2b583430d3e))) (q (q (w 0x1454115823f046a 0x1b0c36486c100d6 0xbdc3208ebd0c7e 0xeb41ab8836835b) (w 0x20046e7801d14be 0x3af40d689031106 0x1b24361863f0c86 0x8ec035856b05ee)) (q (w 0x373c4fc401d846a 0x1cac1bd80e71f5a 0xbdc34286230f12 0x90653086e6835b) (w 0x255a154c8011149 0x1dc43bb801f0caa 0x1ac2b587890ede 0x32dc50041ad835a)))) (q (q (q (w 0x6b41bbc1d30ada 0x1a143118fac835b 0x7b400f42a98552 0x161421a8797063e) (w 0x13e409686850482 0x126c558886b075a 0x3af46e7837f06f2 0xaa400e86c30d92)) (q (w 0xddc035856b035a 0x1d0c189401d85ee 0x3e9456a82e90986 0xd0423985150d32) (w 0x90c4c7406b8b72 0x6b62a5801e825b 0x10ba0f6c5f70c69 0x33fc61189170f96))) (q (q (w 0x4743c5424187fe 0x79208ec7710e9a 0x1b243618ca7063a 0xbec2cc41e5936e) (w 0x2612121caed073a 0x2d6444742a98a0e 0x130a189c03f0082 0xbdc37f4377898a)) (q (w 0x1444274439d86b2 0x351403383b0875b 0x254a033c3b906d2 0x10c2074c0f101d2) (w 0x2ce2078cee71bca 0x16f44674431973a 0x16bc46744958b6e 0x125e2b58565132a))))) (q (q (q (q (w 0x12662d185eb1321 0x126436089fb092d 0x125600e8565092a 0x1f0c24bc5b71321) (w 0x16bc2e4854b119e 0x15942b5801d132a 0x264407681028947 0x16e423d857b00a2)) (q (w 0x159424a84a301f6 0x100447f40fb8ad6 0x40e12083ff023a 0x5a408585ab1489) (w 0x3b475e812f02da 0xbf447f80a50152 0x10bc20082411daa 0x47621a801f038e))) (q (q (w 0x7445684b512b5 0x940548396825f 0xdfc09b8cbf0546 0x3ec21a8b1305fa) (w 0x4bc0e380ed1c9a 0x22b40e3811c81f7 0x7c4c3812b0ad6 0x74456812f01f6)) (q (w 0x1ccc2a3813481f7 0x8340548ccf07ba 0xfc43e4812d0412 0xc741ac8201138a) (w 0xbf46f280fb0eee 0x3af40e9843513ae 0x15b4456849301de 0x744ad82f7003a)))) (q (q (q (w 0x54c4018856823b 0x8241ee858b0b6a 0x26dc07787c909ba 0x276c10089c514f2) (w 0x256c3bb83591956 0x74456811d1d7a 0x17842ae40fb81f6 0x3ea08ec76b0236)) (q (w 0x744ad88ad096a 0x742b6806a803b 0x11ec0658b7881f7 0x2efc00e40cb8b4a) (w 0x16f400f40cb8196 0x19b43b98b888257 0x315c151892f035e 0x18f4096810307f6))) (q (q (w 0xa9466689d705fa 0x3bc207801d0442 0x74c65b8de50926 0x32c17b80fb1d7a) (w 0x1e243b981ae8207 0x81c3368a6b0f2a 0x2c466787c90c06 0x275c31e8103065a)) (q (w 0x7411082a5199a 0x379424980ef081e 0x3ec75e81d3196e 0x201a081c0cb05ee) (w 0x1c9c31586290fa2 0x7411082a50206 0x379424980ef081e 0x3ec75e81d3196e)))))) (q (q (q (q (q (w 0x382c24041038196 0x9f4120829f082a 0x271417e883f0cda 0x29ac39788211672) (w 0x37446d6872b0f12 0x379420789d7199a 0x13fc41a801d0c7a 0xde41ad87cd1012)) (q (w 0x32dc24980ef0206 0x3ec75e80cb03a6 0x3bc207867b05ee 0x74c65b8de50926) (w 0x7406580fb1d7a 0x3bc207867a8207 0x74c65b8de50926 0x7406580fb1d7a))) (q (q (w 0x4d41c0810a825b 0x2a453587f9082a 0xcbc3c487cd00fa 0x20846d6872b06b6) (w 0x271459c83791036 0xbf400e863d1ba2 0x3bc2078ccd13ae 0x74c65b8de50926)) (q (w 0x1a2406580fb1d7a 0x2c5a03ec103025a 0x40c341807d0442 0x3bc207801d0aa6) (w 0x74c65b8de50926 0x7606580fb1d7a 0x3c203ec57b1321 0x25b2065ce5b1b12)))) (q (q (q (w 0x28bc1c540f18932 0x40426d40fb8e76 0x59447c41038ad6 0x4b61b487088217) (w 0x11ba097c1bf1079 0x18c41dd41538d32 0x6be1a78b0482d3 0x2db2100c8a10ecd)) (q (w 0xd3446942098d36 0x9061288462841b 0x73a13ec7250535 0x159c5ba429b8a56) (w 0xc763a385fa8547 0x1842150c3a90541 0x1a2c0ce434f8092 0x4a61e18128872f))) (q (q (w 0x19921ddc77f0845 0x1d0c19d43ff86be 0x100626284ee8677 0xe5220ac74d0f2d) (w 0x1d7c08143958ebe 0xb6311802c8207 0x186a147c36f051d 0x1d7427e436f8e9a)) (q (w 0x118e419882a8847 0x7a237c5711415 0x1d8c00f447b8eca 0x12563c0801e8927) (w 0x7a24cc783003d 0x1f0400f43938726 0x12963d5801e8947 0x7a255c7b1003d))))) (q (q (q (q (w 0x1bc00f44ad8f5e 0x12be376801e80df 0x7a258c6f5003d 0x17a400f441b8836) (w 0x1086210801e896b 0x7a20ec41d003d 0x1be400f441f883e 0xf561ea801e896f)) (q (w 0x7a1a4c349003d 0x1ee400f44b98bbe 0x130e3da801e897f 0x7a262c7b7003d) (w 0x1ef400f44c78f66 0x13263c885f0803f 0x52267c7910bdd 0x1e442f940158f22))) (q (q (w 0x56e0ad805089a7 0x1420b7c16f00a1 0x1d402844db8b86 0xf8e1f1805080eb) (w 0x1420f5c1eb00a1 0x7bc02841e983d2 0x1c6038805083df 0x1420bdc17b00a1)) (q (w 0x77c028406d80da 0x7760ee805083bf 0x1420f8c1f100a1 0xf9c02841e183c2) (w 0x60e0c1805087cf 0x1420c0c18100a1 0x5fc0284185830a 0x5760b0815c80a3)))) (q (q (q (w 0xfb203bc16100ed 0x5840fe417f82c2 0xfb60b085c483fb 0xfaa0ffc16103fd) (w 0x2d744c6416182c2 0x182c0d4812b1166 0xfae28a86690d3e 0x261226fc4b10141)) (q (w 0x22cc7f044e38afa 0x13a625b84c689cb 0x133a02cc0590291 0xab42a044cf8366) (w 0x50e560814289d7 0x319c0a1887d021d 0x4644b586d70da2 0x2b0424c41438d82))) (q (q (w 0x25ac3458c1289df 0x319c2a686d7173a 0x1ad4360829909de 0x225c4cf41438286) (w 0x18dc1108d1889df 0x13be277896b09f7 0x19a227ec99f12d5 0x43c06084ff855a)) (q (w 0x934502889a8a07 0x383c1d4896d054a 0x1e2c2d285b309f2 0x12444b8db91bc6) (w 0x13bc28142a58ee2 0xa944b541438286 0x25aa152c897133e 0x225c15284fb010e))))))) (q (q (q (q (q (q (w 0x26fc0a181ad024a 0x21e0a181ad0ee2 0x50e0438885021d 0x43c0a18add09f9) (w 0x43a043c897010e 0x50e04388c51c9a 0x27fc152c2ad1b89 0x23141a085b910be)) (q (w 0x1b0408c896b0286 0x25aa043c4fb010e 0x10e2043c0871cfe 0x50e0378119831e) (w 0x61221cc06d0311 0x122c237418580da 0x1bc4e444ef8926 0xefc1a6869489f7))) (q (q (w 0x140e0c78b9889fb 0x1436183879f1071 0xaae15584cf0f7d 0x22fa0d5c1b30355) (w 0x264a0d9c8bb1726 0x23a267ceeb15fa 0x1cf424c849505d2 0x106c262408f8726)) (q (w 0x124509451988f6 0x164c43b84c88a37 0x228c20c85170012 0x14861ef81f90836) (w 0x3d22296c47b098d 0x12fa297c499092a 0x6b429645478962 0x48e0d881228a5b)))) (q (q (q (w 0x1a7c28a83df1459 0x107c20e80a08363 0x6423281668a93 0x16dc1d480110036) (w 0x6e1e38b768033 0xf7c2f2854715cd 0x122c249865e82cf 0x122c24984c688cb)) (q (w 0x2b9c20e81668a8f 0x11ec21084c282cf 0x2524063896a8a97 0x15461698906818f) (w 0xab22acc4b91111 0x21c47d455f838e 0x286c2908296810f 0x1324255456f83f2))) (q (q (w 0x27f4004871b0b26 0xf9c156844c8993 0x2af405682f88aef 0x189c216818d13da) (w 0x2b61ac877d07ee 0xbe620d834908b9 0x15e603784a30985 0x16064b3801d1261)) (q (w 0x2c4c4eb82ad039d 0x16945d345838e8e 0x7449387770f16 0x2a46fb85da8b13) (w 0x187c3e28859199e 0x24922c5ce5b1dce 0x162449381651d7e 0xadc4a44589803a))))) (q (q (q (q (w 0x16560b289488b27 0x1b743608b1102ad 0x168e1a1836b05ea 0xdac1b68ba70a61) (w 0x15946cf45af8b12 0x157e0e9855e8b6b 0x6b42dcc4af0985 0x162c2db857b0022)) (q (w 0x362c3bb8cdb12b6 0x3ca4676878b0eea 0xfbc586843505fa 0x1d0439d83550b06) (w 0x14c42da85a506d2 0x1d1c2c4836b06da 0x16da008c5af0abe 0x4407883450942))) (q (q (w 0xdb429885af0e8a 0x16ba008c58906d6 0x1d1423e865913fa 0xdac1b6853104c6) (w 0x169400881730b12 0xb9c03740118b5e 0x119425f847f0dc2 0x15e2078c1ad0916)) (q (w 0xe4c0378549011e 0x25b43a586d482e7 0x130a232c631049a 0x1bba2c1c41b08f6) (w 0xf7c00445899066 0x2684493458b83f2 0x24c445f88a3124a 0x183c2ba83a90a2e)))) (q (q (q (w 0xfbc5b985c70c1a 0x153463445af8e9a 0x1b040ca85b58afa 0x1a7c28a818f0e36) (w 0x12e4444812b00d6 0x12e444482ff097e 0xcc03b4195897e 0x253a019c2f305de)) (q (w 0x25ac44b82f3819e 0x2d04097893a85ff 0x224a056c0ad11f2 0x11a41d180ad1722) (w 0x2b65bf85a50a82 0x1da45bf857313d5 0x16ee17f801d0a4e 0x37945f78b911789))) (q (q (w 0xbdc35080ad0752 0x2dfc56084dd0ee2 0x22b4143895a815b 0x742dd8769015a) (w 0x293401140ad85fe 0x8662a83270042 0x2522011c35912b5 0x199c4ad42ff8212)) (q (w 0x16f619c878a8b77 0x28d40ae8b630879 0x256c4378777021a 0x27c1f3825d0496) (w 0x5761b4818717f2 0xd94399851d1891 0x1a944cd86c10fa2 0x13dc3e287891aee)))))) (q (q (q (q (q (w 0x33ec2d285b30b56 0xc9419683f707ea 0x283c589878b063e 0x241c45687510ad6) (w 0xcb63bb84a1038e 0x128419682c31329 0xb0e4ad815d11a2 0x14c4196c2ad0535)) (q (w 0x216c1b4838d04ba 0x27021b2c2c307ce 0x1b3c2d286a1131a 0x26dc3c58de509ba) (w 0x56e1f3815b12b6 0x16b42b0850b0321 0x275c3c5843505fa 0x1fd442481d30ada))) (q (q (w 0x4c4782804f01ea 0x56c0ac80f7026a 0xdd44568571132a 0x97429880c9120e) (w 0xf9c42d8369071a 0xd940e9856d0586 0x114c701815d11a2 0xbfc19c82c307ce)) (q (w 0x256c577859482b3 0x85a0acc15904a2 0x5241338def0842 0x10841d7405980b2) (w 0x27c59e805882b7 0x61c1de83270afe 0x10a44838159018e 0x241c65d895a80b3)))) (q (q (q (w 0x11ec02c415d82b2 0x56421480c702ba 0x66c2c94059920e 0x256c14c8159115a) (w 0x91c437405980b2 0xadc4ad40c784ae 0x252414c8159115a 0x2bbc19680c6830f)) (q (w 0xcac3e24187830e 0xbf41fa86c70d9a 0x275c4db8de5086a 0x22b40c3819183a6) (w 0x1644ad88d102b2 0x66e67d8668830f 0x10d40dc895b1976 0xc9c02c88d11a4e))) (q (q (w 0x85e0ac8187120e 0xc9c10b855f0869 0x1644688187120e 0x7044a4418782b2) (w 0x23440e388ad08f6 0x91e2d285bc842f 0x2c4a08ec11d1301 0x2dfc2d985ab0582)) (q (w 0x5640c388ad141e 0x25545ec853a84af 0x57412b88d10792 0x241a0aec247030e) (w 0x23440e381591652 0xc4212bc18700b2 0x16446882470942 0xa6c4374267830e))))) (q (q (q (q (w 0x7044a482151666 0x56445684a1042e 0x23440e3815d048e 0x99c12b818700b2) (w 0x16415e896a80b3 0x285c0638b6082b3 0x2652063c05912d6 0xd7c7938b311002)) (q (w 0x31c48383ef12b6 0x117a063c1591292 0x152420f81fb1112 0x16c02c896b018e) (w 0x21ba02dc05912d6 0xe3c12e824b142e 0x7bc31d8720818f 0x19a06fc0df03be))) (q (q (w 0x1f7a033c41b08f6 0x26dc6f2839f0d9a 0x256c3bb835f16ca 0x22220acc75307de) (w 0x256c5b2815d83be 0x25240ac845708b2 0x16c02c896b00ce 0x31440ae40c7818e)) (q (w 0x115c22c80c700b6 0x1a20aec05912d6 0x25244518c5103de 0x31c02d805912d6) (w 0x3144017406982ba 0x256c063805b00d2 0x1a662883e280b7 0x16c4ad8b6507c5)))) (q (q (q (w 0x25aa063c05912d6 0x67a0aec0590ab2 0xc6c0c3c51115ce 0x351428c84bf0a5e) (w 0x11ec02c896b0836 0x18142f2853a833f 0x57408f82f901ba 0x4940cf848b0972)) (q (w 0x25ac20d83b1018e 0x37623d836900b2 0x171c38d86e10829 0xd04334860b0892) (w 0x1694360815d8a2a 0x1ddc06e8b7f136e 0x1644b5805b12b6 0xb6a06ec949018e))) (q (q (w 0x27f43268f49075a 0x6c434f820d0d62 0xf8402c896b069a 0x1644b580c700b6) (w 0xb1428b817280b7 0x241a0cfc06f0e3a 0x1d4c610405b80b6 0x8364db895a8383)) (q (w 0xc141d082770285 0x4044ad835f0722 0x2cb20a1c753132a 0x20045a281471112) (w 0x50c10ac5150aea 0x37402d820d0d82 0x16e02c896b018e 0x164063c3df12d5)))))))) (q (q (q (q (q (q (w 0xbc25140dd80b6 0x1644b580dd16ca 0x3144251402f80b6 0x256a06ec05912d6) (w 0x3741eb402f805e 0x252402d805912d6 0x25ac02d83df005e 0xd042bb402f80b2)) (q (w 0x1400380f480b7 0x1b840a3806e81bb 0x116c2f3871a81eb 0x15ac10a89948287) (w 0x91e2b68b4a842f 0xc841398eeb19cd 0x33643a984f9048e 0x37944db85ad0d8e))) (q (q (w 0x1ddc3a988ad0f16 0x9dc316829c848f 0x88c11784cf01f2 0x13e425d832919ce) (w 0x2bf466c835f0f8a 0xe4c0c780988447 0x2a8455a862101ea 0x9b43a9852301f2)) (q (w 0x25241e2890704ee 0x1644b5802f0772 0x1644171878c845f 0x1f6425d87330b0e) (w 0x133c13b822f0fde 0x1ddc456885519ca 0x33641e2890706be 0xbc1dc89490ea6)))) (q (q (q (w 0xf62117c05912d6 0x6ec39983990b22 0x9bc13b829f109a 0x2bf466c859b06be) (w 0x265424584be8377 0xd7c2d081c101ea 0x8bc19481ba8383 0x91c3bb88ad0446)) (q (w 0x25243a983c5120e 0xbc02c896b0772 0x256c12383df0382 0xee44a483c5120e) (w 0x1b3402c896b005e 0x1b0410b820d0d8e 0x256c12383df041a 0xf1448383b91292))) (q (q (w 0x6ee02c896b005e 0x15f430585dd074d 0x70610a852713fa 0x15942b58515132a) (w 0xf1448383b91292 0x1644b583df005e 0x14542ba81c0841b 0xf1448383b91292)) (q (w 0xbc02c896b07be 0xb24227895a8383 0x7044ca81011336 0x6e40f9820d1aee) (w 0xf1448383df08b6 0xbc1dc89490ea6 0x25ac0dd87a707c2 0x2dfc02a41c180b2))))) (q (q (q (q (w 0xf1448381bb0382 0x25ac01783b91292 0x16945aa420d80b2 0x10344ca820d042b) (w 0x25240dd81c100aa 0xbc1e289070772 0x1efa0ddc05912d6 0xf1448385710846)) (q (w 0x1e6c2e3840d132a 0x1d4c3b881bb07de 0x25ac01783b91292 0x56402a41c180b2) (w 0x25241e289070382 0x1644b5802f0772 0x27f438d41c18376 0x3d428b820d8c1e))) (q (q (w 0x2cc44ca848b042f 0x25242a4895b06be 0xfbc1e289070772 0x6ec220843f0886) (w 0x704017805912d6 0x110c28a820c8447 0x1b840e08441087e 0xfbc3cd85c71de2)) (q (w 0x1d4c11187710376 0x25ac01783b91292 0xf6c1ca41bb80b2 0x15ac080839b0682) (w 0x14544008713132a 0x2524483805307be 0xf140dd82a70772 0x14e02c896b005e)))) (q (q (q (w 0xf140dd82a7076d 0x25ac01783b900a6 0x3e044db41c180b2 0x15e4297895b0a1e) (w 0xe4c07a84a30d06 0x241c0dd81c1054e 0xbc1dc8949078a 0x1540ac805912d6)) (q (w 0x252448380530382 0x25ac01783b9078a 0x1b04564402f80b2 0x117c1f1878916ca) (w 0x1ddc1e381f506a2 0xf8c1708d7880a7 0x25ac01788d11cd2 0x15e4297874100b2))) (q (q (w 0xe4c07a80530a92 0x2344251895b014e 0x14e02c896b005e 0x128c25f84b9052d) (w 0x4445b2829682b3 0x106c23d83e3100a 0x256c1e382b106d2 0x25ac01788d10946)) (q (w 0x2dc5bb41bb80b2 0x128c4ad83c7116e 0x241c1a6802f11a2 0x25ac0dd894900a6) (w 0x2dc4ad41c180b2 0x7042a481f50d46 0x128c01788d1078e 0x31205bc05912d6)))))) (q (q (q (q (w 0x7042a480b70752 0x6ec4a48053120e 0x25ac01788d1078e 0x107c444405380b2) (w 0x7ac05bc45908be 0x31625183c707c6 0xcf44a183c70615 0x1644b5802f11a2)) (q (w 0x25241af8ab28377 0x31440dd80f70222 0x121c22c895b07c6 0x250c4448053078e) (w 0x25ac01788d1067a 0x51466141bb80b2 0x5161e383690222 0x25ac0178e6911a1))) (q (q (w 0x29c04c41c180b2 0x1cec1b5829312b6 0x5144a481c10e8a 0x6ec22587050e1e) (w 0xd3419e8889120e 0xbc468805912d6 0x7ac6288052828b 0x51400d83c708aa)) (q (w 0xbc468805912d6 0x25ac0a2801b00d2 0x14c01788d100b2 0x1e2c540899480d3) (w 0x1dc401788d118ee 0x256c03483ef00a6 0x14c7938800828b 0x28e2029c14512b6)))) (q (q (q (w 0x14c1f283a90246 0x7e43f080690722 0x25ac01788d1028a 0x1822029c29900b2) (w 0x15bc30441238992 0x252445185170752 0xf7c03483c700a6 0xbc468814503f2)) (q (w 0x241a029c05912d6 0x5140fc80530806 0x1644b5802f11a2 0xea404a8bce805f) (w 0x2224732405383f2 0x1a6095851880b3 0x61204ac12b1e91 0xd6401c8549142a))) (w 0xfbc01789350eee 0x6163d3845a828b 0x25ac0ddc1f309fd 0x383))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,10182728842672787832839),(4,9445732883617782431840),(5,9445602263833748250784),(7,6752319071829623316532),(8,12013019161),(9,292768064330964998),(10,1112506767919538279),(12,1053963822531027040),(13,7121298995898702045280),(14,4362510361),(15,9224480053219892379774),(16,38084742278974234513711140),(17,125351036887091),(19,11953886518317070680089),(20,31435871794153345201283096),(22,486445941273698309),(23,15302303844),(24,162185079373900),(25,584369360696268334557657661469),(26,869294787264938012),(27,6826110551174266232872),(28,106115556016156),(29,15638241382),(34,106115154387097),(35,14362927207),(36,15369789542),(37,255046177048802806922496671765),(40,846764701211787292),(41,9445602263833815228512),(42,58335319812791835864408089),(43,7342565338744137859209),(44,77378373745326614687981713),(45,99512245125148),(46,455613017476545893294307467317),(47,120960775897220),(50,756688309946753156),(51,9445602263833748349054),(52,77380476813767555505176672),(53,1876064),(54,79724055724060),(55,16040050790),(56,77524495597596),(57,1153051262750949478),(58,112709404557340),(59,918813498284212253),(60,918813498284212269),(62,128657693294688),(63,869296443176157224),(64,972877036388499500),(67,864783494277496885),(68,55528894308381),(69,98966247776308),(70,314468810276184477844291846150),(71,9261337509270549151846),(72,100616656592982),(74,70730573167168293822038112),(75,1044959372793659494),(76,9076870068534930358374),(78,83021651206199),(79,100617461989529),(80,11678236816),(83,56628808704041),(85,1071984267951915110),(86,8670996640920169660469),(87,436900847076179985),(89,572010482681241625),(91,9445602263833815285886),(96,88520954478620),(97,9445732885817342435424),(98,869294244153507868),(99,1157550455271456832),(101,30528955906383901414785030),(103,572012681973112838),(104,1801489334743490581),(105,314466088606575772399174909958),(106,572010483352444934),(110,1243022086805618709),(111,77378373745326616364810268),(112,74357498213433237096063031),(113,864783493941952540),(116,262470491963585756112791707654),(120,968378381945839712),(121,15089562766279528562692),(122,131400095686697),(125,9113506814115294216232),(126,31133566484719397853405190),(127,1967626490880327118079514537869318),(129,423386197419933721),(130,172883715516336980510398398144829370531846),(131,69825498456095),(132,125351036985399),(133,92363339259944),(135,864744459064385564),(137,7932928709695397634144),(139,8117540284307367256097),(140,1153052362329079904),(142,534855084482545334281527656544),(143,963857191877664914),(144,963870386419859607),(145,5192831713317004968010873360859232),(147,1053962173263757483),(148,7969817694243189366880),(149,122610244370528),(150,855784546662424678),(151,129204898570342),(157,257520848017082000808675057681),(158,35666890743346461774700575),(159,7932964735742563369013),(161,5192886189328378943960538385088608),(162,37887460487885493020820766387073286172),(163,60480052191273),(168,262472305352342210100752252934),(169,15369609380),(171,98418036121702),(172,71938207566067982320779360),(173,74355727132375419448508542),(174,633896634854908654942317133920),(176,105565800210461),(177,4685765761137155178502),(178,4362559543),(179,995401631326519392),(180,129207985283116),(183,88521089064988),(184,12215287927),(185,8560208090637752320102),(186,778599035681720444560526623227061515962162825678668480516),(187,65289890294415920385376392),(188,7047412888726894084121),(189,121508719763484),(190,8670771451595771379875),(191,103915928789021),(192,990879889287643164),(193,990895282853199900),(194,9445602264933595349036),(195,9445732877569461960800),(196,990895282853085212),(197,7896026217644439642164),(198,549474892626935839),(199,1908838),(200,3578961116714045218822),(201,810696865556627481),(202,633897238321680766529836941364),(203,240187570629259616506706305030),(204,572022027821924383),(205,8412706177498963804256),(206,92365755097128),(207,77379812613877961975447648),(208,454916892638224390),(209,120959232319584),(210,105565331554356),(211,9076770962402073321622),(213,9224362949183414722711),(214,17248010336),(215,140753327431825),(216,130854837100640),(217,810740302104338456),(219,468429892758118441),(221,140750441152540),(223,16577388646),(224,9445759841436355264540),(225,6641589058989466239028),(226,1153051258321109036),(229,83571407069208),(231,14765670496),(234,125906229436460),(235,6936768498718703976492),(236,100615515463704),(237,1837535724955205722),(238,88521357598748),(239,106113677910044),(240,88521357131804),(241,106114751668377),(242,3726679187791272026118),(243,106113677910112),(244,88520954880028),(245,106113677860892),(246,3911137636723416375324),(247,106113677795356),(248,88520417607708),(249,106113677393948),(251,88520954880096),(252,106113677860960),(253,106113677795424),(254,7084274890716094791709),(255,5940563244048148340765),(256,8707723493684836311084),(257,3579073703406194597894),(260,129207985676457),(261,7895891080516546781208),(262,77380034105428831225774176),(263,8412535007725828448301),(264,4353931536691911606319),(265,531454995149791251),(266,1761373),(267,5192846557110910011611043928137769),(268,125354526482456),(269,103366241099939),(270,15637749862),(271,756633877140971545),(274,267427088857239611827401883652),(276,7121276433912180310045),(281,100617462030380),(288,7121258457454271889452),(289,7950996747799575637569955248349217),(290,810717758223736884),(292,15369314467),(293,99516876611628),(294,125905155678252),(295,127558718234787),(296,99517145063468),(297,103915996905512),(298,125905424130092),(302,99516876365868),(303,130857052069990),(304,125905155432492),(306,810740302977589293),(308,37886811418587202190821777406763761708),(309,454914143456436265),(312,119990389093255471486640134),(316,8634071634175180144680),(318,3837386676579804274711),(319,10847144907794660253730),(320,57177356402695),(321,265741518093099014),(322,108862993801312),(323,571992890763812870),(325,8412584595705073705060),(326,100616656707686),(327,4990047222293879285499063180378214),(328,100617059360870),(330,128108473950310),(331,7121298997546761527392),(336,1153043562075725920),(337,572010484828872721),(338,125908577681436),(340,9445804952203580547116),(341,981902924790415457),(342,14831845404),(343,314468810239241448999983751174),(344,1153027620096893081),(345,70730204146705235390537773),(351,1071982617677865062),(354,1153052362061488304),(355,571989591960494106),(358,6778749005),(359,96218744381484),(360,129204361715756),(361,57181383008285),(362,3578916077419236630534),(363,21103746043025664333762027195264606214),(364,69218087537905726451449884),(366,828755251175825452),(367,16577650790),(370,55528894341161),(371,60480052568134),(372,128657491853511),(373,92365486620701),(374,6715069736083012263965),(375,8707709976289287110700),(376,2576128490155725774647153941151750),(377,7084121736986776477702),(378,8707709976288884260908),(379,974901),(380,58337460022480482365063264),(384,9224480052670942191832),(391,15369732311),(393,12214247431),(396,4685738737340367863814),(398,1031440325762523282),(408,4746561748935847040430528307200044),(409,55617339998826774261727276),(410,7121298999746523037792),(411,9445723876418326364256),(413,1044961021994360918),(415,106114751733804),(416,1777760),(417,11879653420),(418,14832853020),(419,7121271974299863613484),(420,141300197212256),(423,1153052361860161638),(425,125906228920416),(439,572012681570435078),(441,75566940577960761782354100),(443,127558718603469),(448,69826371133527),(449,69825297080375),(450,4685972949262955946028),(451,846777347407683628),(457,16576921702),(459,92366023991341),(462,4685752250338273230854),(465,55529901039657),(466,125357210992685),(468,14563876960),(469,869295345543512104),(474,1004424227301081185),(477,4058765636908144353325),(486,16040943718),(490,131407411134566),(491,106115154485276),(495,17248559200),(496,106115557138476),(497,106115557138460),(499,103915995889692),(500,37178490582073436274737156),(501,633896937086467145791905448032),(502,995415378107310109),(505,1044949475913695335),(511,531460494117494822),(512,77379960313947288298192940),(513,99517145022617),(514,574442565386721367666364702745),(517,7248552027),(518,69825498636343),(519,29319771778303545676185604),(520,106115020169260),(521,1153051262549762193),(522,69827176546398),(525,106115691372670),(526,106115691307134),(527,106115691176062),(528,105015642808446),(530,559606933243809375611562254494),(531,131407277252710),(536,1026913077708628013),(537,3579082729848245305361),(540,8117414157132809732124),(541,138001327235236),(550,990910677895258156),(553,116011094679596),(560,108312768168068),(561,7951019038278024659525579240570886),(562,619044377288518111753510625324),(563,124805442584708),(567,135254830145686),(568,1876183),(571,92919471153292),(573,16577388670),(576,21878194247),(577,8412526000523754971177),(578,1130507972424163494),(580,14094573767),(581,122609975935072),(582,36876591384763927561019420),(583,124808999772262),(584,2386340367134059938015773232051086025942024208),(585,16577650814),(586,16846250110),(587,128657693180000),(588,16846119038),(589,468429890140798982),(591,15369273446),(592,53330676260889),(593,17248559230),(594,138004749869182),(597,131406606360702),(598,135805726613630),(599,16040943742),(600,16040452222),(601,311979932621640291905047756806),(602,122610245099646),(603,131407411535998),(604,122606217838688),(606,222658218901580),(607,1153052361390276734),(608,112710814679172),(609,9445859000902036734078),(610,9445859000900962992254),(611,9445859000902036996222),(613,120407396073604),(614,129203489095812),(616,3579091737044815364113),(617,141300130111585),(618,7121298997547969658976),(621,14832738332),(623,131402243899518),(625,9445804951657180807212),(626,1153052360450580638),(627,125908578435253),(628,77380476935387837806010494),(629,118760409923612),(630,120959232376928),(631,118207567347808),(632,32439150157850),(634,125909249368228),(635,1783450743219552262),(636,217710416576588),(637,891805646093008998),(638,869299193969451110),(640,7084396500551558438976),(641,1153052358302900326),(642,35738087776304),(644,1765436344710070278),(646,274854124556255105468384968743),(649,1153052360249057324),(650,1712224),(651,14026940512),(652,9445858987704877244542),(653,9224403476630446973030),(655,240188176235921611682650202128),(656,66801121396447848153948256),(658,14647120164125271072791),(662,9224444015624162623584),(663,1130528864486801508),(665,125907235201077),(666,57181383008292),(667,8154348190872022229128),(675,9445858996502446194784),(676,106115691053182),(677,9445858996500299112574),(678,15906480172),(680,8412471959526578651165),(681,15906676780),(682,70124486763724767159984230),(683,846776789799190556),(685,531485786106380338),(692,4685909894469454659609),(698,14564384864),(699,972877031757152284),(700,9224480028478732746854),(701,14832738400),(702,15906725932),(704,963875885453852697),(705,9445858996500970266750),(708,21103969179243074370800930443997315078),(709,8191327260608715497568),(710,4685909873026159288326),(711,10846969271807239315490),(714,1026920777310019643),(716,14462684238689358585862),(718,55617339971801877559967788),(720,69822948237350),(721,31240529460317401196793674171536670764),(724,130854165962854),(727,5192841610489831459229369052692532),(730,1067472970534256684),(731,14832853088),(732,9445859000901835407486),(733,8412165693312111804422),(735,224307486343244),(747,29017724957496356041375762),(749,12913288357382577635358),(753,122610379268192),(754,122610378874976),(755,122609573568608),(758,1004422578033639521),(770,122610110439520),(771,141302076547168),(772,9445723876418527690848),(773,9445732885817342951520),(774,9445732885817342558304),(775,9445732885816805687392),(777,869295893421146208),(779,69826370822199),(780,972883633726759057),(783,216061149134924),(795,129757741351014),(796,11879563308),(797,106114751643692),(808,990910672190349348),(819,292766415063416838),(820,140752253616224),(826,125906229338214),(829,15368765484),(830,120959433646176),(832,14094491756),(839,32040113180906587137638406),(841,220459195646028),(842,7010591510958192271462),(851,1153051258791469152),(852,9445723876415305941087),(853,125347882573849),(857,57181383008297),(860,6778363945),(861,125907236061286),(876,100065759207448),(878,56826007559518022962085932),(888,6789226070776260657254),(889,9445804952204318916652),(891,213862125879372),(893,828762947690086502),(902,974956),(904,2576158191346718699954238591770630),(938,572024229798092847),(939,3911142140323983622172),(941,9076870068531105128550),(944,1031427680909017132),(948,105563317854232),(950,824251651548455014),(957,572022030372397118),(969,14765719714),(974,101166412464281),(976,108864805871761),(977,1053962173263577112),(979,12953460780),(982,1044961021389996076),(989,30528697701501516841615366),(991,14899929190),(993,1153043564894724192),(994,32039854976019803309998086),(995,14462819345579271913478),(999,222839484047765933886581817348),(1000,1787947744971767812),(1001,1062975417483559014),(1002,292172589650920822259486687236),(1003,311980235037580650697946431494),(1006,14698610784),(1009,106115154485292),(1010,240180014990469989262147321862),(1011,262472608100382515613319692294),(1014,8744810653109174239272),(1017,3252501),(1019,99517144965164),(1021,3252503),(1023,15369314348),(1024,14429241440),(1025,3350811),(1026,74356059205296692592320662),(1029,3252519),(1031,3350823),(1032,1044961020786016300),(1035,454892701838712838),(1038,1058473471150161964),(1039,3350833),(1043,26575937633),(1046,3252549),(1048,3252551),(1049,38387896309796549945917471),(1052,4095654622005155168302),(1053,38387121451941820262121478),(1056,116010759135401),(1061,972892975481552997),(1063,30529029805961730265759748),(1064,58035376137028565107671084),(1065,4685765757837815029766),(1069,103366241050668),(1072,2875675),(1075,8523710556),(1079,1026909785281298532),(1086,7248551965),(1088,810737003167514676),(1092,12953460894),(1096,74355948493304303560368272),(1102,124806919266468),(1103,887308643468460076),(1105,106115691372688),(1108,98960409026612),(1109,846777897163448364),(1112,972885282994061408),(1115,9445602264933125660716),(1118,105565196312628),(1123,729666712316706840),(1132,12080480308),(1141,262472608100382515613319667718),(1145,6936791007364280434732),(1150,120957151887492),(1151,14811038588914364519153670),(1152,454916342882410524),(1156,950359038520238226),(1161,55012803315553413962596396),(1165,19344621101943064459608070),(1168,3837377653436489867269),(1179,106114751733918),(1183,14765555891),(1187,262470491963567748312358780944),(1189,5963320608758734235036160794886178),(1192,89070240825402),(1193,32039854976013205434843140),(1194,116010826244265),(1198,828762948092854430),(1200,16846094532),(1201,29318849450107060929896454),(1202,824258248953348140),(1206,1062975421308510252),(1212,1787958192546824196),(1213,792721505616273548),(1214,9224480051571094864050),(1215,477431043960963088),(1218,9445804952206936621100),(1221,108312969625746),(1222,15705260229),(1224,15705260236),(1227,1126024166086426726),(1229,3247018787734594723859),(1230,761200156850913382),(1232,572004985391734809),(1234,454892702174257177),(1236,117657945514073),(1237,3468384250457521315862),(1238,116010624786476),(1239,972880885752832044),(1240,35738288906269),(1241,35738087579677),(1242,8117540271118999560328),(1243,884795),(1245,69825834000446),(1246,1053963821054165046),(1248,990899682778980396),(1249,3691421716),(1250,3959857188),(1253,851279839670779948),(1254,468429893160771625),(1255,486445391383207977),(1256,178677753790540),(1257,53330676531229),(1259,53330676531225),(1260,846777897163194426),(1261,3959857172),(1262,55528894382121),(1264,54172004148844080555065182663311949858),(1265,38085258972452033805811718),(1271,477431043625361412),(1272,4081436564332337578954449468059242113125384226),(1277,1810540),(1278,1941725),(1279,238715522013962265),(1281,617041529609068566),(1282,14765719699),(1283,240187570629259621455381102598),(1284,3578934091817477701638),(1287,35737349365785),(1291,103366442524819),(1292,1044961022195687605),(1294,125908846715044),(1296,684602675207512088),(1303,833265447134036008),(1305,8412440461270913384512),(1306,97866870866067),(1309,56631627382820),(1310,1648386740300103743),(1311,97318120980524),(1313,106115154387046),(1315,57430765657765662059315344),(1319,14765744344),(1323,9445723876415306342496),(1325,75869171848201439781527702),(1326,828759099802157209),(1329,869295345141883030),(1333,4095668131704727093292),(1334,30240126828564),(1336,972878136974057625),(1337,127558718603428),(1338,8412580045369423429668),(1340,753723),(1345,120960709066848),(1348,572022031244599351),(1351,65964988037048597702836393308550381572),(1353,8560118009301034098824),(1355,119990389093253818997841926),(1356,15235514584),(1360,531478637602889783),(1366,15839568098),(1368,753715),(1370,69822948237334),(1375,10846928735012479344649),(1376,1040492),(1377,468429890140839942),(1378,59380540940324),(1379,15369732260),(1381,74356059178275094559613072),(1385,129758144536745),(1386,129208187396292),(1387,15369781412),(1389,9445732883614561083488),(1390,15839567974),(1391,1044961022799323269),(1394,10276902592490412856885252),(1395,106114550341728),(1398,64874877435911),(1399,100617462030500),(1401,32439150157865),(1402,486445941139406884),(1403,14631002263),(1405,138003474997453),(1406,531457195314110505),(1407,6161744002556537618502),(1408,869294787264872476),(1414,100064081485887),(1417,35738288889881),(1420,8523595838),(1426,38387121307823883340161030),(1428,35737148137504),(1432,391847256133091353),(1436,3691421732),(1440,571992890495377414),(1441,972885284001063076),(1444,7248511035),(1448,6778478637),(1450,1802455),(1451,135804451750084),(1453,1941596),(1458,6510043165),(1465,69826907979838),(1467,7121298997547969486944),(1468,6174449684),(1469,9445602264933326987424),(1470,118209782292633),(1471,1040476),(1474,50581092016169),(1475,6174449700),(1477,833265441161150488),(1479,11275042856),(1480,69825834000443),(1482,30240126902313),(1489,1076482915011870838),(1492,14161297540),(1495,1810559),(1496,95668317397088),(1497,9076798002144061104275),(1498,11073413173),(1499,55529028624425),(1507,118760544739473),(1511,869295893421031520),(1523,8043753281628209881224),(1526,7181475932),(1527,314473646569893875051563532364),(1529,972878685924491417),(1530,1810491),(1531,468429891147505700),(1532,103366375415961),(1534,1810554),(1539,7969822195093433688209),(1543,14497120349),(1545,486445941139087396),(1561,56631627194404),(1567,16846127320),(1568,117659959255191),(1572,1153051261744595120),(1575,14610226646838981910546),(1576,8523620381),(1577,128657491853370),(1579,396351403905458184),(1585,33551602663442038795665414),(1587,1053962173263904832),(1588,1053962173263806516),(1593,463926291654434857),(1598,1053962173263822902),(1605,571992890763616281),(1608,572022030372134943),(1609,77682560577619534917451926),(1610,1031423831544315944),(1612,1053962173263708200),(1619,35738087710761),(1621,35738087579673),(1624,115461875294316),(1625,7084396500551491420312),(1627,48380659310599),(1630,468400752277372933),(1638,53330676416537),(1640,3246811620502199762961),(1644,531457195313979417),(1646,3837377657284981891077),(1656,99517815881782),(1661,1157550457016320096),(1663,35736879570961),(1671,69825297129531),(1674,5638727773255976118991888419274760),(1678,4686022466316049661978),(1682,69823350825001),(1683,436884901003075609),(1688,4095654622005155168305),(1691,314467599763850286837285593114),(1698,9076667383459068944550),(1704,869298635421351964),(1712,572024229194113079),(1723,3246811622151735681029),(1726,4685950429615417294919),(1732,53330676473887),(1736,1031430430157873321),(1737,14765719731),(1752,1031415034175504428),(1754,4161200135),(1756,1787958191875923974),(1763,55529229951005),(1766,4990002658265853808806547877462162),(1769,29139474292761),(1770,57181383196717),(1771,53330676359185),(1773,32071438946931713826949519468323864663),(1777,745501),(1778,794715),(1779,16577659076),(1799,876589),(1801,12214247460),(1813,14647169687227289714694),(1814,468429891147571236),(1818,4353900032388126613551),(1819,15369789593),(1822,3579064711051554848799),(1826,7248191524),(1828,6778429485),(1830,53329870954521),(1833,828762947018973320),(1834,55529028624429),(1837,876645),(1838,454892702174224403),(1845,869298094323474579),(1847,1026919682362613907),(1848,109413689352324),(1856,463904850170945558),(1857,7084364974254185283648),(1859,8560158546095726952593),(1865,1031425481550143621),(1867,14765555859),(1870,8560118009301034123397),(1872,436897547735506969),(1873,101167217803411),(1880,69826908110942),(1889,680091924392255496),(1895,1112518866104737967),(1898,32439150026777),(1900,1062977070777917636),(1904,4685936917165052977193),(1907,6778789965),(1908,56631627194409),(1910,688321261383786147337877004296),(1912,69826908110910),(1922,3579064689608527888401),(1923,572024230804963375),(1924,14765670599),(1937,3837377660033761067016),(1939,572013781484757033),(1956,1053967671761666148),(1958,130307497607301),(1975,6936804533561828147240),(1977,7084364968756828586048),(1987,810717756277555232),(1989,14765203589),(1992,35736879603729),(1993,55529297059881),(1995,15839568025),(1996,3556933651),(2001,14094114949),(2003,14429659263),(2006,531481937547378695),(2015,16577691864),(2027,8560320693276444524696),(2045,9224480051020600803506),(2055,3800421126440300650521),(2066,30240126771225),(2071,6936804533563103215656)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2463300 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7020fac4391145 0x2f9c0c041098212 0x1084050806d017e 0xa1c0da80c10256) (w 0x182445681091292 0xab41d4895b0c1a 0x70400e88d10182 0x16e205fc02f126a)) (q (w 0xa1c0958f4908f6 0x256c05f81091292 0x18343048c3f09c2 0x30415683a909d6) (w 0x22b40e0801d11a2 0x31c05fc02f126a 0xcfc1df8454818f 0xf0c60388908213))) (q (q (w 0xa1c67d80be836b 0x24d445680c712b6 0x107c31d40bf805e 0x512063c45f08b2) (w 0x25ac4ad877717fa 0x5164b58039030a 0x12d439d81211469 0x160c25f886f0986)) (q (w 0xc5c167852f1e92 0x5bc03a807105a2 0x26dc36082f505de 0xd6401c83790442) (w 0x7ac017893512b6 0x77c050863b0a92 0x128c4b5814503de 0x65c483407592d6)))) (q (q (q (w 0x1c444a480df077e 0xd641bc837b1bca 0x24d417b88ad12b6 0x25ac01c80bf005e) (w 0x281c483412180ea 0xb1c4a488a30212 0x6240c1806d0296 0x24d41ac8039115a)) (q (w 0x2dfc2d385a5005e 0x2fc4b5807512b6 0x25244ae8906828b 0x37941108711032e) (w 0x11440ef837906f6 0x4844ad8359028a 0xbc49a82f7115a 0x1d603a896b017e))) (q (q (w 0x16541e18a09120d 0x7446880bf115a 0x256c017893500ea 0x28243ce89068243) (w 0x24d400e88d1115a 0xbc05f895b0242 0x4e4199414580ea 0x28241108907148e)) (q (w 0x165421088ad138a 0x77405080bf12b6 0x74468814503d2 0x484017893500ea) (w 0xe041c2878a8243 0x379453541398ee2 0x171c5608eb116fe 0x149c2b981150aba))))) (q (q (q (q (w 0x252409c89950ed6 0xbdc45681211682 0x1d400e88d1017e 0x120a03ac02f126a) (w 0x1742a440bf805e 0xf2c1a6845d07de 0x7ac25180bf120e 0x17603a802f126a)) (q (w 0x83c06082ad0335 0x252403a805d12d6 0x2fe1a4819e80bb 0x26dc36686c702a1) (w 0xd3410e80be822b 0x25ac1a481ba8243 0xbc49a88d1003a 0x22b402e88d105aa))) (q (q (w 0x2524017893500ea 0x24d4218894880bb 0x2d044b54139805e 0x5160178935115a) (w 0xf2c4ad809d0c25 0x252403a8139028a 0xab4276409d80ba 0x744b5815183e6)) (q (w 0xbc49a809d11a2 0x22b4069895a813b 0x17404e802f126a 0x256a02ec0751292) (w 0xbc49a890715e6 0xefc5bd409d80ea 0x34e1a481f30836 0x364c09484210369)))) (q (q (q (w 0xab446880c10752 0x274069896b003a 0x17423d802f126a 0xcac347895a81a7) (w 0x22b40dc8435085e 0x1d4069896b1c1e 0x7446883c30f3a 0x174017893512d6)) (q (w 0xa0c4ad40d3813a 0x274069804511a2 0x1d40178935115a 0x163446840d380ba) (w 0x22b408a895a82df 0x45603a802f126a 0x34c03a88ad01a9 0x1140b740d5822a))) (q (q (w 0x27408a80d512d6 0xbc49a88ad01a6 0x13da02ec05d00ea 0xd643bb818d194e) (w 0x1747c88db912b6 0x1d6456802f126a 0x25aa04ec4b90541 0x182a03ac90700ea)) (q (w 0x27f42be854d012a 0x2e541a487a70e36 0x25241a080f50a2a 0x1d4483802f126a) (w 0x34e1e08b76812b 0x17401786ab1269 0x1e9c06980d591a2 0x45603a80950836)))))) (q (q (q (q (q (w 0x23420b7c17f0561 0x4540b7818593fe 0x241c03a8349012a 0x1d602e802f126a) (w 0x22b403a82990b75 0x4561f588b0812b 0x6360e2806313fa 0x15220cbc9fd0c15)) (q (w 0x28cc1d4845d0c32 0x24d407688d10796 0xd2403a805d005e 0x1d41a689c312d6) (w 0x2544b5802f126a 0x11406a40959292 0x1bc2d4886e81ab 0xa14458804708ea))) (q (q (w 0x18c1d485431ca6 0x7446880910786 0x25403a802f126a 0x1464245811e8123) (w 0x298c1d7848506e2 0x11ec0f38ae70512 0x106c1a483bf008a 0x2c0bf833e823f)) (q (w 0xefc1a4811f05f2 0x1d404a809112d6 0x256a005c05d005e 0x252449a88ad0632) (w 0x234203ac02f0016 0x4e403a4091a04a 0x2540bf828a812b 0x174005814500ea)))) (q (q (q (w 0x24d40488949005e 0x1d64a4805d005e 0x1e9c5bb83ef0739 0x25ac03a83c112b6) (w 0x174005890710a6 0x246456802f126a 0x2344076802306f5 0xbc49a805d0122)) (q (w 0x1d41ef816e8047 0x2c483885312d6 0x22b4017893500ba 0x241c01181850046) (w 0x2e02e802f126a 0x1bc473881110765 0x11c23a81bf051a 0x18c5be82851162))) (q (q (w 0x741a088d10786 0x1d4017893512d6 0x1d400580d50016 0x1dcc26b897e8017) (w 0x375c6f2878b0c06 0x7342d8887d0ace 0x2c5b2895a8047 0xb140b9400b80ba)) (q (w 0xbe251818f0a06 0x19a202ec4af0a95 0x1d615680c1035a 0x138c4c2854d18cd) (w 0x182c050812b0962 0x14541a081e103e2 0x24615681ad0cd2 0x8d400e887b0935))))) (q (q (q (q (w 0x137c4c240958d16 0x19a428a81e103e2 0x25449389b70d82 0x16c0d6800b055a) (w 0x2c35c80750122 0x7402d88f48123 0x24447d80751176 0x3541cb853481ab)) (q (w 0x23d4129838d0442 0x23ec45d801d0022 0x24600580750122 0x12e42f186390245) (w 0x17429684c31762 0x151c5db893d08f6 0xea46338495095e 0x16942db857b04d6))) (q (q (w 0x194202ec1ad1252 0xea4494805d046a 0x1746e988c480bb 0x1764948235010e) (w 0x138a04ec09b0139 0x145404e81191dd2 0x15ec00c89fd095e 0x3e2c02f40d58016)) (q (w 0x2a646c9889f084a 0x130c26384b9140a 0x30fc33e893d01ea 0x2fda09cc3a91f7e) (w 0x11a434581390462 0x26b209cc00b0cfa 0x4e45fc809f02c2 0x1741d480d50a76)))) (q (q (q (w 0x1760d6800b0122 0x12bc25c85e309c5 0x24f41f7900e81ab 0x131c29684bf0726) (w 0x264424a84af01aa 0x4e6462857b0b6e 0x51627185131321 0x1bc4c680470951)) (q (w 0x7f405d8145095e 0x19a430581a90256 0x6dc09c83410a2a 0x24402e868b12ce) (w 0x12bc2a341398016 0x30c0fe416f892a 0x12642db81ab0c1a 0x15d43e1816f1322))) (q (q (w 0x30e24584ef0a4e 0x26444c6854d09e5 0x4ac05a8145095e 0x19a428a81a903fa) (w 0x5141a0860a828b 0x266c6bb884f139a 0x16ac28a86690372 0x4e42b585a50b66)) (q (w 0x1a2c44b80c312ce 0x2c048805d118a 0x15ec00c405d835a 0x30e0b08bf88033) (w 0x130c4f181470725 0x10b40de83ef07f2 0x10ba09ccf91086a 0x24920c2c1bd07f6))))))) (q (q (q (q (q (q (w 0x16cc3e2419b85da 0x249c4458ca714f2 0x396c6f18f910112 0x2c04489271366) (w 0x2020cfc05d0122 0x69c061809f021a 0x1b2442540c388f6 0xfe409c87c50e7e)) (q (w 0x10d42168893037a 0x396c6f18f910a0a 0x16cc16641398d16 0x6a644987c4834f) (w 0xc940d3818502ca 0x378c72d80f50272 0x329c3e241399f22 0x396c49d89b302cb))) (q (q (w 0x223c0d38f911bc6 0xea406181390357 0x244005819f035a 0x15ec2a040c380ba) (w 0xd043ee8991131a 0x4ac03e81448273 0x1f0c24b860a80fb 0x1f61a0851500fa)) (q (w 0x67e24c84951321 0x6a60c283f10351 0x223c49d83f50f89 0x2c4c21a83250352) (w 0x378c72d86d9038e 0x1eea0d4c1a71f22 0x3e444d98ca71bc6 0x2c43d81a71186)))) (q (q (q (w 0xcdc28981fc836b 0x67c25c83410af6 0x30c04884c3097e 0x6dc257807c836f) (w 0x71c23d842f07de 0x2c04881a9036a 0x1a2c359805d0186 0x23e202ec1ad0016)) (q (w 0x3a47cc407d8cce 0x8fc6f18e5b12a6 0x30e0d388170456 0x30c47a825317f1) (w 0x244441810b11ee 0x6a6005805d11f6 0x1b040dac4531891 0x1e2c18f85a5136e))) (q (q (w 0x94c47c8a0f0eee 0x6a445d801d11ea 0x6b402e88fb0122 0x42e08588f68353) (w 0x15420dbc25317f2 0x6a402e8091072e 0x28bc1c7405d8016 0x6a603786f28123)) (q (w 0xd643bb848d1389 0x2c0ddc2f7129e 0xa240ad41bd9252 0x24a406181bc82b7) (w 0x16c0dec00b112e 0x5dc303816e8383 0x364c03180190a6e 0x29c45a18ea30716))))) (q (q (q (q (w 0x17414c83a9145e 0x27f40a2860a82df 0x6b41a08515038a 0x6f4128816f028b) (w 0x13a20b7c1c100ba 0x6424581130c0e 0x14ec3a081770292 0x3ec4aa838b00c6)) (q (w 0xa641d48ea314e2 0x44e136821281f7 0x3ea0bbce551251 0x3ee0bb805d1ee6) (w 0x3ec14c8a2f02ed 0x259c249848b1766 0xea402e816f0016 0x6b430440fb927a))) (q (q (w 0x31040c080790172 0x13ac7c5814108da 0x18c1d482ad0182 0x2e672a893c80f3) (w 0x2e449481610a01 0x2c07d854300f2 0x131203cc05d02de 0x364c0a485e50c0e)) (q (w 0x1084242889100c6 0xf0c09480930512 0x1741d4807908f6 0x319c257871480f3) (w 0x784272409393fa 0x2e603786690a2a 0x2634050817d00bd 0x7c4295890908ea)))) (q (q (q (w 0x14ec2a08d9303c2 0x24a41a08669149e 0x5bc02e800b1caa 0x3060d682ad127a) (w 0x24e2bd85b70125 0x7f40308115035d 0x24c334860b0972 0x1741a0869f0a2a)) (q (w 0x6b4060806180f2 0x24e23d815a80f3 0xab411d8ac50171 0x21040e740b98d96) (w 0x1e402e80b91252 0x6b4005816f055a 0xe3a030c1ad00c2 0x1e612883c907ce))) (q (q (w 0x2e628a81970d4d 0x2142060c1f715b5 0xc4c06140fb87ce 0xea40c641158722) (w 0x2c08a80748253 0x456333892680eb 0x17414c80751116 0x27f4767407580c2)) (q (w 0x125425b84bf098e 0x645d886070bca 0x2554031853b0292 0x661d4805d0792) (w 0x392402e81ad0251 0x2c00c80750386 0x230a00cc06100ba 0x18402e82990cce)))))) (q (q (q (q (q (w 0x1392030c01910f6 0x19a409c81e1095e 0x240446140758a2a 0x22fa094c87b0186) (w 0x2c10c81290466 0x6403088c100ba 0x27f425c860a8033 0x6b4037811909ca)) (q (w 0x1a1416940618a2a 0xe1a030c34100c2 0x1d208cc0fb07ce 0x1d602e81ad055a) (w 0x17403081250289 0x6603a80190016 0x14e1f183c700a5 0x13ac304849d179d))) (q (q (w 0xab40f983a90782 0x44452d851880bb 0x18617c863b0972 0x116203ac3e100cd) (w 0x7e41e0841b02fe 0x4ac3d141298692 0x145c28984e3041a 0x8340958c688273)) (q (w 0x3d428b851309c6 0x30424581228283 0x2edc0a040c18a2e 0x107c2a4863b03f6) (w 0x22449341238692 0xd2407a81948283 0x640918bb7028b 0x3042a441238016)))) (q (q (q (w 0x3060fc8349083e 0x130a0a4c57b066d 0x125406a84af1f7e 0xd240a4812b1932) (w 0x12bc13c40d58032 0x52406a84bf0c1a 0x7e41d487a70182 0x641a481231176)) (q (w 0x7e41e380c681ab 0x1522063c3e10692 0xd2422d841f0272 0x15343d141238f4e) (w 0x12fc0a1812b0afa 0x1e9c0918ae7083a 0x31c45d834901ea 0x35600c80d507c2))) (q (q (w 0xe4c24a83d50985 0x22241d480c08247 0xba060c019083e 0x3d44448139939e) (w 0x3543658019083e 0x3ba4005415b8016 0x12fc25c8889005e 0x56c07a80190692)) (q (w 0x395447a40f581aa 0xf1c12980b682b7 0x3d445d81f902b6 0x35400c83490016) (w 0x10a420d8556816f 0x24ec7c9892481ab 0x1e9c06940f58836 0x11741e08e1281a7))))) (q (q (q (q (w 0x7e41a484b90c76 0x58625789bc82b7 0x5841e087a705f1 0xea40ad84bf0c1a) (w 0x56e0fc8349046a 0x56c069c0d31249 0x6400580c701ea 0x7cc01c845a818f)) (q (w 0x106c3d3808901eb 0x641a48075117e 0x2dc06388c10016 0xf040fc8060818f) (w 0x23dc45d847b0836 0x2dc00c80c70692 0x14e029892480c3 0xa5a063c2e50015))) (q (q (w 0x31c02983c1013a 0x18400c80b70692 0x1c1c2c540538182 0x6c14b81590972) (w 0x6e49283a9078e 0x44405080bd179d 0xda46a28805061a 0x11ec1e0812908ba)) (q (w 0x30402982e50036 0x18405b83490016 0x17200dc01903f2 0xf0422c82530252) (w 0x7e400d88f70836 0x18405b80190692 0x14e17288ba8037 0x12e425f8ee900dd)))) (q (q (q (w 0x1761a4845d1112 0x1745738ee90521 0x14c45f83b91a8a 0x22ec460847b0836) (w 0x2dc00c800b0036 0x4044d5401b80c2 0x171c24589570ad6 0x246c66e87d480a7)) (q (w 0x14c1af8cd915fa 0x1d4c1f7868b1b6a 0x18ec1a48429042e 0x15240fd80a3083e) (w 0x144c2718c7c80a7 0x17628b812b0956 0x17410681610c1d 0x18ec0fd80530a2e))) (q (q (w 0x641a4841f0a92 0x3b453640538016 0xf4202ec0f5046a 0x18622e845b07c2) (w 0x1740a283e10899 0x18ec03086050bca 0x1761a481250972 0x2614271854d18f9)) (q (w 0x2b9c2f3805d0962 0x12e4095863b00c2 0x18202ec1250692 0x12fc2588ae70f4e) (w 0x641a4805300ba 0x652029c00b024a 0x52202ec3490836 0x1742578c690682)))))))) (q (q (q (q (q (q (q (w 0x3d403a812b0112 0xd2420d84b90c76 0x18ec4d280f4813b 0x14c1a4841b0972) (w 0x2de00580190036 0x2b9c05b84b100b9 0x14c03a800b013a 0x17600c83490036)) (q (w 0x22463484b1030d 0x12fc03a800b01ea 0x146424a84990836 0x1e9c00c834900a6) (w 0x14e00d801900ba 0x145c28984e31931 0x12e41a485490956 0x138c3f6405d8256))) (q (q (w 0x2b9c2f384b1130a 0x27609584b90692 0x1d41148ed511e9 0x3d404e806108ba) (w 0x4941a4800b00ba 0x240a02ec0190f4e 0xd7c0048b310aea 0x23e447b81fb0a2e)) (q (w 0xd241f7841b0a92 0x87c47a40098032 0x2b9c26a80610772 0x2425f80f50962) (w 0xd2402987a700ba 0x14e00d81250032 0x222425586cb0271 0x2224106405d883e)))) (q (q (q (w 0x1744e7851700de 0xd2420f854903f6 0x1bc017405d8d96 0x1b2c25c8889139e) (w 0x1ba030c00b0032 0xd2403084bf139e 0x2c00c805d0d96 0x5e4481405d80a6)) (q (w 0x1a1405f40618916 0x181429c40758d06 0x1914129846908b6 0x147439688f50b4a) (w 0x1ddc2a78e550f1a 0x2224030807511f2 0x122c481856b0202 0x1b2c1a485c70972))) (q (q (w 0x2d2447c40618ea6 0x116c383860f0b4a 0x2b9c72a88f504a6 0x18400484bf0962) (w 0x2c36580190692 0x18612980668013 0x12e444480751825 0x12fc562806e813b)) (q (w 0x18447a823b013a 0x17400488f70836 0xd2400580530d96 0x6c2004c01b0032) (w 0x12ac0d8401b8962 0x49a029c0190012 0xad420082ef0b6e 0xdca02ec9fd086e))))) (q (q (q (q (w 0x249a030c5b70af6 0xd1c030409d9b8e 0x12bc4fe871f00ba 0x83430784a5095a) (w 0x107420d83490a2e 0x7ec004841f126e 0x17602980190a92 0x1b2c28b89fb0c1d)) (q (w 0x15240fd805300ba 0x14e00580190692 0xd040908047178d 0x6c25c80190142) (w 0x27f4307405d8032 0xd2402e86a70a2a 0x2c0788019069a 0x1e8c8128c7c80bb))) (q (q (w 0x4ac2be854d18d2 0x111c25884bf0286 0xd2407a805d15ce 0x641e583c5069a) (w 0x65437083ba80bb 0x1e3426c85870eae 0x249432287771542 0x5fc562823b124e)) (q (w 0xd3403a8349066a 0xf1409086230e9e 0x6c57340618d96 0x24029805d00c2) (w 0x130a00dc00b0032 0x11a45ab85390e7e 0x1b0400586230c8a 0x12fc30285e70e36)))) (q (q (q (w 0x135422e84b102ce 0xd3409080750036 0x2400c83490016 0xd3417c401b80a6) (w 0x6400d83bf023e 0x375c06540098012 0x6e5b2894e8033 0x30c49440538012)) (q (w 0x14c071405d912e 0x16c407940538012 0xd74558802b0b7e 0x27741bf8e2d1bca) (w 0x8d472286c30d92 0x794493402b8d16 0x24005802b1116 0x224c00c406180a6))) (q (q (w 0x15fc22640199276 0x29e400c407587ce 0x1ae403a85a50033 0x6205bc00b0012) (w 0x2400580b70b62 0x14c36c806100a6 0x132c1f688fc8033 0xfbc1d8810d0982)) (q (w 0xf9c12e824b13a6 0x27c5fc83bd06d2 0x2400586b9016f 0x18400c847b00a6) (w 0x21ec0f288c28033 0x14c004800b0032 0x23e444181a08033 0x2400c800b11ea)))))) (q (q (q (q (q (w 0x14c00c88bb036e 0x18944e880268033 0x2bd432586470b5a 0x592030c56d0816) (w 0x379472d8ee71956 0x32dc00e892719fe 0x1f1205ec56d03a6 0x3794192897f1c7a)) (q (w 0x1b2421a842f19fe 0x1a2c65b80610d86 0xe34110856d03a6 0x2c35c80bd07ce) (w 0x6402980090022 0x184250800880c3 0xe22029c01900a6 0x4447a8253006e))) (q (q (w 0x49402988fb003a 0x253a00cc0090032 0x262a029c8970342 0x394c60780619526) (w 0x15fc031869f14ba 0x2fe0298928817b 0x231405f801b00f1 0x86c741838c8183)) (q (w 0x32e1a28990818f 0x12d41da40f189b6 0x153400f89c11322 0x12c4168831508d2) (w 0x168c0eb82f50136 0x31c39d80710dba 0x4641f3843b10b6 0x28fc092801b04a2)))) (q (q (q (w 0x55c03886dc803f 0x94408c83e7018e 0xe4c037875b0036 0x2fc00f86830d0a) (w 0x2c0608125147e 0x70a00fc0190012 0x30603c80bf9152 0x2302079caef0db1)) (q (w 0x10ac121410d83b2 0x47e12880f28223 0x1dcc1124121917e 0x8fc2d685a70e4e) (w 0x49e722878f0f12 0x484093887d0181 0x12c30140c1824e 0x1f94088827f0162))) (q (q (w 0x1f9c405821307f2 0x209c30f8ae50026 0x8ac11f8b791bca 0xbdc5588aed06f2) (w 0x2fc36486c30532 0xb72009c0c100f2 0x4c025c93b0786 0x29e455883790442)) (q (w 0x2009c079017e 0xde424d837f06ba 0xc4c7d6876c8003 0x4110863f152e) (w 0x617b88270fe6 0x1e405f80130f0a 0x1ec19740138182 0x37942df80c3103e))))) (q (q (q (q (w 0x10d44e982fd0532 0x21842ed40bf839a 0x5ac2b380cd02aa 0x29430185ff02da) (w 0x36246f289470162 0x274c17e85b116ca 0x70a058c1cd086a 0x2fc05881118fee)) (q (w 0x1b2436182990026 0x1ddc46140138182 0x21ec24d8827152e 0x4e06080130242) (w 0x9b427d80570575 0x1bc3ad80c90426 0xc4c4e18ae50726 0x2ce4110823f0456))) (q (q (w 0x15e17b83430722 0x1cac1bc82210095 0x12e02b89b70f12 0x2ac449d83c30179) (w 0x190459c8379138a 0x1a1434183430096 0x222c08a81c28097 0xa6403c804b00af)) (q (w 0x2ac432083788097 0x552058c5b110fa 0x2940b6816b019a 0x274c6c484350fca) (w 0x37945b281cd0b62 0x1b246f285bf1006 0x2d94449887d0d86 0x12c05881110532)))) (q (q (q (w 0x38ac08982b88097 0xbdc4e18b390442 0xe441e7887b104e 0x1c62052c3750686) (w 0x1d0c34086c10912 0x230414684fb0132 0xe4c3418343014a 0x22fc025868500de)) (q (w 0x2c009804b023e 0x4e00f80190012 0x46444582990229 0x12e00e8011024a) (w 0x2ac3a180f11e11 0x1bc097828d0132 0x29623d84a1043a 0x2a44f880dd026d))) (q (q (w 0x3b9c30f87c510d2 0x32ac71a87f31016 0x10bc72d8de5104e 0x1a143a78927199a) (w 0x12c49280a50c46 0x12842b681191116 0x49400c82990016 0x240e98011003a)) (q (w 0x692009c01f0026 0x5ec1c4400f801e 0x15fc7d1853b19e2 0xe94009401f8806) (w 0x3e724800e8097 0x26d44db817b13b1 0x18c201857f1f46 0xf244aa86cb0722))))))) (q (q (q (q (q (q (w 0x2c009804b001e 0xf244aa801f0032 0x2c009804b001e 0x395445e400f8032) (w 0x29472488be803f 0x230400e8924814b 0x1dcc2d682248157 0x1e243c7823d0eea)) (q (w 0x29431186851866 0x7e365801f0156 0x15c412f848f0a79 0x2bb447540a58a4e) (w 0x3b9c72d87890e56 0x2c63a986cb1bca 0x4f205ec9b71185 0x25143c484b30e52))) (q (q (w 0xc8c195812d111e 0x275c4db843507de 0x26a405e870d03a6 0x29603780a5017b) (w 0x1dcc2d689ef1ba9 0x1e243c7823d0eea 0x29434286cb1866 0x3c365801f0162)) (q (w 0x64004800b0096 0x1b2c43e400f8026 0x3c00980090033 0x1642a4400f8016) (w 0x2d444934013883e 0x115c0f18458803f 0xf8c04840138026 0x392400f404b8852)))) (q (q (q (w 0x7bc2a4401f8016 0xf8c02cc45708be 0x15240ef84588123 0xf14048834b126e) (w 0x640ce809187c6 0x7c00780090946 0x19c2ab40198016 0x6200fc42907c6)) (q (w 0xba00cc00b0d72 0xcc2017c06f0f4e 0x2d405d82410d6e 0x22dc22f85490402) (w 0x94419f83c507c2 0x1524036897a80cf 0xe425187a708b6 0x29600c800f03d6))) (q (q (w 0x2c0528a21117d 0x2d9404e40a58012 0x276052800b0012 0x162014c68b0051) (w 0x16601c84a30f4e 0x29644183bf0625 0x152447c806d08ed 0x1e9c251803908b6)) (q (w 0x49427283d08163 0x77c05084b10946 0xefc47c40b583de 0x171c3008507016a) (w 0x110405084b1097e 0x2c40dc81df03de 0x15b425180a50342 0xe4251845a814b))))) (q (q (q (q (w 0x2bea058c7a70836 0x17f42f68c530b4a 0x160c2e38499092a 0x106c2b684b1097e) (w 0x77c0f784510142 0xf444e280b10372 0x4940528299046a 0x2740058019001e)) (q (w 0x6400780590012 0x2947268008814b 0x151424040a5813a 0x28f428482e709a2) (w 0x14941d0839f04f6 0x6a443486230e66 0x3b9c36088310c3e 0x37943c488271cb6))) (q (q (w 0x249c3bb835f19b2 0x23d41df8171124a 0x128c092808b1116 0x153415440b180b2) (w 0x12542e38c690c02 0x12c42c184bf0932 0x6e40ef81ef0142 0x1541e880d508b6)) (q (w 0x1e9c02c80b10532 0xe4092808b0946 0x2740058019001e 0x249a045c009014a) (w 0x2404580a516ca 0xf84817804a8117 0x12c20888ba8097 0x162025c4291716)))) (q (q (q (w 0x22c00784291716 0x29c017409d8032 0x128c062801f1186 0x64045809d001e) (w 0xbe3a9810c803f 0xf841e384a30025 0x27653c88c28027 0x2400f85b10026)) (q (w 0x4e00780190116 0x128c02c8091006d 0x24650b8f6e803f 0x4c0928019003d) (w 0x7e004800f0116 0x7c251806705d5 0x3c00c808b0012 0xd142cf8182803f))) (q (q (w 0x3c00c805480cf 0x2860098009003e 0x10a405087e30aad 0x3c00c808b07c2) (w 0x1543f1893a8143 0x7c05085b114f2 0x3c00c808b0026 0x19c3df40098012)) (q (w 0x2b04004400f8556 0x6600586cb0027 0x7e00586851485 0x2bf430b877b1071) (w 0x2fe447b4055880e 0x3f2033c8bb04a6 0x22e34286231f5a 0x2dca050c1eb0f39)))))) (q (q (q (q (q (w 0x282052c7590f8e 0x2dfc00440a18796 0x2d61ab836e8163 0x230a05dc0090016) (w 0x2400580bf819e 0x6c45d180b88183 0x243b8874d0682 0x2e61ef80190686)) (q (w 0x175a062c3cd0de5 0xf643cd814d029e 0x31206ac7330332 0x3e1c49440c58afa) (w 0x7435581ba821b 0x44600487690016 0x24a2089cb91124d 0x2c4a08ac92707ee))) (q (q (w 0xbcc4944119961a 0x2c0048897023f 0x43408b8d0e8243 0x48400e8baf124e) (w 0xd0428a80090ed2 0x45c128811c822f 0x45e1a080190a4e 0x81c2e980310b1d)) (q (w 0x1b84778866d0f2e 0x1b0436186c90e32 0x129c2348a3b0c8a 0x2c3118685008e) (w 0xc6004874d0ee2 0x24a2061c0c30015 0x259c01889650222 0xd0428a80190686)))) (q (q (q (w 0x2e408b83910d3e 0x24c401881128223 0x45c088801d0466 0x1da400c83430722) (w 0xd0428a80090172 0x3eb405a40318d3e 0x1a14004874d0c46 0x35205ac93d0016)) (q (w 0x1d343b8840706be 0x2d44948577129e 0x150c1a08019127a 0x2400588010c46) (w 0x161426c89ee81ab 0x1b043c38645005a 0x3bc437086e30e32 0x1dc40558d6107fa))) (q (q (w 0x2c34286230e9a 0x4642bb402d8012 0x354016c02d0223 0x1da400c83431002) (w 0x1a7c1a085150012 0x24f44d0894e81ab 0xb208bc00912ce 0x1012016c0090032)) (q (w 0x1604055819307fa 0xb40888769003a 0x1a7c01880d5022e 0xd0c3b485150682) (w 0xb600480b90032 0xb7472980611161 0xd0c1e1869f00c6 0xc601683a90032))))) (q (q (q (q (w 0x2d405687dd18cd 0x643fb80091252 0xea403188b108da 0x88457f82ba80c3) (w 0x2d631186851476 0xc403087f700ad 0xc601680190172 0xc405687dd05d1)) (q (w 0x11fc234846d016a 0x1a7c03182851162 0x2e43a6802d0752 0x64004800b0686) (w 0xc606788f8805b 0x10ba02bc0190899 0x322c5bf86c903da 0x2c4db83f71a1e))) (q (q (w 0x148452b40618012 0x30c0a840639146 0xbbc2a68076815b 0x7ec12582cf03ae) (w 0x1e9c334805f15ce 0xd044d7815107be 0x16945c7407787c2 0x6405688f500ee)) (q (w 0x23e203bc02d1106 0x71c004842f07ee 0x23ec00e88f50aee 0xb400c88bb00ee) (w 0x1dc47d40ad8682 0x58c47c4077805a 0x2b409280091106 0x2d603b802d11ea)))) (q (q (q (w 0x1dc05a807d00cd 0xb444180ad024a 0xd6c43d80e8805b 0xde46f18e5b01da) (w 0x19e11a81a706fe 0xdd41e883df08bd 0x643d381f30072 0x2c016829900ce)) (q (w 0xf7c0fa80f480ef 0x643d381f30072 0xb40338077055a 0x6402d40778016) (w 0x26bc455805e80b7 0xf7c2d7845a80bf 0xab40f9805b0f4e 0x1f600c80091aa2))) (q (q (w 0x2b9c0fd83170065 0x19a40ae871b08da 0x26dc5d786c10a82 0x1e9c1ef85150282) (w 0xd0400487710032 0xb4005807700fa 0x1e9c1ef80728067 0x88448940738032)) (q (w 0x1184039836d1476 0x14f44c686c108d2 0x114c42d87dd1096 0xcc1f089af0fc6) (w 0x64005868b0682 0xe3a019c02d0532 0xf841e38e6b0102 0x18342e3824480e7))))))))) (q (q (q (q (q (q (q (q (w 0xea403981f90012 0x2ebc1ef80190066 0xea4039819b176e 0xb400580190066) (w 0xf7c03140778012 0x2c1c8808901a6 0xea403981f9005a 0x18e03b80190066)) (q (w 0x18c01982ad0345 0x1744458b248067 0x185a031c0090016 0x272c7938afd1072) (w 0x2c72d8019127a 0x464039c0090e9a 0x19c03181a71bc6 0x1de00487690016))) (q (q (w 0x19c031801900bd 0xf4c00487690016 0xb401980770532 0x18a02fc009175e) (w 0x1da4005806700ae 0x15e01680330012 0x17547788cd105e1 0x2fbc4b386e10ad6)) (q (w 0x1dc43a688010b52 0x1b947784077912e 0x254a03ec74d0812 0x29d4399823706ce) (w 0x150429d84690a3a 0x69c72d8771040a 0x15c4e588971bc6 0x1d3403380630032)))) (q (q (q (w 0xb401980090ed2 0x254a044c00b0c46 0x22403b80e501d6 0x17c00c88971396) (w 0x15c6f181a71cb6 0x19c0318793040a 0xcc00487690016 0x224c1574057805a)) (q (w 0x396c02b8c8b1626 0xcc00487690016 0x15e0048baf005a 0x3e440c28db50f89) (w 0x1cc0d58b0d1a4a 0x2b040d386c31bc6 0x28142268081013e 0x17e004800b0032))) (q (q (w 0x243e282af1361 0x3c8c44540638016 0x378c031803d0082 0x69c3618d251f22) (w 0x1a2c02f805d1582 0x2c201ec0090016 0x15c01e80418b4a 0xf61a0802d0066)) (q (w 0x24005811f00b6 0x249a02bc033112e 0x243b48e5b00c2 0xb402b80950066) (w 0xf400c85770016 0x7b458c40578682 0x396c3648115021a 0x11a456083a316fe))))) (q (q (q (q (w 0x15c1d484eb00ea 0x24005803d055a 0xb6019802d0032 0x152019cbb70015) (w 0x249c68e86170d5a 0x16b40c180750296 0x6401c80b10b4a 0x243b881eb0e9a)) (q (w 0x10a42ab8033005a 0x1e8a019c0190072 0x185a01ec4db068a 0x16b446185a10a1a) (w 0x270423480b10b4e 0x230406088bf0082 0x2400c80390066 0xce005868b005a))) (q (q (w 0x10340f5800f1149 0x24019888f10f6 0xce00c8039005a 0xe4016800f0011) (w 0x240a020c01903d6 0xb420680410142 0xe421485570012 0x25a020c0190066)) (q (w 0x7bc1a28a99133a 0xaac2b8821d03be 0xe40168009001e 0xb420688cd0032) (w 0x10446088bb0012 0x39bc36e400f8066 0xd1457b815f0df6 0x1064036818900a2)))) (q (q (q (w 0x1e9c22a84171146 0x7ac1e080450fc6 0x22fa019c0190072 0x2c3f18041817e) (w 0x156004887b0032 0x155a007c00f0066 0xe4214800b0052 0x23cc49340298032)) (q (w 0x10a40148035014e 0xa600780190072 0x2c1ab831306dd 0x6458040338012) (w 0x24c42b98bf280af 0xcc0f588f500fe 0xa40258057081a 0xa60048019005a))) (q (q (w 0x230400780a71185 0x12c020400f8052 0x64014887b001e 0x9a2007c0090016) (w 0xd140af800d002e 0x1064036818900a2 0x1e9c22a84171146 0x7ac1e080450fc6)) (q (w 0x15400780190072 0x854058400d801e 0x24016840d12ae 0x1f3c11b8646801f) (w 0xb5c69b86c30c4a 0x1dec6da826f01f2 0x168455a838315fa 0x15b400c84070c2e)))))) (q (q (q (q (q (w 0x2c01680b30d16 0x3400780090e9a 0x2c016840d0116 0x155c004874d001a) (w 0x3e00c80390852 0x219c5f686c902e9 0xb406787710032 0x155a00bc00b0012)) (q (w 0xe421483130176 0xc1c16b40298032 0x15b430b85a10706 0x313a019c009005a) (w 0x156c07c8d1d0a4a 0x185c55a80330d5a 0x2cc3b8874d06be 0x292019c009005a))) (q (q (w 0xb400481d10bee 0x149406881308083 0x249c20888f8808b 0x6405885a70066) (w 0x340078029005a 0x28ec01281348067 0x15b4240802704fa 0x1a14004802d081a)) (q (w 0xd841b187d10016 0x20c402080450e66 0x1a4c27c861f105a 0x10343b8856d0e9a) (w 0x169c00586230012 0x2a012c02d0b5a 0x9405840279cb6 0xce0068033004e)))) (q (q (q (w 0x10644184111115 0xa402080330069 0x324a007c019001e 0x2204036805101b6) (w 0x3a7445184450aaa 0xa3434a821d051e 0xcfc004874d037e 0x6401c83bf01be)) (q (w 0x3746be894a8053 0x291c07b813109a2 0x2034451810903be 0x12f405181d10fea) (w 0x6401c87c50d26 0xb42b683bf0722 0x188c004874d001a 0x169c2d680338016))) (q (q (w 0x249c013807d1922 0x1d3401688f5003e 0x6e408440358012 0x172c3bd85fd07de) (w 0x11601680190012 0xd443386c90066 0x249c648807d004e 0x10447a801f0052)) (q (w 0x15b43a6800b0072 0x243b8800d005a 0x7e00780190756 0x13f445184450871) (w 0x6401c83bf01be 0x17343df89028053 0x2fbc01680090b8e 0x1dc43a6800b0d86))))) (q (q (q (q (w 0xb42d685a70012 0x136c1a28c528067 0x33c47c8029025e 0x2400f800b001e) (w 0xa45fa8892806b 0xa600780351106 0x2c361827109f1 0x16b42d380090ee2)) (q (w 0x1dc43c48035805a 0x188c3a686851f5a 0x2782020c00b0012 0x2542002c623000a) (w 0x134038811b0b3a 0x11fc09982f50ac6 0xdf44a580d70442 0x32400380e70e66))) (q (q (w 0x171c002801712f2 0x20c423185270ed6 0x13e430f8957101e 0xefc0228ddb03b6) (w 0x1e9c067856d0072 0x188c3a686851f5a 0x1b243608bed0032 0x10a41c880410f0e)) (q (w 0x24016800d0ee2 0x3eb401840058016 0x24311874d0d0a 0x7c01480050016) (w 0x13c68a4005801e 0x1efc49840038006 0xb42e385cd000f 0x1dc45f7801f8012)))) (q (q (q (w 0x16b42d380090e9a 0xa60058e5b005a 0x105478380af18c5 0xa45f68833003e) (w 0x2c01687710ada 0x7e44580090e9a 0x28ec13a8abf1d85 0x35f4235866f08de)) (q (w 0x188c3a6868b0ada 0x173449885c70016 0x20340018009005a 0x1bdc25e87fd1052) (w 0x17442e6856d0d26 0x24c43b58009005a 0xb400485cd0bee 0x315c07f40038722))) (q (q (w 0x15b400c804f19ba 0xa6005802d0d16 0xd9c1ee80d90e65 0x89c4a982cb124e) (w 0x1dc43a680191476 0x2c311888b0012 0x16b42d384bd1026 0x3c1c01489ef005a)) (q (w 0x16b4013800316e6 0x10a400f87710b4e 0xb4004874d1116 0x2c400c87e3001a) (w 0xa0401a8c128007 0x7e005868b046a 0x1f1466e82fb1241 0x4ec00b86c9020a))))))) (q (q (q (q (q (q (w 0x7c3c38bed1066 0x8d472e89c50502 0x10a4002868b0006 0x1d34005800f0722) (w 0x1dc4006802d0ada 0xf9c0da40038012 0xe0475885c7000e 0x641a186f30dc2)) (q (w 0x3c4004874d005a 0x23ea002c019018a 0xc36080050216 0xc4c05d893c800b) (w 0xc0028007803a 0x23ec0db88f4800b 0x2a24492400d8006 0x1bcc03c86e11252))) (q (q (w 0x134c3a68019001a 0x3e0018009005a 0xe0459c813f1289 0x134c00c86f30dc2) (w 0x23da00bc009005a 0x1b0432080171672 0xd45bf40178016 0x3c00b801f8626)) (q (w 0x134c36080050ed2 0x4c0018009005a 0xd8c65e8a8e800b 0x13e410882730606) (w 0x3bc43bd8d311072 0xb434583fd1b6a 0x1b2436180090e9a 0x245c8893b0016)))) (q (q (q (w 0xb40018005021e 0xbd2002c0091582 0xf9c12880c700e2 0x640718929147e) (w 0x3e00186c1005a 0x2cc216843311fd 0x3ec49283fd004a 0x3eb400787550022)) (q (w 0x64092856d000e 0x243b8802d0e9a 0x1b0c00286850c46 0x10ba003c00b0006) (w 0x1dec3aa861f0b32 0x1e4492888b07fa 0x1d3400c800d001e 0x1b0c0028771005a))) (q (q (w 0x1c3b4800b0d92 0x2400f80090006 0x1e00580050d0a 0x3ec492840d01f9) (w 0x2b0c00c81250022 0x1d34311802d1f5a 0xc00586850012 0x31cc6be8ee0802f)) (q (w 0x24016800b07fa 0x24945d78074803f 0x2b0c00b8769003e 0x1b24003810f1f5a) (w 0x243a680190d86 0x1a143118003005a 0x16009800b000a 0x1e00781130011))))) (q (q (q (q (w 0x25941f380370121 0x140168019000e 0x3411981c2800f 0xe4400c8007001b) (w 0x20ea003c00f000a 0x5e6928dd7020e 0xb42b681d3196e 0x2a00fc0090016)) (q (w 0x5e0168009002e 0x7c3b480b71116 0xb400c81bf000e 0x3c0018009000a) (w 0x2a41518eec800f 0x3334083883b0ff6 0x1b2436185a709f2 0xb4004856d03a6))) (q (q (w 0x3eb43aa8b7f0016 0x141c8874d0396 0x188c00780090ee2 0x3400580070d0a) (w 0x3c00283910032 0x347d68016801b 0x3c00386230d0a 0x1e004874d0016)) (q (w 0xc01680530015 0x2244019400d800e 0xde45bf80a306aa 0x244dd83ef011a) (w 0x7401586c90d86 0x224c0df800b005a 0x2c00486411722 0xd40008882801f)))) (q (q (q (w 0xc3b4877116fe 0xb400e802b0012 0x1a1400740018016 0x3400e87690002) (w 0x14004800b000e 0x2c2000c0130006 0x6000802d0b62 0x41558345061d)) (q (w 0x41f18d908007 0x5cc1a88502800b 0x1aa003c06f0946 0x384493400998a2) (w 0xec206893105be 0x1a005c0010092 0x4024803b06ee 0x1c0058150800f))) (q (q (w 0x1ac000400b924a 0x40048006801b 0xcec65840098016 0x2b7401d80030d82) (w 0x1c206800108e6 0xe1f184290aae 0xe00183530001 0x41a98c51000d)) (q (w 0x2001c0090006 0x441c6400985b2 0xa5456f8259018e 0x43a005c0010092) (w 0x1b0456e400f9a4e 0x22009c0011582 0x2e09283e70016 0x26dc4a7889312c5)))))) (q (q (q (q (q (w 0x2f40cf8996802f 0x11e400b893d19e2 0x9643e986570d82 0x494024829515be) (w 0x220c4b140178002 0xd4c00b88fb11ee 0xd4a00bc0010016 0x40058017001e)) (q (w 0xd4c250801a8017 0x694009800b0002 0x19ec000400b8006 0x126424a8c68801f) (w 0x10347d38930802f 0x41d482a48033 0x16943548bee803f 0x1b1c5bf8de307be))) (q (q (w 0x7e400f8ac10d9a 0x24943b880190752 0x22f4003800f02e2 0x3e00588bf124a) (w 0x26413683ff1185 0xbc1c9803b00de 0x1243b488c51182 0x19d400040198002)) (q (w 0x2c00780030032 0x2e36088d88007 0x1a2007c00115ba 0x325200cc3490932) (w 0x7e0008253142e 0x2012c69d0001 0x964000402788e6 0xae2a980008053)))) (q (q (q (w 0x2016c6310001 0x196c000402f8c66 0xce32c80008063 0x201ac6530001) (w 0x1b5c000403988fa 0x10634c80008077 0x2022c2630001 0x195c000404b84b6)) (q (w 0x13e4be8000809b 0x2028c8110001 0x3a4c00040539b62 0x15e539800080ab) (w 0x202dced90001 0x3e5c000405d95a6 0x186273800080bf 0x2031cfd70001))) (q (q (w 0x207400040678ffe 0x1ae7a6800080d3 0x2036c6370001 0x1240004071893e) (w 0x1ce56b80008093 0x203acaad0001 0x2864000407795aa 0x1f650e800080f3)) (q (w 0x203fc2090001 0xafc000408189ea 0x22e29980008113 0x2046cadd0001) (w 0x9240004091958e 0x25e35d8000812b 0x204cc31d0001 0x934000409f8602))))) (q (q (q (q (w 0x28e3d680008143 0x2052c34f0001 0x75400040a992da 0x2be3b08000815b) (w 0x2058ce370001 0x98400040b384aa 0x2de2388000816b 0x205cc24f0001)) (q (w 0xddc00040bb82d2 0x2fe0a98000817b 0x2060c4650001 0x11402640018a36) (w 0x165c74b40398072 0x2ea44c880010996 0x2f401380b900ee 0x3c024818f0072))) (q (q (w 0x88470940018006 0x2b04360806c8007 0x80a001c0010006 0x2e5445d400f9bca) (w 0x2ac003893c8073 0xdd40018071176a 0x82c46040038002 0x1d241b88052800f)) (q (w 0x13424c8c52809b 0x2ea4045857d0a9a 0x9c03880a1016a 0x4c04681bf0092) (w 0x1242026c0010006 0x16b4707873116aa 0x8b45c283790b4a 0x1ec04180851106)))) (q (q (q (w 0x3c6f2803f0086 0x401fc56d05ee 0x10e0018a43009a 0x160c25c84271b99) (w 0x2a0c29f873f0a32 0xacc1bc857b06aa 0xd4019822104ca 0x290c1ba81bf0092)) (q (w 0x106c1a48123131a 0xd600180130032 0xd2024c2b3012d 0x48c4c680490076) (w 0x4c00c841b0692 0x10c1ba80031486 0x22200cc04d0002 0x64043803580de))) (q (q (w 0x40098003003a 0x15e4052808e8033 0x106c251806f031e 0xd4001403b837e) (w 0x8b401040358026 0x231401a88bb001a 0xc00c804d0076 0x2d6a000c0010026)) (q (w 0x9c2bf808d181e 0xc4c00740018002 0x1e003818b0007 0x1d147fd834500f9) (w 0x28c03487370e7a 0x4e01280b300ae 0x1f429f804b1751 0x1c5d78b548033)))))))) (q (q (q (q (q (w 0x8605b89a8800f 0x6604a80270031 0xd14634800b00b9 0x230a005c01909b6) (w 0x9c005808b0006 0x1cdc56540138026 0x15c74384670512 0xcfc05980550572)) (q (w 0xd61df8095004a 0x224c01dc00f1185 0xd4013800b0116 0x15347fd400b8026) (w 0x14a45d480a90176 0x14fc49f87430e7e 0x9c00a8baf0027 0x4a00ac001016e))) (q (q (w 0x3fea009c53f0e72 0xd639e8745005a 0x1ca00ac01500b1 0x54021c02f0142) (w 0x1f5a00ac00b07a2 0x3c1474085cf0612 0x51c024c1010206 0x23d449880a704ee)) (q (w 0x4492888b117e 0xc01c88c08097 0x5400380b70096 0xe010800b0852) (w 0x16d4634802d00e9 0x9c00984db068a 0x12540608032800f 0x11ec01a8c530afa)))) (q (q (q (w 0x169426d834516fe 0x1c013808b0026 0x4e0358074800f 0x563a185291752) (w 0x173443386cd0b11 0xce000874f0ee2 0x13c1b880130999 0x1a84019847b002e)) (q (w 0x136c1a28c69005a 0x24c400a853f0b4a 0x84013888b016e 0xfc0d94013800e) (w 0x39c07783e8802b 0x1e3c3c588831176 0x4a00bcb8516f2 0x1d2003c007002a))) (q (q (w 0xbc46c80138d82 0x8400a80428043 0xe0058003000e 0x122003c52b0131) (w 0x255c13b8147081a 0x23e449d88c31126 0x159453c80010852 0x14fc2d280b700c2)) (q (w 0x1401383e3000e 0x27a001c00307ae 0x17c03b89611bce 0x1602080270afe) (w 0xd0427540038006 0x202001c003004e 0x280c1f940078052 0x24c449285070202))))) (q (q (q (w 0x9c0e48e4d1d42 0x1b04018400b8002 0xd5c1bc878f0442 0x16c400588c1117e) (w 0x2b2a005c9a9004e 0x117444081ff0136 0xd3425187a100aa 0x11ec1df8095004e)) (q (w 0x11c7268c510836 0x24c56540158002 0x231c1b88c5108f6 0xd343d08055002a) (w 0x2dc023800b077e 0x25401380250006 0x3934493400b8002 0x8840208050802b))) (q (q (w 0x5445f8017170e 0x2c01385b116ca 0x2274003400b8006 0x1e00583c50052) (w 0x104c018804500c9 0x128c1f9887d0d82 0x15a400080270082 0x2d94301850712ae)) (w 0xc0e489a90b62 0x2dc00185b1013a 0x3c0070016 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,102),(1,1581084),(2,153),(3,12953256033),(4,7084364968206199521308),(6,96),(7,436878303933177862),(8,12013019161),(9,1851501),(12,1802409),(13,105559626350621),(14,4362510361),(15,828761848514125864),(17,436896996973158429),(19,197),(20,12148088997),(21,1941548),(27,6826110551174266232872),(29,5608247079460952973318),(30,1053963819040342040),(32,233),(35,14362927207),(45,129757943062724),(49,1044953874094686360),(51,1384492),(59,15772483780),(60,127557913174197),(63,15772065961),(72,1802404),(86,12148056108),(87,103366241173548),(88,1859737),(91,215),(95,1679524),(101,128657693179932),(113,864783493941952540),(120,15705284636),(121,6678482553190037856280),(200,3578961116714045218822),(499,103915995889692),(519,29319771778303545676185604),(592,53330676260889),(632,32439150157850),(655,240188176235921611682650202128),(1250,3959857188),(1253,851279839670779948),(1259,53330676531225),(1261,3959857172),(1428,35737148137504),(1458,6510043165),(1625,7084396500551491420312),(1778,794715),(1830,53329870954521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2463300 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x2c42d880130f1d 0xe00680070006 0x13c2003cb651185 0x3c20788c3019a) (w 0x24a2005c2391bca 0x3e0018897001e 0xc4948e4d01c5 0x2b44e58cb28027)) (q (w 0x38c006401596ca 0x6a00bc00300ce 0x54009401b8006 0x19c00b8003118a) (w 0x2fc0654013801a 0x3c03f80290122 0x4c0718003118a 0x3e006801b0006))) (q (q (w 0x16c03b80f10a7d 0x4e0158041004e 0x22ec01180b71199 0x4c00784a100ce) (w 0x6444934013801a 0x4c007801d1116 0x1dc01e8018802b 0x2c4ed4017804e)) (q (w 0x21ec45f803b138a 0x2e00680150026 0x24057801101e5 0x2c00780ad07ce) (w 0xdc00f40038006 0x169400580910032 0x10d4191832b0a3e 0xc4eb8de51652)))) (q (w 0x14fa001c00f03a6 0x18c03b8079007a 0x2dc0208047002e 0xc000800b004e) (w 0x4250800e8003 0xc00380008007 0x5001a 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h28 h30 h33 h56 h58 h60 h62 h64 h74 h93 h100 h106 h120 h122 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2463300 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3445,(R u1 Z3 1),(R u1 Z3 1)⟩,Z808,Z1563,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u7 Z306 7),Z3898,(R u7 Z306 7),(R u7 Z306 7)⟩,Z943,(R (R Z1787 u33 33) u36 36),Z2646⟩,⟨⟨Z503,Z3989,Z503,Z503⟩,(R u7 Z1143 7),(R u101 (R u71 Z1997 71) 101),(R u120 Z2892 120)⟩,⟨⟨(R Z700 u74 74),Z4117,(R Z700 u74 74),(R Z700 u74 74)⟩,Z1316,(R u100 Z2267 100),(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3609,(R u1 Z36 1),(R u1 Z36 1)⟩,Z864,Z1597,Z2488⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3919,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z977,(R u100 Z1859 100),Z2700⟩,⟨⟨Z544,Z4012,Z544,Z544⟩,Z1183,(R u57 Z2080 57),(R u57 Z2919 57)⟩,⟨⟨(R Z728 u143 143),Z4153,(R Z728 u143 143),(R Z728 u143 143)⟩,(R (R Z1365 u28 28) u155 155),(R u101 Z2320 101),(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3670,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z887,Z1638,Z2554⟩,⟨⟨(R u71 Z368 71),Z3943,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1022,(R u101 Z1890 101),Z2753⟩,⟨⟨(R Z594 u74 74),Z4039,(R Z594 u74 74),(R Z594 u74 74)⟩,Z1220,(R (R u106 (R Z2169 u74 74) 106) u122 122),(R u121 Z2941 121)⟩,⟨Z765,Z1426,Z2370,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3757,(R u100 Z186 100),(R u100 Z186 100)⟩,Z909,(R u101 (R u65 Z1692 65) 101),Z2604⟩,⟨⟨(R u65 Z431 65),Z3965,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1080,(R u101 Z1932 101),Z2806⟩,⟨⟨Z652,Z4066,Z652,Z652⟩,(R u57 Z1250 57),Z2221,(R u121 Z3036 121)⟩,⟨Z788,Z1537,Z2412,Z3353⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3500,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u1 Z817 1),Z1568,Z2464⟩,⟨⟨(R u7 Z315 7),Z3902,(R u7 Z315 7),(R u7 Z315 7)⟩,Z948,(R u100 Z1845 100),(R u60 Z2656 60)⟩,⟨⟨Z515,Z3994,Z515,Z515⟩,(R u7 Z1149 7),Z2026,(R u120 Z2896 120)⟩,⟨⟨(R Z704 u74 74),Z4121,(R Z704 u74 74),(R Z704 u74 74)⟩,(R (R Z1337 u74 74) u122 122),(R u37 Z2284 37),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R u1 Z43 1),(R u1 Z43 1)⟩,Z869,Z1606,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z340 7),Z3925,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z994 u28 28) u148 148),(R u100 Z1866 100),(R u37 Z2712 37)⟩,⟨⟨Z551,Z4019,Z551,Z551⟩,Z1194,(R u121 (R u106 Z2096 106) 121),(R u57 Z2924 57)⟩,⟨(R u71 Z740 71),Z1375,Z2333,Z3251⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3692,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z894,Z1646,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z387,Z3949,Z387,Z387⟩,Z1032,(R u101 Z1896 101),(R u62 Z2770 62)⟩,⟨⟨(R Z598 u74 74),Z4044,(R Z598 u74 74),(R Z598 u74 74)⟩,(R u120 Z1224 120),Z2185,(R (R u121 Z2945 121) u122 122)⟩,⟨Z771,Z1434,Z2383,Z3317⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3820,(R Z269 u5 5),(R Z269 u5 5)⟩,Z914,Z1712,Z2613⟩,⟨⟨Z446,Z3972,Z446,Z446⟩,(R (R Z1098 u30 30) u150 150),(R u101 Z1937 101),(R Z2830 u56 56)⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4072,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,(R u121 Z1265 121),Z2230,(R u121 Z3040 121)⟩,⟨Z795,(R (R Z1548 u93 93) u126 126),Z2420,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z833 u145 145),Z1574,Z2472⟩,⟨⟨(R u71 Z320 71),Z3906,(R u71 Z320 71),(R u71 Z320 71)⟩,Z961,(R u100 Z1849 100),Z2677⟩,⟨⟨Z525,(R Z4001 u93 93),Z525,Z525⟩,(R u71 Z1165 71),(R u120 Z2051 120),(R u120 Z2904 120)⟩,⟨⟨(R u7 Z713 7),Z4131,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1341,(R u37 Z2294 37),Z3211⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R u65 Z65 65),(R u65 Z65 65)⟩,Z877,(R (R (R Z1630 u30 30) u64 64) u160 160),(R u121 Z2519 121)⟩,⟨⟨(R u7 Z344 7),Z3929,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1002,(R u100 Z1870 100),(R u101 Z2729 101)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4026,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,(R Z1206 u56 56),(R u106 Z2144 106),(R u57 Z2928 57)⟩,⟨(R u71 Z748 71),Z1390,(R u62 Z2345 62),Z3257⟩⟩,⟨⟨⟨Z158,Z3703,Z158,Z158⟩,Z901,Z1651,Z2586⟩,⟨⟨(R u1 Z396 1),Z3954,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1053,(R u101 (R Z1904 u69 69) 101),(R u120 Z2780 120)⟩,⟨⟨Z618,(R Z4052 u93 93),Z618,Z618⟩,(R u120 Z1228 120),(R Z2194 u171 171),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z776,(R Z1444 u124 124),Z2392,Z3322⟩⟩,⟨⟨⟨Z290,Z3824,Z290,Z290⟩,Z921,(R u100 Z1751 100),(R Z2619 u179 179)⟩,⟨⟨Z457,Z3979,Z457,Z457⟩,Z1125,(R u101 Z1941 101),(R u120 Z2837 120)⟩,⟨⟨Z681,Z4083,Z681,Z681⟩,(R u121 Z1277 121),(R u106 (R u100 Z2251 100) 106),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z799,Z1554,Z2434,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3546,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z847 65),Z1585,Z2484⟩,⟨⟨(R u71 Z328 71),Z3910,(R u71 Z328 71),(R u71 Z328 71)⟩,Z970,(R u100 Z1855 100),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z535,Z4007,Z535,Z535⟩,(R u71 Z1172 71),(R u120 (R u100 Z2056 100) 120),(R u120 Z2908 120)⟩,⟨⟨(R u7 Z720 7),Z4146,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1358,(R u101 Z2311 101),(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3663,(R Z87 u74 74),(R Z87 u74 74)⟩,Z881,Z1634,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z364 71),Z3939,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1018,(R u37 Z1880 37),(R u101 Z2738 101)⟩,⟨⟨Z577,Z4033,Z577,Z577⟩,Z1213,(R (R u106 Z2164 106) u122 122),(R u121 Z2937 121)⟩,⟨Z758,Z1421,Z2359,Z3261⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3752,(R u100 Z182 100),(R u100 Z182 100)⟩,Z905,Z1655,(R Z2592 u122 122)⟩,⟨⟨(R u1 Z405 1),Z3961,(R u1 Z405 1),(R u1 Z405 1)⟩,(R (R Z1073 u69 69) u93 93),(R u37 Z1910 37),(R u120 Z2792 120)⟩,⟨⟨Z629,(R Z4058 u93 93),Z629,Z629⟩,(R u57 Z1242 57),Z2217,(R u57 Z3012 57)⟩,⟨Z780,(R (R Z1470 u30 30) u157 157),Z2406,Z3327⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3868,(R Z296 u69 69),(R Z296 u69 69)⟩,Z932,(R u106 Z1755 106),Z2642⟩,⟨⟨Z496,(R Z3983 u93 93),Z496,Z496⟩,(R u7 Z1132 7),(R u37 (R u7 Z1971 7) 37),Z2847⟩,⟨⟨Z688,Z4092,Z688,Z688⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u100 Z2258 100),(R u57 Z3116 57)⟩,⟨Z803,Z1558,Z2448,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3449,(R u1 Z5 1),(R u1 Z5 1)⟩,Z809,Z1564,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u7 Z311 7),Z3899,(R u7 Z311 7),(R u7 Z311 7)⟩,Z944,(R (R Z1788 u33 33) u36 36),Z2647⟩,⟨⟨Z509,Z3991,Z509,Z509⟩,(R u7 Z1145 7),(R u101 (R u71 Z1999 71) 101),(R u120 Z2893 120)⟩,⟨⟨(R Z701 u74 74),Z4118,(R Z701 u74 74),(R Z701 u74 74)⟩,Z1319,Z2276,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3610,(R u1 Z37 1),(R u1 Z37 1)⟩,Z865,Z1598,(R u57 Z2490 57)⟩,⟨⟨Z334,Z3920,Z334,Z334⟩,Z982,(R u100 Z1861 100),(R u37 Z2703 37)⟩,⟨⟨Z545,Z4016,Z545,Z545⟩,Z1184,(R u57 Z2083 57),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z733 71),Z4157,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1366 u28 28) u155 155),Z2325,Z3240⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3689,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z889,Z1639,Z2560⟩,⟨⟨(R u71 Z369 71),(R Z3944 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1023,(R u101 Z1891 101),(R u62 Z2758 62)⟩,⟨⟨(R Z595 u74 74),Z4040,(R Z595 u74 74),(R Z595 u74 74)⟩,(R u120 Z1221 120),Z2170,(R u121 Z2942 121)⟩,⟨Z768,Z1428,(R u106 Z2373 106),Z3300⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3773,(R u100 Z187 100),(R u100 Z187 100)⟩,Z910,(R u101 (R u65 Z1698 65) 101),Z2606⟩,⟨⟨(R Z436 u74 74),Z3967,(R Z436 u74 74),(R Z436 u74 74)⟩,Z1083,(R u101 Z1933 101),Z2817⟩,⟨⟨Z653,Z4068,Z653,Z653⟩,(R u57 Z1251 57),Z2222,(R u121 Z3037 121)⟩,⟨Z790,Z1538,Z2414,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z819 1),Z1569,Z2465⟩,⟨⟨(R u7 Z316 7),Z3903,(R u7 Z316 7),(R u7 Z316 7)⟩,Z950,(R u100 Z1846 100),(R u60 Z2662 60)⟩,⟨⟨Z519,Z3998,Z519,Z519⟩,(R u71 Z1158 71),(R (R Z2034 u36 36) u56 56),(R u120 Z2899 120)⟩,⟨⟨Z705,Z4122,Z705,Z705⟩,(R (R Z1338 u74 74) u122 122),(R u37 Z2285 37),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,Z873,Z1614,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z341 7),Z3926,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z995 u28 28) u148 148),(R u100 Z1867 100),(R u37 Z2714 37)⟩,⟨⟨Z553,Z4021,Z553,Z553⟩,Z1196,(R u121 (R u106 Z2100 106) 121),(R u57 Z2925 57)⟩,⟨(R u71 Z742 71),Z1384,(R u62 Z2339 62),Z3252⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3696,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z895,Z1647,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u1 Z389 1),Z3950,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1046 u5 5),(R u101 Z1898 101),(R u62 Z2771 62)⟩,⟨⟨Z599,Z4045,Z599,Z599⟩,Z1225,Z2188,Z2999⟩,⟨Z772,Z1437,Z2385,Z3318⟩⟩,⟨⟨⟨Z284,Z3821,Z284,Z284⟩,Z915,(R (R (R Z1734 u33 33) u36 36) u42 42),(R Z2615 u179 179)⟩,⟨⟨Z451,Z3973,Z451,Z451⟩,Z1119,(R u101 Z1938 101),(R u120 Z2833 120)⟩,⟨⟨(R (R Z676 u30 30) u142 142),Z4073,(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,(R u121 Z1270 121),(R u60 Z2233 60),(R u121 Z3041 121)⟩,⟨Z796,(R (R Z1550 u93 93) u126 126),Z2424,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z840 65),Z1577,Z2477⟩,⟨⟨(R u71 Z321 71),(R Z3907 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,Z964,(R u100 Z1850 100),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z526,Z4002,Z526,Z526⟩,(R u71 Z1167 71),(R u120 Z2053 120),(R u120 Z2905 120)⟩,⟨⟨(R u7 Z714 7),Z4140,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1352,(R u101 Z2304 101),Z3226⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,(R u65 Z67 65),(R u65 Z67 65)⟩,Z878,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z361 71),Z3930,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1007,(R u37 Z1873 37),(R u101 Z2732 101)⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4027,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,Z1209,(R u106 Z2145 106),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u71 Z749 71),Z1391,(R u62 Z2349 62),Z3258⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3706,(R Z163 u36 36),(R Z163 u36 36)⟩,Z902,Z1652,(R Z2588 u122 122)⟩,⟨⟨(R u1 Z398 1),Z3955,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1056,Z1905,(R u120 Z2783 120)⟩,⟨⟨(R Z621 u5 5),(R Z4054 u93 93),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1229,(R Z2195 u171 171),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z777,(R Z1445 u124 124),Z2394,Z3323⟩⟩,⟨⟨⟨Z291,Z3825,Z291,Z291⟩,Z922,(R u106 (R u100 Z1752 100) 106),(R Z2620 u179 179)⟩,⟨⟨(R Z462 u42 42),Z3980,(R Z462 u42 42),(R Z462 u42 42)⟩,Z1126,Z1957,(R u120 Z2839 120)⟩,⟨⟨Z682,Z4084,Z682,Z682⟩,(R Z1282 u93 93),(R u106 Z2253 106),(R u62 (R u57 Z3110 57) 62)⟩,⟨Z800,Z1555,Z2435,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3547,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z849 65),Z1586,Z2485⟩,⟨⟨(R u71 Z330 71),Z3912,(R u71 Z330 71),(R u71 Z330 71)⟩,Z971,(R u100 Z1856 100),(R u120 Z2686 120)⟩,⟨⟨Z538,Z4009,Z538,Z538⟩,(R u71 Z1174 71),(R u120 Z2057 120),(R u120 Z2909 120)⟩,⟨⟨(R u7 Z722 7),Z4147,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1362 u28 28) u155 155),(R u101 Z2313 101),(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,Z882,Z1635,Z2537⟩,⟨⟨(R u71 Z365 71),Z3940,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1019,(R u37 Z1885 37),(R u101 Z2740 101)⟩,⟨⟨Z579,(R Z4034 u93 93),Z579,Z579⟩,(R u120 Z1215 120),(R (R u106 (R Z2166 u74 74) 106) u122 122),(R u121 Z2938 121)⟩,⟨Z759,Z1422,(R u106 Z2362 106),Z3262⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3753,(R u100 Z183 100),(R u100 Z183 100)⟩,Z906,Z1656,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z424 65),Z3962,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1075 u69 69) u93 93),(R u37 Z1911 37),(R u120 Z2795 120)⟩,⟨⟨Z632,(R Z4059 u93 93),Z632,Z632⟩,(R u57 Z1244 57),Z2218,(R u57 Z3013 57)⟩,⟨Z782,(R (R Z1471 u30 30) u157 157),Z2408,Z3328⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3895,(R u7 Z303 7),(R u7 Z303 7)⟩,Z935,(R u106 Z1756 106),Z2643⟩,⟨⟨Z497,Z3984,Z497,Z497⟩,(R u7 Z1135 7),(R u37 (R u7 Z1973 7) 37),Z2850⟩,⟨⟨Z694,Z4094,Z694,Z694⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u106 (R u100 Z2260 100) 106),(R u57 Z3117 57)⟩,⟨Z804,Z1559,(R (R Z2456 u64 64) u176 176),Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3469,(R u1 Z6 1),(R u1 Z6 1)⟩,Z811,Z1565,Z2462⟩,⟨⟨(R u7 Z312 7),Z3900,(R u7 Z312 7),(R u7 Z312 7)⟩,Z945,(R u100 Z1799 100),(R u60 Z2649 60)⟩,⟨⟨Z512,Z3992,Z512,Z512⟩,(R u7 Z1146 7),(R u101 (R u71 Z2000 71) 101),(R u120 Z2894 120)⟩,⟨⟨Z702,Z4119,Z702,Z702⟩,Z1325,(R u37 Z2278 37),(R u62 Z3166 62)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3612,(R u1 Z38 1),(R u1 Z38 1)⟩,Z866,(R Z1600 u93 93),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z337 7),Z3923,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z991 u28 28) u148 148),(R u100 Z1864 100),(R u37 Z2706 37)⟩,⟨⟨Z546,Z4017,Z546,Z546⟩,Z1187,(R (R Z2086 u33 33) u42 42),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z736 71),Z4161,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1372,Z2329,Z3246⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3690,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z891,Z1642,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u71 Z370 71),Z3945,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1025,(R u101 Z1892 101),Z2760⟩,⟨⟨(R Z596 u74 74),Z4042,(R Z596 u74 74),(R Z596 u74 74)⟩,Z1222,Z2181,(R u121 Z2943 121)⟩,⟨Z769,Z1431,(R Z2379 u126 126),(R u120 Z3310 120)⟩⟩,⟨⟨⟨Z188,Z3774,Z188,Z188⟩,Z911,(R u101 (R u65 Z1703 65) 101),Z2607⟩,⟨⟨Z441,Z3969,Z441,Z441⟩,Z1089,(R u101 Z1934 101),Z2824⟩,⟨⟨Z656,Z4069,Z656,Z656⟩,(R u57 Z1253 57),Z2223,(R u121 Z3038 121)⟩,⟨Z791,Z1540,Z2415,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z821 1),Z1571,Z2468⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3904,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z952,(R u100 Z1847 100),(R u120 Z2674 120)⟩,⟨⟨Z522,Z3999,Z522,Z522⟩,(R u71 Z1161 71),(R u100 Z2048 100),(R u120 Z2900 120)⟩,⟨⟨(R u7 Z707 7),Z4123,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1339 u74 74) u122 122),(R u37 Z2287 37),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R u1 Z45 1),(R u1 Z45 1)⟩,Z875,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2511 u33 33)⟩,⟨⟨(R u7 Z342 7),Z3927,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z996 u28 28) u148 148),(R u100 Z1868 100),(R u37 Z2716 37)⟩,⟨⟨Z559,Z4023,Z559,Z559⟩,Z1199,(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨(R u71 Z745 71),Z1388,(R u62 Z2343 62),Z3253⟩⟩,⟨⟨⟨Z141,Z3699,Z141,Z141⟩,Z897,Z1649,Z2577⟩,⟨⟨(R u1 Z392 1),Z3952,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1047 u5 5),(R u101 Z1899 101),(R u62 Z2773 62)⟩,⟨⟨Z605,Z4049,Z605,Z605⟩,(R u120 Z1226 120),(R Z2191 u171 171),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z774,(R Z1442 u124 124),Z2388,Z3319⟩⟩,⟨⟨⟨Z287,Z3822,Z287,Z287⟩,Z917,(R u106 (R u100 Z1749 100) 106),(R Z2616 u179 179)⟩,⟨⟨Z452,Z3974,Z452,Z452⟩,Z1123,(R u101 Z1939 101),(R u120 Z2834 120)⟩,⟨⟨(R (R Z678 u30 30) u142 142),Z4074,(R (R Z678 u30 30) u142 142),(R (R Z678 u30 30) u142 142)⟩,(R u121 Z1271 121),(R u60 Z2242 60),(R Z3050 u124 124)⟩,⟨Z797,(R (R Z1551 u93 93) u126 126),Z2430,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3525,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z843 65),Z1579,Z2482⟩,⟨⟨(R u71 Z322 71),(R Z3908 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,Z966,(R u100 Z1851 100),(R u120 Z2680 120)⟩,⟨⟨Z529,Z4004,Z529,Z529⟩,(R u71 Z1169 71),(R u120 (R u100 Z2054 100) 120),(R u120 Z2906 120)⟩,⟨⟨(R u7 Z716 7),Z4141,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1353,(R u101 Z2307 101),Z3231⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R u65 Z68 65),(R u65 Z68 65)⟩,Z879,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z362 71),Z3937,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1011,(R u37 Z1875 37),(R u101 Z2734 101)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4028,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1210,(R u106 Z2148 106),(R u121 Z2935 121)⟩,⟨(R u71 Z751 71),Z1392,(R Z2351 u42 42),Z3259⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3746,(R Z164 u36 36),(R Z164 u36 36)⟩,Z903,Z1653,(R Z2589 u122 122)⟩,⟨⟨(R u1 Z401 1),Z3959,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1062,(R u37 Z1907 37),Z2786⟩,⟨⟨(R Z625 u5 5),(R Z4055 u93 93),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1235,Z2201,(R u57 Z3010 57)⟩,⟨Z778,(R Z1446 u124 124),Z2401,Z3324⟩⟩,⟨⟨⟨Z293,Z3854,Z293,Z293⟩,Z924,(R u106 (R u100 Z1753 100) 106),Z2627⟩,⟨⟨(R Z465 u42 42),Z3981,(R Z465 u42 42),(R Z465 u42 42)⟩,Z1128,Z1958,(R u120 Z2841 120)⟩,⟨⟨Z686,Z4088,Z686,Z686⟩,Z1288,(R u100 Z2254 100),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z801,Z1556,Z2437,Z3417⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3550,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z853 65),Z1588,Z2486⟩,⟨⟨(R u71 Z331 71),Z3914,(R u71 Z331 71),(R u71 Z331 71)⟩,Z973,(R u100 Z1857 100),(R u100 Z2689 100)⟩,⟨⟨Z540,Z4010,Z540,Z540⟩,(R u71 Z1175 71),Z2064,(R u120 Z2910 120)⟩,⟨⟨(R u7 Z723 7),Z4148,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1363 u28 28) u155 155),(R u101 Z2316 101),(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3666,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z883,Z1636,Z2541⟩,⟨⟨(R u71 Z366 71),Z3941,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1020,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u101 Z2745 101)⟩,⟨⟨Z591,Z4035,Z591,Z591⟩,(R u120 Z1217 120),(R (R u106 (R Z2167 u74 74) 106) u122 122),(R u121 Z2939 121)⟩,⟨Z761,Z1423,(R u106 Z2366 106),Z3263⟩⟩,⟨⟨⟨Z184,Z3754,Z184,Z184⟩,Z907,Z1657,Z2594⟩,⟨⟨(R u65 Z428 65),Z3963,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1076,(R u37 Z1913 37),Z2798⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R Z4060 u93 93),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,(R u57 Z1245 57),Z2219,(R u57 Z3014 57)⟩,⟨Z785,(R (R Z1472 u30 30) u157 157),Z2409,Z3351⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3896,(R u7 Z304 7),(R u7 Z304 7)⟩,Z938,(R u106 Z1758 106),Z2644⟩,⟨⟨Z499,Z3986,Z499,Z499⟩,(R u7 Z1137 7),(R u37 (R u7 Z1974 7) 37),Z2858⟩,⟨⟨Z698,Z4102,Z698,Z698⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u106 Z2262 106),(R u57 Z3118 57)⟩,⟨Z805,Z1560,(R (R Z2458 u64 64) u176 176),Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3488,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z814 1),Z1566,Z2463⟩,⟨⟨(R u7 Z314 7),Z3901,(R u7 Z314 7),(R u7 Z314 7)⟩,Z947,Z1817,Z2651⟩,⟨⟨Z514,Z3993,Z514,Z514⟩,(R u7 Z1148 7),Z2011,(R u120 Z2895 120)⟩,⟨⟨(R Z703 u74 74),Z4120,(R Z703 u74 74),(R Z703 u74 74)⟩,(R Z1336 u122 122),(R u37 Z2281 37),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,Z868,(R Z1603 u93 93),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z339 7),Z3924,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z992 u28 28) u148 148),(R u100 Z1865 100),(R u37 Z2710 37)⟩,⟨⟨Z550,(R Z4018 u93 93),Z550,Z550⟩,Z1193,(R u121 (R u106 Z2093 106) 121),(R u57 Z2923 57)⟩,⟨(R u71 Z739 71),Z1373,(R u62 Z2332 62),Z3247⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3691,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z892,Z1644,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z386,Z3947,Z386,Z386⟩,Z1028,(R u101 Z1895 101),(R u62 Z2762 62)⟩,⟨⟨Z597,Z4043,Z597,Z597⟩,(R u120 Z1223 120),Z2183,(R u121 Z2944 121)⟩,⟨Z770,Z1432,Z2382,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨Z247,Z3810,Z247,Z247⟩,Z913,(R u101 (R u65 Z1704 65) 101),Z2610⟩,⟨⟨Z443,Z3970,Z443,Z443⟩,(R (R Z1097 u30 30) u150 150),(R u101 Z1936 101),(R Z2829 u56 56)⟩,⟨⟨Z665,Z4071,Z665,Z665⟩,(R u57 Z1254 57),(R u60 Z2229 60),(R u121 Z3039 121)⟩,⟨Z794,Z1543,Z2418,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z823 1),Z1572,Z2470⟩,⟨⟨(R u71 Z319 71),Z3905,(R u71 Z319 71),(R u71 Z319 71)⟩,Z958,(R u100 Z1848 100),(R u100 Z2676 100)⟩,⟨⟨Z523,Z4000,Z523,Z523⟩,(R u71 Z1163 71),(R u120 (R u100 Z2049 100) 120),(R u120 Z2903 120)⟩,⟨⟨(R u7 Z710 7),Z4130,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1340 u74 74) u122 122),(R u37 Z2291 37),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R u65 Z64 65),(R u65 Z64 65)⟩,Z876,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z343 7),Z3928,(R u7 Z343 7),(R u7 Z343 7)⟩,Z997,(R u100 Z1869 100),(R Z2722 u181 181)⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4024,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,(R Z1205 u56 56),(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨(R u71 Z746 71),Z1389,Z2344,Z3255⟩⟩,⟨⟨⟨Z155,Z3701,Z155,Z155⟩,Z899,Z1650,Z2583⟩,⟨⟨(R u1 Z395 1),Z3953,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1050,(R u101 Z1901 101),(R Z2776 u56 56)⟩,⟨⟨Z609,(R Z4050 u93 93),Z609,Z609⟩,(R u120 Z1227 120),(R Z2193 u171 171),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z775,(R Z1443 u124 124),Z2389,Z3321⟩⟩,⟨⟨⟨Z288,Z3823,Z288,Z288⟩,Z919,(R u100 Z1750 100),(R Z2618 u179 179)⟩,⟨⟨Z454,Z3975,Z454,Z454⟩,Z1124,(R u101 Z1940 101),(R u120 Z2836 120)⟩,⟨⟨Z680,Z4078,Z680,Z680⟩,(R u121 Z1276 121),(R u106 Z2250 106),Z3105⟩,⟨Z798,Z1553,Z2432,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3545,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z845 65),Z1584,Z2483⟩,⟨⟨(R u71 Z327 71),Z3909,(R u71 Z327 71),(R u71 Z327 71)⟩,Z969,(R u100 Z1852 100),(R u100 Z2683 100)⟩,⟨⟨Z531,Z4006,Z531,Z531⟩,(R u71 Z1171 71),(R u100 Z2055 100),(R u120 Z2907 120)⟩,⟨⟨(R u7 Z719 7),Z4142,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1355,(R u101 Z2310 101),(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R u65 Z71 65),(R u65 Z71 65)⟩,Z880,Z1633,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z363 71),Z3938,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1017,(R u37 Z1879 37),(R u101 Z2736 101)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4029,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,(R u120 Z1212 120),(R u106 Z2154 106),(R u121 Z2936 121)⟩,⟨Z754,Z1393,(R u106 Z2356 106),Z3260⟩⟩,⟨⟨⟨Z181,Z3749,Z181,Z181⟩,Z904,Z1654,(R Z2591 u122 122)⟩,⟨⟨(R u1 Z402 1),Z3960,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1070 u69 69) u93 93),(R u37 Z1908 37),(R u120 Z2791 120)⟩,⟨⟨Z626,(R Z4057 u93 93),Z626,Z626⟩,(R u57 Z1239 57),Z2214,(R u57 Z3011 57)⟩,⟨Z779,(R (R Z1469 u30 30) u157 157),Z2404,Z3325⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3866,(R Z295 u69 69),(R Z295 u69 69)⟩,Z926,(R u100 Z1754 100),Z2641⟩,⟨⟨Z493,Z3982,Z493,Z493⟩,Z1129,(R u37 (R u7 Z1962 7) 37),Z2843⟩,⟨⟨Z687,Z4090,Z687,Z687⟩,Z1296,Z2256,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z802,Z1557,Z2439,Z3420⟩⟩⟩,⟨⟨⟨⟨Z35,Z3551,Z35,Z35⟩,Z859,Z1589,Z2487⟩,⟨⟨(R u71 Z332 71),Z3918,(R u71 Z332 71),(R u71 Z332 71)⟩,Z976,(R u100 Z1858 100),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z541,Z4011,Z541,Z541⟩,Z1182,(R u57 Z2076 57),(R u120 Z2911 120)⟩,⟨⟨(R u7 Z725 7),Z4152,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1364 u28 28) u155 155),(R u101 Z2317 101),(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3668,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z884,Z1637,Z2548⟩,⟨⟨(R u71 Z367 71),Z3942,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1021,(R u101 Z1889 101),Z2748⟩,⟨⟨(R Z593 u74 74),Z4037,(R Z593 u74 74),(R Z593 u74 74)⟩,Z1219,(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u121 Z2940 121)⟩,⟨Z764,Z1425,(R u106 Z2368 106),(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3756,(R u100 Z185 100),(R u100 Z185 100)⟩,Z908,Z1658,Z2600⟩,⟨⟨(R u65 Z430 65),(R Z3964 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1077,(R u37 Z1915 37),(R Z2804 u126 126)⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R Z4064 u93 93),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R u57 Z1248 57),Z2220,(R u57 Z3015 57)⟩,⟨Z787,(R Z1473 u157 157),Z2411,Z3352⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3897,(R u7 Z305 7),(R u7 Z305 7)⟩,Z940,Z1765,Z2645⟩,⟨⟨Z500,Z3988,Z500,Z500⟩,(R u7 Z1139 7),(R u101 (R u71 Z1988 71) 101),(R u120 Z2887 120)⟩,⟨⟨(R Z699 u74 74),Z4116,(R Z699 u74 74),(R Z699 u74 74)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u106 (R u100 Z2264 100) 106),(R u57 Z3123 57)⟩,⟨Z806,Z1562,(R (R Z2459 u64 64) u176 176),Z3443⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
