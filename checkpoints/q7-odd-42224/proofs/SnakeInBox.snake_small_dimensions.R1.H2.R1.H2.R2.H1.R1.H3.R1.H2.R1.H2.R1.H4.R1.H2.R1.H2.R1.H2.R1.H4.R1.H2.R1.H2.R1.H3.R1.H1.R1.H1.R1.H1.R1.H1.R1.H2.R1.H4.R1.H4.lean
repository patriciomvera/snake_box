import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2459269 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819226795) (lf 123159866671304) (lf 69827243663423)) (node (lf 14027202705) (lf 4501284809600976371738) (lf 9445746397716005191840) (lf 3195211)) (node (lf 35736342700049) (lf 55530236715013) (lf 7315742763) (lf 13087604776)) (node (lf 11745435815) (lf 14027432133) (lf 17248886961) (lf 1597519))) (node (node (lf 11074084997) (lf 97318524526761) (lf 6510321755) (lf 17249067261)) (node (lf 29138736029701) (lf 1564735) (lf 8634112179769926238370) (lf 3244397)) (node (lf 12013838499) (lf 8412634141899923931268) (lf 59930565189677) (lf 11543371820)) (node (lf 101716705222823) (lf 53331750395977) (lf 679987) (lf 116561655005256))) (node (node (lf 79790579942186610048679940) (lf 3959840803) (lf 123709890928845) (lf 3285391)) (node (lf 3959644179) (lf 17114325179) (lf 4353900032388126785574) (lf 548871)) (node (lf 29139809902597) (lf 119310502125765) (lf 16980484301) (lf 123157382692916)) (node (lf 129205167038635) (lf 12470404363979179180050) (lf 8389615675) (lf 17046683727))) (node (node (lf 9961593105864873607174) (lf 12416622741) (lf 17114587355) (lf 3211559)) (node (lf 6375612447) (lf 12953526433) (lf 57731139051561) (lf 548888)) (node (lf 125905692598437) (lf 1794255) (lf 16040911023) (lf 139650460008506)) (node (lf 486413501586505740) (lf 117112149942421) (lf 2072701) (lf 139654889193596)))) (node (node (node (lf 1597573) (lf 16040583343) (lf 8255152219) (lf 572024230804963390)) (node (lf 5570207763) (lf 12953542829) (lf 1859683) (lf 3342667)) (node (lf 123708011454609) (lf 97926681079912863791333380) (lf 4501501009324950700074) (lf 116559507521576)) (node (lf 15503515811) (lf 15906480325) (lf 1153052362329948336) (lf 15033172035))) (node (node (lf 13221798021) (lf 12953460911) (lf 68725987057749) (lf 17249067201)) (node (lf 5704425477) (lf 69823350956079) (lf 468429893160960036) (lf 3244399)) (node (lf 15235113123) (lf 12027736546106338197510) (lf 59930162339885) (lf 125355869110316)) (node (lf 6789194545579406164104) (lf 14027432137) (lf 2056371) (lf 138551887888456))) (node (node (lf 110512261177481) (lf 12148170915) (lf 1008927827197329612) (lf 3211529)) (node (lf 1786011) (lf 1581121) (lf 1071984270166999206) (lf 1695751)) (node (lf 55528894341157) (lf 7969930299079227113608) (lf 139104127590573) (lf 139650057355316)) (node (lf 1053944579064430763) (lf 1744981) (lf 8255266875) (lf 126458065109076))) (node (node (lf 13825851536) (lf 104465954128038) (lf 53332622934048) (lf 3244337)) (node (lf 1318945) (lf 1597507) (lf 128108608659625) (lf 1695768)) (node (lf 99517413499013) (lf 1925339) (lf 140203773452463) (lf 12885549120)) (node (lf 3288719403) (lf 990910679573217428) (lf 8389607516) (lf 3288719403)))) (node (node (node (lf 4630585349) (lf 35737416622125) (lf 14832853203) (lf 141304358887615)) (node (lf 29138736029715) (lf 16980074669) (lf 7181492323) (lf 3227987)) (node (lf 1335331) (lf 112713432342661) (lf 15906726059) (lf 138549740404776)) (node (lf 22542605918217) (lf 647239) (lf 974947) (lf 15435874371))) (node (node (lf 1122313) (lf 106114751733905) (lf 8389402717) (lf 141304224555201)) (node (lf 12080816260) (lf 11732417495893935505438) (lf 1062977070778040516) (lf 3187075)) (node (lf 29139809902627) (lf 44535120453701) (lf 15906726117) (lf 102266661453876)) (node (lf 8560118009301034123400) (lf 123709085524113) (lf 137454121795762) (lf 15033172047))) (node (node (lf 3020038157) (lf 1482805) (lf 69825498701915) (lf 3162383)) (node (lf 6241394709) (lf 4362584096) (lf 1908841) (lf 15435874311)) (node (lf 95119098552483) (lf 8560262142083443753096) (lf 69826438324327) (lf 109963645616186)) (node (lf 26941055131685) (lf 51132995510293) (lf 16980599003) (lf 126458870415456))) (node (node (lf 5436219409) (lf 106115288703145) (lf 141302345490653) (lf 3350935)) (node (lf 53328528793625) (lf 811075) (lf 15638241481) (lf 15435874328)) (node (lf 6641602578041397330052) (lf 6241787981) (lf 16040960209) (lf 125357211287616)) (node (lf 4228243499) (lf 1827033) (lf 16980599021) (lf 4228243499)))) (node (node (node (lf 4630814725) (lf 35737416605713) (lf 9224371956933029675162) (lf 1153061709118554302)) (node (lf 46732801122323) (lf 16980025517) (lf 15369789603) (lf 3244383)) (node (lf 3422871587) (lf 125908377247941) (lf 16846250155) (lf 105564659515436)) (node (lf 468396903785332744) (lf 1695943) (lf 1007699) (lf 17046683715))) (node (node (lf 22541666230281) (lf 1466419) (lf 8389369933) (lf 3187075)) (node (lf 2147688456) (lf 12953575599) (lf 1062977070777794724) (lf 11543085063)) (node (lf 55528894275619) (lf 468414498119122952) (lf 130307900350637) (lf 109963242962996)) (node (lf 58827831877675) (lf 1728595) (lf 2056315) (lf 15435874383))) (node (node (lf 112711552868493) (lf 29140413874196) (lf 12913288357382577569822) (lf 3293455)) (node (lf 50579279872012) (lf 12953575601) (lf 7047274569) (lf 11543085080)) (node (lf 125905692565667) (lf 1695949) (lf 16040943847) (lf 123157785346106)) (node (lf 59926672416805) (lf 414377900465750036) (lf 17114816699) (lf 138553766936676))) (node (node (lf 11879456905) (lf 549473243359494186) (lf 123709890961569) (lf 3211591)) (node (lf 6509830169) (lf 1859779) (lf 1049465172316979368) (lf 98967321215016)) (node (lf 10846892702916925472774) (lf 7315497029) (lf 17248919785) (lf 13422362691)) (node (lf 7449600047) (lf 15101272277) (lf 16980484317) (lf 7449600047))))) (node (node (node (node (lf 286739) (lf 16040452267) (lf 1794139) (lf 69826438225983)) (node (lf 7674638256168252833928) (lf 12819325099) (lf 9445746397716005126304) (lf 3244363)) (node (lf 53328528744465) (lf 55531042086981) (lf 7449960547) (lf 109962437656616)) (node (lf 127005338443943) (lf 14832771277) (lf 1153052362330144976) (lf 1695939))) (node (node (lf 13221568645) (lf 11879702701) (lf 68725718605909) (lf 141304359002337)) (node (lf 46730922074117) (lf 35738356244527) (lf 1876069) (lf 3309933)) (node (lf 15235063971) (lf 8412670172895966150788) (lf 68726792478765) (lf 13892943916)) (node (lf 128105521160359) (lf 53331750363153) (lf 549504032302579762) (lf 123158724870216))) (node (node (lf 79791760605864921497911300) (lf 3959840787) (lf 139103322218709) (lf 3293443)) (node (lf 6107389979) (lf 140200551866543) (lf 4353927054535982366758) (lf 1597447)) (node (lf 55528894308389) (lf 114912455614601) (lf 16980484269) (lf 125356405981236)) (node (lf 129205167022243) (lf 1745107) (lf 8523833451) (lf 17047347326))) (node (node (lf 1433745) (lf 12148056213) (lf 1144037465621479630) (lf 3227943)) (node (lf 4228112411) (lf 12953460897) (lf 7047028777) (lf 1597464)) (node (lf 99517145063557) (lf 1925327) (lf 17114718383) (lf 12885450816)) (node (lf 486415151055273996) (lf 119311307415701) (lf 68727732019293) (lf 486415151055273996)))) (node (node (node (lf 1597603) (lf 8781505959783715651750) (lf 6241869851) (lf 572024230268092478)) (node (lf 369322658980069395) (lf 16980123835) (lf 6913040483) (lf 3178833)) (node (lf 12886220944) (lf 97926681115943859833552900) (lf 16040960235) (lf 123156577386536)) (node (lf 15503581351) (lf 15906611405) (lf 1153052362061512880) (lf 15033983072))) (node (node (lf 73735) (lf 11879686313) (lf 6510321749) (lf 141304358772929)) (node (lf 5704687637) (lf 69823350956063) (lf 486445941139210276) (lf 3285391)) (node (lf 8338730055520019054755) (lf 15503794375) (lf 68726792233005) (lf 126455380754476)) (node (lf 8560118009301034123428) (lf 15101206733) (lf 1859795) (lf 139651399532616))) (node (node (lf 92368641532036) (lf 1532083) (lf 1135030266232520908) (lf 3326217)) (node (lf 2214813717) (lf 35738356162593) (lf 1044962122311188646) (lf 14227767303)) (node (lf 55528357404677) (lf 8560226109437932765320) (lf 130307497500845) (lf 105565599039546)) (node (lf 1053944578930204834) (lf 51132995625029) (lf 8255135803) (lf 138552693194836))) (node (node (lf 3288473609) (lf 12953526453) (lf 53332622835744) (lf 3309873)) (node (lf 2214846489) (lf 565315) (lf 15638257865) (lf 14227767320)) (node (lf 125906229502117) (lf 1053962173398220994) (lf 9372022478413690945710) (lf 13893107776)) (node (lf 3288719399) (lf 972894631594852500) (lf 68727664902236) (lf 3288719399)))) (node (node (node (lf 1409392645) (lf 35737416622121) (lf 16846135515) (lf 140204578824415)) (node (lf 46730922074131) (lf 12953493677) (lf 6913024035) (lf 3277139)) (node (lf 2885984291) (lf 125908377215173) (lf 16040943843) (lf 139649252048936)) (node (lf 26940786663433) (lf 778319) (lf 974931) (lf 15436636262))) (node (node (lf 22541666164741) (lf 12953460905) (lf 68725718556749) (lf 17248821441)) (node (lf 14228299908) (lf 11732696719070832476190) (lf 1062977070778040484) (lf 3219847)) (node (lf 55528088969251) (lf 40136939708425) (lf 16980484331) (lf 105565196386356)) (node (lf 8560118009301034107016) (lf 14027399313) (lf 1040503) (lf 15034081376))) (node (node (lf 3020005381) (lf 29140480991253) (lf 53332690034719) (lf 3211535)) (node (lf 17593931038732) (lf 35738289045536) (lf 7047274597) (lf 16912449543)) (node (lf 99517145063587) (lf 745539) (lf 69826438291503) (lf 12482895930)) (node (lf 24741897609229) (lf 50583239802948) (lf 16980598971) (lf 138553498501216))) (node (node (lf 2951695242168969035784) (lf 105565532881064) (lf 123710025212065) (lf 3178821)) (node (lf 53330676293663) (lf 1614019) (lf 15638241449) (lf 16912449560)) (node (lf 1368103) (lf 7315529805) (lf 16040960177) (lf 126456722931776)) (node (lf 7449468971) (lf 1827027) (lf 16980599005) (lf 7449468971)))) (node (node (node (lf 2508919334607006007301) (lf 35737416572945) (lf 1810525) (lf 1153061709118423230)) (node (lf 1677893637) (lf 105565599989932) (lf 15772475619) (lf 3277151)) (node (lf 3615787041520735256611) (lf 117111747289221) (lf 9224444023324234498218) (lf 11543273516)) (node (lf 468400752277372936) (lf 1827023) (lf 1007667) (lf 17047249022))) (node (node (lf 40133852274697) (lf 3959857203) (lf 123709890978005) (lf 3195139)) (node (lf 17593863929864) (lf 17114341567) (lf 1892455) (lf 12080021511)) (node (lf 29140078370853) (lf 468418346611163144) (lf 16980484325) (lf 12080242740)) (node (lf 10994736874783114616866) (lf 6107603027) (lf 8523849851) (lf 15436734566))) (node (node (lf 112159850864772) (lf 29140413874196) (lf 15101321435) (lf 3326223)) (node (lf 50579682525196) (lf 12953575585) (lf 7047274537) (lf 12080021528)) (node (lf 125906229436579) (lf 1679555) (lf 17114718443) (lf 125356808634426)) (node (lf 59926672416781) (lf 50583239688212) (lf 16846250171) (lf 139653278580836))) (node (node (lf 14026940553) (lf 549473243359494170) (lf 123709890896033) (lf 3227975)) (node (lf 4362346513) (lf 1613893) (lf 1925227) (lf 102265856147496)) (node (lf 10847144907794593103878) (lf 7315628109) (lf 15906709713) (lf 13423370312)) (node (lf 4058562945784431853606) (lf 14564368585) (lf 1153060609606910172) (lf 4058562945784431853606))))) (node (node (node (node (lf 9518817198302440767492) (lf 12819226791) (lf 6376104027) (lf 572024230805094494)) (node (lf 1812111379) (lf 9224227823600260169882) (lf 9445746397715736690848) (lf 3260747)) (node (lf 53330676293657) (lf 55531042021381) (lf 8255299691) (lf 11274936360)) (node (lf 15503532199) (lf 15906513101) (lf 1153052362330144944) (lf 14227767363))) (node (node (lf 11074183301) (lf 106114751783081) (lf 6241869909) (lf 141304359002305)) (node (lf 46732801155093) (lf 35738356244511) (lf 486445941139456068) (lf 3342701)) (node (lf 11476983971) (lf 1630279) (lf 68726792429645) (lf 116559775957036)) (node (lf 128104447402121) (lf 12396576851988690042896) (lf 2056419) (lf 125357748158536))) (node (node (lf 92918464454789) (lf 1482931) (lf 139103322218701) (lf 3326211)) (node (lf 10404369013426501148690) (lf 17114325167) (lf 131407277777063) (lf 13422362631)) (node (lf 55528088969221) (lf 128106595131529) (lf 15906480301) (lf 126455917625396)) (node (lf 837765199746654370) (lf 14698586323) (lf 8523833435) (lf 123159530176596))) (node (node (lf 1695889) (lf 828761849185206420) (lf 1843297) (lf 3195179)) (node (lf 6375596059) (lf 17248559281) (lf 15638257893) (lf 13422362648)) (node (lf 125906229469349) (lf 1794243) (lf 140203773485287) (lf 13087801408)) (node (lf 15906218149) (lf 121510330671253) (lf 68727664902236) (lf 15906218149)))) (node (node (node (lf 13020446852) (lf 1450033) (lf 4501428942933745877018) (lf 572022031244836926)) (node (lf 1220629) (lf 12550840493) (lf 7181475939) (lf 3211601)) (node (lf 15033704592) (lf 117111747322053) (lf 15906726115) (lf 125355600674856)) (node (lf 1035923583082487970) (lf 1695823) (lf 1153051262549885104) (lf 15301640259))) (node (node (lf 319495) (lf 12953460909) (lf 68725987057741) (lf 17249050849)) (node (lf 46732801122309) (lf 69823216705583) (lf 128108474425541) (lf 3309935)) (node (lf 1351717) (lf 1035941177416278210) (lf 13429720636300764741676) (lf 138550008840236)) (node (lf 8560081976655523119240) (lf 14027432081) (lf 1859763) (lf 14227767375))) (node (node (lf 109960827576452) (lf 1466531) (lf 1135028616763703500) (lf 3178765)) (node (lf 6241345557) (lf 35738289045536) (lf 1071984270166769830) (lf 15033171975)) (node (lf 55528894275589) (lf 8560262138234951729288) (lf 9298226494919463764140) (lf 12482797626)) (node (lf 1053944579064422562) (lf 51132995624981) (lf 17114833147) (lf 139652204838996))) (node (node (lf 5435957257) (lf 12416622761) (lf 53332488618016) (lf 3326257)) (node (lf 4362346527) (lf 581699) (lf 15638257833) (lf 15033171992)) (node (lf 125905692565637) (lf 1679437) (lf 16040960233) (lf 116561118134336)) (node (lf 4228259887) (lf 990909030104334484) (lf 8389492828) (lf 4228259887)))) (node (node (node (lf 2483200005) (lf 35737416605737) (lf 16846151899) (lf 140203773386943)) (node (lf 3556941843) (lf 16980123829) (lf 15504023779) (lf 3342675)) (node (lf 6644080675) (lf 117111478853765) (lf 16846282987) (lf 98967589650476)) (node (lf 26940786647049) (lf 909391) (lf 974899) (lf 16912449603))) (node (node (lf 40133852209157) (lf 11879653521) (lf 6241820749) (lf 1157564759124213952)) (node (lf 2147688468) (lf 12953575611) (lf 1044961022799544484) (lf 196615)) (node (lf 29140078338083) (lf 44535120437257) (lf 15906726061) (lf 12080144436)) (node (lf 32438747504683) (lf 15101206673) (lf 974951) (lf 15301640271))) (node (node (lf 5167751181) (lf 3557179428) (lf 69825498701855) (lf 3244303)) (node (lf 50579682574356) (lf 35738289045536) (lf 57731273498697) (lf 17046683655)) (node (lf 125905424130211) (lf 876635) (lf 13503516619794991923246) (lf 13893058618)) (node (lf 59926403964965) (lf 50583239802900) (lf 17114816747) (lf 139653010145376))) (node (node (lf 9731940489) (lf 1531963) (lf 123710025113761) (lf 3227973)) (node (lf 2214797329) (lf 1630403) (lf 128108474212521) (lf 17046683672)) (node (lf 56627600613411) (lf 5436448781) (lf 16040927441) (lf 138551351017536)) (node (lf 4228243495) (lf 1827015) (lf 17249050861) (lf 4228243495)))) (node (node (node (lf 9463472261) (lf 11215841098488869093392) (lf 53332555817045) (lf 1153061708313116862)) (node (lf 3556974613) (lf 138551351525548) (lf 15504007331) (lf 3318163)) (node (lf 11208532131) (lf 125908377182341) (lf 1941613) (lf 13087637548)) (node (lf 468400752277356552) (lf 1958095) (lf 811091) (lf 13422420040))) (node (node (lf 40134926016521) (lf 3557187619) (lf 139103322218715) (lf 3227907)) (node (lf 1269787) (lf 140200686117039) (lf 4353927054535982596166) (lf 12482723847)) (node (lf 24741763391493) (lf 468418346611146760) (lf 15906676941) (lf 13893009460)) (node (lf 102815948431523) (lf 5704933395) (lf 8389615723) (lf 16912449615))) (node (node (lf 112161729912964) (lf 3557064724) (lf 140202833862875) (lf 3277083)) (node (lf 2214846491) (lf 17248559295) (lf 7047258185) (lf 12482723864)) (node (lf 99517413531813) (lf 1794253) (lf 16040943791) (lf 126456320278586)) (node (lf 216197523944275980) (lf 121510330785989) (lf 16846119099) (lf 138553901154406))) (node (node (lf 11879587985) (lf 549473243359428634) (lf 9445746397716005191888) (lf 3342663)) (node (lf 6509830161) (lf 55530505183301) (lf 7449976939) (lf 105564391079976)) (node (lf 11342766243) (lf 7315496973) (lf 15906709681) (lf 647235)) (node (lf 16040468655) (lf 15101272265) (lf 2089087) (lf 16040468655))))) (node (node (node (node (lf 1335429) (lf 16040452263) (lf 6241869907) (lf 572024230805094462)) (node (lf 3422724115) (lf 12953542837) (lf 9445746396616225063072) (lf 3293515)) (node (lf 53330676293649) (lf 97926090784102505085681668) (lf 7449960491) (lf 13892911144)) (node (lf 11745419427) (lf 14832738501) (lf 1071986469257216176) (lf 14228676692))) (node (node (lf 13221666949) (lf 11879702697) (lf 8389369947) (lf 17249067233)) (node (lf 3556941829) (lf 69823350956091) (lf 486445941139456036) (lf 3211631)) (node (lf 15235080355) (lf 12027628456416746422278) (lf 68726792429613) (lf 123156845821996)) (node (lf 128105521160329) (lf 12396644407632502292496) (lf 2056403) (lf 126457259802696))) (node (node (lf 110512261111941) (lf 12550840499) (lf 139103053717709) (lf 3350935)) (node (lf 1523867) (lf 1144019871287689390) (lf 1071984270166999238) (lf 647175)) (node (lf 29140078338053) (lf 8560262142083443769540) (lf 139104127590605) (lf 138550545711156)) (node (lf 1053937981860438178) (lf 1794259) (lf 8523833403) (lf 125358553464916))) (node (node (lf 1695919) (lf 1564839) (lf 53332622934096) (lf 3309867)) (node (lf 6375858207) (lf 9445602264933327044768) (lf 128108608659657) (lf 647192)) (node (lf 125905424130181) (lf 1925315) (lf 140203773485231) (lf 109964048269376)) (node (lf 8707655931444491223180) (lf 990910679573217476) (lf 8389607532) (lf 8707655931444491223180)))) (node (node (node (lf 2483101701) (lf 26941189365801) (lf 14967087323) (lf 4686022498755334094910)) (node (lf 1677893651) (lf 16980074677) (lf 6778806307) (lf 3342673)) (node (lf 15033958561) (lf 125907840344261) (lf 16846266603) (lf 126455112319016)) (node (lf 1384489) (lf 663631) (lf 1007735) (lf 15302418532))) (node (node (lf 581639) (lf 11879686289) (lf 6510321741) (lf 17249050817)) (node (lf 117110136283269) (lf 69823216705567) (lf 130307766132901) (lf 3252619)) (node (lf 24741763391523) (lf 1646665) (lf 13429788191944845393964) (lf 139649520484396)) (node (lf 8560118005452542083208) (lf 15101206729) (lf 1728691) (lf 14228774996))) (node (node (lf 109962438189188) (lf 12550824099) (lf 1826911) (lf 3326221)) (node (lf 6241345549) (lf 4362584112) (lf 1071983720075411622) (lf 15301640199)) (node (lf 88255274378863047984037892) (lf 8560262142083443769480) (lf 1957999) (lf 13087752250)) (node (lf 1417261) (lf 46734814781461) (lf 16980599019) (lf 125359358771296))) (node (node (lf 3288604689) (lf 12953526441) (lf 123710025212113) (lf 3277119)) (node (lf 35736342749209) (lf 680003) (lf 128108608430249) (lf 15301640216)) (node (lf 125906229436549) (lf 5436448837) (lf 17248936173) (lf 123158187999296)) (node (lf 7449485359) (lf 990910679573102740) (lf 17249050875) (lf 7449485359)))) (node (node (node (lf 4630683653) (lf 26941055115281) (lf 14967070875) (lf 1153061709118554334)) (node (lf 5704425491) (lf 16980123821) (lf 15772459235) (lf 3211615)) (node (lf 2886000675) (lf 125907571875973) (lf 16040943787) (lf 102266124582956)) (node (lf 468400752277372964) (lf 1712335) (lf 1007715) (lf 16913031292))) (node (node (lf 40134925950981) (lf 12953460881) (lf 8389369941) (lf 3162371)) (node (lf 1677885448) (lf 140200686117051) (lf 1062975421309026468) (lf 11274616839)) (node (lf 55528357404707) (lf 468418346611163204) (lf 139104127639781) (lf 13087703092)) (node (lf 32438613270563) (lf 8265082710607389065360) (lf 8523800679) (lf 15302516836))) (node (node (lf 9887797121270329483268) (lf 3557179412) (lf 12913153249393756454942) (lf 3260687)) (node (lf 50579682574348) (lf 4362469408) (lf 57731273498665) (lf 11274616856)) (node (lf 99517413499043) (lf 12175328519692063703106) (lf 13503584176538449985582) (lf 116560715481146)) (node (lf 26941055082509) (lf 46734747664404) (lf 17114816731) (lf 126459138850916))) (node (node (lf 10805715081) (lf 279255615845777434) (lf 141302345474265) (lf 3342661)) (node (lf 4362346521) (lf 1728707) (lf 15638012073) (lf 94569274638376)) (node (lf 56628003282983) (lf 6241755205) (lf 16040927409) (lf 139650862661696)) (node (lf 7449468967) (lf 122060287918278) (lf 17249050845) (lf 7449468967)))) (node (node (node (lf 10000343173) (lf 11215908654132681342992) (lf 68725987057755) (lf 1148555359906676926)) (node (lf 5704458261) (lf 138550948823212) (lf 15772442787) (lf 3342687)) (node (lf 11476967587) (lf 7822338331541218279556) (lf 68726792478821) (lf 109962706092076)) (node (lf 97318121824421) (lf 1712209) (lf 811059) (lf 13893173320))) (node (node (lf 40134926082057) (lf 3557187603) (lf 139103053766869) (lf 3252619)) (node (lf 3959676955) (lf 12819325103) (lf 4353927054535982596134) (lf 12885426183)) (node (lf 55528357437477) (lf 114912455614661) (lf 15906676909) (lf 116560312827956)) (node (lf 129204227498147) (lf 6107586579) (lf 8389615707) (lf 16913129596))) (node (node (lf 647185) (lf 12148170901) (lf 17114603743) (lf 3178789)) (node (lf 4228128799) (lf 12953526449) (lf 7047258153) (lf 12885426200)) (node (lf 95119098552453) (lf 1925325) (lf 17114718439) (lf 138550948364346)) (node (lf 486415151055323172) (lf 121510330785941) (lf 9372081034554964132026) (lf 139653412798566))) (node (node (lf 14027071633) (lf 549471593488007194) (lf 8302034753247350751392) (lf 3162443)) (node (lf 6510092321) (lf 55531042054213) (lf 7315742819) (lf 11274838056)) (node (lf 127004935774371) (lf 3984911095072614285324) (lf 15906513073) (lf 1695811)) (node (lf 11745452199) (lf 123709622493385) (lf 69827243663455) (lf 11745452199))))))
set_option maxRecDepth 524288 in
private def p2459269 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe741cb858a929717a42cc83d292932204409494789e212c245bc047116d25161c1858c928716ec2f44941892a24b249fc58d0b0608dc114839d00d124f605288d89277220412b4939892a125c2b549378a2e071a49ac167096506f60de812a926708d4498c049036124be2dd86088c6f1ac431b80048ceb1abc33a492d8abe131a495c5410bf524a603b801f0099249e05588d991b2095a492c5c1124710c42f44921813a02ea344c68906ad247e1e183fb07d1247621f841892370e8c19d49198922124c3fa48ff8b320f5247cc2ff11f123a612c88d98b420f52435c0f908d921762f7831a8ff30234465431b8b9a23643ea87c30b9e1e6c1e587cd0ff2169c18d83f907d10c6e2e6879b0f860f2c3e6885d0b9e1fe443585a711d20f9c18d80b090bb173446c87d50f86173c3cd83cb0f9a1fe443585d30b52169c2d2854107560a5414c88e907ce0fa4464885d0636098c031807d001a07242c68589025613142b548e98b9a0f2c3e688d911fd194e329806091b3173437a88d90f86173c3cd83cb0f9a1fe42d388e907da245e04680b491d3173448b874911b21e6c3e1886b0b9e0e241c0829505321ddc397890312160834389858d0b1213b413682d10ad6081c47449178b9a1bd42e98915921e1d82489c5cd0f86173c3cd83cb0f9a1fe443585d30ec2169c2d2854706320fb425b808d04c620243a44911891612f246cc5cd0dea17342e7879b0f8621ac1e587cd0ff203e43ea80e911b1243e11d890d813a095a47fc3f90fa923661fc88c98b4e121c1c083e6879717341e588ff0eee236414c88c90eee243438948e98b5223a2486c72f1217085416b490987fa121a1e5c5cd07961eac27b88ff0eee1e6c3e1886b0752150446c85cf0b5217bc2c1858d03fa08342b588c9059a0a84483c26d120b0614134490381fe0b5a47fc29511b118fe2ce84a6879717343cd87c310d60f2c3ed854711b20a543bb863f0e261bd404f88fb81ee238a3f4c4e5096518fe2d2816509e612ca31ec09f11cd0f2e26e85cd07961c4c31e88cb0de918f62e688fa879723642e6879b0fd2236413682ff11b217343cd87c310d60db43cc86d50f8216e42d4826505320234397863d07ae0f6c0a581370b2616742d083bb077a23fc1e5463d91de12a405480970b3a1234247800507a618f4212863f0d071a0c1ab490181ee0b4247fc5210fe923f63cd87e891f7027c37a48f98916129247bc173032d23d605288f3820a02d2478c42b11d523be254859d07ad23b607c80b491d70bfc1ed48e9854209a2473c0f911c523960b084b291c700fc05d48e18b6a1f7a46cc5cd0e92174c3b0823b11b2095a46fc4e90965237605283d691b704b43fd48d9814a1bd246bc4f70b1923560be826891a70c6425b4685827a0672320c3570c821a12468c1ff024a0732467c0f70169233631687d4919700fc05b47f78b4a125c3fb85fa919303dc37a48c7862e12d2462c5eb1187165c25348c18476204a45fc8ad02ce06bc25984b50712008c18f48bd892a0cac27384ca9177129c2cb85e6916310fc45848b9814a0972159c061056619be32b86ab0cdd22de0b381ae916b01f403448b386320f9a458c3c507d922be24a831309ce12d2456c167063a12d23f5c55f0fd6117c30b48ab88b611f2454c55f111e162a453c5410b0522962ad88a38a66160a450c45b078e0fda44fc0e905a12276096825491370f141f34227844e01a244cc531112f125c25848958abe061426448938576131c2d286189123157c42448578b9a215a447c237045201a233fc07d03fa01a231cc6390cfe0d5a1e5c5a307961292446c48b094d222e2dd85e691130ce403683368c1b029403ac2570b420f5a00ec1ad003a01d4026460b8c1a163c30548878b8e09e2442c5950b361822441c62d0f8922062cd85e890ff106c1f6487d862612c243dc499096521e6340835690ef059413248758b9a186a439c2c300d121c629d877090df117c30d486d86561d12435c5cf0ba20daa434c2bd00d1219e11581610365219624a84b090c714ec25948618a3a106c2fd485f8456150c2c6485d8216121a42dc389070e17ea42cc5cd0bf5215e2af861890ab176414248538b76214629385e6909f17042f4484d862612d2425c48b09a612a2424c2bb0c31211e1128181036121161128068908714fc1168841875e18cc2c6483f8656132a41ec42b07b520ee11582330e31199635986648f0f1e1c0064839875e121a3a7c74f0019188e311876e906f08cc2c2483589e21d0a419c2330b1520c61e385b0905f16b425a482d80c20d5c32986b30d0120ae22183e8905310ac413c0ff08d120962e985b09047125427484c89043085440fc0f705ad2076227860490370f0c2d8481987860fda40bc51d0bcd19f621b85e88cb719f4323c0610c8e196a40ac43108d1204e09d82549023052412a480f821201a2406c53f02d612ca405c14304a9202611d8256900f0414168480582ca2002401c3b5090520062798235036601ec2c647ff800a018431d86b30ca51ff6002863f0c791fee11d82548ff310fc223836a8fef10f4222836a8feb00141ab863d0d5e1a0a3f9c4430bf51fc62e085e68fdf0ed411a858a8fdb05740b584f88fd717542eb836a8fd3054c0b1800c8fcf13b40c281b08fcb0bfc1e9436786ce00323f1c31307cd) (q (ReplayFast.packedGroup 6 0x294e31086f49473027c51c4a51854e271a527c03f0331293601580b89497056c3584a41874a11b251cca3914822332318c6250c621f52311c6230eed233631088cc94930dc41b783da948f194432b868b0d360e9422c846a948b0bdc17c85b094871a2431c86450ce609043c18308948323cc5164a3f871e0e4c2354a3d8f8218943b44a39940628e2512c3d506ee0f5a4deca25137928ee330817a947323b4317862d0edd28de2908686881b0eec0618425144a103251ac2ef05d60f5a519c0ef054a0b42518c62d0f6128be10982a3059d28b631786210eed28ae34b84569453171c07080b4944f03bc05a49bd8cae26f2512c3bb080a0f52511c0390207040c05c4a218ca2194c339863b077a0f541eb83770611038606f80e10c11287e1ca83930c09287617782f10b45286e1208a1a9423171c22a8a10943704cc24783cf0b4528661eb83050c75285e4658766942b1c1c004800b0d5d284e15382ce92130ebc484441d877610741ea4a11855e18224a3c30f128d283e04f80b4941b118430b4a0b861e139c2584a09813e23ca503c09f085627a406a8469077202f42278418940b00c405d49c180122702501c2a7120128063b589ce92e704ec4b949ff8e4614ec2c685fb0b4a173c2e884b1070227224fec3ab0b1927ee29d85fa93f300ac05b49f785520aac32149f5874a18e434549f3820a0b5a4f8c5470a6e274639e89d093df04fc25349ed88c60fda4f5c15b02de1c724f4c09f08560f524f3c08d11e5279624482fb0951278e17f84a893c30e8c1d089da93bf122c26049dd89c20bfc47749c38012270a4edc45108aa20b24ecc039020602ea4ebc1b70926046a4eac21700a2078a4e9c7230a82272600489c893a3002c0048700939f002c004871c939b029412b42818b8e181c14081f30a0e155603086ad0aa9272e002866703752726005869c938f085416749c580161b8a4e1c00b0e9d27060058786937f12242d149bd8d36115a4ddc4b509660e2418f407380a20e8c03949b9827e067248ec565098d21e621880ff01a921563e784df0e151e6e2d383e88f2f16ec49782d1059e17a4070840508ae01bc3c9c6470d3d1e3e24b85b08f17092c1608854834f08f411f87fc834b06940d382688f07123c2d147818bda179c21384390b7a1a0a3bdc5a707d51d962d783ec8cbf0bcc1f6414f8c6e1ff432f86830a4a053a1b5c5d112390cb61cc832c86530e44194432787220c9a194c2ed06510c9e17683268017002c1b5400980120daa006c78b00191cde3cb800c8dc71b8c006471d8eca0032380c73700191b0e3c9800c8d671e3c00646b18f360032357c70100191a7638e800c8d2b1dec00646938f060032348c781001919c6361800c86cb0d9400642f585ea0032174c2e900190bde17b800c86b70d6c00642f385e6003217cc2f90019191633886448cdb19c4336464f8ce2193a325c6710c950d5e34e835680c31a7403040058d3a00121e0c6af0781198e35786628cf71abc33d46878d6621e231dc6b30c751946358865087831a441e046598d2a0f0232ac69307810d5e343835680c3196403046518ca20182321c65500c1001632180048c8b191400249b7892a16c24aac94d12a922fe00488be915318ac454496f8c6625ba340c3950d01246617889189193110446447f785f21fda499c4f7126524761e2891c914b188445249ab89a62232433c4f310cd211e1378846908713c4421417b805a05ea0bcc02d02f10f0617783c08aaf0e542ab43a5871e0e92184c2eb061115561ca855488b30e4c22c44578726115a185c2eb06150c1e1758306808700ac021404180560102194c02f06510c9e0178326874f0e3c1d34939873a24e249bc2c1135519fe1ce867e916b0e6c45a431f85e60c7a1dbc397076d118e1cd846286430bcc19044a185f212822b5c39d0ad50cb617a832c8407080c49b49b5857618a417349b3891612fa4d8c8ff0bd126be22f8480930f10dc4c349ad8656131a32bc65700c126ae2ec861e8cdf08fc11e81410ff90ac633782b093530294404463b8c7600124d3c429128526962d983cd1285268e2d284c89343167c253499f88be120a4cec0a5133710dc49d499988ba186a1e6c433084608ec12b80ad01320f342e0823b0b46179c12a811509fe1fd24cbc429109d265622f83af07fa11f20dfc1bf02551a061ab85550d021acc35349938c0a113c1fb4991883617a24c7c5a904d126362b185889317189c43749898836261e055893a930b106c42749838ab618624c0c5bb0bc925fe36b81430ddd25f6052893a92f702944744223845e088c03449798a7e12e24bbc6290abe16124bac53f02c212e2355c5650c3119be33780608caf1aac32b497382861ca24b2c5450b1125564aa896486470bcc191497189d6157c2c5496f88e6042440788690ac618724b6c031069d0f3e2ce83cf095125ae20d894292d30e741cc84cc92cf060413449658b1616341c5850b06d5258e150854f0c0d2586208840f07ed23862d988e092bf0e1c1c1834692bb153c40e495b857201a2496c14902761c323f5c62b09ca125449682f5073222a41d587ea92b3223c2c4495392a6138c26c870e92af134431586d70dd2138c26d86e50de20ebc454495585e60bd41a349538e06136c3d3495191821b72422c2311089253e1628068929b) (ReplayFast.packedGroup 6 0x22c07886330c521d644d3876081e307c436e87570ea61d34045874b152203c421b89430bd2252c3b085bd0b7e0de431389d90eb20f4610a89f281e32a043a9874d0a3e149454b89430bd2252c3b085bf0c4e1a1c3ac868d020a0f440784a9795021d4c3a686bd0852108c3ac86270ec22a5441680ef05560b4254ac21305520b3a549c6830cf60c9a548c1f10eae022c44585ed0ec210a431387588ccb19943294a8b89d6102e24e8189099107c60458a8b0dd6102c0f84667860a0514477440b8c6618a437689a70de907c636f86e70d6a1b842e08a2f0bce17a4214837b08461bb431386f50b660a9c53d82d1059e13f4070821b1059001611d85c11182202412a884f0bce0244050813106f600143fe86670d06102c13f827b03e206ea547c23b145e28cc540880904aa194c04880a1151919662d186450cb12a36098863a9517022c2e08a87151618cc49187c495171eb43c286cb0b821db45178a331502179c2f4864706f62a2c344841f080a1f1431387cd0b660a9c4974a8b8eda17042f385e909fa29ec3e6862708621f12544c241036e09fa4ecc52d06ae1a8a34bc3bb07a503c620e89d911d61a1c3468697074a11b423380f108b12a1e2e0867c950b1b543cc882c95071b343c4882c9503086c53fc10105ad29f63e786270fb529ee2d982a70c0d28a65308a290c8d29be01f8338822b04542d14a2782b61a72510c38f0726119a503c2ef05d60f4a4dec48f144d266624a84e709650f2e0ad86ae8117022c37d8a210e121b5c38883cb0dfa0a544de43cb94061c4c1e585fb0a8214cc50a80f71202281c15089990e15288636b87110c5e18b431086fd0e1628843894a6b854e0b424dec9a90df1200e01d80ba811726f404586f30f961d7c5378a7b0eea027c2e385b30f7e23b43e98a6b0542256c304844f1005299e1208a6694f71bcc3f08a7b0ee91a16019868494f71efc15d8a6b911e0b9c1358a6a94df022c3e58a6f14f3027c3794a778202190a53ac039017129ce24c82f894df022c5374a71893212da537c8cf0de529b6278831e94b7117c401894f0c3926f604586f30f961d7c4de809f01d602d24dec9bd0eea18cc3e98a4181f2283a4deca41013e23cc4de4a4185ae0b3c08282a70fa6189c3f043d186060bfc1e88a40945316cc51449bd8f7a1b4c3e986330c4e1dd43f08a5b042616cc2e382a7137a1822535c9a90e8d29a6122826b057609a2533c2430ff9298e3df800b00121cda045c08b0eae1bac5318a65921e1cfa531c29505321db452fc8210e4929762278608946f050c3fd4a21854e201a4e0c16f02b61e1a0f0c7af1381022e510808b0dba078451b86db148708ec0558256946f0a5414c86df14a21b624e2c5d10b9e1ba400489c483c31bd41e581e113f61bba0f0c4a303c21b6c11d8a3592fe09520f0c29505321b7c36c821512061bb44e382a110dd022e510808b146a16942f881e10e62029412b88b90b4204b40a188dd0eb60bec25b4a3593f61d6c0f0873110e3050c45c41e1852a0a6452e874a8117022c0f084df09c6136c4d48871139e1d0c39c8745092a282c51c85fa90e30a5450187710ee61d9c4388495141617ec50bc5cf0ba2280231fc53b0c7d078604f81e092b3085c0ce42818a8228020f0c5b30b8e07844d4873d14061ccc14b871505021d0c4e785fb0b4a28e44a387390c7a1d041d58483089e18142a7895883c316cc51a89f91452171c50f8295053210345018719148617ec2d285cf0ba229841408771142e297c3298a0106da251c34381e10ece13f431e86050ede113c1d5848283c316cc4fc85c7143e28a45308a5f0c8619d4329840d146a1a1c0dc81e100a628dc1eb83db0b42033c13f4a3791960c2250bc12d096613c450b42818b6629842e3840d146a27e45148a1f027e27744778a5f06060c143298a370501298601c80f50175297e2e382ad041e181c0fb8196850304fc2d985c7143e26ac25389d50501290e2d98a030b8e103451a89f91452287c28e8871027e277447789ab094e275418183050503167c2ce848d0d0e290c32980c1055a0a0231fc7b70a82002c00486b28117027c31f84df01160f2c2fd89a9139f14ec3a1463f81160f2c4d487490c7e17ea4cfc3af133d18fe4d485330a8214ec2a189d1139e1d0c38a863f027e1d044ee845d0e72294e1d7848293ff157c4d649cf9352150c410871481170f2c2fd82950532022c26f887109be134407b82d7041a08544ff872881170f2c2fd851d05320a544fc8a35139e294c3b487190a761dc409f88ef094e277418183050b3e16442cb859d091a103452180c10115294e14c83cb01ee240416b82a1042a1cbc39385330c3611744e949cf852a294c3b585330a8203e450389ce94a70a64082881f042a1c8c2998541140e272251cc5cf0ba2274231fc5fb0a3a28e414b89a90c7e03e450389f08c7f1d0c38a813f0c7e27a251cc9a90e65288651c8a210c5e1d2a513c133094d288636e87530e9a1af45298a5f0e62029452d862d0eb2041405d88e30066289c15482ab13ee069c12c813102862882513c0bb0066296c16a8213032a09640d38a270c85297e36e829914bb208438b4a5b8072040405d4a538c421d8251cca3914a618bc36f49c58dd2173c2e889c494a7294c153862d14b329543764a57847609ea52ac0ff05a1))) (q (q (ReplayFast.packedGroup 6 0x23fe47f85e4966316f428f85e6965f149c0a48ad6965b0f5c2ce84a4884310842288468952312345484b2b813a23b2594c431164f027449d4ad185fe10dc4a54aa18d7a1d343a98aa10ebe2c9409c814d15a2095c04a87fd0f02149428f868315cb109c5724ad18b3622040d38ad0964b097412a8095014e166c11e88810ffa2b462f3842708722b42591c1490a4e0954590c59b0bcd2a8636e8aa10e96027412e8149052e1c5a57dc55b1091215e42b888f15f518de31b8673060d2c7e2158926963b28140d64b1b83da11b4234807101ce190a58cc6630c852c5e0f781eb097d2a8655088cf0db92c5607b86dc9627188442b480b8b3e202a42fc62d10bd2c4609c814d034e18ec587c09504ad2c3612a859f09512c260a18b08961704e43fe4b0982920872583c4e510c91a162728684960b156424d89ac960708cc13881aa9603156424d84c895ff0cac2664afd875e162a472c4950a7e239257dc971076621a257cc0e901692506272894095bf2b7c2f34af788be189c30b4af588be1872579c22b0b092bc609a8ad895df16f429185e695bb095c56e85e895db147c09987f495d7024c051863a95d3023c3fe4ae7883e2b962df85e895c717a42f3837b083e1a0a570c21b157d2b7e2cb84a495bb023420d83e895b7097412a80a1034d2b6632986430c76069c048825695af268412a4ad595861292569c12d12f12b4628f8682959f04b4046825c959b0c2c19e4acb85520aac4164ac9803e00940d74ac781f22052337c2570cde0972559cab30e2d2b1622788189587165c2f24ac185f61292559c15902da1d3a33fc5830cfe16322e2cab30961170e2e185c4957f041c16b4abd87860f9a2e2c5c5105928a6254803114512aee24d85b0957310fc1f441fd8b1a160c0fe856a956f02744734ab58b1a160c0fe8938956700a418f4ab1813a0972557c105155b00fc05c4aab82920972554c31d004a12e2553c3fb0fc5264e1e189929547009c17c4a7b8eaa10fc53d4aa1813a1b7254bc15902da0d9a547c49509952a0e136826494f7111c4e14a6787f60faa529c4f310c5291e07982d0838f07fc09281c6844f08d41134a2985f60d22513c24504d127fe01f809f016d196e25f84bd02ee196c19349b187ce0fa43cdc02706411dee3bd83870f3500ce019809b0175077629081dc934b070c095499f849a0bca4b2c22f075a25924ccc31311c212d24abc45f103123862d583ea9153159c30c48438a4e27ba0b5c16b12f11fae252859d07a519de21185e88cb305bc51345038a06168a067c0bf01d60352002c08b019e134426f84e309b600143ab875b0eba1d4421b89b112861d82002c0cf09b6138c26f84d1011619dc3f586eb0e7e1f1c3d087c9092a00143e286591086203646087248cb320343b6400584761eb43c286cb0b8227fc3e685b31286095c20f80050122028412a85e7026213fc32c480d8f5a1e143658a8e8fd71fac37086b50dce1b6c4cb86ed101a255c454480d89c61b9426884db0de2137c3778495132e1bb41d786e70d6a1b842e08a830db214fc40688a9934a1bd2406ca6713311fae2e084db09c6137c2688a47132e20343f589a90bce1cf439c87450e8214741d786330b06120c454854f089e18143a447eb89a216cc47084d11452267c3f58952933f18a44cf497d885225f2523c5c109b6138c26f84d1132e20344d485e70bd21aec39a873b0e721ccc3a0837b08462a045178a33105a13f453d8749148e267a470c8e10fa920364d487428cef022c2e080cf09b6138c26f84d1152e1e143d787c70f421f2424a880d0e4a2a8c55087c50c660ebc52986771152113c3e689430872109c49786050bce0ab42918680954310c44a18aa095471c9424a8aa30ed92a0e54186de91c316cc47087ab075e0ff445e832b03120d3c1a3802305e52a9621b894295472944550c9ff0f992a2619f8582950727fc52886f494cf189c52d86ec94cb1ec454149098faa24243d54a5b885217a2523c62714531e8c3e889b1865625024ccc55f0b051a1624a880c83e3027c21b89b0819f033c36e8757011607c42cc83cd0bc6140604f83d4879b10dc2f641f1819e1d5c33e808a83bb12344f740f18aba1622067c0f10116033c0ee86eb0dc21ad437386e90db6213c21483cd0dda26942da86f514b61bc20eec0cf152e2992067c08b019e2a1c37540dd854a037416840cf81162a5c0f887ad0f0a1b2c2e087f1019e0a4c2f4872506f6026c0478427019a148c3448a890c89033e3f887ad0f0a1b2c2e082930bd21c941bd84270a461a24341826b03ba083c067868514cd07763d687af0d9628a43e6888f1369033e0da820f04fe1a1406080cf0ffa04bc0ee41f1952e03c4045876d14662a0451785c10bce17a455088210f8e1db451986cb0f5a2a0451780610d4614741bd86430f0a1c94296816b06aa13f427f850114f6266404d808f019a07c43fe4999950228cc5178a470f8a19dc07b881f0176064c01f84bf0f4226643e44a478f5a1b2c08280bb007e291a550c6cb0f5a0dec3c2851f084e20b23c1c2410f0519de3d785b30b6a1f3452d87c8861319dc1844a9f84860ef42d140dd81ba09ea54ec1ef0d012a6e24684a4952f022c2e08a970bd12a662ad85d50c2d2a5e21b808a95231a0c24787fc94b7157c52d41f1848209fa078c1f10eae) (ReplayFast.packedGroup 6 0x11940d185e10592019c1cb839d0bfa18d42c4820d1205068e0338397073a1dac0d187070466162431486330c5e1f0c3d98b3b0f7d2d263bf86c9071a2ddc0d3825691ef107c24585b50efe1b241c68b2f171a2ddc59885e7034e09542d181390112053a0d1c76b0dd2068c3d988f716921cf43d782950f7e2efc52d4b4991ee1ebc0528b490e462ef609d825c96931dac0338397073a08b42c4862f130e1efa47bc399073620641fd879f11d300fc2bcc0f90171068e1cb8067073a18cc2c4822d0e461ba40d187bf0af2106c22187af013e0a5439e813b11d115e61cb839b0af1068e31981a30f860e5c1cd8943083615e6171848280cf147447b857900ce14ec3df8bbd169216e42f344cf87320e6c1ce85b30b6a1f0c3dd861d1692169413384ce978716cc5ea40678f6e23dc26880670a3a0d841b18bcf13a62f1c3dd84eb027e1e7c1cc839d13de12242678173178606625e3c13f135525a617f84aa83470e6c1ce81a291ef019c28e839906c60d641ce8bc90f6e137c4b488f70c5e15345e387bb1796131c24484a6978f1edc5e38bcb82860a4c39e48f78f6e14741cb839d0b1608341168723027e23dc5e387ba91ef1edc391813f09be23da5e3c9ab0f6d25a60338bc90a3a0d844b48543178e2e624b4c76b0f6e137c28e8723027e08544d587bb11ef23dc4b44bc98a3a14ec5e387be978700fc3744bc181fe29aa5dfc36106c60e6c1ac839d0b8216ec5df89c2929b04b44d541a385761872033c06706c2150c5e68b9880cf1c1c0338bcd0bea1efa0d0c2191059067e28e888a80cf1c8c28e8363072e0d641ce80670ed608cc5e0858b0f6e153427687bb052a2f22033c0670a3a0d841b1819f0f6e18fc0de84f3129a08345e1419f83421c8c28e836306b2128c2a6819f17961cf20d0c1a3034225325eacb370f852f2e0a489ab030a1eea0cfc19f09da1eec5e587550be22d243e18a030dd1067e4a6819f048a099404688cf0dd1019e3918067179d2f4e15082ce97a309b40d54bcf8f7e2f3628e8bc786c20d8c1cd8359073a222c2f387c30b8224dc4e14bc589e605945814bc387360e74167888b054218743e1406797861eec1b083630c7e2f2c0334b378b9a18845a44067966e2f0c3dd851d00ce17d42f88bc70e7a09b41228b49058e09a259bcbc30f76122c28e8397073a2cdc2688295178a1cf25e5c51d051e2f2639e8bc7829226aa5e2c149094d2f0e2768968978313cc119894c977f24dc3e14bbd91161f0a5ddc7c7014a1bba5dcc0e905a92ede3eb81430e892ed64c4876c97671c2426f87c682a305fc0a848d382b2152c4694bb18a72152c0054baf8bb616c25d6c02905e5246e01e891a9757029c0d346678146199a51dc63b14750e162c583850b092cb617f8b2c9753156c30e4ba78c1207e430246ad80c21ab25d2c5270bd5260e2ea898294db12dc259838714d92e8e29884b29743166c12a4b9f8a4a10b42f64b9d84d204ac10082c69737050409887fc837b14f42988a6282a3093c24e8151037926e627089b88ef71dec59a4b998a8a14d45314b978bb614441424b758b5612c25acc8e109612ce618d8b1b887e17ea549c2ed152520ae1e1882a934b127c4d24aa3947e2c6a4f0c2eb16e9172e1c989e0881b172c20649db8726276a547c26f151d2a4e1c98a92950b16ac551463785d618da42bc62110ad22fe3e08a8480e703f403948b7916e22fa4ebc4e91671008613780208cef16fc33b48f98482275a26ac4d511f12d3e27a8b58960f18a45a747e9892a1fa24d2c24f1349282e24a8a0a928f14f44a349d38a86274a582c4eb160918c629d8b068c4718c4311491d893624724e4c7231391270e3aa89c2966b176c59a4b95859e0b5c15181070c852e2e3e1800917152e4e0b18264972301ec025437d86fa035a5c7c43b0882002a5c6c301029a12a25c5c7c300161ac25c4c48b09aa129a5c3c2b5170b092c1344a8f908a06142778a8f107d2a4e2288a92916f13d445b4b5d849a1c02547c5ad030a13bc5ae4897862613d444b422589d22a3a010c847030208945c2802103552e16031804d108d2e0e59f804d035d0afe1258181057e09a2551c3e715460fa25c0c5af07ed08c6118804503652dfe04f88f096fb12740bf84c893bf13544ef450983721422190c32107d9278e26a848b13c52dee1d1810708d92de61d1846a96ef2cc4571482f803e008c417826496eb0bf418087f496e716345a3858a96e31764160861896df054c0b1873696db0b044374b6b815e1b8a5b4cb690b5e09925b4c15302c60bda5b3c3eb07d20e1c1904b6583020b141344b63825a09920d8c1ab004206c25b0c5130b61235612688d496ab16ac1f64b4b96962d525afc0a504b52d7613481b10092256a5adc5b70552154c3034b59808e059c0d94b5782a6058c371486382ca218a5aac269049a1cda336c66d0d112d4e195834c96a30e7c2334b4f857a2d362b18618969705f439b4b49873a0e6c30b4b478a1615aa3ffc049036507a608382cb04f2044c0f487fe90570fe44154b4588ba175c30d4b4389361564267432380460c8a5a0c24d05e92cfe0d58079035d2cf6055809d0dd52cee2dd8922967312540b3815505ea132a59bc62f10652bfe2778afe966b174c2ee8a62840b0804102812a9063175c4184b33801202c241cc3ff1071)) (q (ReplayFast.packedGroup 6 0x2f2435a86e10dce300437682670dd6157c2728941135a0c9437284e31236037449b86dc81bb163c2ca80dd145e2a3432942679792125460083c3129e1b742af84e51282102c26483f50dc6099c30f831d162621fc3794c018b662f2437a4971876625c25ffc4cf05cd2f962eb8be48d5717543554bfd846e16325fdc3f50c3d2fe618e816d096d2fde1cf833c95e713b45794a0d8bae2832040c081076d060e0c180688d67002400586b297eb163c52d47e7844e1f9a5f9c84517e3160c5f7c0810b092fb60c484ca97d71e3c5a94a8d8b2a095c12a801501322a320f4c0f303d1164e2c987e4916f13a445b4be989fa2a725f3c02100d12f96230861a95fb13dc57e49a38abe13b44d1476b88761daa5f1c4ed0abe133257bc4ed030a157c4d1c9a315ed2a1624e8a8497c314dc25b41b18b5a061426581b116812f7e27484950fed2f762ea878e97b706141e183fb065613bc57f83f70996247423086130b5a1274522804700110d061f4834107d92f562748495115a2f5249bc3f5126d2f5e2238bbe97ab16c4112c1851682089241fcb5309690d661ac883e8ed711041fc876b00120bd440c4b198baa2c623aac75507d52f4e2208abc9793165448648c987f223225e1c3fd09092efe004800b00192ec627184df0f4921fe2d38809109e023443f4bab801205c25c7c3a508cd2d4e18e83191693002c1794b37801600243614b33888e151c42c4b198aca2122568cb290fc1224631488908a970c642a584b8912718a4195855f09d6224a55fc767155f02744654aa78c3a099c2644a8f87860fe4221882b14270e64058497392e61f224f6c55f09d6160a4b9c32b128125be18a83ee929f17644a7495b80161a524a7c24b0b6124b620d88f784ae02341f6488f82862ac2140c533050121ce31089fa90d315041d4858290af041404e80b4908b1c1c30c856300d1203e15082d08fef157c26447c3888e28023dfc5d714291eee04e88e28f6f24b44b986f68f6716ac1ee84b68a33146409547af955a1eaa3cfc58f12451e6e1e18aa6806f00dc547477f806e2ec23b5c037171d1d5601b8b328e7b00dc42b4227806e089a004c0370011002e01b800a8e4700dc4ad4707806e253a374c03710e51b2601b88688d3300dc4b74223806e088a267c037111d11fe01b87f6873b00dc4074069806e01a2188c4950a7e21f2023c04706222d4a1cdc2fb07dd057e0af81ad0046007c1f7437189d20dc21ccc3e7004e0fa21cbc03710890e361f383e910b61e6a1b8c49513ae22dc5c143638b2a0952025c07700950d86234837108d50d6624e85ab06560fec40c89ed081e2a12172c80b094d068e5d5825c82f72c640bd406782b605bc17b406582ca294a01bc6e9073a0e5c03380370b06161c03287b303460b943b541a3841a27ca032c6e900ca1efc1ce839700ce00dc2c18587041a1dfc364838d0c66189c3b587c303461c8c4a182d7020203bc167888b15de0aa429588f71059068e0338397073a00dc2c3822b0e0e01943df85830c4e1f0c2dd86330ed6133c23286e9041a1dfc364838d12860b5c54a888b15020dec07086470ca61a7c1cc842317b21a1a032c03700ce0e5c1ce85870b0618bc31687b30d321daa01bc1a300ca1efc01b839700ce0e743168589041a0d841b18359166e1f0c50989c30ba61fcc3d7839b08360a3c493873c87370e5c033839d0c5a2f4c2c4403780ca068c01b87bf17861ecc1b0836306b22cdc3e1839b0e7a11fc14889c28d3308345ea82d688ff1dfc364838d047628443fd8809054e171c13d8015059e0b4404281e887370a643df4037834601943df8bc30e4600dc39e87b317aa019c1b08363072e0d641ce82d705a208342c486210f860a9c14789c2806f1ecc268877f0d920e341b0836307360d641ce80370f6e052412a825d0ff6166c2cf89a1138612a42948521126e005c3e181a70d06114430489f704322afa01bc4d10efe1b241c684f309e21c1c3cf813b1026085448582cf032e067408380f303ea00dc0d3864280cb068c032873d0efe1b2423f875508ca133c5e487c311160dec3dd88f70d322abc56d86e8955f05340a087b709e61c1a47bc42307331ebc1cc839b07f220623ddcbc90f86222c1bd84650efe1b243dd8257034e2b9434cc6990b761dfc1c6868309fa181c30282ab08ad1eee04e86e88eab2efc26880650e7a1ecc23f87550e0e13cc27684f70f6e1eec3cf848b171a23dc5a447558346019439e87b30efe1b241c687550f762abc27887b716ee050c12a825d1096005c0d34aaf8f661e7c55786e88eab13443d9877f0d920e3427284eb0f6e1e7c5bb814310162e34349c1a704a911fe5df85e880cb1d540d18bbf048a1ecc267806700ca0d6423f870709e613dc13687b70f3e2f5c428872302ba099456887af015e013402d8693035204940f34bd789e61edc11588510e45133e2d984cf0c4e1f0a23fcbbf0f6617a45e487c308fe10dc3d7447f952a2efc2f385e906f6106c3d9877f0d920e3423f821b17ae0aac323869f15ca20b45ecc4fd08ae18125ebc6c9071a1e5a23fc39707360b5c07483f908fd2f4e1cb839b041a160416b80e909052f26033839707360e7431385890c3a08345e9475587360e745e487550f852f5608286e8979f041c3234bcd88522f2e17f894a8eab24dc49287549793) (ReplayFast.packedGroup 6 0x31de47a86ea945731cc37543f5943e1a1c51583f498eb050c40584a898e72a943794c7189e221f25a4c46b06c20e924ccc31309ea059425a89990b4a126406e4a6587320f9c442c30d169111562928a64817f171c05f8455110a09ea637c03f18412fa6445894306f610145f44c6d88062d4a578caf115b531ae20f8c698a56148c344478f8bb61e3a633c6510d160e9a632c53d0961318e057800c98c317742d84c5f8bba2d4a62ecadb0cdf2e6c048866e98b715142c64c5987ce0e641794c578a4a2b2a5d1c49717451e5e31689fa8437086c3cb4c55826a1fd2256c3e7095a16c2629c5a70bb617745a983e6873702341cd4c51863a1b8a627c4d909a61e92626c02f005a1302625c52509493126004800b1489006e04d801a951b0554546496989ba25a2062c1ed0189192e510864a80370c0400d4a8d849a2a32548c2f1152100160c780048bff163c2ff404789de011a472c4e511c90c46272831091a712644694bd788862f5a5ccc543173106f629d81bc87b316741ec4c478132311611f82568f2f03ec16b41ef8b76181c47a8465059e07bc3cb4221844201a2621cc2f0db5256e004895a94ef03bc53b4c4185d60bc42524035807e066a00dc053029600d400d47ff89ee089c3ff818103551ffe27b82270ffe01a261fc17d03552b265648b82987b05946194c3b888a17ea619c62d186530e631684f30a7611fc2584c378a3a26aa16ac0fb05a930d617682f1097930c60c28c30986714ec23f8a52986313b41138b5703550f2e0b283ca92ff25fc3af82990e2d25fe147897e985f1b7414686d882d305a4357c15d02a6058c34e41698dee05a435748f591ea0b241e483350e821bb46178900834308440d04c2f854e30bc3ac487b82b621ea617c28f154a1f4a616c26d0e21296614786f291eb0b241e488f48d5f055c3574a098a7e163247aca59141223d2615c03f09c606722f2c51f0bc930a61b9846c984b2fec2c44c1f8446163252ccc25183e29641478a030eb1309e07b8a0e984b282452c4c23844e06a2610c2151371010e215883d017600440214c1f94b20cd45048740983b009c0594c1b96ae099252cc33514b12e3e46e8a5494b31b6c46e8a5894931b6c14c82cf042a1b6246ec2a7051e1b72325c64713b61a3c5c7433591ba1dbc3b686df085624f2036c1f5097d010e1ed846d017601b45248335074a010c325868e83432bbc0d04c19834e0f042d14c17828604ec4ec4bd98d3e2f622cac9fb0b2a18c260ac05101a5269e24b84b291eb269c37948dd91ea1bb43d887890d9a1f14052825704ba168446e8019034e03dc16882d7017601ac4fb48f591ea0bbc4648b1f0dd61eb4082880705ae0aa460a809d04ae02ec11e800f80d6003c56c4c15820a2b6c4fb806b01710bbe17782eb0f0a237437048f58d9623d435a4be180ce0faa588c5ad04c92ae624b8be0926b125c29b893490c70f1455c41e984ca05940f4465d89da218a326c49910990dd632986431622068a062c46d154601c40d186570ca2197432680c501aa035c053837503ae015a431c49510c524462698910982701c42364c11834e04d412a4bbf8a662efa607c84b0ee530363ca85bb143902060408584981710fc5a94c09862e12e2335c53303c10186030866b04390b5610c82d4973b05145ce4c0782b605bc3614bd7887e2f5a5e7c0f3179d301612388248aab0e542aa4b9d860a12a21e5c16f07952a360be88d509322e74141812a946b125c28d47c3887e1f0a30fc8090c3e1fea4bfc28d0e59210e421891b12fd210e54a8a3505a22a3416b44d78916135c4214c03862613c41a34c0186f218da5fdc39f08d92fb631d866102f12f7e0a981630e392f6e0a981630f0d187e00a823b054e171c13d8a6b0c3e0b3a32fc2f70cbd17fe2cb85ff097d2f263e7816f02b600325bcc21905ad2d9e2a089d0961f14ec27884b295ef2b94577890b0d1203b407d86468ccb2a843ad41bb8b4609ec13f848d054619940dd4aa781fa2de2546c21b13ed28d607680fb0c8525fe5cd81a2923708fc58748c98556291a0d1c1a304a922de10a89028d03084c16a4595870e00a6318853b063e00a43f443f5974e1a0430241e984ca058c5b341cd893a2fb206ec0af148900765e485b50de2300400e8af701b9007606e818503d230045e4858f0b2a1bcc1fa86ef0abe13b45808aff099a102c26486e50b4a13745978bfb0e0e1b6416082c5046a09542f381cd025a147400e81e687eb2f7c60040dd81ba2f2436b42258b5a061445b822483d330042e68bc903d2224436f41e997921bb435a86e10dce30041fa82a105821b7446486eb0b1e165412b80ad01320b3c16881e904a923265e48c0107ea0b0436e82a101ba1b5c37686b50dc21b9c2e685910b1e16541e18bdb17aa1b9437784dd04ae09ec16782d104aa2e3430fc08503d10fd65898c0086c7111c19440dd87ea037460083630c562f2415d8b450c562c6415d818f0de60ca422f886f0c3a17642b4839d11921bac4c4800486c70fd40c78bc90b2a1bcc1b18a3517921bb42c7861f179230042ec86dd0bae17545a9887e86c70d8c600461f94b61baa1facc010b9a0d8e44880dc8653002400586e284cf0ca419c417b805a05ea06ecbc901ba063c4bf836281bb2f2436f8c01092a037422f855f09ca189c55340dd892a)))) (q (q (ReplayFast.packedGroup 6 0x2ec03582d694cf2c2c56d40a3814623ba4e5c31314cd04c6098823d04a9237e0488c44910f125446f443395de10cc33b8682827b13d4604412f825e04f43fa423182ce08c20d8c4ed03622412283c31d02de2c4425b411383e60054443827b0c0e141c089808513952dce003815b14d90f7e1ef8b6896c317545b08618910b0c5444248a98baa22a2455c72910961caa288c49f0a2204aa3f9c44307fe217431687f3187614cc4558b558016002417982f707cd22ae1ff862d08860ebc4554ad9802a2b6257ec55f16e1040e01d81028c9b13c4326407980f2018c1d98b72956b176c62f45e58b7a1792529c3b30b15216e15383598b7616cc497860717d20b3a0e8c1d105aa17f41ac86d710b62bf436d435989de06141ac485b8dda294c5c786f283a3074436d8a530de60a6436c81d10db61bb4122885a94a7250c21886ec90b703fc52a890b0542241c36b45f389ba2b5a0e8c6ed0dc21ad4373861f0dba1b9407f8b3b14aa0b5c37982910db2074410c81a313ed0cd6629881a85ab07bc37542d38dae0a5c14a86d911821b6a0e8c1d10db6052419a86ee83a31bcc2d98cc90dce1b8435a85f30dde052c09b80ff051e1b7415385c714220b54169821103a2190c13e80c10ff90cd666486f3065e119409685fd14a614ec2f984f30b4a126436d84b9066a18bc1198ab50b0a216c1db806312710cd62328c51066917ce14a84650dbe31dc032c5f316d6126403245f38be62d521b1c43f06c5332637986d7199222dc36f4cc98276331e14a86da998b2bbc2f6842d0d05330e11d88108be7056c1248499198617e43d985f30b61330e1e1824909320fb418c89c50b612d56371816f063a2ae445883290a8e111c5aa84b690ef09141368876926709a44998706942f110c65e42838b4a169c2e78a170f86151c1f68cc1096d09e614182010389070e0e1820283e70ab413c81f30c0d33061318acf0e6532fe3a585c10bd532f61fc8abc99770d741b4854c99732bbc5714a0989e6282244ac4ed11291e4e082846901ce28fc5268792996f0414218894313e607b45268925158e11b451f80e700e20aca65ac08f0175315e2dd821b15ca315c2f34cb38a4e22ea658c7710e3204fc37e4caf8a4e1fc2656c24514892e4e122826d172532ae29385ec995322bc0ad816f05e9303e60787709577175455d4ca58bae106264ec165192f13cc0d94121823a04841344c95848a09ac1344c55828606725edc0df0171268e61682648ed705941fc8957194a0cb2356c3950d5a155a0c1cc95028e2b6a064c3f908be255c54c876b132a11f419683b50306268a022c5fd184e1eb436587850e4a1f2c06486270f8a2f6c022873e97b7041416b82190422201c5778bdb0c860acc64a80a110112f6e08280e719020d842348c970142024420f8c54808b041461387cb008a1e2e4928756808b09b41228b6500d208d4160890711aa09a43e48bdb0f0e05cc2da8a49008a1e840d984d909e61f1c64e80b90916277c19984a48193309c3e5872501921cfc3c587c5020a0b5c106880716460a843e384f319521d5c3f881d90ff532a62ec861b0c3211842ad884503c20eb44d3c53d0b191e2e3c58757038f2cf440440c9984e1f2c392824504da2d9403480c90eae17042f3851d100a3272064c2450bb20b0430d861904d211840e380c88a7314e44d34ca7818e11841b549af87f226ba4bcc4f702c20c4c4bc4221967e08840d54ca5933213d42d6884c98cb2d4c6324be3830a2f8a651c91707d1328606e8264993f05540d54c9d8f96149c3e34c9b8c42216264cc6830b7e2b8a64ac1a71929325e12a8adb0b361a0c20f85e890e717344394c9584ae024442f4b8982922e224abc3f912ad2c2e0a68b0a96db1dfc25b4b4d91961ea24e9c53313a51e2e2ec8b6c8c1b0bfc30640c981921e2a374c0690dd22d32649c3b311ad15a603487070ad21862648c3c7191f031c20c4c3b8a8230ea46cc41b11b12466299863e90c3137417f8b2d10c20f6a08dc919097e141c08d49958c4e26525e1c627075e117c5e14aeb858209a250ccaeb143132362dc85e8991726440024c8990b6151c43247938f2611625d4c44f1751321e1dd83d4990b245c1324c83825e05d447c4c5b875a08bc62d4c8181be02d263fc61318fb088c2c44c7b95de068453f882c98e7041451f4417882e032201ac4e30069145e46587a2886710cc63941c78a2e071a639c52b0bd930f629285ec93171cbc39385d9131519b6030821d0d8219b25bcca1f0b761ef20dbc241036e221a576c9f714ee2de2548c13b1171292613687fe8d2f1a5c54884a915da12924fec06b00c123764fe85c58b8a12ca0f7cc7311ba07bc36b8afd149130ce2e8843d0f2d07be639807518ee30f461986db025a07ba63cc7fb0db92376639807518ee0a9c46e86dd0db6174c3cb841b124d304642f80ad1457051c12e485f98221ff203ac0750dd51a5e211869683df02ac12e407583de217c63b86ef14561b6c03a8c7695fb1b9c37086b5108528ae31685b3051e0a6436e86d90b8e181c1678a510a9e083436b8a2b0de230c457e86e4986313540ec89e2945709b461841ef8b66217c35a86e703de1bca42fc6eb14560a9c63b86ef0dba0a3c36d8075967a01d437283af0dce1b8435a884304ba1b5c0a484f710be1b6203ac2ff00e9) (q (ReplayFast.packedGroup 6 0x25c625d8c0e92a72aec09348ab897622aa3fbc7f7024d15a62b4812692832f8c093491d9912049a483ca85024d24165be812691cb241c09348dd920a049a2cac595024d197632e8126805300a409348239046049a112c225024d22f64b88126915f2bcc093489391ca049a3f3c7e7024d1aae355812691232c64093486f93da049a432cbd5024d214644981269083224409341cd839a049a023c047024d0c46188812686e30dc40934037806e049a0a8c151024d20e657f81268fdb2d0c09347e993ae049a342c685024d07f625d81fc8fbf26b409347dd90ca049a3e8cb05024d1f2658081268f731fa409347a79626049a318c631024d1cf639e81268f23250409347739416049a3aec977024d1d1654581268817102c093472b923a049a387c4bb12a51bc64db81268da322bc093456b917a049a0c5c18b024d05fe0bf812683130624093432b8656049a2b0c561024d131626281268acb159409345598ab2049a24ec49d024d06160c2812689db13b409344e989d2049a277c4ef024d13e625d84f889cf139c09344eb89d6049a0c6c4bb0319133626681268993132409344cb8996049a263c4c7024d157e2af8126894312ec250449b8936049a24ac495024d139625d856a865b12ec196442389ca049a1cec4bb0fd90e6e11984f30b1907be2118c86815b309c0f7409984ae02b404c8c06824f049c1cd87730e8a1bc442887d10f721e44368870f0c4e0e72387c75d0f921b443c887b9024e1d14378839b0ee621443e8872b04e603241cec00f0fbd0e6e1ce839b05c21caa1cec39d0fbe1d743e488510fa2106c22189430fb90e6e37888510fa21d743e4863310721e9c39583f9090e0e7c137870f12a600fc05b839b06791e5e104856a873b0aec42887d10c661e5c420839d0ac62bd23cbc8510fa218cc3ae87c908821e5a420c8510fa218cc3ae89af0f911e5e629886e8ebb2d143ee86f1024e26743a2472b8f2e1c3c3958773024e1d14378809d01ee097416b819501751cae09387450f2e1c3c378809d121e09743ae813b05121caa3ebc13b15611e5e0938745108221443e887970fba23743b986f113fa1f7c31380c88f2f210442887d108861bc4093874514ea1d742e982910f2e02743958aab0fad29d60938a750e89237609387450de20274093874504ae30ec093874504761d7415a88dd04660b9a46ec1270e8a08ec3ae88510fa20afc1ce484198321f2223fc53b08fe210446e4b458de2309c3b981270e8a26a45a24c1998321bc461387731877214431987d098331bc4613877304661bc4613877310a21f44093874513521d7415a82bf073a0b9a312c5cd0576189430d41138b8e044a603c85f08652f0e585868296db12645b0c24d0b612d1e3128848968b0a2c3ae4b378766018c27b858b168e324a588c17d193d2b7e00e8c189457060c65c4995814228aa428c8510ee6049c3a289950fba0a2c3ae8a758476095c04e86f0932b049c3a28b290de12146093874510ae1bc2415c06118ba190a3b5c2a114a91b0e28e89808d3303d453a43f595de0fd220acbc30d322652028c05101ea036a0b1c42b10d5049e0b18127050e1d72093c1270f92058c14a8a870fb9049e0b184150eba049c14a87dc882b0a1c0b14127824e0fe449287d0824f1dac05786c302c60f0c1228287052a0a4c131875d0fba1cac0938abd195e1f5c24c8a710b620e2c209850f166d049e0b182950fba0a1c3ae82930e56049c18c882a824f1dac05786c30786058c12284150fbe0aec6298c95024e16c220ac16305261cac14a87dd050e1d743b58263015e1b0c04686f1048a1054415ccaf0fad10562fe83c309320c4c2d8832d0f4e206446584150e1e177c0be85188ed7058c135824504ca0a1c14a82930eba1f7439585c1180e21443eb41638ee6058c61d43df8a4e2b7a0b1c773048a1dac1ef87dd16221c3c136816318ee09921efc82b0bfa0f7c3e887f3065a255a3b5c82b07be1f443b5877310560f7c3e882450e1e2d145b085ab0b4e0f1403386f101ee242c168872b0542189c29f8619096e156c5a94b6187f231ea5a2c7730e1e20ac1ef87d1048a02bc36186f1180e03dc48582d10e560a8431388d316da2d845a28b3698f72f741f483eb08762d4a415c77318761dcc4158c77811a1bc407b80b50de12db61e283e116d920ae37883df0fa231dc41587dc98ef1dcc3ef87b90f221b4442d875d01ee250c16b82d115ca222c1bd81ed055631ec146872a87bf1dcc37883df18d61f721efc77307be0a3c5e0875c87bf1dcc3ef8cb718ee1f7c3788cc9051e309c3e4826d020a09141ef85410a66329c59b43df86361f7c2fd8b39088e0f7c59b880f16c133263878299116e1caa63bcc770ee532de3b9862118ef1f743788c6b996e29520b1c15302c61b0a62fc4df176d02fe15780be987730ec3e44c538bae175459b4c5182aa2eb261dcc270de13026298853d00111dfe3bf8a7096db16ac5b682f697d317a463585e6976f149c09f88ba96231bc407b890b0e562c4410d8ae5176e0a343ae4bb78fae2cc43dc87910da2170451785e70a4a20b451986f096231f5c3dc87910da21d145db8b24801f03dc04e890104ae0b5c15582a9047a097400780ba93fb1ee43c886d1013a03dc48082ab0552250c16b8439084e210c63d89fd01751d5621d875495b7) (ReplayFast.packedGroup 6 0x17f45bc82510dce1bb43b4874101891b3627982510f821d5437386cd0f5a105661384150ed11d56373800d07260e3c07c846a8e83309c385c6cd0f591bb6145890f0ea51b36366831307fe2f4a366c31307fe22641e187550f35187e00e84db0751170e3d68491984e1b9a1d4c391072a12f2141c5d10b9e2d4c14140c5801a03140e8cb2b0dbd03160068b2b0189068e08282d7100e07b44648a3f149a2bb408282d7043228fc52688f301422bc2062c00d0dc21ad437386f50c3e1b741d486f311ea074407f84211236295448188c9018a07b421782910db2086441686430b8612440d1814715bd145e4a1841f085a23240d04455978627621d4c00d16522cec37a4081875221ba006c0810f46145c38586ed007e003422a8741052623443b744558a2e1c2c04087a3155e1bb210fc06f0cd229dc10f40818f8a0fec56987cf0eb202043d887890d9a115459287408eb3145c385800d02861d643a04ad38f8a0034278831315a6003429f87c509e20c4c5ac816b011a09743a048d181ee02e23acc6ed05261d643b7445591a2145c385800d08aa1bb2582c00701611d6628b870b001a115607b82d704261154146875888ab020428b870b16622b9410d85c1151611542f34afd82862c92499c32509951f163e289330e821bb461388d191a21dba499c081130e1f1245ecc93186e22f228bc9330eb2145c57e87408a2f003428b82930edd2aee5b280689267145c3b7828900192346149800c8a2f145c37648cf91a2079a3eac3f10831145e28b87410e4f0274467451781ee145a31ac8d50542240228bc00d02ba245c541400d8102178428b800d05390c6624a8c70801b145c3b786ed0e4e24cc0068741048e2aec18c86350fa90c6618c84ed157600343a086ed0a2e1dbc61387c516661f3c24a8165115a2c641368b8286331bb428b876f0e4e0c64499c8210e150c6655d800d0e82020439383190f9e149c42985e70faa17043ac82450c6b09b45754319801a1d0437685170ede309c3e280810bc205942798ba312661f5431a8b130a3a12e40fe831306320edc03184e517e124ce279800d0e8205940c78abb160a0914136893315912a0e1228a8295772c84006874101021c9c59b8abb0e162c143e7824504da149c5b189aa960b00345828740966f145c3b7800d0e821bb461387c50e4e318c410817d0e152cce04088530e4d2c8655d81850e152aee37685170ede20843934517801a1d0414387590a2e1f14543808091ff10dc47f48bb825a1ffa3e9c24504d6099228bc00d0e821bb445d87d30e16020439385270f9e09141358b211576099424c808d1632145a590c00d0e8222ec04087270a4e2f223e9c0810e4e149c3e7851d001a1d04279887b0fa52c66278884c9607054c0bf84ed16052c4e44580808fa700343a0816509e609c455d85ad115a1f4a45dc00d11761d02582c8770e152aee6318264917702042f385c1050e1d62409c5270292134c45d41839642204a006c727001a1c2c3eb86ec801b0204393800d16461f3a006c6ed0e4e00340c1876e8f0313cc298849717463144258418381021b343c481830f6203dc04e878105ae076412e400d89e609bc1198b1115760084034823100192aee137823309e62aea580c1f90aad2bfe21184950fed2a162af8618942710dc5d247d384920032040c7d301021d0450982950edd284e04087410fa6284c14c872694eb14ec3dc4a138dda03dc509890b0e1529962af86169073061441c44cd89da1332509ca130ede1bb43e980810e820a3c3ac8a6514061f52532c7d301021d04532828f14261dbc3768c270f8a1f4c2e6862101021d0412483c30b62127c5eb85fb0a82329c5df4a6581021d04509876f0dda309c3e28c6317260032509c0810e820a543e9408181021f4c3b786ed121e2a12495cbd714c9233650983e8914b173c24d85590a35225e29b889690ab13b431782330a6615642c247bb8c5e24aa3dbc49d16c108be04688b0810329d43e98081045e14742a1853b0f9e21543db8ad6845f1c2c36687890f62210c45287d5119a173464d8bd70ab62114117858907661e8c37680f70f7522963938215103e1bb2040ca750fa62bfc39386ed013a2c040408aab0f9d020646687d50a7613cc4398b3317ae22942ad889701012c0637686cd0f121ec40074aff85221d6457ec90f0dd92bce2af8a0c95170a9407682d094eb1f145458a750edd2b662af84ed17e52aee5888b4f00192a2e37687c5014a1f4c12b823b150b0a2c3ac4a7f8e460b9a53acc270dd9258e0c4840b12c609a2515c4290bd9282e505821914fd282e11d8255026a095c5198ad90546084416749e787f60fda4a7c671052a1c72338c6e30cbf197c39b89e70ce1197e4fe89e7184e1e1c32f8985129d19c635882c90ce2173465649e78592279c33882f705f20d6c1b28367140630144e149fd811a233a4f3c737184e1e1c1798943083632f432f89e70019253e358836706b60d944e182f705f2253a4f6c245189119c6380809d0ce220243a746718e021c7417b82f90d2219c4174800f129e1ac24ebc4ed030a132a4dbc44f0c1d26be2dd8a2a8f2f158c15e861c84b710dc055825b0b3617aa25dc4bb0f2d26b625d8b3680f312ec03c412795fa049a443c887024d07460e88126836306c409349779952049a44ac895024d))) (q (q (ReplayFast.packedGroup 6 0x6443ce4769916a11f2348c3af09d6017e19583fd068d009e24a86e70f3a017c39d84230d221e7402f873b02fe1eb425a89bb004e1f4c068469182de1a423acc02710ed13a612284e902ca23940c282d903551b9e02387590dce05fc3d68c2710a21da23b9c3fb120e0cac3e8896111091c1626f8c7488ff13ac3ef439389d6157c3ef417f808e1ef40bf8393071e1056218846682ff05fc3b986270f810cde27583368753089c2c54337875e0ffc22d832b0fa222141a3417f82fe0cdc22f87c1008e2de219bc5b308be1f020bfc391071e0fe439583a90efa1e7402f873b0f121e5c23f83c50876120462c83e707d20bec494833700be1cec0ad84d1082a1364382817f035d1e5e0238a990eb31d643e0469182b61a423c4c3f90e561dcc3e08789153211fa3c4c3c5087609841f4477d87520fe439583af062613c423e8899087611fa3b9c0470eb316cc5bc441589b6138c1a6879c875310542da87b509a6122c1d4441587f21cac20a83af08fa10ec3e8847e882b0fe439584150b661f0454c855f141a11fa20ac3f9008e1cac39e843b08fe2a6420a473d878626c2395c3ab088211f2324c3b50d910d3627383ff12ee0c4c368834d068e05940b78b908c3f0cac4f3407f890201fc23e40478e561da430f8a31008e110c39e86490f82170e22f8a98808f187c39587690eb2117c3e086490c3e1d6422d8a310b86011c1e18abd05f61c2c3ce84d90ee51c2e38586cd0a6617ea3b9c391071e0cda3acc61f1462170c3958755890211f403f810a8b871cac3b4861f07f2170a39ec61f088a1cf2395c04700821d5230fc04700821cec30f82950ed11b1e2b88616872b0ebc2c640478dce011c38283950f821734310855f15b2185c2a0853308c211fa023c0470f3a0e441c7833a872b011c3ce805f0e760e4c1ca8295051e1da43a982a70c1512462d98604808f1b1c3b4872b0e761244023472b89d61b1c3b4872b0eb21eb41fd85fd06560f0c40c86e70ee602bc0e6865e8ee7218c1f4846308851d6636380d08e571b1c3b485c30f820fec2e6832b0786073412288190e56316406e840f110a0faa363c6c70eab0a5439d473d887a11fa363c01d0e7a1b1c3e0411b821201a426785610b15000e001811a83e7171c0f94741805a2fb2390c35d18c91c2e1ff892a8d9b0ffc36644858c521e5a232c4f312e9031631780c488031194200410d88ca0432225c465089511262328448876f11941db410f88ca043a231c46508c50036242800c8907120c00644818902003223ec47d0019121e243800c82130424006445b88b6003221ec43d001910ee21d800c88f311e400643f987f200321fec3fd001911ee23d800c876b0ed4006447588ea00321d8c3b100190ebe1d7800c88e711cc006446f88de003222ec45d0019117e22f800c88e311c400643ab87560032220c44100191116222800c8c4f189c00646338c66003223bc4770019110e221800c8c5b18b4006462b8c5600321ffc3ff00191526267858a85cb156445140478f5a017c3ce8041008e1ed424a84e70ede1522023c7ad0e161da40238705146e1d4c1488721042a011c382801d09be1d043858769018a0b940a1819702e61d544818bd685cb137c0a182e4818b1884062475580be1e74020870b003a13ac3a0849b0a661d643fb85fb018b18b4062470b80be1e7402084eb00be1e7402087550b9e126c3b787b50eb21c2a3b7c53710f91d66221800d083628823aac01d0a921ed43a0870b088e10fc23f474187260e542dc85cd0c0a1f02385c0470e0a137c0a1870b05cb17ec28e82e48e170074023870502860b2451e8ba1143d1526023805f0f3a010412884950dda1b44189887d08fe22c42a485d1078a00943db81708ddb151c3b94649815a1eb223fc00b00121a42023c04100be1e7401b80470c920032023c04100be1e74277801d08fe287c2dc85c7030a1d4c125832b07fa124c45081cd09361a440238c488d9b169c2e785d11255124e19584ca88ff017c3ce87f30f5a034402f879d008200da064c161110d017e02f800d09261c1402084ed08fe1f042af86270fde1b3436487690c4e03242e146cd8c4e157c57a447f80be003400e825116f228c423f87690dce309c54787ac88ff007402084930e0a017c0068b7909da0e441c7885508fe1ed426e833705f60bfc50b87ac88ff08cc23f8c3918662d4a02fc01d08ca017c2fe80c50d8f2de450f85c705161d4a02fc7c109261c1402f80410abe08ec3a989371281017e51f8393071e017c23346498ed2187e63986e6898714743f8419189ba0642249c391071e1b9c19dc4e3007e0cea20acb790f81064617f833681a312443b4405f81a2095a020c39307220e3c30f859f09161ed436687c10082003402f879d09b20cdc0c887bd08ce106c439419185f60e4c1c78467083610a43d683c311ed017e020800d07260e3c02f87ad03221ef421484668323187c24587b50b3e122444e8b0e80bf187c24587b50b2e1224638851d0a76179c3de40418c3e122c3da8251008213c438586cd0f82010420a86e68083187c36687c10926167c3be805f0d8e0e541c8838f003a0cb43ce84d912ae1eb412a84c304ae2734623833b002a18ec0c8864900811b3600e861f0b2e287a30fc01d0c3e1ed426983a88c3f187c38284f3003a0ea426c879d0d9a) (ReplayFast.packedGroup 6 0x28e6147875694631b2c3c2800e9443116c23e4a1f811627ea335c5410cd5285e29389aa8abb0eac1da806903c21574299858494172a640f049f78a8a14d40f049f58c3a1c1c30b8a9912ca175c0f0439589ee0e524f8c45f0c35279e63586ea809301240d646118b1a18442c349af8c2a0ea2453c5310a7a0782421c37b09fa1e5a0d1c1a30eda063c16a88430f8e229c15082a70eae26bc3928853027e08543e5819702e62e141478272935f1db445382a70eae068c42187c7135e0a443e549af8eda1b2c3c2894796622142453c76d0f0a26bc3b681a310861f1c45387a1007e251c39f8c2105321c924a3c6cb0f0a1f7a453c62d0eda16cc1d784eb05ca27844a385b90ba2181c3be854f114d278621e84450ef9251e2fd8543138e1c92421c423108627841d789470f0a0d624f0c78512ee26be1ac87ca9087108c36582a90556210c3d0803f12ee1f2c2dd85e911162a041bd851d105a0cf417d87dc92ef022c3168594928f1f2c045862d123a25da421c3af108612544a387d103c1210e15582a908461b2c3c2835d080625dc42187ca83471db43658785031e134426d84e317661e8424a894703460ebc4bb87cb13c2078420182d506b20aa415588439502222c3d6864718ba210c4d749e189b6138c3e887a092ef022c31689fb05ca10f40f041a389b6063c5d9849509c61e84268876d03461f2c29d8b0f0fba0c5c4bb873f13b321ec5d6497792ee1254587818f04a205c44ddc11d0ad525de1488bc10ead068e0c78bb309b61db4365878503461cfc4158976935f1cfc4bbc6850e4920ae2dd835905520aac57086471169068e16a81a3100e041416b8ae105520aac41545db892a15645d188990a62176c28d811f175925d61d7811a80bf0ebc27583fd0656046c02f8487069e257c191411b8c66046a41fcba3107d1f8e1e2843b0fc5255e189879b1132253e220843b17150cde1e1832b066e279a49bcbf1045201a2489c777126e244a4a0c489120d24de04e8bbd121e1cbc14887609257309c3bb892b052e1cba495cc270eee2a44489c2950e91241e12285b08c3f0f0c30f480d860e1e2633a868285071ff4321408b81160a0c48985d3061e1e24483815b02aa0564406874b0e321ccc46086fc901b02b439f8757101a1c223c4c913061e022c09682830ba605bc49580ad0f121cfa495c74b0ff61cca483c5cf0ba20c3c1ad877c91ef018c272858891eb23d4056873e91eb05940568708804f009c64c4517804e145a22ac02708a923460138afc843f009c10f4099804e026245ac02717d120ae013882a801f009c00748a3804e26ba450c027141505ee013817a913b009c6624433804e10ca437c02713e921460138c56825f009c0974003804e000a34bc0270d2d210e0138c688feb009c3fa466d804e19b2416c02718cd208e0138aca8fef009c53b4375804e0dd20d0c0270341018601380608fe7009c60b47ef804e2bda3efc02710851f3e0138bce8377009c0dd42b1804e0ac23e2c02717291f060138b768f7b009c4f047b5804e2c923d8c02715c5196e013865a8f5b009c4fb47a3804e20b23cbc02713b10d5e01383568c73009c31c4641804e1902343c0270d0d1a2601386888c8f009c3234657804e195a329c0270ca5194601386508d07009c3414643804e190a0a7c027029d0ace01382b2870f03a405c430f8b9e17440458295061e063c14b83910b4a251c14a8387061d0ec608e818c870f0e1c141873f07621ce21c3c5d30506022c09683868f131fec3ab473b8756121a1c3c25503f60972187c30f070d12be0c28822870f14ec04585d10b9e16940058a15175a13cc258430f81160c3c0b3815506b50c3e14a86f9011604b414187090ba61bec11d8b5f0dad022e04583870ba2173c4e885a513e212dc187873905061cfc25984f30df20ec64ff86da870f0a0c2e885cf070e07842e985d10b9e290c4e143878b4a151c25b82fb0506174c1c382570b4208ec1eb875683f708ec0fd438785062cf20fdc0ab0ead022e2d484af04ca09b41d885a50a8e12dc1c38299061e244c14185d3011506d60da820f02ee0ab42a981fa81170a542f0808b01d21cec373c6e70e111cee14a80ad0dfa1d9c36f809f11c51b9e3b68a5f0dd512be14183b10a8e169460e84b6876317442e7800b0012253a141c5d10b9e16945a982830e750e3e0ad835a8507173c2e88b530b4e0e3c22383ed011a1e5c257812d1226174c2dc85ef04c616cc1d8828304ba1cc415382d10c0e0b3c2a7820d0b1203fc1d543b18b9e17445a985a7071e111c1f682630f121b9c14b83b0871f173c2e88b530f12002c338871d071e1e7614a89d08f2f173c2e88b530b4a128c31f84b08f1317442e785a7004a002422383ec8efb28043a9c00b001219c2373c5cf0ba22d4c2d286e70e7717c425b46e782ce05540b285cf0ba61b9c2238a7b06c6243c51c46e78b9e17445a985a707da2b3c380438f8b9e17445a985a5094618fc25884f30b9e17445a983c90ba6169c2d282510a7612dc096838f07da0a5c01283b1960a05c21c8c00b17550e3e2e885cf071e1fec4e1438f888a111c0c8cb2b0dd505fe22f8a6481a3175c42240478db2309c38c404187620424006402782fe1eb406880470f7a009c020873b02fe1eb41438a870ea5009e01387b502fe1eb41c8838f0dce)) (q (ReplayFast.packedGroup 6 0x107c3d142798c320ed438341c7876a01a209ec55b18f903463ab8035038e1cfa040cbad0fb9019e24b855b0a362dcc13c8618806b00d43e68245010215740338bdd027a118445381e101a21694309810d89620e042c140d1821a1db40688725010200d43e6813d08c2229c22f88450cd616aa2dbc9f30dd504f604080350f9a04343b685b7011621cc09e876b0c3519ae13688048b6f04343b680350f9a034439287cb0b6e1c2402286ea8b6f085416b80e9138e0a8430d85b90bb2322a2aec0350f9a16dc22f855c8b6f0344392810d0eda020427985ab8e1215d61e886ea8abb02042798709006a1f34086876d01a21c942ae87cb027a21ca2aec21505ae03a44e382a10c3a186c2ba85b91322120a033c5ab078e229c03384b2827b10f422f89f480830ff4020410d852a1f2c01a87cd04d60aec14387570b82133c173810d12460422086c0350f9a09ac26782bb05ce0204034856311522c1c2eb88a703c2162408683aa806b020409e82950f9616ec2ae8709006a13c414385b68cbb16ec2f4892308360ed452e84828b6f1e84375803f0bd2106c1c38004806b02044e0813d099e020409e80350aba1c2426d82950f960344392865d065e16ec2db888b15de147429584b30b0a1634244854f075e12f454986048cbb1bac3d0813d006a157438484db01020a543e585fd007e067c335455d827a020414a87cb0bfa05942798bc50466067c2598585040e24e209ec76d0dce1d5c15380d10e4a271c3b6855d01021974278887b04a21c2447a813c8dcf02042ae828f0f9616ec3b680d10e4a1974278887b006a222c2958b5b0dce1c240b2813d827a1e1a373c6cb0f0a1fba32ec0d10cba1b9a335c4b917460bec5fb81fc8cbb00d4040855d0bfa059427984b9174607f41c08759063d1576040853b033e1f2a01ac0350dd5068e22e8a64806b020401a8165110e229c0d18af30f99068e04080350cba1f2c0b2819f110d00d604080d10e4a1c2401a87cb0a760a54045876d0b2a085433587cd13e6068a01ac7090102108c01a876d0aba157c50688a7126e1d72335c55f0f22108c54487dc8abb1f342dd8081092a108c2f3851d096627643ee403581a21c943658785059200d43e6882b034500d60688725042a020457f81730aba00d43d0455d92e6020606887250f8e02042f0855d0eda17e43e686eb008a317c38445f990a61f1a2aec0810f8e0344392855d10a61f322aec0810bf20344267855f0f8e1c942f08c5f0e1213b43ae838511221532040c6eb010219ac2fc87cb0e1215743e684ed052a1db451889e1136b126c2ac81850991157627685cd0f4e299422e89af044e1572335c0810e121f2c2fc8a470eda0a3c3ab8bc10f9a0c6c2af8ad9141a19aa040c7cb01020a543b6469b90de11b2040c7c70f9617e40688725059208544f981a30f9a0c6c532845d0cd6020463787a08bf3034439286eb0bf21a6c3b6821513e60344392869b0eda1f1c41387a1145226d43e649f5888a282a4dac3af07fa117c23e8a99083632ac3e588d7887a11140f0404188be010446b469b8bf21f1c0688725178e149c52345f98e1227d452f85f90eda09c412289b516ca0a5414380690f961a6c3ab45f993ea17f438486eb01a2011418d85f9020a0b441508a8f073e11b4235841b089e17ec2b8861c951f1c243e385b509a6297c41387a109ee122c2c6858b0a3a153c4d584bf025a05cc5e845f993ea1bac0688709008a297c41387a1075e0e5433585f908ba290a52fc2270e1126b611a89ac94531bac3e380d114521c924fac7cd0dd61f1c068872513ea1db4514c85314be1f2a4f3ca290339209e3e380d10e4a209c135826d0eda1c2463786ea904f1f1c0688725104e149c42985e70bda1f342dc85c10eae0b0421889f0904f279c3b687cb151e1f3418d828f152217ec20d88270c360a8448086ea904f113c413845e880310f42008960952319ac2fc846119212a3e3e589e70eda01d452fc28f14061d5a4f3c9e70f9a27d64fa8a47852a1f2a4fac7c701a2214c39249e7899e26d414382950eae1f2c2e0892308be042446bc48500d120b60a5830109511aae22f861c8187030406187f481a3034414c87ca81a30a4c068469b924a0422068c0d10ed902062af84eb01022fcc2eb85d503c10346068828d0eae170452f851d0d36157c4fa892308ba31f41da83ab03c21c1c355469b8f0a216c3e646578ac2157c163415d82ba09b40c284ed0441115e1528a4681a3034422b89e7075d115e068828d0eae170452f851d0d961e140c98709151628bc10d8ae50bd2191c1bd868916621f1c2788c1e832708ac46b40d18b6a091452f851d051a1d5c3d084d9124a03440c9870902ba09b41158a090dd616342c487c71202153c24582a1097e06940b98c22832717042f4837b08362b9454586cb0f0a28bc10d86570ca220b43d1869b0ce62cc427e84ff097e115c30287cd08be120c07482d70dd6064c0198acc81a3297c14687570b8216d42f4837b15ca2a2c49286cb0f0a0eac1da8a8f0e1228bc10d86570f461a6c27d84fd03c2115c30280d10f992a3e1da8245051a1d5c13686eb14062aec3e64a7b88be0fda53bc55f115d297e146875705321fc43e549419282129a521c3fd08f9251e4a38900947f16cc4974a3d821201a2518c7cb143e01d45188a030e7e) (ReplayFast.packedGroup 6 0x31450f429f8b7a16fc34142838b3a0ef462586968227138c527409181161bc203fc54f136e120a023c0910e2a011c03f811304ae08ec38b828b130e1cb2089c07f014a1b62048c047052a1cb414387170b8219f403fc04701221c5403f8c95008e024438a81130dee0a7c38f828302261bdc14f871f09c605cc0968a4f0db10a7e02380910e2a0a54396804701221c5414f8287124a1c5a14fc29f00fe1c940488715008e09ac505863307fe0ebc0c38207050e16241e187170a3a31642e0841b0bd50a7e267804685071f4c04688cb0db1044e0238397008e024438a82950e5a0a1c38b8925048a01fc1358a0b00c6144203fc0910e2a011c15d872f056a1c5c3918725054216cc2e38609089e0a5416e872d0bd2249420d83f900fd024622a80910e5e011c15082b50e2e08ec00e871b0d721fec0898808843f0614277893081230244396898b008d024602382c9012220ec023826f0bc209444e98a0b057e0a7a091c6330729024649684550e5e1c9438d86b90dee0244468872881430fec52e40918a3a1bdc2f082510d3a272404884f1062631c425c812302e22aa41fd88e08123128c28e89b30b76007438d86b90e3e0cb41e186d9007e024405087970a5a100c350866f0e2e087c3c7812d02822e6c5a981a7077e26fc25b40a186f20dcc19e4091878616ec00e84ff09fa12fc303860502ea05dc073844f07ee0fe4465810301420244141466f8cde1fea10fc71b0d721b6401f8c2b033205d40bb88cb0172028404887fd043d272624a84230f7212c409687fb0e2e2ad440d49b389c6137c26d871f06321ca2496c45511161cba34ec72d047216bc126824b0d3a1c5c18e892d109d262e1458a5e909317344f844558e4a212422a44858c521214405ca3d09051e06267858888ab011c52b89c90f021cb422a872916a626cc2ec887f0e2d11561b687810e5a011c314898b1082049c2d28717112a1bdc405845494af18a42ea8afa9317122c3c0872d06da26cc2ec898a9367011c3c0872d057626cc4e9cb290db126ce31489f093171c5c22ac5c10476007438d86b904ae179c28f85a301121fec427840708a92126023862905762f923c0c0470c52173431288490ab611844e989c9088e17ea38cc173136606121c4c3890cb30fe455e4047808e1c6439386d88c1718ec33c8661064e0a7625e84c103ee05e20b4c4f3078a2dd43c08b52803309545868ad7047a08fc00c8c00808f1c5438c80470e3e1b6407b8917053a05a42ffc0f715590a7607b8a83155a1bda08ec2451035011e38c80470e4a1b6438a829d023a0f0c1fd828f04c21c5c1f488631315154e1d7847c8927154c0bb82a916b617fc305411d8db2091407b8c850e4a1b6452b8123023a1964394812d051e098c38b849310960bec458898b151d124e2758492951f0fec1f74a57975a1a74057828f11621c5c4e9898b1936280c397498b81ee106c22184470bee29544e48a0308d20a845d4872e9157126427a429d8e32011c39286d90e2a1cb44c5829d18d622ac4ccc263149122ae12283ff133209b45418b69025a0fa41f5843b05f622144558a5693171bdc3968719008e1c9436c8715048a31ac14e83ff0786262c3f1879b0f1e11044e4498b8e5203dc635871b0d720b44150894713152a262ec8a7b8c4e27c252fc717121e1b6252ec32b08c6206252bc49b175d28c621f85d1078a0e3244dc43f113528a6221838c93eb18ac4fa4a0b8c6627d651e82e6935b1c8c16e89ac84b3052412c49f384de09a223cc3f9090d11de23b847905cd276631984f3076a27062c5858d0a1612ea28cc49f0a3216c2498c26f0e460e5c49849b588ba10f424149af8a4a1e8a4c8c59f0b2e09ea13bc2770b3609f24b9c73f015a1d2249cc3b50105233e1af838900b2233a065ca6b1272032c404496789e626ba49cc5c7054e295a0d7c17d02a606ba49bc0ad0f410d6e1b3836506b6112c5aa48fd89e61d0a47ac597097d22a621885ec845f08bc12e48a781ce2052448c3f9078629ea3e2c25d0c272bbc0a387f48af71ed40a681390af510ce3098432813310a404c41358ff6115c09a87fd106e1f12422c1cf053520de10c82110c8515ee2bd837690570ffc402c3af090d1e461d78582896712542594787851e0a543a5475d815e0d6a358c1490a4e17ca1ecc633106d0f361378185170d02a6054830507b22e721bbc5e70b36165c2de85bf04ae12942f683cd012a0ddc3de86368cef1ed42bdc5250a3e2b9448d845489eb13d442644e991fa13a437a89fd150513a63bb857b0fc20a1c274457b852a1dda274c7770ec224942e0824504da08cc31982930e5e13a42888109100a0ed417387db0b1a162427684bb1426144c28a881b0f991446391896700d113a633b84e9076a15ec5f344e98cee18cc119826d0a2213cc21a84e9004213942c545118e5e1784122826d0fb6284c3e683c307f207a447e80af0d6223540be82db090e1104288854c8cef18cc119824504da13dc01b83af072a162c28584bb12ce139221ac1651745109629485210ced005626e82ff094a2cb42558a9b0b3a123c00a809707a6191421284350d111d6627689b48dcf0f4c1ed83bb077a02a41e78677826e1fd200cc019002e0972309cc471821026662386770bd2252c2f688810b7a0de412a809908a916ae22185fa8abb))))) (q (q (q (ReplayFast.packedGroup 6 0x16d436d86f5048a157c0b486f30c4228341c486e506b21bac1e18953065215042ca43898abe188450685cd09d61f4425683758a820ca21acc5b30dea173431085b502fe10ac1e4832f0746164c37741698b6a16cc37a855f0b1e05a437583590dbe0aec52d837486b305a437585b50b661bd42af8359112a1b5c5fa85050c4e0dd450682a10e0e0ca44e38965008d0dd631386aa86b305a437585b50b661bd42d28bf502fd05a62d986f50b6a05a42d2879f02ff189c0bf41698b661bd400e86db078609142da895310620ca41e4858f02d2248c31381790e5505a62d986f50b1e248c22f40cb82de139c463406580ca1b7406586db02d21bcc5c780ec80cb05a437980ed0bfa1ad437083590db61f7c36b837500ca1bba1acc16914b10b5629985410ef905a62dd892301d9051e07d85bb0a2e22d43e782d681db0e2437986e101da03ee2dd8b5b05520d62076c6e10d6a0e2437981470b7616cc2f4842711160b5407682d1054e1b7407d86d702d219dc62141699116147402385bb07921b84377884312f20324302832d02f22b1207dc147008e1ad437087df051a1b6a076c3890de616ec2d985e9084e222c1bd86b50dc203b407d864717b21e8a0a3c1470dae0e243798a95111614ac37086b50fdd051e1c486f3111614ac28e88530dde2bbc2dd85e908360b5416486b50dc205a4279864f0db60fe41f383e915ba023411f823d04ba04b40a38ba318da1fd2327c26d0bfa193c43b438985aa110c34989c507121a4c2e986dd0b660b5415385b90c0e153c304844f138a110c31683ab0b12120c1068bb88d270b5422186930d3e1bba353c495120d1a7e31689fa8d270b5416484a30c5a16ac29985410efa1a4c1fc8a308d270b54221862d0b560b2429985410efa0f1434983ff0f6e3162349c4d309160b541e482c90c5a16ac28e85330a8212943be82fb02f2226a331c299008d193e5468b6a8c070f0c432437586ea1bd2300c41b0bee30921bac0ff0d6a1b8416b88c905a20aa415386dd051e0a4436d804704320dd2032c0ff0a7613cc03286db018a0afc16b841b041a2fec2c6406580ca0b522fac8b70dad14fe29f804686430ffc221832086170c2c39945ef8b6a24422cac4471935155e3188a1f18160e8a27ec633127d05660ac804689c3002c00482f4893b309c3774459893a0be20b0c161008d114e2da88f4844b089446e44178e86137439c4409875e2884385433f88862af422f862110320cfc23e43a3811616521b8c18506e10a0e27082ff0cce0a0c1e94279845a011a09ec55b04f204f21c6c53316cd0d5622387ba85130a24023413d8a6a04f202bc0570c9e1a22185cc270db507fe10181c503fe1322180c297008d0a764878664850b027455541e985d61e2418541c38b56173c2e8877c820f041c61882d6820f021c24585b509ba0cbc626890b020e0b5c168821903d20a84043832f065a073c0e1845f03f21c240228627109107e61fc881883870a8410c820d010e0cbc14e81f909d21f343a486b11986070a0fcc2a10916041c04384a3065e1eb442982a703861e143e5862d104e07e439f41c383861d7c22189170b85070e19683f9050a0f0c0e1881908e2328a142c9170ef5070e1e183f9039e128c514824b1032116c05a808d07d211042378a63082e2e5c14281c30b110a7625187090e260fe41e18853054e1c4437d84430c5a174c1c641e9865a0a8437086d70dd605e41e1881908be07a437a86db0f5a07e60a4869283d309b412288d516d607a20bcc3f90dd5046629085290d0d041e26e882c810f2954481821101fe16d426e890b03f20c0417e82eb0916041c08c88c901ce038c235833113be12f404389ab0a421a1c3538b00810f04dc0eb81790e82034c3308087011213f434341078b6a1374245829d020e0e8a08cc48b09ba16d462681f905d6240c10882190c86198c07f890b02320bf41aa87a28233122c26e85b5189a240c10c82110c8e1a7c07f890b03f2277c25f8331023211ac301845887470cc425e43558a4226ac09b8178853b17bc236411983f20b44083c5b509ba0e8c1aa848b189a155c33181070d5a180c300846908d6101c19885a313be046414e41078b6a13742458453020e11a42358409080e0cc42d1811913bd155e35487ad0aad0e8e5bd83a30bdf1014235410781ce17bc23540f381e6041c32945ef86620a720fcc0ff0bdd01b60fc806c8bdf122c26e84a50952076416b41f583ea05e22c0c5290a42137417f8a070dcd12b62af8bf287c722742f3885f0b36051c12a43e197de0eda0d7c1af0ee21c5c2fa85ef0bee1604057826304be1c7443d8a7107c60f84256458187860fb418e8a73023906be2f785f7018a1ccc0d784a30b02091448f83c30ece0fb42d884dd13c916060968a83196106be06287330bde023413080af04c6097c38e8a2d0c5a1bc436f80f90842134c07c84a30ec6011c05d8031035e1bf46588bc703ba239c01989710a5220320d7c17d035e16040d44717818a1cca38ac15511551bde5e386f88de3127440d46d9883a1fd235cc43110d51a7618a80af07d51a5e317844312ea20aa337c07110dd170e1e183f907d1141631385c28a070ffc3f144fd8a0a140a008c307002e004405d44ef984e01d222ac21b0bda2cc457289ae849f126412785b0877f125421184b4857f) (q (ReplayFast.packedGroup 6 0x2e7c14f45f58a4e096a2cacc270091164e2fe8b390b2a1d4a2c7c6f3184e1f2a0fac6e5184e1e82044c0890ca9069e31989c1141501be0a18139029a122c269801d189a08fc0d3863b0cd21aa433081f5059e0b4458b806f161107d658081f5097d011e2ea8046893b13cc5d14097877a025c1ea4305851a0a4c3a5413d827a1f1a051c305014507fe62c85af0b4e0bdc06e896e827b12743b84047827a011a0e7c1cf03fd06be0e781ae8af7233c023457198fa011a2b4c9f7008d064e0c980468abb2fe4023415d82ba011a2a6ca77008d01160e780448723073c1c840c98192011a0a8c151008d152e342804686230c440234545915e011a2a1c1cf197506fe0df80468a7328240234535839e32c2110c221008d145e29c804688cb119402344e78a96011a261c893008d057e0af8046895b2e6402344a191a6011a240ca97008d05ae0b580468407073c10142238446011a22bc867008d01760e7805c838307040234415839e15320b8c1cf02e107160e781c48393073c0e441e783ce011a0e5c1cf0395102629a80468803151402343f38a86011a0f2c1e5008d0a46148804682af055c023416d82da011a115c22b008d00e601c8958833700fc089819b03b2179a1bbc14f06ed0f9e295885f053d0eb611e87c4851b0a3402341bf893e06fa1bac0490de50d6617682f109810a4e149804685a70ebc278858c853714ec2d54299806a1cfa14bc77f008d0966316816988860f0c204405980ca1b7a024c0490dbe0a2c36e81690dde01643758295052e1b6c02380ab04b105a602486df0c5e016403b853b143e05a41d1829b065a08cc279858d07061004224416980921b7c14a86db00b21bac055807702d209ce17d883c82d313c4317853b05161b7425885ad05a609bc1198c930a2104d62fe80a080cf31e436d405980921b7c14d80490dbe0a2c36e8295052e1b6c023805919861bba02cc0490dbe0a5436d826f046603142798a1f16220d8c49a86e28093019437a81350dba0b0403386db0b9a01dc31086190ab601243778a1f06c60a62024c0650dea0b0430c854f024e092c164816900b2134c24586e5097e05cc5758273044e1ba427b88bd025a012209ac0670db601dc09a8299963e1baa09ac0670db608ec03286f50b9a01dc35a86e101fe0b4412b82a1014e025409a80470c42150c30c8b390b2a156c194406780ce1b5c33188b700ed019e122826d1836019437a826304da18841ac82990c42292403386e486b3173430c824516ca237430d855b00d2235423083f306522d5c2d8854110021282112c45b0901087e10f82248237116c64840ed875e13ac08d40778c5a069437a80ed0dbe01dc14a86db052e011c50f86ef0516330c36e4331935a087a03bc1a50dea03b436f807705370a2c16986dc80ef01dc29981a50dea03b436f862d04660e5437280770a66110c37584450836069437a80ed0dbe0a2c14a86dd0db62cf4475829b092e1bba14dc2950db62cf437286eb11d60b4c377822d89e617120d2c359034a1504299832908ba08b4316847d0b9a27ec377805907fa1b92116c5410a660ca422e85cd0c5a1b1a0d2c62d10b1043e16b820d0c0103ce26980870292006203bc43d06e9019e15d86df05821c1c02c86ef008e01dc379853b00ce0a6c33585f480cf019c14d407785761b7c16086dd0e0e0a8402c86ef021e0ed444f85c1054217a44e3841b0dae259c2414059834a0164379807701e608b436f8087008e150c2e6861b0c32113c2ad84610652165441486ea834b01643798077045a1dac36f405980ee0164087c2c1021d016603b80f30662149c0238059021f249436e405980ee05a407984d9065e122c25185d904962dc430d854f0ac6156c25f817304d201a4230822306520eb462d805909f209bc0d2810f01050cc626c848b094a1fc436e85d916e2186c2a7844f0bde0cc420a407787ce1bcc03b89f10bb21b74261807713e217542eb8329075616e41f386f30bd2179c293804718fe106c23e843702f10e7622f848480ef0f9c379816901e6136419782c10dba17042f3851d08ae1b6c38383b5094617a42f3841b0a4e011c1118c7d0c22153c30a84f9073a1c64241826d00ee308a22bc3e70de603cc26c86b50dc2204c2bd43e787ce08b436f85cd01e6150c2998541008e0ca422e843d0c2e15c424180e9020d107e1e380c719490f9e64d8359887a1114282832880cf1734439853b0532110c21e844500ce0ca2116c62514ae08b42308328845b150414a85950db62cf41168873052e1bbc023828b0dba096611d8258845b15042ca82950db62cf41c1854105160a5c36e804704760b4c119858d09e6096437740f38abe049c36e83590de603cc2d285d50bae225419486d707121bbc1168545008e138c5db422d8dae17542eb832907ce1b7c271822d176e011a116c22d0b1224941d543e786da1b5c2e086b50dc2179c28f8527008e28bc2f48c7d07562b8422b855c8713108c086c53d021903ce09386dd06b21bcc2e088410ad2205c36f8a85054217042af86b50dc22b6425686d70846179c16886ef0a4a147c293804718fa28bc2f483b501e6107c3434359824e1b742af85cd168e0d6436f4375888a0ca21acc55f141a0d64299837486b31e9c15085cd15b212b436b84230dde271c51b804705321b6a0b4c01d0b66) (ReplayFast.packedGroup 6 0x1adc37f86d718d603dc48082d715de2b9410c82a106a22a240504605855606822c9c89101410d46411852b111509661a882590dae18144804259834e1c242c983510c4a110c3168a1f0e1a198c12c87030dae03dc08346258b26069c1fc87088c0b280c15087a701410d4638885930dae03dc48b83508b27164c30287108b272f0405086630b261c343128703010e1dac3d346258b9a03fc35b832f1206086410886211516295432382a10d1e186c2278b488b272f0405080ff034e1c2431088730a76043c2ad85928c470f0c4e5460598d61b5a2c0c3130a060a5a1a8c1a70e1208de4c285c2834f160437e8295050e1c4437d8997034e117c315826b057629a430e820700d208dc4fa41a7954a028203cc3fd0c660ebc1a884cf0d2201e40d3858b0e46081c64a4581984e1b5a00ac5810029068e0d180a08beb05242fa460181562aaa0efc26f03bd0df621c837c8bd7023447d40ed87fe03b440240a181421bd2274ca371541124e27b8a5280832244020832c88ab18bc2d543e7888219621f2c8df132a096a1f1cbe10fa50e96082810e867f22441fc833f06590e3e25384a5029604dc31b43798926276a1b9c7f715b50d5e0b7838e863718842d542b58a7e1ee2152c0af0cbe2daa14dc459098d087e29487f483bf087c1b8412f84560e52001c48b173a1e0c50d89bd048205d409983bb11de0de447c80030a5e0d5c35140e58bd222042f685bd0fe60952050c0a101f203943f080a1025e1f6c0ef871309be03dc3bb829b0e92050c56b87fb0a4e193a14dc0a101ca1f8409781df0e2603dc3bb87db0536106c26f8293054704fc29388c48537028409781df0e2603dc3bb86330fb6137c074829b0f9a20ac3d5803f041d0a6e05080e50fc204bc0ef871301ee1ddc31987db01d21e6436a8437050624220efc0a103be03dc3bb41df846618cc2748749014203a413782e7056a2452097c1df0f9a181414d8777025e1c4c119826f0cd61c8c4ec8370825f0284074812f03be1f3430287ab05361ddc319803f09c6083a14dc0f701410a5e0ac8296843b0fe462c420f87f2196424382fb17ed077e07287e1013e077c10e899b0e91077e61387770c6604bc05080e9121104be05080f70eee04bc3a481df0f9a083c10ec4e913fe1c4a107c20f03be1f3407287e1014203dc3bb86330f560b4c28e809f11fd083e05080f7099e1dda0efc0a101ee1ddc0978749129e125c29881df096e0f943e941df82de292a097c0e50fc226243e6894f013a243c12e8761025a0a2424e867681cb03943e6892b0e2613a43a480a101ee0f8c3bb40e5814203e407b862306361ddc074844306020a6c41582950fb61eac3128748814308743a480a10caa04bc07281df085a11b41b985ec825f08743a480a10cc61f842de892303bd039610e81df01ca04bc3a4879909d21c4c51180b9007e21bc35c412f843a1d24050865481cb077c0728ae70fc10396050821d0cc61d22050c21d0e9213a438982a30fc2077c21886b9158e2b9457785ed06e6028410b820f03b622fc07280d68143077c15187e1043a1d242748713086217a42cc89e90f9a17b435c837315de1e6457286390d16147405087db0daa0a9426d812f0f560e942788313007204b425c412f91c630ac047812e854b1ee418c812d18561eaa151c21d0e92077c2748713116e244a050c21d0e920a9410e87490546149c3f081df122e1eac274871312561f3409f80a0859b023c05a40a187860fec43183eb01420bec42542a3843a1d24274871305461f8449587cd178e04fc26f82a5059a0f142e88940859b1eac10e874909d21c4c49587cd0142077a152c4e9155a1c4a151c4e918be1c4a0efc21d0e9213a4389845512161ddc0ef82870ec1077e10e874909d21c4c0ef87e108aa0f9c2e086010fb6149c2f5841b09be04fc25581e385f619620efc455043a1d241f384e90e261e6436a862d06360a3c14d85ab0ec20a543ed851d0a8214cc3bb813f1716100c10a82cd13aa078c0ef82a50546194c02a81b90d0d115610e874908aa195633187e088ab08743a482930eee08743a484e90e260b5c1098a8115ca18043ed8b3108aa28cc14687608c030f9c10e874909d21c4c30287ae88ab1e6436a8455087222fa1f3ca0f0f99087610e8ad1043a02741f188f30eed0f8e487828b0ec1096e1f18aef10be0f9c3d8421d843a1f34613877704b61c4c45c89a90276193a12dc21d0f9a096c6138777014a180212dc21d0f9a309c3bb8233014a19a4279821d0f9a309c3bb82330c6602943d583af0246162c28e853b0a621f8432a84e5040e096c0968b1c8cab1eac10e87cd184e00dc3bb460b8756269a10ec09d0cc21ddc32a821d0fb6182c3d58bbd0e2608cc3344677977a1c4a335c23309e609bc0108a0a8cd3097409688e301761c4c018826f192d198632a87990daa0b5c450821904220b4433086d50565198604e8c808cab182c3d586d50caa1ddc16b82d1013a185232ac09d1012193e14487608c4b330c358876105161f8230ac1ed11c602ec640803b00c1087655884a3029208743bb861185120a7210ec7990daa237c58586690292050c16b82d103da087403589208c170f2400e87990daa0cbc30287db066e134c24588df0032050c09c814d0c15181627889568c031f6c14e8aab05110a7e46f8a670f82))) (q (q (ReplayFast.packedGroup 6 0x13bc3b385cf00fe05a439980ab10c105a6014841b00a20b843b386bf0ec6005433140a380a200a43168a1f0a76125421184450886278417085c480a3069405080290c5a014450f844313c2028c0b480ad12e61b2c3c287df0e1213cc24e893502aa0d9a0b4c62d143e110c20d876d124e1cca051c0510c5a022c0148a1f13c2125c221841b006a01dc12285b107721402028c62d034e01441ff816880a3098c3168663034e0ebc0d280a1005216cc2f0807f006a13bc3b186bf050201444f081fd0bf613dc3c385b9008214d403b84d3111a148420f80a280a30694050862d006a13bc03f81a5014218b42e787870bf6106c27d86bf0ec6198c0288076819f052c21240518b66027c067840d07b6140418185a10d1207cc028864684c7098c299862d0052069c1af81c30c5a0b4c097829105390b4e0d280a100fe048439f8b3d1555098e0d383af034a0284014862d0efa15040fe84f704c601fc14e829102421db439f828500e90486050807f09de0484399429d834a028403f862d01a213bc3a58733146e1bf2131c6cd0b55087e1fc88cc834f18b401481a5034e1df42a083ab03fa13e42a0862d13c20eac131821f07e2120a10fc62d034a087a131c3ab0a8206944f0862d0e76087e11388f70215069e0d280a10c5a0d7c29985cf038608b427787670bf6106c10f81a6845b1db401a873f0d961e140078074843f027c03b412182920f8a03fc77109de1f1a014c0290c5a01fc10f84d30e1e048448c84cf05a5087e014807f043e1344316822d052a0c04187891d12ee29d41708390845b01fc014821f0c5a08b4386805f176108b603f8029043e18b426f84dd00be1c0a10fc4d10c5a110c50f81210d2e2ec438184dd0e19048626984db0e1901fe014862d00fe110c50f812109b2134c48c82630f490486316807f0886287c119802909a2215434b81210b1a11541d585a7052a00245aa80b1064104862a081210c7d01fe014807f10aa087c2a0863f0016002417984dd0d221a5210fc07f10aa08cc01484d10c5a098c2c6897707561acc090c4dd12b501fe119802909a218b426c84d31232098c2c687a5075608b44ad40298c5a01fc29985cf08aa0a2c03b802904c608b414e84550c5a098c14a82990e721d0c04f88eb08360e741378511076a042424183f1090d00a60d280a100ee00a4180828b0b6614cc2e784550c5a0a5427d85e10796121437c82990e6a1aec39885c7083e048409f80a2824318b429982950e8620d424b82d3161e12c416f82d902422eb2051c48b178e028c0018a9f043d1216242807687970f2c242cb3d121e2ef437d43cb8df20a644ff873886b704fc4f1402986020a2c29985cf08aa18b414a835f10aa0b84014829d0df20a6439c8743013e0b9609f89dc85c318b4170417182e229b2078ca3d08f603c2116c53306be125c11642e1875e13ac172426384660e52114c48d0a42129a03fc1a5014218b42d9822904c601fc1ad83010796287c145829505be0b844e887430e6a1aec398836d07561cec09f85c70906162403b844f0a9e183c01c81dd055a0abc3d1841f07f21cfa20fc09f08190f2e222879c86b70c04131813b07960d6c1f1c8b900ed0d6e316835b143e0a2c33243cb9182098a1adc44311ad01fe13182290c5a0d6c22283ab143e0a2c03b829d034a02843168a1f052a0a2c1ce83010b661d0c39885c707960a8416c82db00fe16221e5c13f0c5a09a40b98197041a16241038a0a86b7098c316835b143e0c04359828b052a04fc4e187fb13a10d6e22188d7083601dc14a893d13a1098e14a8229034a18b4131844507560d6c37c82330b1a162427684bb09ca081c4f9839d8b5217ea1adc263088a0a2c3168a1f053a01da131c9d100ee0a2c48789c2845308a42a0800900160bd417c863f07e614744eb8a15027e0a544d08255071908a62a0863f07e6147444681490f39069622f81a504c618b4242864910e9069611485410a0a069421e844311ae106c2e6893d13da2742114c26306b608a41ce4351921e1bea114c1a506b618b41318229147a26d41a882950b9a0c6c282844511ae274450a839b04660e5456c86b312b6278c487814905122a821adc5cd06b6098a1a8c2630b9a0d441adc3b50d9229ea1a8c1a504c60a542e6831b0a0a18b41148a3d136a0e7422288d713a2027c12e813b060108a6114898c867f1bf4613870884c7117c2e68a7b067e0b04316850504c6216420f8280867f0cfc6138076867f17343168a6505820cfc0684263887a1114500425983ea1d9a0d3c8eb0ee101e63998bb50ee9010612c86fd04d60d4431282590dfa0a1c37d82950e220a4c0d38709008218e414a831307c602bc131864d06b501061a880410142096437e82950e220a4c0d3870900f2214c3864079862613c403c4351808202842d9862504b21bf414386fb052a1c442e08293034e1c241a8864f07960cb442985e90e1a106c12280a1050e0a541e185c318b207e41318b6d089e116c26785df125e146415081871415193e12c826b0df90f2e02080a104b21bf414386fb052a1c4414987f110a6147438683cb0f7118e6657870c8083096437e8625050e1bec14a8711034e1c2449286fd0c52117c282804114ca1cac3df4625834e1c241fc835184b21bf414a8711050e249437d425984b21bec1478711051a) (ReplayFast.packedGroup 6 0x168432283d7144a0c22246c4df02862b5a242c0f30332028223cc39300ea1092235c36b0949118e0d280a088c3069403a839308690dde5988b2f0f6a234448d813906ed117e204857088bb0f8c21242c78bfa0b1a222c5fd08c510f62fe84e48143185c05044358c360282212c6190141103630e80a0880f18ac05044058aca02821f8c56701410b0e16180a0857b0af405042c5858a028215bc2b701410aee15d80a087c7158c05043e18ab602821e5c62901410ece2eb80a0874b175405043938bb20282087c10f00510e262d9865c86fb09344b1437b989a196a16ec3a500510b5616e82d4835f0f240d743738846176a16fc5c905bd0dae175880c86cf12541c4433185760cc21acc26d0fcd08d611a84928197125406541238466048a1a9c4f308690d0e24b876e864302bc283431b845614e2187c2351925049e2e7812685e302bc5c942cf8a662292160c24511c90a7e2778004815b02b40024253800a1db20e0c5890b06089c27c41278a6e28d2077c727009103963fe883681ab1174050400f80920fcc148885706360284487874d0d7a003a068c005184e026403b4095814e02543fa405381aa036c02980c2808f0d7c3904045800a01140234099800a01142ca858e808f309c3794045800a10a4613894b05d61ad461380990db5001602380050f0a1b2c022870901de034413a828d0e7e0a443e58ae715c210c407f890314aa03942f6821306fa038c15940d181a2011a080c621014103be02287090aea011a022c047008a03460688757000a02844928100808b011c022820d0b6d0116077804509e600140508047024e1bac0e08c6b0f95070629e8621128a21ca077c00501420b042ec8045092e14c42ad851b1306070431080ee824f0014050804703c2049c31087cb01de0a340d6c6eb16521cfa0ccc4610141049e00280a105822f92023c0050142011c2ec82c114f5011e0028047014103ee1c980a081e7157c05040478c4e0342022c0470f8e011438480f301f6317c3e540fb800a028431087a705820342079c7c7008e0114384813f000a028436580fb01e6285c14c81018c421f2a022c0470f8e001405086cb0dd60114014862105320344079812681f7011c3e38005014200a431387cb10260a62077c005014201143754047808e1baa02bcae516622e7c02b4047800a028402387cb0c420a44068407585820282023c7c7008e0a6400280a118d6189a002c0ef01f61f1c03a8047000a03bc2fc80fb80ca1b2c3c2800f01de16ec3c286cb02021c2407d85e70bd20dec3f7800581de0664002410181de1cfc2dd84f302ca179c28e84b9183a21da077c0650f0a1b2c007873f0f9628e415380ef100e0192077c7cb04ea220c06840058eae0a9c2e385e9083603bc44f800481df01943ab82a70f0a1b2c16880fb020203bc03082ce83330a3439f417f8c4e028208ac7970a5a16fc35085e90ffa101c08a406f8a060ffc18983af09e20f0c6018899036e1382023c01d0bc2309c03782ed0d820bac17883530f0a011c403810505ae08340f68b2302fe1de426e861511122c342528253181a28742f1879282ff0bc4175801d07f6053c269884b186a0d642528c75025a153c0b9851d0dfe13dc2c381ad073e0d0c562846a829f0fec275861f0656113c23580b9073e25b2037c047020a293414f406b82fe0282023cb23008e1b0404e825d028603dc48082d7017632040f6806b00c1011e4868047156100ae015802d0331011e2cd85e7110208f45988b2311be050c0a6825313f2299c0a78403080a011c05080fb147e0dcc3d640478b36179c0a1851d16622c8c2fe862700de157c2a68047044616241d58a1480ff01fc3e3830f0eb60a2c55287d8861f08ec5dd825685c30f842c142df8a42142216ac72305b20ed42c642d387fa116c006429d87662ff213ec49902b6213213dc43f057d098e31980ec838f15840e384fc845b042449c421f902e1ee2105c31311321b441c883c510fa14743f881fb0e6105c624a87470e7218bc318853b14ea287c1808317137605c2040c0810965017e319833700bd07f61e285d1120d07ee1258c60839700a43d441c382fa2b220dcc26f0a2106de22088b2834f163c3ba41a588be0282028c1cb041500a6028828b005210f41e385d108b6323a0b4c11b0169048622d8a428237027c04e873e82171bdc3a140bd8486090400d87fc8147171c20181b70c12113c1b580bd04f6264413e8243094a06e43de407d8e72041c3a14051805210f422d85d100a206943168a1f0bf614741f9875507fa02841fc807f00fa05242f989370ecd01f64b9873280a300a421e85d1051e046a014c051024200a403e810a80a318b401482d50146110c2d585a7043e0144316802905aa028c0e183ab0b1a110c2c484c50b56174c1ce865704d209842e141218c5a00a416a80a30886070c1d58478814706940508029014601fc31681690efa2784090803509de01dc31680290cc60eac0518051013e07ec3b384dd05fe069c29a88ee83f718b41d5805109d6160c2c6856107fa0eac3b4873a824318b401481a50142028c11680290146069405084ef0c5a05a43be83ab00a2048437e81a789da089c2c641218052028c0d280a109de1ccc03f81430242097412a829103f505a631685cf0bf6069405080290c5a028c02882e1045a)) (q (ReplayFast.packedGroup 6 0x68c2988083039e0a660d2840d05761df20e7c083081e104c1954083834600a403a80f3065a020c0e7853107160a642c981e0853305fc2078413087602c41294083837a020c3a341cf80ea14741e4898711fe046c36d41a38a3a106c014829b055a068c3e381cf00ea261c3a141cf8716068c0c881ce834705fc1c5829909a2313c26e8bb101e602ac0d18702853305fc1c5829905f2118c14d82990d8a1de4014841b0a3a0ab41c5850b00ea03cc4ad87391356100c0a6837685f30ecc1d2895a853300a420d851d05360ab40bf851d05f20bfc14c825305fa129c0a48569081e104c05842fd8a3a106c56142f98a3a106c56a42ad8f521f643e584dd05fe1faa14dc43b07160a6c20484e10b250a6e014838b0536105212fc32d0b25074e15b8434836718cc23982ad1479020e20d843b124e1f2a025c633075e01d402584f10a91012e004838b00520a4c2a1844c801301d4025826b0011012e1d786330a9100261ff83af0c6615f4004800d05720f0c041400987fe01bc21d807506960ebc1c581b30812221400484e100960d220d9c02907521052041c0d907fe1a74037838b00ea00a42398293082a0174287850d075e18cc267858b0106097c2d840838c660ffc1d784cf05ce0fac1a280830e45036628e841b130200a420d82f90c6609440d9829908760e8c1c5851d0de61b4c3ca81bd0fb21ea45318711095a313c24589ab003613ec09b82870ebe129417e80c304e204b420d8a83062a023415080d903a609da1d1c51d0d8606f43ec8bc7095906ce03a8029074606cc28e841b13021bcc3d48419813e232c38841b38c6609c411984f302ca327441781b287470be428e841b005226041d187d885f30e2c01482f9083211461b4844c88331064211838b00521054149441984d618cc03a85490c6615fc23d83b514fd0be617c83a98a1a143c08e42f9887601d41c580290012138400582f90526105421184c680eb0ea41358074878f203c21a43a980520f1c1d481a70823106c28e85ec86ff0164613837e87530ea41048207144d0ea620c850b00520e2c1d48415078e11342088413087a1a9a20cc57305710f1e2858029071615cc28e841b0876298c3be898105710ea61498074874713543d440758052142c2b7838b0a3a106c3be840f082610ec1d18775130210d403a8cbe874717b42c7437f93021dd21a7c2bd00d10d2e27b83af0c6620ca0d1c4ed014211bc1d440a382fe02ac0d180a2865705fc05041b38b1606cc1da804c864713b40c281aa862b08cc31981b108ee0b9c08484730ffe0cb45c081b8857318cc15d82e7141611cc156c3e308190a6e0bf850f0a16118a0e7c17f08c506461d983a50d6505c639182b905b20ed421e858a81630aec21a40ab8b4a0ecc1d280a389c2131a03fc62f007a2174079807385761092028c6d712a21b6a01ec62f007a13ac145830100e621a402884eb0e8a01fc00484e1053501fe24d81cf059d01460398301051600f43178369099e0fb4034818b0e8a0ae402840738ab2028c14a803d00e6150403f83fb16aa218c44d8315016101fe01e8037052a01cc2f885410ab2153c0518365051602ac1e3807f018e106422781710e62171c2484171967a202455040738ac200f4275862f00e502ae4e18a150d6628dc4e840a3807a00a4051843f0269028e3178029032200a401e8295055a18c417d832f0bc202ac0518170815702ac41e42ad805218bc156819183220a62156c29500fe106c18082ad052a1b6c0148295007a0cac20d84eb01f2046c41e846d05f60e7c502834a855b05244bd804880ff01fc3a14217868e0c8c1a740a3806e00f2039c29d00d100f601483a3092616cc317849905160c0414a87310e72105c35d87350e86171c051838d142212ec37c81dd099e1314228837f0c0e0ab42e580550f4600f410b807286ff04fc39a80290c5e153c2c4839f00aa2a7461586da80ab14a4217805505fa0dfa262c5b309222e9c55385548977171c27682330b0a153c30382a1036112ce1458aa0893300a404585570a76108c48e855905c10e8e24984b300521264317829907460a544788742896718bc14c809f198d126624c82950e7112660148b2b0dc9124e0148b2b00910fb62758a52814710fc2e8862f05161cc40148301017e16cc2fd851d06ca1d0c20187350d761ce420b80a305420ab40d886f9027e07744ea84ab05fa1e8a0d8c26f046606c21b2c62f143d0d7621f83c508060d7439c83650e86105c4d881fb0912040e39a86bb07f21b6c082880705560aa405a8103011a194c1f68119158112361e281fa86cb128c014809901fe242c37c88fd0db612341b2816709460c744e784b8849f0584273851713a20f142ee8465063a093c179448d984e00140aa817d134a126425a8b53156a0f145b64205849a309c00283c3000e11643938151104a04a64298746824b04a408f812504d208141634309849a05f4003826d051a06a4134804d047f018c16341eb80521dd20a0c4eb0f2104c636f81410ee2137c0a1813103d622e412941eb8d7e0f2400c413182821dc40a184df0dbe1d8c35f8255007e04c42cf823f18aa044c5c681eb1475050636f830902820c6455f43d7921e1d2a0a0c4a30dbe1d8c35f8253014a04c446581408613147424687710a7e1f5c36f414191be029445c89cd0282) (ReplayFast.packedGroup 6 0x6a4221896b0fb106a607f86ef03c231ac3ec8065087e111c359885d078616c428985f70405043e162826881fb03f4357810f04da2a0c04682a50dde05f407b822b140a06a20dac6af04da2a0c152817d044103f607e828d0eb503f637780fd18d6043c1fc870d046e06d420d8a030bd6069453e85530f4906d642780fc821f0b2409e40fd8cc61f6205fc3c513a1005e1b4835f0896106c27d810f060201fc145873105520a6c1b4835f0896043c03f844905161cc415482a706020f2420d84fb065e1d0c09f86bb0e6a320c05f8bc7109614a400b80fd036a192a00bc42100a6005c1b542a986d20d7c225810f0b9e18bc15442a786d20d7c224844b0a66125c638810f0c5e0a2c39883010b9e13ec15382a985760f8421242a780fe106c14dc29b01f21b6a14dc7390d761cd42368469036a172a087c36906be112c2998449083613ec35d87350e6603fc14d849718e21ce42718b7b08da11a41d0810f020210842e588230d01043e20d84690a6613ec24c810f06f20f8214dc36906be112c29985e10e6603fc03283e1021d0a661ee831d133e2faa124c0f3069e02ac09a424785421bcc2c78727048e1d1a078c9ab01e2212a123c26d05e22d2a10bc6af04da2a0c46a82a482d713c4189816a80ab0e8402a41e1848a0782101c80f0849080612482470b520714101820108490786393824b0e62078410b8a030201085e0f0821707e61c9c12587310592309c129839d05ba111c21f8a0304730f843be421784960b244224209864e17ba0f0c72716ba092c39387470e6224941648c2704a616bc39387470e6217042f4841b07f20e620cec0f3084905ee01f89b8826b03cc1e5842482330aec20382e682072cac37940a984760f343af406581520194038c7470e4e1bca032c0a9053e019403884170e8600a4081829117821cc2081c739005203fc21083c30592242c0438bc10df21cc42e9835d04961d6440d877d09121164223810307310196032802880e30b24393805880cb0a7c05480650e4e04143a1807101c329ac39840718e4e1aec39a8291020a0b24070841b088e10fc23681350efa10844818a5502f613ec03885291045038648b891e815302a407082c90052201c02c410794aa00a2070c0e10152041c14782a70ea21bec2ff8064820f038405482a70542198c136824511ba0a3c3a8875b162a041a070c0a9053e0384014819d0cc609b4032828f020a295415482ab054e1d6c35e874d05ae083410c84f7019e194c21082a502322534541419d8052065e13682450ed62372070c0a900ca198c4108040815302a438886f301b303dc501890b12fd004600884ab095213fc29740a981c2065c3d487d901b20a9c05482cb020e25fa06cc0d905a1065e14f818f01b20b5c1068c2d05e2050627b80cf0e6d03c62948010819f054c61f40a985420b0203ac02900ea02a43e583c3088210ec0a08a630a2a144c06789070e8d01d601486f300ea1c4409f84df0c66128c02587a909f20d6c01f87cb088210ec53187d7033a1d1c106826b01e20b5417341418c66012c1d78780819f00a437987d70e2102a601483c901520d7c22840a987920ebc03a848b0052134c25180cf0c021d1c054854f0bde0c941fe814109ee15dc388813f13ce08543ba826b057105064af82168153106c02580cf005201d4269809702fe0ebc3ca86d30b06162427b820d0e2204fc5e380a903ba065c29481750fea29e464340cf87920ebc03a84a30052012c14f87750c66128c1e4829f0eea18043a3878109460f2414f8775087a081c1048c9480eb00a425187950da6106c03a87cb019e03cc14f8775002a017c3d440cf805201d43e584a30f2a1b4c025841b03c20a7c3ba863302821ea415684dd05fe0f4c1ed83bb077a033c1e741e1805201d43e587950da6012c20d817f028200543d440758052110421d8a630ab2012c03a877503c21c4427683d883c300a402584410876298c2ac80750eea18cc0a087a9027e07841068589073e08e43f6817302261bca11cc7a9064a0cec37941e1827e00a43d48c2b0de501d601480750e220854070c2d701b303dc37940758052110421d875914c5012e20d80290a3a01d402581cf0da61e540de84ad0fb203640708775053e016407b833702f726ac16882d7026e052c15482ab0432075c32180d701b602143fe40e18096073c25680290716298c28580d906961c4422680090e8e1f5c37940d980520e2c02581cf14c6143428781bd0fb212b428e841b055a036401487a90eb22e2408e874681b300a428e804b039e06f43ec87a909ba12b403a85b30e2204fc5e389bd13de167c2cb88110e8e03643ba8215152a242c10d819701c205ea098c1310df9073e03a851d08362602041c5311812138400582f3068d012e03a851d083600a421d804b0c660dfc129404b887601d428e841b0052012c041837f13020364379893d0e8d012e21d80750a3a106c014804b010726043e54079847206e2025c0750a3a106c014837f00f21bcc4c4804b0db501e604f83af15f20b4a002cc27000901d60148083087601d4208858e80eb05fc0e78083081e10ec209802900ea02c403c4083839e01d42b9850b0ada020c1d7817f071600a4531895513a20ffc4c481e0839f05fc1c5846307660e9414c41b3858a10920d1ca3d057a06ca041c17f0716)))) (q (q (q (ReplayFast.packedGroup 6 0x16fc2de842d08d50656079883901ab31ac36d86b10dc90186008818f001a02cc06a885d032a198c1f98101046e122c07f84d30b6a0a442fd806708360b4416b8c4d151607b46098060836b22c43b28c48832b0354006866303170744399403b80761e8a06ac011031e03540ca8727184e094c0c587470d5e30b454186350549062e06a818b032b1bcc06a8011001a02cc0ca81bb0dc21ad437284f7027206d436d41bb831e22a428f8525086203fc4818a55102a2dec57381ed01ce19b20cac25302f6147c2928bcd0852281c07f890308da2b9c337417b9456094a06ac00d0eea015c36f877500a72ca4399401180221bf406a81ba8023004400680b303760b0c1e8813f10ba1afc3b18a2d0546094c447873301f21e1c16785fb08361f0c27d8195178e212c29480531906026c04780c30c6e035c0ed817a859f28b442e851d05022f1c24242a3945a1d8c35f813f09be21744388733013e18f421588ef0ece0c0c3c3822900a603cc3e882a3014206643be405381f2320c02942cb89be04fc04f88ef060610ac31e80f914c21074114869a858706ec008800d01660b0c3938c2704a6198c12dc85d07e6040407e825b0bf50b0e331888f0e650ae65568766854703cc275886884b7111c00bc01713a1084e00786da83770124008419590ba0b3c24d82011035004e42287c307c211e2008c013002204f637e80d58e4e010437c4011801a03543ba88b701aa004c3ba87270e8e003408287950da602cc019897f05ae2a045198a2f0c86191c32986750d4a00440998195196a18ea008c4df020a00cc613813d155a00442178c28827b137c5178a8b0ca6230c4d089bd094e04f431d40d5802603540c5cc6b001904f62c8859d018206ea06ac0b3002600342188b2909be1ccc1518057924a0c12009c6d70de61b7c00680b30dc21ad426f8bb7086203fc52a8ae50bca0b5c5708b9f04261e8c071887901ae004c02b400d801a217406a84070279003606a81190019019e5508730801b035420380b300ce00340d282bb016210341d983a514c601d41f183ab1015019e06a84070166003429380670576010437c8149034a10344d580f280cf02cc006852701aa101c15d81a5081a2f1c079400d80ce0354203800d04f206940c5840d07c6282c144826b06a21be20c5c2bb01a9003606a81a504f2035420380b1074a0ecc15d840d052602cc0c589d107c603cc20083ab147a163400683fd09f1062e1c984e880cf01dc03380d501661b5c15d825b0db609ac64a82b9147a135c0c542b9880e2ffa12dc6d7027e137c2938ad680cf1b5c05980d505261b6c0a1828900cd09261d2840508490886220873a83a713a439841a3875e06941fe847d034600320e7c39303a5035615380d483031ad4370813881ab096c06a414d81e613b42c5412f875e08841ca40d582fe092406a814d0166094c0f585f50e6604bc3b38bdf149104be21b8a130b321f9206ac1eb054e0352087c181021d03560bf8253029a02cc15c8767075e04bc0e784090802280406a8a42857310dc17f86df013e0f6a11bc0f30a8905360bf82370dae092419f413985061ed409c814d15ca2cc43fa809518890ab65728094846f0a9c11b42a980521d1a153c17f04910a6e3a686bd0f450a0e21c8c3c846f08dc12dc253184e02cc03b8437179607d41d7817f034a0ff400680e905a20a8421a85b90cf908de0f5817f01661b7c11b8253049306941fc872b022a1df421d8754847710043be4237886e027c0bf81a50ec61afc141876707fa1d8c35f82830ece0ebc0d9caf9001906a6399814315621b7a0d0c3f1036501de03b86f2822b0e941f08462814f0e4c161845c803b03fc218801d15ce246c2f4893b08da166c2de80a70742095412d81150bd902ce0d087d9035202cc3a18b290ddd080e1e584eb07da0e1412441a9840606843ec80b30e861e3436781a90ee21bbc04e89431236095c21c8427047608f43ad825d0c260a22101c20303521dc408cc26f02320aec203826f147a06044c7813c8443073c23e420381661d0c38682030fae1bba101c2030dde02cc308874284071dc40d4c0b303521d0a0d0c0b30e8606843b881a98e4e1bba0d0c0b30e860a2c3ad890f0ddd054e2a78072827b069405840fd8ba22c6a076c0d5016102ce05987d901fa0a543b840b38dde03f43b8826b01fa1dc40598633016603f43b88b3b079502ce09e80fd0ee20a1c3ad85c10166054c4a18aa50fe2106c3e3851d01da06343d28191807e0e1c107418d875e0ffc415847d05c6113c2c4854f092103b626d80ed1761054e059813d01fa1dc40a982a105b60e24391415381fa1dc43868233048a0b9c08481b8816704f407e877105763254059870d030228f408cc397023102ce09e818f02a6069407e87710576325412280b1081a064410383ab147a06341d88483000e099422080b282a703f43b882bb034a03cc206413d81fa1dc414389250eb503f6164813d0dde03f40d48153034a066463587d910ba246408085fa82a703f437780f70352054c2e18c6b0fb2217408083c682a727f437740fd8dde019463580f7040606a407e878d0d9e0f0c1fc85c318b202340a98a491362250c16b836d084e240464081a0840703f43868215103e1bba0d4c1a90876110435986ef03c2080c0c883c30b62144c53e84628407) (ReplayFast.packedGroup 6 0x2cc269848b094a212c2948521026e07540618276807b09c43198233013e13dc1988a0b05ce211c0748a04806701dc00ac00d16760054006801106ea03e402a8071148e0224019803d00ce2ab43d4406781f2053a019c0b3027e03e400685b30916134c62684210066212c175806681130a54388407180aa0dd407c800d00ca005405987630d7e14d437e80330842019c15c80f9029e094a033c4df03ba2f1c42585290d060dac08988e702ea2ba202ac37500220054006806700aa00f458180990f95015607c800d0b6602cc24584d3189a108414a87950f960a1c3af8a1100e201543d4407185e208cc138814080cf0dd40088015001a0194129877505e20f0c136828f0f0e019c16081850eb20d643e182270cae0b1c19184cd00c633041a0804c80cf1afc3b180f9001a16cc059848b1422108403380550ecd019e129826d078609141fd899904ca0fac09682fb12e10056033842b0166281c165801480cf0034059885306e9010e3ba81f100b1005604f80f90085004600680b3002a004401481288023004400a8077050a02ca00ac00d0166214c00a405580aa035c00685c701661a0c32080bd0b4607cc1e080890f46030460a40158166031c00680650e661d1c03f84d30e6a1b6c07c8421002a1be4085813f05960774019852910962ab41b540158166003403287330e8e01fc2d980f90842122c39a86bb0516019c2e38071002a015406a80d78aa20b7a06ac48b0d06190405e85a3011202d2038c00d00ca1ccc1378739117602cc00680650e661d1c03f84d30e6a26ac114807101e214a43c440c78022003405981490152040c3fd84b281532cac02c407184660034059807f09a600a431789ab13c608a428e85290e7210ac27b858d0b0a0e7c2a78467152617ba00cc853001900460068853016500360088019052600441e58071001a10c406380a9109e034e5638731089e073a063c0a900e22ca400640a980e202cc0c086da812f0f8c2c24071803200441498070810b126c20284c880e301c43a38103001901c600c83010021006600c80b318be021200cc0850032004403f86f3016604fc038807d0f520aec64a8173022500562158014810b01c404b804080e3021405980710152137c09f8cb30e8d02a604286f9012f006404b8010814f02ac0394097857606c2042c07101660064008809709be2cbc66180850ebd025e03880b3003200440a48097165e1c440548254812f03cc1e584d109ba021c2d280ab01f60e141198702810f03cc1e5807280fb03cc03e408587260adc09a407d899e080a038c01900fe004200cc011001a02cc00c807100fa135c36986f30f2a0214143875e810b03e40198bc70a4214a409f884b1906021455682cd0c6d01f6059807100320044006808700fa1c44138807d07960aec12288d5021e01a4053830f0a3a025a053c7a916fe00d404cc2f10e6d025e4a687fe810f01f4379407180320a540084019801a02cc00c807100fa1d1a038c813050a1bca00cc5b50166134c2458011001a18bc42e8019031e01c435d87350db6042c28e85290a4203e401980730a9e0f8425f8175010a1cfc1aa80fd13a10216215809f012e1b62038c0b3009204fc558401981660044038885d0c5e01cc05883e100321cfc1aa819913a1006600880b3001a01c436d80190c5e1be442e80b100d22dfc39c830f03320e32030c58501fa0182038c285009101861f089d08033217431782bd08b900460068071003202cc030801101321ccc042808701e613b40808227029a0e141db807b06b1021600880710166003403080190ece01f43ba8101014e147436f8b7f04a60264399885d0bf61f0c1f08085078616c424f82f11489029e03880b300c200643b3800d00fa1dd400886df16fe094c04c87330786040442e828f091613744d584a5025a0bec12289071506037424f87c3018e17ec55e87d50501026614286de810b16b4100851a803302cc03880610022003400c8085010f01f43ba408581e62174080819d046a0b14034407d8a4e22a200cc01100e202cc03086bf065e1b7c00c873300fa00440388bdf0ffd01f635f801904da1cca00cc4d3029222e400c4071810a00340388061002202cc03e8099010e065a04cc7a918d61b9203ec085001a02cc03080ff10ba040404c808700fa1b140fa86e505ae0b4428e83c903b217ec078841b0cea2a8a04cc10110ba0674150810680fb021c0fa83c900f9021600680b300e2018407f80110132021429381d0810b13dc0538253010a029c19780ff03760742053c3c902f6069a04cc4f7065e03fc42e81010b2a094c04c807d05ae147410680fd0bf616142238238813313dc042c0f3120a0a940ca407d81fe122c26985b513560b5c168814b03ae084410c807d083610bc62684a50bf60c1c17d85410a6619cc0da8651011a038c069407d8b6a134c24580ff05a226ac09b814b03ae035c06d8c4d1882038c04280e480e30184008800d016601f406a807080fb21740068099079202cc03080ff0022040407786db0d76207c4228211043209d408382a1033a021c24584d300fa0acc64080e7014e01a40478361061e14741c741d1848e0b420ddc4d30a4e285c2f385ed029616fc2de842d06d60f7a0cac3c307f611fc3b983ea81ab149c02283c901aa0cbc0ca848b09a6285c2f385ed0296)) (q (ReplayFast.packedGroup 6 0x14dc00140cd896a000a064c1550005031e0b38002818705bc00140c182b6000a05ec4f1000502e618b80028167151c00140a7863a000a04dc4b10005026625b8002812b12e40014093892e000a047c53f000502262798002810314ec001407582ca000a033c3130005016e4008002804f15840e4401984d616cc00184230b760df4445851d010100363a380270e661b6c0f0800d00061254211804700b6206a006c00d0e661b6c0f086bb10b6051c398896b00310036033800c804f009c3a34071880e0ecc07640278006019424a8423008e009c07983cb014d009e0018423092a011c36d86f90b7616cc03380710e7200fc271819b02e61f2426584c913a20c942a78403078a07ec19d83390c0e1cc4157836f004e0fd2038c00308461254023820a80cf000c21186db092a0c4429f82b50e721f74096803f09c60bec089833902e624ca032c1df0005016e1d983a513a101561888002807b000c24a842301e6011c055881a8077000c2118ba2804f000c2f38aef0a3a14ac01387dd0cf60bec1334033800618cc211853f04f2071c2c24019800612541fc8334801b000c29f80c90a961be2003c4a30007000c003800d0592019463580588007000c00c80491656001a00cc00d000e005659d81028007005439980030066198c3ba4015802a00cc00180188067001c59d800c80131c8c03481871929001e019800700761f2c3c286cb0166002409c873e801300cc00380090c6600d201dc015001100ce0048003052600cc552800c806701dc01980b310e20aa2019c009000600cc0148633075e1c440c9804b024212b2019c07701660aa430681ca80130034003829f03d600340038aa504a5001e1fc800d007625ac00480330076003402c80b3007a0154001828d1662001c50189010e9a1af44284007801200cc01d800d00b202cc01e805500ce07fc19b80b309160024019803b001a01642d9803d00aa000c18286bf0ec62b941418b310b76044400383ef07d20bec1dc89710b46051412187f4800f0024019803b001a01642d980b3007a01540018157000e122c57284df05062cc43b186870cf2222c28e828d00ce0cbc1228261064e2af42608223061a04940b981e704d208fc02d4067801200cc01d800d00b202cc01e805500060a34598828315ca019c5408a9514062404155829a80cf0034004803300b21d9c02fc7f90b85015600680b303521cd435d8946807700cc006806503d500ce0018293001202cc019803b001a16ec00186330512074c3f8896b0a3a063201dc0330076000c14986db001202cc00685bb0e6a1aec39c8055011e026c02f81d315ca213c1418b310fea0334099824104fe045c089405f80060a2202ac8cb001100ce01d8003052600ca01ec1430e0a0a0c12e825515ca2cc4175809d047a1ad404a403b800602cc004828909d100ce18087468013002436b813d000600f400486b70dfe02cc14981390df100260048055007a000c019833709ee0ebc197800d00b2000c115803b0e4e1cd400680b311162b9459882830a3a1a0c2c3867b0a9e082201dc0b30ec61afc09c87328013015401e80030456002401d800302ba13b40068059045602cc03383f9030a003400187330e6a216c398815112d6057c380403b8166134c00685b309160164626832d0b760fe41e18819089e11c4248892f174e154402f803b0e4e1d8c09c403b801a01642d980b30e661cd439c82ab09a6122c62680f7050602e4572803a80bf000c00686af06123162004c055007a00243ac805f07f208843be843b0449017e01e805500be003402c80b300cf1c9c3b186bf0271017e1fc80e900120614001815d09da003402c822b0b7602cc399806700be08144b5815f05e9002600685bb065a01c4006800307f20f0c11083f7089e116c248877d0a9e117c237800880e300341968003045616ec02f406781c21cca031c2a50e39017e001800d07f20f0c1fb844f08ea116c248854f0b12117c11d40558c66000c115800d007a16ec2d9805507fe0d2c4ae812e80ab00f40068003045616ec13780550bce1474196800d0b6618cc1fc83c307ee113c24886090a9e0a840e0847505cd015611584ed03620c8c0f282d4807b003403281eb00521bcc0148003052618443a340338d5e292200dc961088a0fda00cc2930e8d005600183008023113c2484009957a0e0439e40038166006400680b3002a01940f58011005218cc019800900ea1c4426f8003148e006c13181910f51006e0088015001a01940f58003148e02cc01480090e2204fc03a81e31095000e05980150052002438884df027e00cc3ca86d30072000c3d4803f05fe0b944b4833d0952024c1e78529074e123c50c868c8007000c00a800d00ca017c0f54003802a00a400487110166137c019800d0b660774333813f0f2a1b4c03281eb0022122c4d58529050e1d7c2e38003083e2a7c3fa4009802a00a4006806503d6004400d8a4700122c0c04c4009802a003403281eb0022006c5238009065a0f0c17882450c6600a41fc81f90372116c0848b6f0e6e08840be851914c5002600a802900220d2c09180090a86142c442865880370054008800d00ca07ac13880290466006c5b7832280370054006806503d600441388233006600a4143875f0f2a1b4c0598245007a1ea400d81b901660bfc0318a0b0542) (ReplayFast.packedGroup 6 0x1bcc3a3807d00421c4400087cb014a2d32006c037007a010c00082ef005e0034013897d0d69010e01e80010e7e0aec4cb8731072604d201bc001015a00dc0218252806f01c40008037004202143a380770f52011c3884085954a0084000873f0f421bac3848047967a232a01bc071010a1d1c03b80370e2213ac3eb8046810b00dc0008085167a2a9427580010e122ef4023408580021cfc21b89810a3a0212048c1850291021e4d486fa80430614276802104de01a40768b3e810b13ac0a7886d039a1c0405c809a80e32cec035c1030e8d01960d687ca807b051401e40478c660ebc13c808f0b1900f6035814f01e605fc08680aa806710ac0a78a2b1296147417d8145013500be07981450796023c13c8584805b0a243c540278f0a1b2c39f800d886600ec375400b818a07a2000c00b009202640058049029e01fc00080b301aa0242000c0010016061c08a400b800200343708795007a1cd4393876300ca1bfc02a81870a3a060c00686e1000200f439a87270ec6019437f80550296002c0e0816d05d100360008027001a00bc36f802d0dae051445b80a2805b0004016402f85760f2c0798145026a06a4055400d804e00340478136804f00340008727004e04c4016c0f302f5009e013800d04a2000415d8065005a01c4203824902120f9c1c8818e805b0194013800d000200b40508087030d00b601d802d0d6e04ec4a481130836041c3624027801a1c9c01381310002053c0c284ed03a6058404283b30199009e00680330017000404781870142053c0d880e7001616c41d283b3072604240a1887f0e9d002e1e282f701de06240ac81bf0015000600086e1008e022c01381d30dfe00bc39a812b00a900be017804680ab0bac17680a6808f000437080470e4e1d8c03286ff05d60bb402a80a7814e1de2023c0010f2a1b8439a888b0a3a050459d80c080030004024804701331c9c04581d300fe04c2023c001008e00a2048c77d078a07f404881e10e65011e0008049004e022c0e9807f005e1be41e88732805f022c1e181e4804f022c0e983f3004e1c9c0178455026100be01387270116074c0a783f3030e00bc0c983f3011610fc2238003156e02640da895a805f01fc37e40278cc6022c01380ef049a06240ac81bf017e1eda013c14f07e606c433187008003000401386f3029a0162013c001001a011c01387270eea01943888251029e00ba013c727029a04c40c280ed004d05360cf85bb029e05140e381df0136102c5d64047801a1c9c0008033032a04c2000c00d04a2053c00086f300b201940a68051091a0514023815f065105360a781370a3a100420487f10652123436e4137829e06c4073814f036205140ea809b025a05643fd82f70dba04dc2d84001801a1c9c0008b290ee90006006805504a20f240a78065029a0004388802f91821d7c0a28047091a057c1c881668003228c445802f00021adc36285230a562b9c0c080a6829b023c0a7814503aa026c0ac8bac81cf267c125809911b6039a02ac1870a3a015444586f280ab01540c3851d0e4e05340a7888b0e2223043af848d01e1053601b888b0ee904ae128806709d6052c0ab815d025a08bc1c84115820207a2050c3cb01e605140d480ab05c202840cc80f0810f1bcc393877501e20ecc04340c185d60bb40ad80750ef21bfc053c4e314dd028e0a7804701e605fc08a80a280772b9c1f24027833e0542006c00d004e030401e8775029e05140a6804703b600ec05380af05ee1c440f28b3514a21d7a060c0c1007902be136819680c702bc03140cd82121df420080988183033401dc14d028a09140a780c10312102c095803b02ce158424681c8819b2cec0a78145014e0bdc4a1841b0439030e1368040804f00340f6814f028a029c0a282450526053c143873701820624205812b0076009a053c0a7018603320edc14503b607ce065873683db00340f6803d848a00f20f6c0190019000e14c800283d3126400141e794e6000a0b5c16b0005020e041800283cb1a9c001401d86ca000a003c0070039078e127800283bf087c0014047808e000a0dbc1b70005077613d800280df01bc0014127824e000a0edc27d000507661cd800283af127400141d5856a000a0e9c6030005074630580028397188c00141c18b02000a0dec66b000505b60b6800282c3058400141bb912e000a0dac481000506c62ae800283530d9c001419d89ce000a0acc1590005065e1b880028197032c00141958986000a0c9c2bf000506465b68002831f0efc001418d8e2a000a048c0910005061e18c80028303001c0f4408b8116000a086c10d000505ee257800282eb13d4001416f800e210a0b3c83f000505961a9800282bf0dcc001415d8686000a0adc34d0005055e376800282ab0d5c0014151910e000a0a7c495000505362a5800282971b4400141498ad6000a0a3cb1100050516211800282870a5c00141418f72000a09fcc09000504f61908002827321dc0014137956a000a099cc9d000504be18d8002825308c4001412597d6000a091ca710005045e2328002822321ec001410f9572000a085c7b3000504265a98002820f1e6c00140fb978a000a078c1bd000503be250800281db1fa400140e79566000a072c9eb0005038e50f800281c3001c4e740dd915a000a06dc4570005035e298800281ab))) (q (q (ReplayFast.packedGroup 6 0x7e41fc839908b619c40f38016804702244a1841b00020024037832d078607e41fc85c30732116c66081e702cd0086004805918d6007e0048052803b00243b186bf00761cca008c0090e8e1c9c3ba400d80121ce43938766801300b40048023003e01dc00882950c66007452384190041002600f8633003a000400f8633002209ac149800d065a0f0c0fc83f908b606dc267802b00ba013c004802508e60b9a011c023005b007c20382bb002209ac0d2840d099e0f8c505402b802209ac09f813c804b007c39182d905b624e2011c023002209ac5528035003a00344a1841b1116147409e804f0013007c008829307860fe462c81b70012133c02e822c804718cc00fc023004a004415d800d00560a5437987a901f22ab400f80408057008c1e540258002004401182bb192a05cc00683cb003e1c3c49185b902a6114a00fc01104d600341198133027224a4173401d802209ac006807503ae03ec1198089026604e400e801f0b1601ec02640239676004414a86f30042004414a826b11d21c4407d8233026604e40be801f0e6d0086008800d052a1ea200ec043000100560148710802300740088015004600a408c8710803b003400a8011004200ac4c3801d00020cb43eb802c803b00040068987065a0a2400e8025005b164c375402b8002004400a800d00420cb439c86db004b00fc2c9811b016d008600a80110042009436b8001080e00341968593034a1c240e78086804b004400a81188043005400881190df1004600880210047005403b80230fae0aa2011c3010e8e01dc48782890ebd0086000800d0022009426d8021004604ec0c1825500560974291852b047a0ab2011c021002200540118001001a00942dd85b5065a18cc1448aa515ca222c016894302de05e44c986ea805b16ec01f809d164e238c20d80e90059009602a86e080470004010801109b616d400a800d0dca1de4011809d164e109c4458257190229840b7859f06f5008e000800d0b7616d41968609089e07e44ce87a08043000400884db0b76005400686bb0e721b6c01f86330042066c4a181770836008c5ed8025070e00b600084db041e322a012c2c904ea1a641584023800200342dd85b5065a182422781f9086e1cfa010c001002a0034196802105121cc2010c0010e6a16ec2da8aa5109e1fc4572873f02de20740fc401d8dca243c3a8401b81ea200a008c011002a00a400d801d0e221adc37f86d7164e02742138439008d007600a8633001a02240de800102e2035c16a40118036000400a8029001a0cb400e84d900421c4437f85bb130e250c4458ae50e1205bc1fc8011103100863198117025e0bec1cf833d006209bc06d401d8c6600343728703013a04bc12b83b500f1006e00a86f9011200a43a3800d037a222c28e82d4802f03240b34015802e0054317830101160074145804900e602c41f0840f0042006c00e8081004a07641c1844880430074040800d0e72274422383830e7e076431e86f88033042404a4017802a005c0108103079610c449189490bda16e400c851d016207642278b50802f003400a80230792005c0108019130e00b455b86f28047003400a8021005a01941e5802300322adc379892505121b72016c7a916521b92011c08f001a09bc0448161025e016c0ce83b680431d1c36d83cb124a034a00cc71116521b5a00ac01500e22c7c070862f0db6003439c81630c7a0e7c0ec86f8802f003413780890466058408b80db0356008c144804d0af60c7a00ac01500321baa00ac0150042005c180828b00a2006e487801a802f005401086f901160384317801d06aa03f400b4021804200960458089003a0774001803c8043022c04480e10c5e007401e80fd000500560108015001a1ce436d86f9007e15e436d402180421f2c36587850e7e1bac01d802c80430054044826f0466051c380812901ba16b40dc400d801a00a4010401b8e621f5c37d400d801a0a54010400d8036008431780810019006e00d8021009203e40b4401b8042002e033808b0786041c0e583fb087e111c00d800b09c216c40878025168100f6045862f01020d5404d80fd0015008601e8021017a18cc1d784cf0b1a012c09080f08087081c21e403d807a010a023c91b075a095a021c021080e068a01ec943083602f40108633075e00f424384cf0cfe04840e88082807b00841fe403380ea063401985a50b5a328201bc51d0129008601086f301f201ac01b8a0f0f9500860108037007a248c2e082870db900f614381f10f1500de03383c3020e072c1fd869d03ce241c209844b0eba0e2c0aa8122806701d40ba4021804200cc59e8026801b02f414e800c80671b6c520873e805f031c3804021839602340108027886224ea010c1cb011a23b436d400d899e025c034400b8b4a16b40498c4880030034014800b001a000414a8253011607941dc89e90091002e000800d01a20084399800b0002008400680d10e660244098402180fe003200ccb2b0e7d003600680010042006401387cb034e1bcc388809f169a091415d826b04d206240f94027801a006401e800d004e00040198252804f006401e82bb0862323409a4019800200641298aa5034d0066010800100321f2c3798711013e2d3400c80cb0292062439b4021830a0524057400d8002003412981a7130e0c2a006c00d006e) (ReplayFast.packedGroup 5 0xaca006caad0e21001e0048003000e094c00280d1008a0c2c4c38076800f0004003800b0029001e0078003000e003407f801312161b5c36d800b011204040408193088e0d8c1f081bb05c1004e001800b0e4e207c10682150df2038404481010026111c03040138202038a007c009001e004600582a6801f001c00680030116084c0f0800f07e6002c12d81010df2038c59c8161022e042c0924007800631ac35a86e10db6001c3728027011a072a006c0110de5000e00480010b6a1b7c35f8763002e000c129800d03d6027c21b801304b2136447f801b07b607bc1ea852b0a46167434380b7016a0ccc07584bd098207dc32940138012094c36f809f001605fc1d781a507fa06ca006c0090006094c36f809f085607c43ba8081001a1bf431e893d107a1d9c39982fb017a039404a400d80121b7c001825303e21dd4040809f0112003403a827301290036004818a8007000400580150012002c00b80030eea003436f40038012022c516808101c603f43e1800307c206840878479024e047c0e2400d8012000400686fd09b603e43b1843112462b9c23685ed0b7a147429582b9065e02f4033886f012a04b401c400d801200743ba8a2d001a004c071401d8012022400e8431004217b200bc0090dbe002c00b8253148207ac0bf8a8708c21d2a00bc00900160a9c00486df002e1dd4331829107ae1cca00bc0090dbe015c00f401580de097a005c00900b2002c12980ad002a07c40f540158012002c1298a4100b1002e004800b00b2005c01180250052036400a40298012008c02c80250052222c29580f71216240457282d7149a1bfc30240298012008c02c801700de009400580f7140600a404680bb051a1bec01f8750805325ac2e140258012005c037800b00ea022413680248047002402c801700de00a43ba876700461bf44a1841b00bd008e00480170052008c3ba40258272070c03140218a3a044401240178012002c02c8017004200ac45b80408057002402c800b1676005c501897e804b018c09c4021820a245c09c401780122cec00587750cc6005c0d780e2802f002404587c301260472006c00902ca1f0c07181af0cc5002e004800b04a60c2c02c80a5130e004446c81928017002402c800d002200a400b8727020a002c37c890b0e4e280c14887308017002402c800d002200a400b80810112002402c872700420784045800b07860644501873106ba0494017809480431c9c0f18a030e61005e0048059001a004401480a90e6500360048059004201bc0068017004a1c9c4b5805f0df10096004806f001a1ccc55786fc802f0084011896b00020224037832d0786)) (q (ReplayFast.packedGroup 3 0x37c33e821b001d001e004800d04a6001c03a8437129617b404482fb006d00460068009000600141298007150e30ba006c009002200341ba80030026003435a86e101fe10c400a86e512462b9c16b846d14aa16f410882190742229c3d14015800e0034001801301fe242c36b80c30065004e00680070cc61bcc4928c2e801b001c001800b001a22dc00980750112059400a810101022ce400c40158006003445b800718d6004c0448903041a00541528c2d019d0056001800700ea07844d140138082001a006c003000e198c63580130f5203fc16882a1042e000c07f8c6b0019004e0b58006801f00042cb85c100da) (ReplayFast.packedGroup 1 0x4800d000600140008049034d000600480010006003400286b504a616d40058011000e1b5c26d890b138e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459269 : (runProg 6 (evenMask 217) (s2459269,get4 s2459269 0) p2459269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h30 h44 h56 h58 h60 h64 h75 h91 h94 h107 h120 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u78 := (R u14 Z652 14)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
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
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2459269 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u71 Z1169 71),(R (R Z2275 u76 76) u124 124),Z3226⟩,⟨(R u71 Z370 71),(R Z1473 u157 157),Z2484,Z3663⟩,⟨Z775,Z1728,(R u37 Z2710 37),Z3986⟩,⟨(R u91 Z948 91),(R u101 Z1932 101),(R u120 Z2903 120),Z4083⟩⟩,⟨⟨(R u65 Z64 65),Z1209,(R u14 Z2333 14),(R u120 Z3292 120)⟩,⟨Z454,Z1553,Z2537,Z3813⟩,⟨(R u65 Z845 65),Z1761,Z2760,Z4006⟩,⟨Z1001,Z2022,(R u57 Z2928 57),Z4105⟩⟩,⟨⟨Z162,(R u57 Z1253 57),Z2366,Z3324⟩,⟨(R u14 Z605 14),(R u91 Z1592 91),(R Z2618 u179 179),Z3911⟩,⟨Z878,Z1846,(R u120 Z2793 120),Z4027⟩,⟨Z1058,(R Z2086 u43 43),(R u57 Z3112 57),Z4130⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u94 Z1326 94),(R u107 Z2420 107),Z3500⟩,⟨(R u7 Z714 7),(R u94 Z1644 94),Z2663,(R Z3946 u76 76)⟩,⟨Z903,(R u101 Z1895 101),(R u120 Z2839 120),Z4064⟩,⟨(R (R Z1101 u30 30) u150 150),Z2152,Z3158,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1175 71),(R u37 Z2284 37),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u1 Z396 1),(R u94 Z1528 94),Z2488,Z3670⟩,⟨Z804,Z1735,(R Z2722 u181 181),Z3990⟩,⟨(R u91 Z958 91),(R u101 Z1937 101),(R u120 Z2909 120),Z4089⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1217 120),Z2341,(R u120 Z3299 120)⟩,⟨(R u14 Z458 14),Z1562,(R (R Z2565 u58 58) u178 178),Z3821⟩,⟨(R u65 Z856 65),(R Z1791 u43 43),Z2772,Z4011⟩,⟨Z1017,(R u120 Z2049 120),(R u121 Z2941 121),Z4112⟩⟩,⟨⟨Z186,(R u121 Z1270 121),(R Z2377 u78 78),Z3352⟩,⟨(R (R (R (R Z647 u69 69) u73 73) u78 78) u79 79),Z1606,(R Z2642 u123 123),Z3918⟩,⟨Z882,Z1866,Z2797,Z4033⟩,⟨(R Z1073 u69 69),Z2117,(R u57 Z3123 57),Z4135⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u91 Z1389 91) u123 123),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3547⟩,⟨Z758,Z1659,Z2677,(R Z3950 u76 76)⟩,⟨Z907,(R u101 Z1901 101),Z2850,Z4068⟩,⟨(R u7 Z1132 7),(R Z2166 u122 122),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1184,(R u101 Z2307 101),Z3246⟩,⟨Z443,(R u94 Z1535 94),(R u57 Z2499 57),Z3701⟩,⟨Z811,Z1751,(R u101 Z2736 101),Z3997⟩,⟨Z973,(R u37 (R u7 Z1971 7) 37),(R u57 Z2920 57),Z4093⟩⟩,⟨⟨Z141,Z1225,(R u14 Z2345 14),Z3306⟩,⟨(R (R (R Z487 u73 73) u76 76) u78 78),(R Z1574 u27 27),(R Z2588 u122 122),Z3866⟩,⟨Z866,Z1819,(R u120 Z2780 120),Z4018⟩,⟨Z1021,Z2055,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4118⟩⟩,⟨⟨(R u14 Z261 14),Z1288,Z2385,Z3382⟩,⟨(R u14 Z665 14),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2647,Z3929⟩,⟨Z891,Z1870,Z2817,Z4053⟩,⟨Z1077,Z2135,(R u121 Z3137 121),Z4148⟩⟩,⟨⟨(R u7 Z344 7),Z1431,Z2464,Z3613⟩,⟨Z765,(R u37 (R u1 Z1678 1) 37),(R u120 Z2685 120),(R Z3955 u76 76)⟩,⟨Z911,(R u37 Z1907 37),(R u120 Z2888 120),Z4073⟩,⟨(R u7 Z1143 7),(R u107 (R u75 Z2203 75) 107),(R u94 Z3193 94),(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1196,Z2325,(R Z3259 u123 123)⟩,⟨Z450,(R u94 Z1544 94),(R u121 Z2523 121),Z3753⟩,⟨(R u1 Z825 1),Z1755,(R u101 Z2746 101),Z4002⟩,⟨(R (R Z994 u28 28) u148 148),(R u101 (R u71 Z1997 71) 101),(R u57 Z2924 57),Z4101⟩⟩,⟨⟨Z158,Z1235,(R u14 Z2349 14),Z3318⟩,⟨(R (R (R (R Z571 u11 11) u28 28) u44 44) u140 140),(R u91 Z1584 91),(R Z2593 u122 122),Z3901⟩,⟨Z873,(R (R Z1842 u44 44) u164 164),Z2786,Z4022⟩,⟨Z1032,Z2064,Z3105,Z4122⟩⟩,⟨⟨Z289,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2408 u43 43),Z3388⟩,⟨(R (R (R u14 Z677 14) u30 30) u142 142),(R u94 Z1634 94),(R u60 Z2655 60),(R Z3941 u76 76)⟩,⟨Z897,(R u101 Z1889 101),(R u120 Z2833 120),Z4058⟩,⟨Z1089,(R (R Z2142 u58 58) u170 170),(R u121 Z3144 121),Z4156⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1469 u30 30) u157 157),Z2474,Z3644⟩,⟨(R u14 Z771 14),(R u101 (R u65 Z1704 65) 101),(R Z2697 u124 124),Z3981⟩,⟨(R Z938 u27 27),(R u37 Z1911 37),(R u120 Z2896 120),Z4079⟩,⟨(R u7 Z1149 7),(R u107 Z2250 107),(R u94 Z3204 94),(R u7 Z1149 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z1171 71),Z2276,Z3231⟩,⟨Z386,(R u94 Z1475 94),Z2485,Z3665⟩,⟨Z776,Z1729,(R u37 Z2712 37),Z3987⟩,⟨Z950,(R u101 Z1933 101),(R u120 Z2906 120),Z4084⟩⟩,⟨⟨(R u65 Z65 65),(R u120 Z1212 120),Z2335,Z3293⟩,⟨Z455,Z1555,Z2541,Z3816⟩,⟨(R u65 Z847 65),Z1763,Z2762,Z4007⟩,⟨Z1005,Z2029,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4107⟩⟩,⟨⟨Z164,(R u57 Z1254 57),Z2367,Z3325⟩,⟨(R u14 Z609 14),Z1594,(R Z2619 u179 179),Z3912⟩,⟨Z879,Z1851,(R u120 Z2794 120),Z4028⟩,⟨Z1067,(R u121 (R u107 Z2093 107) 121),(R u57 Z3116 57),Z4131⟩⟩,⟨⟨(R u71 Z321 71),(R u94 Z1331 94),(R Z2432 u79 79),Z3501⟩,⟨(R u7 Z719 7),(R u94 Z1646 94),(R u60 Z2667 60),(R Z3947 u76 76)⟩,⟨Z904,(R u101 Z1896 101),(R u120 Z2841 120),Z4065⟩,⟨(R (R Z1102 u30 30) u150 150),Z2158,Z3166,(R (R Z1102 u30 30) u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1177,(R u37 Z2285 37),(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R Z410 u11 11) u137 137),(R u94 Z1530 94),(R u57 Z2490 57),Z3689⟩,⟨(R (R (R Z805 u76 76) u78 78) u79 79),Z1737,(R u101 Z2729 101),Z3992⟩,⟨(R u91 Z961 91),(R u101 Z1939 101),(R u120 Z2910 120),Z4090⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z1221 120),(R u14 Z2342 14),Z3300⟩,⟨(R u14 Z459 14),Z1563,(R (R Z2567 u58 58) u178 178),Z3823⟩,⟨Z859,(R u107 Z1799 107),Z2773,Z4012⟩,⟨Z1018,(R u120 Z2051 120),(R u121 Z2942 121),Z4113⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R u121 (R u91 Z1274 91) 121),(R Z2379 u78 78),Z3359⟩,⟨(R u14 Z653 14),Z1614,(R Z2644 u123 123),Z3921⟩,⟨Z883,Z1867,Z2798,Z4050⟩,⟨(R Z1074 u69 69),Z2122,(R u57 Z3124 57),Z4138⟩⟩,⟨⟨(R u7 Z340 7),(R u91 Z1421 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3550⟩,⟨(R u14 Z759 14),(R u37 (R u1 Z1666 1) 37),(R u120 Z2679 120),(R Z3951 u76 76)⟩,⟨Z908,(R u101 (R Z1904 u69 69) 101),Z2858,Z4069⟩,⟨(R u7 Z1135 7),(R Z2167 u122 122),(R (R (R Z3183 u30 30) u58 58) u190 190),(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1187,(R u101 Z2310 101),Z3251⟩,⟨Z444,(R u94 Z1537 94),(R u57 Z2503 57),Z3703⟩,⟨(R u1 Z817 1),Z1752,(R u101 Z2738 101),Z3998⟩,⟨Z976,(R u37 (R u7 Z1973 7) 37),(R u57 Z2921 57),Z4094⟩⟩,⟨⟨Z155,(R u120 Z1226 120),Z2346,(R u120 Z3310 120)⟩,⟨(R (R (R Z488 u73 73) u76 76) u78 78),(R Z1579 u27 27),(R Z2589 u122 122),Z3868⟩,⟨Z868,Z1822,(R u120 Z2781 120),Z4019⟩,⟨Z1022,(R u120 Z2056 120),(R u60 (R u57 Z3000 57) 60),Z4119⟩⟩,⟨⟨(R u14 Z264 14),Z1296,Z2386,Z3384⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),(R (R (R Z1630 u30 30) u64 64) u160 160),(R u60 Z2649 60),Z3935⟩,⟨Z892,(R u37 Z1882 37),Z2824,Z4054⟩,⟨Z1082,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3138 121),Z4151⟩⟩,⟨⟨(R Z360 u136 136),(R (R Z1446 u76 76) u124 124),Z2465,Z3632⟩,⟨Z768,(R u101 (R u65 Z1692 65) 101),(R u120 Z2686 120),(R Z3958 u76 76)⟩,⟨Z917,(R u37 Z1908 37),(R u120 Z2889 120),Z4074⟩,⟨(R u7 Z1145 7),(R u107 (R u75 Z2209 75) 107),(R u94 Z3194 94),(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),Z1199,Z2329,(R Z3260 u123 123)⟩,⟨(R u14 Z451 14),(R u94 (R Z1547 u78 78) 94),(R u121 Z2525 121),Z3754⟩,⟨(R Z833 u145 145),Z1756,Z2748,Z4003⟩,⟨(R (R Z995 u28 28) u148 148),(R u101 (R u71 Z1999 71) 101),(R u57 Z2925 57),Z4102⟩⟩,⟨⟨Z159,(R u57 Z1242 57),Z2356,Z3319⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u91 Z1586 91),Z2594,Z3903⟩,⟨Z875,(R (R Z1843 u44 44) u164 164),(R u120 Z2790 120),Z4023⟩,⟨(R Z1046 u5 5),(R u57 Z2070 57),(R u57 Z3106 57),Z4123⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R (R (R Z1313 u30 30) u58 58) u154 154),(R u107 Z2409 107),Z3390⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),(R u94 Z1635 94),(R u60 Z2656 60),(R Z3942 u76 76)⟩,⟨Z899,(R u101 Z1890 101),(R u120 Z2834 120),Z4059⟩,⟨Z1092,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3149 121),Z4157⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1470 u30 30) u157 157),Z2476,Z3645⟩,⟨(R u14 Z772 14),Z1712,Z2700,Z3983⟩,⟨(R Z943 u27 27),(R u37 Z1913 37),(R u120 Z2897 120),Z4080⟩,⟨(R Z1151 u151 151),(R u107 Z2251 107),(R Z3205 u122 122),(R Z1151 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1172 71),(R u37 Z2278 37),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u1 Z392 1),Z1499,Z2486,Z3666⟩,⟨Z777,Z1732,(R u37 Z2714 37),Z3988⟩,⟨(R u91 Z952 91),(R u101 Z1934 101),(R u120 Z2907 120),Z4085⟩⟩,⟨⟨(R u65 Z69 65),Z1213,(R u14 Z2336 14),Z3294⟩,⟨Z456,Z1556,(R (R Z2562 u58 58) u178 178),Z3817⟩,⟨(R u65 Z849 65),Z1765,Z2770,Z4008⟩,⟨Z1006,(R Z2034 u56 56),(R u121 Z2939 121),Z4108⟩⟩,⟨⟨Z179,(R u121 (R u91 Z1265 91) 121),Z2369,Z3327⟩,⟨(R Z625 u5 5),(R u91 Z1597 91),Z2627,Z3915⟩,⟨Z880,Z1860,(R u120 Z2795 120),Z4029⟩,⟨(R Z1070 u69 69),(R u121 Z2096 121),(R u57 Z3117 57),Z4133⟩⟩,⟨⟨(R u71 Z322 71),(R Z1338 u122 122),Z2435,Z3519⟩,⟨(R u7 Z720 7),(R u94 Z1647 94),(R u120 Z2674 120),(R Z3948 u76 76)⟩,⟨Z905,(R u101 Z1898 101),Z2843,Z4066⟩,⟨(R u94 Z1120 94),Z2161,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u94 Z1120 94)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z1182,(R Z2299 u173 173),(R (R Z3236 u64 64) u191 191)⟩,⟨Z440,(R u94 Z1531 94),(R u57 Z2493 57),Z3690⟩,⟨(R (R (R Z806 u76 76) u78 78) u79 79),Z1749,(R u101 Z2732 101),Z3993⟩,⟨(R Z966 u67 67),Z1958,(R u120 Z2911 120),Z4091⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z1223 120),Z2343,(R u120 Z3304 120)⟩,⟨Z460,Z1568,Z2570,Z3824⟩,⟨Z864,(R Z1814 u67 67),(R Z2776 u56 56),Z4015⟩,⟨Z1019,(R u120 Z2053 120),(R u121 Z2943 121),Z4114⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u121 (R u91 Z1276 91) 121),(R Z2380 u78 78),Z3372⟩,⟨(R u14 Z659 14),(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z2645 u123 123),Z3925⟩,⟨Z884,Z1868,Z2804,Z4051⟩,⟨(R Z1075 u69 69),Z2124,(R u121 Z3132 121),Z4139⟩⟩,⟨⟨(R u7 Z341 7),(R u91 Z1422 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3551⟩,⟨(R u14 Z761 14),(R u37 (R u1 Z1672 1) 37),(R u120 Z2680 120),(R Z3953 u76 76)⟩,⟨Z909,Z1905,(R u120 Z2886 120),Z4070⟩,⟨(R u7 Z1137 7),(R Z2168 u122 122),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1193,(R u101 Z2316 101),Z3257⟩,⟨(R u14 Z446 14),(R u94 Z1539 94),(R u121 Z2516 121),Z3706⟩,⟨(R u1 Z821 1),Z1753,(R u101 Z2740 101),Z3999⟩,⟨Z982,(R u37 (R u7 Z1974 7) 37),(R u57 Z2922 57),Z4099⟩⟩,⟨⟨Z156,(R u120 Z1227 120),(R u14 Z2347 14),(R Z3313 u124 124)⟩,⟨(R (R (R (R Z569 u11 11) u28 28) u44 44) u140 140),(R u91 Z1580 91),(R Z2591 u122 122),(R Z3895 u76 76)⟩,⟨Z869,Z1831,(R u120 Z2783 120),Z4020⟩,⟨Z1025,(R u120 Z2057 120),(R u60 (R u57 Z3001 57) 60),Z4120⟩⟩,⟨⟨(R u14 Z267 14),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2392,Z3385⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2650,Z3937⟩,⟨Z894,(R u37 Z1885 37),(R Z2829 u56 56),Z4055⟩,⟨Z1083,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3142 121),Z4152⟩⟩,⟨⟨(R u71 Z361 71),Z1447,Z2470,Z3635⟩,⟨(R u14 Z769 14),(R u101 (R u65 Z1698 65) 101),Z2689,(R Z3959 u76 76)⟩,⟨Z921,(R u37 Z1909 37),(R u120 Z2891 120),Z4077⟩,⟨(R u7 Z1146 7),(R u107 (R u75 Z2214 75) 107),(R u94 Z3199 94),(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1205 u56 56),Z2330,(R Z3262 u123 123)⟩,⟨(R u14 Z452 14),(R u94 (R Z1550 u78 78) 94),(R u121 Z2529 121),Z3756⟩,⟨(R u65 Z840 65),Z1758,Z2753,Z4004⟩,⟨(R (R Z996 u28 28) u148 148),(R u101 (R u71 Z2000 71) 101),(R u57 Z2926 57),Z4103⟩⟩,⟨⟨Z160,(R u57 Z1244 57),Z2358,Z3321⟩,⟨Z599,Z1588,(R Z2615 u179 179),Z3907⟩,⟨Z876,(R (R Z1844 u44 44) u164 164),(R u120 Z2791 120),Z4024⟩,⟨Z1054,(R u57 Z2074 57),(R u57 Z3110 57),Z4128⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2411,Z3446⟩,⟨(R u7 Z707 7),(R u94 Z1636 94),(R u60 Z2661 60),(R Z3944 u76 76)⟩,⟨Z901,(R u101 Z1891 101),(R u120 Z2836 120),Z4060⟩,⟨(R (R Z1097 u30 30) u150 150),Z2148,(R u121 Z3150 121),Z4160⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1471 u30 30) u157 157),Z2482,Z3651⟩,⟨(R u14 Z773 14),Z1724,(R u37 Z2703 37),Z3984⟩,⟨(R u91 Z945 91),(R u37 Z1915 37),(R u120 Z2898 120),Z4081⟩,⟨(R u71 Z1165 71),(R u107 Z2254 107),Z3211,(R u71 Z1165 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1174 71),(R u37 Z2281 37),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u1 Z395 1),(R u94 Z1527 94),Z2487,Z3668⟩,⟨Z778,Z1734,(R u37 Z2716 37),Z3989⟩,⟨(R u91 Z954 91),(R u101 Z1936 101),(R u120 Z2908 120),Z4086⟩⟩,⟨⟨(R u65 Z70 65),(R u120 Z1215 120),(R u14 Z2339 14),(R u120 Z3298 120)⟩,⟨(R u14 Z457 14),Z1557,(R (R Z2563 u58 58) u178 178),Z3820⟩,⟨(R u65 Z853 65),(R Z1787 u43 43),Z2771,Z4010⟩,⟨Z1016,(R Z2035 u56 56),(R u121 Z2940 121),Z4109⟩⟩,⟨⟨Z183,(R u121 Z1268 121),Z2372,Z3328⟩,⟨(R (R (R (R Z646 u69 69) u73 73) u78 78) u79 79),(R Z1603 u79 79),(R Z2641 u123 123),Z3917⟩,⟨Z881,Z1865,Z2796,Z4032⟩,⟨(R Z1072 u69 69),(R u121 (R u107 Z2102 107) 121),(R u57 Z3118 57),Z4134⟩⟩,⟨⟨(R u71 Z332 71),(R u91 (R u75 Z1384 75) 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3524⟩,⟨(R u7 Z725 7),Z1657,Z2676,(R Z3949 u76 76)⟩,⟨Z906,(R u101 Z1899 101),Z2847,Z4067⟩,⟨Z1125,(R Z2164 u122 122),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z1125⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1183,(R u101 Z2304 101),(R Z3237 u191 191)⟩,⟨(R u14 Z441 14),(R u94 Z1533 94),(R u57 Z2497 57),Z3696⟩,⟨(R (R (R Z807 u76 76) u78 78) u79 79),Z1750,(R u101 Z2734 101),Z3994⟩,⟨Z970,(R u37 (R u7 Z1962 7) 37),(R u57 Z2919 57),Z4092⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z1224 120),(R u14 Z2344 14),(R u120 Z3305 120)⟩,⟨Z486,Z1569,Z2580,Z3854⟩,⟨Z865,Z1818,(R Z2777 u56 56),Z4016⟩,⟨Z1020,(R u120 Z2054 120),(R u121 Z2944 121),Z4115⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),(R u121 Z1279 121),Z2382,Z3380⟩,⟨(R u14 Z661 14),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2646 u123 123),Z3927⟩,⟨Z887,Z1869,Z2806,Z4052⟩,⟨Z1076,Z2126,(R u121 Z3136 121),Z4147⟩⟩,⟨⟨(R u7 Z342 7),(R u91 Z1425 91),Z2463,Z3610⟩,⟨Z764,(R u37 (R u1 Z1677 1) 37),Z2683,(R Z3954 u76 76)⟩,⟨Z910,(R u37 Z1906 37),(R u120 Z2887 120),Z4072⟩,⟨(R u7 Z1139 7),(R Z2169 u122 122),(R u94 Z3188 94),(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1194,(R u101 Z2317 101),(R Z3258 u123 123)⟩,⟨(R u14 Z447 14),(R u94 Z1541 94),(R u121 Z2519 121),Z3752⟩,⟨(R u1 Z823 1),Z1754,(R u101 Z2742 101),Z4001⟩,⟨(R (R Z992 u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),(R u57 Z2923 57),Z4100⟩⟩,⟨⟨Z157,(R u120 Z1228 120),(R u14 Z2348 14),Z3317⟩,⟨(R (R (R (R Z570 u11 11) u28 28) u44 44) u140 140),Z1583,(R Z2592 u122 122),Z3899⟩,⟨Z871,(R (R Z1839 u44 44) u164 164),Z2784,Z4021⟩,⟨Z1028,Z2059,(R u57 Z3010 57),Z4121⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z2404 u43 43),Z3386⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2651,(R Z3940 u76 76)⟩,⟨Z895,(R u37 (R Z1888 u5 5) 37),(R Z2830 u56 56),Z4056⟩,⟨Z1088,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3143 121),Z4153⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1468 u30 30) u157 157),Z2473,Z3641⟩,⟨(R u14 Z770 14),(R u101 (R u65 Z1703 65) 101),(R u120 Z2692 120),Z3980⟩,⟨Z924,(R u37 Z1910 37),(R u120 Z2892 120),Z4078⟩,⟨(R u7 Z1148 7),(R (R u107 Z2217 107) u123 123),(R u94 Z3200 94),(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1206 u56 56),Z2332,(R Z3263 u123 123)⟩,⟨(R u14 Z453 14),(R u94 (R Z1551 u78 78) 94),(R u121 Z2532 121),Z3757⟩,⟨(R u65 Z843 65),Z1760,Z2758,Z4005⟩,⟨Z997,Z2011,(R u57 Z2927 57),Z4104⟩⟩,⟨⟨Z161,(R u57 Z1245 57),Z2361,Z3322⟩,⟨(R u14 Z602 14),(R u91 Z1590 91),(R Z2616 u179 179),Z3909⟩,⟨Z877,Z1845,(R u120 Z2792 120),Z4025⟩,⟨Z1056,(R u57 Z2083 57),(R u57 Z3111 57),Z4129⟩⟩,⟨⟨(R u7 Z306 7),(R u94 Z1320 94),(R u107 Z2414 107),Z3488⟩,⟨(R u7 Z713 7),(R u94 Z1643 94),(R u60 Z2662 60),(R Z3945 u76 76)⟩,⟨Z902,(R u101 Z1892 101),(R u120 Z2837 120),Z4063⟩,⟨(R (R Z1098 u30 30) u150 150),Z2150,Z3155,Z4161⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1472 u30 30) u157 157),Z2483,Z3661⟩,⟨(R u14 Z774 14),Z1726,(R u37 Z2706 37),Z3985⟩,⟨Z947,(R Z1931 u166 166),(R u120 Z2901 120),Z4082⟩,⟨(R u71 Z1167 71),Z2260,Z3225,(R u71 Z1167 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459269 ok2459269)
