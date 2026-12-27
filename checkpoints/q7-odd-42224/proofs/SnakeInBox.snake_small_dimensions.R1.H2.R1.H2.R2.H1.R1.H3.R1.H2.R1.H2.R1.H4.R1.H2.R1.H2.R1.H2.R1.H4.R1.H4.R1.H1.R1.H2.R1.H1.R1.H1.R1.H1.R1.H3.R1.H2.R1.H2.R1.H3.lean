import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 125358553464916) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204227498147) (lf 53332555767885) (lf 3391779)) (node (lf 11879456909) (lf 3959840803) (lf 6778806307) (lf 3440993)) (node (lf 84628054252196339615170568) (lf 106115624206496) (lf 139104396091597) (lf 1597447)) (node (lf 53328528744465) (lf 6510223377) (lf 2072701) (lf 13087703092))) (node (node (node (lf 10000343173) (lf 139654083887216) (lf 10000343173) (lf 10000343173)) (lf 97318390292621) (lf 139103053766813) (lf 3506485)) (node (lf 1220629) (lf 1396149973103820822) (lf 129757943210180) (lf 3441003)) (node (lf 120409073885339) (lf 125908377247941) (lf 8523751535) (lf 16912539772)) (node (lf 123708011454617) (lf 12544200349672429731860) (lf 14093889002893577404510) (lf 123157785346106))) (node (node (lf 73733) (lf 7449600047) (lf 9298167940976408625308) (lf 3350935)) (node (lf 83418980732527781374738436) (lf 104466155389082) (lf 7449960491) (lf 3252619)) (node (lf 86322065875085) (lf 1925327) (lf 62129722499121) (lf 16644243480)) (node (lf 3020201989) (lf 188022797303830) (lf 3260675) (lf 17047224446))) (node (node (lf 1302673) (lf 11216124826914795126800) (lf 53332690051105) (lf 3424597)) (node (lf 117110136283269) (lf 8523341883) (lf 68727060930605) (lf 3506559)) (node (lf 86441664369572614550798358) (lf 15906611405) (lf 1007699) (lf 102266124582956)) (node (lf 1026915284114751620) (lf 123159866671256) (lf 3391763) (lf 17047249022)))) (node (node (node (node (lf 1597573) (lf 139652204838996) (lf 1597573) (lf 1597573)) (lf 129205167022243) (lf 53332555702301) (lf 3522857)) (node (lf 14026940553) (lf 11363464596172608782356) (lf 59930162520133) (lf 3375461)) (node (lf 720660063086346376) (lf 565315) (lf 139104127590573) (lf 1695879)) (node (lf 88521357631641) (lf 132506252353681) (lf 14020102025499227422780) (lf 123157382692916))) (node (node (lf 11074183301) (lf 97318390243469) (lf 139103322218701) (lf 3424567)) (node (lf 46731190509587) (lf 466997) (lf 1062977070777794724) (lf 3309935)) (node (lf 981886983952621714) (lf 1026932878448541828) (lf 8523735087) (lf 94568200896536)) (node (lf 10699552943005631807523) (lf 121510599237829) (lf 17114718399) (lf 138550948364346))) (node (node (lf 79174032212100) (lf 16040452267) (lf 8523620447) (lf 3424585)) (node (lf 99516339626131) (lf 68723570860085) (lf 15906726059) (lf 3375485)) (node (lf 720662262378037388) (lf 1053962173398220994) (lf 13577380161132323012656) (lf 12886179868)) (node (lf 6778298373) (lf 5973385241) (lf 3350935) (lf 14228676692))) (node (node (lf 1433759) (lf 106114751766673) (lf 106390194929469984315408416) (lf 3359063)) (node (lf 1237015) (lf 106115691405487) (lf 59930162339885) (lf 10200743943)) (node (lf 14966595743) (lf 663631) (lf 679987) (lf 11543371820)) (node (lf 162731479400484) (lf 6376087635) (lf 3424537) (lf 15034081376)))) (node (node (node (node (lf 1597587) (lf 138553498501216) (lf 1597587) (lf 1597587)) (lf 59926403964965) (lf 68725718556701) (lf 3522861)) (node (lf 1204243) (lf 1482916) (lf 1603340847750594628) (lf 3506533)) (node (lf 972865490711134344) (lf 1613893) (lf 9298240007368016167084) (lf 15033491552)) (node (lf 123708011454623) (lf 6107603027) (lf 2072812) (lf 138550545711156))) (node (node (lf 1105927) (lf 1062946280693907620) (lf 121510330736797) (lf 3359035)) (node (lf 46731190542357) (lf 1531963) (lf 2932846) (lf 3441009)) (node (lf 33537319477269) (lf 180325813190664) (lf 1144046262788374734) (lf 10201096216)) (node (lf 1351717) (lf 120960776315076) (lf 70927023841377) (lf 1572943))) (node (node (lf 86321394720901) (lf 8781505959783715651750) (lf 8523603999) (lf 3195211)) (node (lf 99516339658901) (lf 33538661785629) (lf 62129722712165) (lf 3473789)) (node (lf 990879889489035404) (lf 100344827939109294114897932) (lf 132507057660081) (lf 116558702215196)) (node (lf 99517413499043) (lf 6510288981) (lf 3514795) (lf 15302418532))) (node (node (lf 1140957193) (lf 1080961229026328720) (lf 1013431976714764496) (lf 3490135)) (node (lf 188435) (lf 140200686117023) (lf 139104396091627) (lf 11543085063)) (node (lf 12819095703) (lf 1827023) (lf 16712007896) (lf 125355869110316)) (node (lf 1333096279248764936) (lf 14967070875) (lf 3244315) (lf 16107823216)))) (node (node (node (node (lf 1409359877) (lf 138553766936676) (lf 1409359877) (lf 1409359877)) (lf 90673421238059478307651596) (lf 139103322218715) (lf 3375413)) (node (lf 10134659219) (lf 12148048020) (lf 1603340847750348836) (lf 3424615)) (node (lf 50031738724379) (lf 5704818693) (lf 9298240007367613317292) (lf 16107233392)) (node (lf 106113677893777) (lf 1744981) (lf 2089087) (lf 13087752250))) (node (node (lf 1237127) (lf 4228259887) (lf 8265136760400524181660) (lf 3195197)) (node (lf 29139004465157) (lf 105015911211163) (lf 16644964585) (lf 3359091)) (node (lf 85837127663781805736230924) (lf 1679555) (lf 1974385) (lf 116558433779736)) (node (lf 29140078338083) (lf 990910679573102740) (lf 3162371) (lf 15302393956))) (node (node (lf 112711552966797) (lf 7583703087) (lf 1008928926708908190) (lf 3342667)) (node (lf 117110136316053) (lf 11658617006051033448476) (lf 59930565189677) (lf 3383707)) (node (lf 2080595991) (lf 14027432077) (lf 1085498367919390896) (lf 16644276252)) (node (lf 125906229502117) (lf 136904298930389) (lf 3244303) (lf 2031811))) (node (node (lf 5435957257) (lf 3557187603) (lf 1013431976446263456) (lf 3277151)) (node (lf 1253401) (lf 1144019321196232862) (lf 139104127639725) (lf 12482723847)) (node (lf 53328528793629) (lf 7583965261) (lf 8389615675) (lf 139649520484396)) (node (lf 58827831877675) (lf 53332555816989) (lf 3522847) (lf 16913129596))))) (node (node (node (node (node (lf 1106053) (lf 131955623329876) (lf 1106053) (lf 1106053)) (lf 129205167038635) (lf 68725987057749) (lf 3375401)) (node (lf 14026940557) (lf 3959840787) (lf 876643) (lf 3490145)) (node (lf 84628054252200188107210760) (lf 106115624206496) (lf 139104396091565) (lf 1105987)) (node (lf 10625473221738958618640) (lf 7583965201) (lf 68726792364093) (lf 12080242740))) (node (node (node (lf 11074084997) (lf 16913465468) (lf 11074084997) (lf 11074084997)) (lf 130304007577771) (lf 123709890928845) (lf 3522869)) (node (lf 29138736029715) (lf 170428060811286) (lf 129757943210148) (lf 3195245)) (node (lf 102815008776339) (lf 117111747289221) (lf 7584210991) (lf 17046683655)) (node (lf 123708011454609) (lf 12544182333624451366932) (lf 14093889002893577404478) (lf 125356808634426))) (node (node (lf 1677860873) (lf 12819243183) (lf 1826911) (lf 3547567)) (node (lf 86321931657363) (lf 12550750362) (lf 7181459499) (lf 3449251)) (node (lf 121506572230805) (lf 1794243) (lf 13577380161132323242064) (lf 138548666662936)) (node (lf 6778363941) (lf 1777753) (lf 3285391) (lf 1597519))) (node (node (lf 1433745) (lf 106114751783085) (lf 106390194929471084095537232) (lf 3473749)) (node (lf 6641530511650192507012) (lf 8523341871) (lf 62129722466349) (lf 3539327)) (node (lf 10805829787) (lf 14832738445) (lf 1007667) (lf 12886310956)) (node (lf 1026919682161262724) (lf 136354006204568) (lf 3178773) (lf 14227767375)))) (node (node (node (node (lf 1204359) (lf 125359358771296) (lf 1204359) (lf 1204359)) (lf 1053937981860438178) (lf 68725987057693) (lf 3309867)) (node (lf 11879587985) (lf 11363446580124630417428) (lf 59930162520101) (lf 3391845)) (node (lf 7969714099905612644488) (lf 680003) (lf 130307497500845) (lf 14227767303)) (node (lf 106113677910173) (lf 1008921229322190992) (lf 14020088513050138345532) (lf 125356405981236))) (node (node (lf 13221666949) (lf 130304007577765) (lf 123709890863261) (lf 3473719)) (node (lf 46732801122323) (lf 3825639449) (lf 24025874530) (lf 3342703)) (node (lf 1286173) (lf 5973254153) (lf 110621361578709332567638062) (lf 98966247473176)) (node (lf 11208532131) (lf 121510599237781) (lf 140203773386943) (lf 139650460008506))) (node (node (lf 24740957921293) (lf 12819226791) (lf 6510338079) (lf 3457353)) (node (lf 117108525670547) (lf 33539064438813) (lf 16040943787) (lf 3391869)) (node (lf 990879889489084564) (lf 6241787981) (lf 13577380161132188794928) (lf 10469531676)) (node (lf 29140078338053) (lf 794713) (lf 3449251) (lf 15033172035))) (node (node (lf 1695903) (lf 132504104607917) (lf 123710025212121) (lf 3408215)) (node (lf 1677910035) (lf 106115691405471) (lf 110016382146554406048989228) (lf 10201653272)) (node (lf 10671579287) (lf 778319) (lf 1666398938913718322) (lf 13892943916)) (node (lf 162730942431240) (lf 6376087579) (lf 3473689) (lf 15301640271)))) (node (node (node (node (lf 1597603) (lf 139653010145376) (lf 1597603) (lf 1597603)) (lf 33538393350181) (lf 68725718491165) (lf 3178801)) (node (lf 1543675923) (lf 1482900) (lf 1603340847750594596) (lf 3539301)) (node (lf 972865490711117960) (lf 5704884293) (lf 8855504637150434525356) (lf 15301640199)) (node (lf 88521223381137) (lf 5704933395) (lf 2072796) (lf 139650057355316))) (node (node (lf 73735) (lf 1062946280693907596) (lf 139103053717661) (lf 3391803)) (node (lf 29138736029701) (lf 94905178124558541550665770) (lf 136905372803301) (lf 3457393)) (node (lf 51129237020685) (lf 1477229061658411016) (lf 1080995317913600174) (lf 13087473688)) (node (lf 3020202019) (lf 120960776315028) (lf 70927023743073) (lf 1695936))) (node (node (lf 95117487743109) (lf 1450033) (lf 105785658228184424664121374) (lf 3244363)) (node (lf 117108525703317) (lf 68723570810925) (lf 68727060930667) (lf 3506557)) (node (lf 1302559) (lf 14027432133) (lf 132506789224625) (lf 123155772080156)) (node (lf 125905692565667) (lf 53332287332377) (lf 3547567) (lf 16107044931))) (node (node (lf 3288473613) (lf 434227) (lf 8302034753247350751392) (lf 3539287)) (node (lf 253975) (lf 140200551866543) (lf 132507057873069) (lf 11543830572)) (node (lf 14966579351) (lf 1958095) (lf 8523849851) (lf 131952938975276)) (node (lf 1400875) (lf 1810525) (lf 3326235) (lf 2031695)))) (node (node (node (node (lf 2483101701) (lf 139653278580836) (lf 2483101701) (lf 2483101701)) (lf 90673421238057828838834188) (lf 123709890977949) (lf 3391797)) (node (lf 10403094675) (lf 4228325399) (lf 130307766132933) (lf 3457383)) (node (lf 10404368998033204142098) (lf 6778560517) (lf 1957999) (lf 2031623)) (node (lf 123708011454621) (lf 46734814781461) (lf 70927023726687) (lf 12482895930))) (node (node (lf 1122313) (lf 7449485359) (lf 9298167940976811344028) (lf 3244349)) (node (lf 46731190509573) (lf 104466155389082) (lf 1925227) (lf 3391859)) (node (lf 88521223397525) (lf 1794253) (lf 70926084202605) (lf 123155503644696)) (node (lf 55528357404707) (lf 188022797303890) (lf 3195139) (lf 16107700336))) (node (node (lf 918820095555379332) (lf 3288702993) (lf 1144036915530023070) (lf 3440973)) (node (lf 99516339626117) (lf 1564735) (lf 68727060930661) (lf 3408255)) (node (lf 6375596059) (lf 14832738501) (lf 1085498367650955440) (lf 138548935098396)) (node (lf 125905692565637) (lf 123709622493337) (lf 3260687) (lf 16912449603))) (node (node (lf 5436088337) (lf 483379) (lf 1013430876934635680) (lf 3318163)) (node (lf 13745439023113) (lf 106115624206496) (lf 139104396091621) (lf 12483354682)) (node (lf 53328528793625) (lf 62128917192781) (lf 8523833435) (lf 102266661453876)) (node (lf 10994736874783114616866) (lf 68725718605909) (lf 3178785) (lf 17046683727))))) (node (node (node (node (node (lf 1204357) (lf 16644735060) (lf 1204357) (lf 1204357)) (lf 102816082649251) (lf 53332555767837) (lf 3408169)) (node (lf 10805715081) (lf 1482805) (lf 811043) (lf 3514795)) (node (lf 84628054252200188107194376) (lf 12953452704) (lf 132507057627309) (lf 1597575)) (node (lf 10625756950164884652048) (lf 62128917192721) (lf 14020102025499227553884) (lf 13893009460))) (node (node (node (lf 13221568645) (lf 17047683198) (lf 13221568645) (lf 13221568645)) (lf 130303739125925) (lf 139103322218709) (lf 3359031)) (node (lf 46730922074131) (lf 170428463513622) (lf 127558718357668) (lf 3309933)) (node (lf 120409073868947) (lf 125908377182341) (lf 69826572574767) (lf 17046757502)) (node (lf 1335331) (lf 12544200348022960848916) (lf 14093889002893577273406) (lf 131953878499386))) (node (node (lf 139273) (lf 16040468655) (lf 6510338139) (lf 3375433)) (node (lf 99516071190675) (lf 33539064504365) (lf 109412288176133265261609002) (lf 3187075)) (node (lf 121506572230797) (lf 1925315) (lf 13577380161132323242032) (lf 139648178307096)) (node (lf 3557072901) (lf 6510288981) (lf 3293443) (lf 1695939))) (node (node (lf 1302663) (lf 132503030849709) (lf 106390194929471084095537184) (lf 3490133)) (node (lf 7822122132367603810436) (lf 8523341855) (lf 68726792429645) (lf 3211649)) (node (lf 10805829783) (lf 15906480269) (lf 811091) (lf 11543273516)) (node (lf 1026919682631049348) (lf 1794139) (lf 3375385) (lf 14228774996)))) (node (node (node (node (lf 1335431) (lf 131956428636256) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 68725718556749) (lf 3391789)) (node (lf 14027202705) (lf 11363464594523139899412) (lf 55531981545509) (lf 3424613)) (node (lf 972865490711134356) (lf 811075) (lf 139104127393965) (lf 14228185172)) (node (lf 106113677910169) (lf 1080978823360118928) (lf 14020102025498287898684) (lf 131953475846196))) (node (node (lf 13221798021) (lf 130303739076749) (lf 139103322218653) (lf 3506487)) (node (lf 15944596496389) (lf 466969) (lf 24025874530) (lf 3375473)) (node (lf 18143888236565) (lf 180325813190724) (lf 140203907735787) (lf 102264782405656)) (node (lf 11476967587) (lf 119311307415701) (lf 140203706269886) (lf 1572931))) (node (node (lf 24740957888517) (lf 16040452263) (lf 69825498701855) (lf 3490121)) (node (lf 117110136283283) (lf 68723570860077) (lf 130857723322538) (lf 3416479)) (node (lf 990879889489084556) (lf 6241755205) (lf 132507192107217) (lf 13087506460)) (node (lf 55528894341157) (lf 6510288921) (lf 3482023) (lf 15033983072))) (node (node (lf 927837191354318982) (lf 132503030833297) (lf 123710025212113) (lf 3424599)) (node (lf 2080579607) (lf 140200686117051) (lf 110016824881924623630434348) (lf 10469212167)) (node (lf 12819095707) (lf 909391) (lf 2089209) (lf 116559775957036)) (node (lf 162731479302152) (lf 14967087323) (lf 3490073) (lf 15302516836)))) (node (node (node (node (lf 873787397950718084) (lf 131956697071716) (lf 873787397950718084) (lf 873787397950718084)) (lf 59927477723173) (lf 105180088500219139439820828) (lf 3211569)) (node (lf 1812127763) (lf 12148048020) (lf 1603336999258325028) (lf 3359079)) (node (lf 32437673631771) (lf 6778626117) (lf 9298240007368015970476) (lf 15301927012)) (node (lf 106113677893785) (lf 745555) (lf 16980476124) (lf 12886425658))) (node (node (lf 188423) (lf 1062944631225090188) (lf 139103053652125) (lf 3440955)) (node (lf 46730922074117) (lf 94905178124558541550665754) (lf 16108036324) (lf 3482023)) (node (lf 51131384569877) (lf 12175328519692063703106) (lf 1144046262788145326) (lf 10201194520)) (node (lf 3557072931) (lf 118761551593620) (lf 70926889525345) (lf 14228652116))) (node (node (lf 95118293082253) (lf 3288719405) (lf 140202833862875) (lf 3260747)) (node (lf 99516071190661) (lf 68723570810909) (lf 62129722712109) (lf 3539325)) (node (lf 4228128799) (lf 14832771277) (lf 1085498367919587536) (lf 125354795368476)) (node (lf 125906229436579) (lf 5973385241) (lf 3162383) (lf 16107724912))) (node (node (lf 2214731785) (lf 3959857203) (lf 1013431976714764448) (lf 3277149)) (node (lf 87421443301523) (lf 140200551866527) (lf 139104127639781) (lf 12080021511)) (node (lf 14966841503) (lf 1712209) (lf 8389615723) (lf 16644407340)) (node (lf 32438747504683) (lf 53332555817045) (lf 3490077) (lf 2031823)))) (node (node (node (node (lf 2483200005) (lf 16644964464) (lf 2483200005) (lf 2483200005)) (lf 90673421238059478307602444) (lf 139103053766869) (lf 3424565)) (node (lf 10403111059) (lf 4228276247) (lf 128108474179749) (lf 3506535)) (node (lf 102815008792731) (lf 55531042086981) (lf 7584211051) (lf 2031751)) (node (lf 106113677861009) (lf 51132995510293) (lf 70927023726655) (lf 13893058618))) (node (node (lf 1140924421) (lf 4228243499) (lf 9298167940976811278492) (lf 3277117)) (node (lf 46732801187861) (lf 12752216234) (lf 7315742763) (lf 3424627)) (node (lf 88521223397517) (lf 1925325) (lf 62129856946225) (lf 125354526933016)) (node (lf 55528894275619) (lf 1540282755513466902) (lf 3227907) (lf 2031808))) (node (node (lf 9961593105864873607174) (lf 7583703085) (lf 1843297) (lf 3375445)) (node (lf 117108525670533) (lf 4228341807) (lf 62129722662957) (lf 3441023)) (node (lf 4228112407) (lf 15906480325) (lf 1085497268139327664) (lf 139648446742556)) (node (lf 125906229436549) (lf 136903762026649) (lf 3293455) (lf 16913031292))) (node (node (lf 5436219409) (lf 417827) (lf 827491) (lf 3375457)) (node (lf 84628054144109948558278664) (lf 12953567408) (lf 132507057823949) (lf 1572871)) (node (lf 53328528777241) (lf 53331750395921) (lf 8523833403) (lf 12886376500)) (node (lf 102816082665643) (lf 51133398294557) (lf 3277089) (lf 17047347326))))) (node (node (node (node (node (lf 1335429) (lf 138552693194836) (lf 1335429) (lf 1335429)) (lf 129205167055019) (lf 68725987057741) (lf 3457321)) (node (lf 11879456905) (lf 11363464596172608782372) (lf 1876069) (lf 3539297)) (node (lf 119307817394325) (lf 1597507) (lf 139104127590605) (lf 1105999)) (node (lf 10625756950164884619280) (lf 132506252353741) (lf 14020102025499227553852) (lf 116560312827956))) (node (node (node (lf 13221601413) (lf 139654889193596) (lf 13221601413) (lf 13221601413)) (lf 130303739125901) (lf 123709890928797) (lf 3408183)) (node (lf 29139004465171) (lf 170428463464470) (lf 129757741613220) (lf 3285391)) (node (lf 981871590655615122) (lf 954875284410613892) (lf 8523735147) (lf 85772107743256)) (node (lf 6644129827) (lf 12544200349672429617172) (lf 14093884496544365527102) (lf 16644522042))) (node (node (lf 204809) (lf 12819226795) (lf 69825498701915) (lf 3408201)) (node (lf 117108257235091) (lf 33539064504349) (lf 16040960235) (lf 3219847)) (node (lf 121506840682645) (lf 1925339) (lf 13577312605488510795824) (lf 102265050841116)) (node (lf 6778429477) (lf 729173) (lf 3326211) (lf 14227767363))) (node (node (lf 1433735) (lf 132504104607919) (lf 106390194929471083827036192) (lf 3539285)) (node (lf 7822230220957683957892) (lf 11732696719070832476190) (lf 68726792429613) (lf 3244417)) (node (lf 12819112095) (lf 8707854109071898083468) (lf 811059) (lf 13087637548)) (node (lf 3288637449) (lf 6376104027) (lf 3408153) (lf 15033172047)))) (node (node (node (node (lf 1335443) (lf 16644833376) (lf 1335443) (lf 1335443)) (lf 26941055131685) (lf 51132995575837) (lf 3440941)) (node (lf 7674638256168252833928) (lf 11363464596172608667668) (lf 59930162274341) (lf 3457381)) (node (lf 972861642219094152) (lf 1614019) (lf 9298240007368016167116) (lf 15033171975)) (node (lf 123705863954585) (lf 696403) (lf 16980476124) (lf 16644472884))) (node (node (lf 7231862348606289805445) (lf 792728653582860428) (lf 139103053717709) (lf 3522871)) (node (lf 29139004497941) (lf 3825639449) (lf 2932834) (lf 3408241)) (node (lf 15944730714125) (lf 180325813092360) (lf 140203907735727) (lf 12886147096)) (node (lf 93469629776035) (lf 121510330671253) (lf 70927023841393) (lf 1597632))) (node (node (lf 42334217805837) (lf 16040583343) (lf 8523604059) (lf 3539273)) (node (lf 86321931657349) (lf 68723570860061) (lf 1941613) (lf 3441021)) (node (lf 990878240020267148) (lf 7315628109) (lf 132507057856689) (lf 13892812828)) (node (lf 55528894275589) (lf 729113) (lf 3490053) (lf 15301640259))) (node (node (lf 1187857) (lf 132504104607889) (lf 123710025212065) (lf 3473751)) (node (lf 204823) (lf 140200686117039) (lf 132507057873125) (lf 10470088732)) (node (lf 14966579355) (lf 1712335) (lf 16712016089) (lf 123156845821996)) (node (lf 162731479400456) (lf 14832853147) (lf 3522841) (lf 16107044943)))) (node (node (node (node (lf 1089541) (lf 16644866148) (lf 1089541) (lf 1089541)) (lf 59926403915789) (lf 123709890978005) (lf 3309873)) (node (lf 82814444134824463330082835) (lf 12148048020) (lf 13134568224772871192612) (lf 3408231)) (node (lf 32437539397651) (lf 6778691653) (lf 9298226494919463764140) (lf 16107044871)) (node (lf 123705863938201) (lf 679955) (lf 16980476124) (lf 12482797626))) (node (node (lf 1122439) (lf 1062946280693858444) (lf 9298167940976811344076) (lf 3522875)) (node (lf 46732801155093) (lf 94905178115550791936065562) (lf 16644907236) (lf 3539313)) (node (lf 85837127663781805736280084) (lf 1695949) (lf 1144045712696787118) (lf 13892780056)) (node (lf 6778298403) (lf 120960574849172) (lf 1729453183866896480) (lf 15033958496))) (node (node (lf 95118293049477) (lf 62125695688749) (lf 140202833862815) (lf 3293515)) (node (lf 117108257235077) (lf 68723570745373) (lf 68726792478821) (lf 3359103)) (node (lf 6375612447) (lf 15906513101) (lf 1085498367919587504) (lf 131951865233436)) (node (lf 99517413499013) (lf 6510288921) (lf 3211535) (lf 2031683))) (node (node (lf 3288473609) (lf 3557187619) (lf 1013431976714698912) (lf 3211615)) (node (lf 86871553228934) (lf 1144019871287591070) (lf 130307900350637) (lf 12080701492)) (node (lf 1318945) (lf 6510223437) (lf 8389615707) (lf 138550008840236)) (node (lf 32438613270563) (lf 68725987057755) (lf 3522845) (lf 16912449615)))) (node (node (node (node (lf 78582687194285503361908741) (lf 138554572243056) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 97318390292645) (lf 121510733455517) (lf 3473717)) (node (lf 84672462880915) (lf 170428463513650) (lf 130307497435301) (lf 3539303)) (node (lf 102814874558611) (lf 55531042021381) (lf 69826572574827) (lf 16912449543)) (node (lf 123705863905425) (lf 12544200349672429731908) (lf 69826438225983) (lf 116560715481146))) (node (node (lf 1677795333) (lf 7449468971) (lf 9298154428528259072156) (lf 3277119)) (node (lf 46732801122309) (lf 12752216218) (lf 8255299691) (lf 3539315)) (node (lf 121506840682651) (lf 1794255) (lf 62129856716849) (lf 131951596797976)) (node (lf 3557138469) (lf 188022394601494) (lf 3252619) (lf 16913006716))) (node (node (lf 1187975) (lf 7583703057) (lf 53332690051153) (lf 3391829)) (node (lf 117110136348821) (lf 4228341791) (lf 68727060930637) (lf 3473791)) (node (lf 6375596055) (lf 13758931085) (lf 1007715) (lf 98967589650476)) (node (lf 1026919682631049378) (lf 136904298930329) (lf 3326223) (lf 17046683715))) (node (node (lf 10805715085) (lf 417811) (lf 7181475939) (lf 3408225)) (node (lf 84628054252200188107210772) (lf 12953567392) (lf 132507057823917) (lf 1572999)) (node (lf 53328528777233) (lf 7584096337) (lf 8255266875) (lf 12080144436)) (node (lf 102815948431523) (lf 68725718605853) (lf 3359011) (lf 123159530176596))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14c61b9853088b70dcc29a437186e2116a22cc37108b114de1b9853692eb09244ba45e38286178a4dec52111c926ee4a1858893730e3c07783bc8bb7176c02e48e9882223a24dbc27904ee07142df45bb8b7600024dac317065d22a610082308c6f190c31b46318db218c2045c08b11511ae62b3849284db1b6435c426584da099403645f183fe0af22dec0bf023600042de85f0914f229c144436386c20d8c1194937926e16224d9c203057926c60e3873c935f04fc18049ad838e2052254c4ff095126ae16a82c90e8d26a609382be88a311442278884934f26141cf45fb8bf601720c1c05d030617ee2ea86c50bf52696031806105f123a616a80bd11d1268e1b8836f08f1268629084b0933f15cc2c4410b81d200ec08545b984b2097c173c2e70b7201722edc6a70bb526762678584933709cc14f499987de0afa4cbc7a108921eaa4cac57304e623a24c9c1a3060926462b985a4931f05dc180498d825610fa4c5c2d50511262614589878c0e07a24c2c565073612524c1c38f074118762b9861c930306540d0843a92ff09cc42b497d81420a224bdc5890ac20e7a4bcc38f077d25de27384e1102911061bf854a8877110419d843a91d30a2430ec61d11d216224bac4cb041525ce08f814a92e309d4164828c92df0e5422283ba92db03bc080496b81d60402450c1e50c8919b6450866c92d314042c7496790821b224b2c8410c05258e144896190c20e824afc57912bb102c2c446598cb20cd24adc1c703e1256623e81e91232124a312c6d90c4a0a8a4abc61b0511255613982a292a70e041984951859222d24a7c5630ace162c4a6c68f0925252e1c783c7062e0e8c456849092930c64257894789061214360494588060e824a1c5610741250607680eb107924fe0e3893d84e60a2a425c2c9109523ee18b88fa92770a2c453c5690741181e45386069273162c49bc8d9074124d60e3881a926703bc15042bb823a0aea498c199115d24be134826300d9247e3478490921705f423448b38b0a1a3e459868e91570f5c48f45ef87ae242a2f6c8ab0bd917a636185e88ba7174c2f745d78bae0172496c61b020924ae41c828c92530b6c181492781be0a4a492c16f025117362e686069247076414b49218162242a48fc37f08d1194e3298334923b041448dc6070d6a17aa48cc68b0c09118623080fe922f0c5c24c4905813a241248ac405121d244e23e84dd0925244624a85650745243e1e8890e913f0c5c44f490f862e0e9a485c17d121524361ea890b808e0412484c0b70745241e28685968ceb07040f846558cea170e19a85c30ca924160b5812892071a142f645cb8c3a187c2e585cd0d9e1a3c480c58b11ff157c24948fd86fe0cc247dc47d092123e6031826905f20c0a334c4930abe161a0f2c6d90cd1077e0ef800703c918fe16982868bc7026c1f781268b73176c353863e8183000406085b90d8a178a47bc1b1050d218e431863091eb035c1da48f384de099c03648f18116091403648ef88fa124a476c5730b0d23ae427858691d31b0c36748e7871e0ef203cc32f00f20cb2472c47d0959238e2be82b291c3158c2d248df90720a1a46ec78f038e205a46dc195032e1eda46cc6cf0cc31b0c33048d785c20a8246ac0d9052d19462b185888beb194419a45d18ba217d217ac2f305ea01b2469c7b909f61eea468c1ff058522be17488ae919f11242d248cd82c6230615f82c302ce2302465c6d70d91232617782f100d922362da840308d11a564468694918b0f7446248c790c20e8a462c0d3021d230e430828c9183091c03648bf83a20a4245ec35d06b6163a45dc3df0ae122e62b984e70b0d22de42184ae916b15e42c448b38d6a1b42458c1a107be04421b2c22f04620d9402d48af85d601b2456c68f0d6a198a455c6850da522a6121816700d9229e2e6861e8bef174c2fb48a58d5e1a2e366868a9147140c2c848a18b961a0244fc38f074521e616a84110b151836366860c8cbf11a443c865e913b0314149489b8a1216423e4c7c900291e6638687e500d91a36361868c8df71e6437d8014913303641dc4897834211ea44ac5a111271b5c33e4891907e180a447c0d90525223636c86ac91170b842d2488981fe221e31286d90bc9221602e83350bae1b1c3284883884e0eca43fc3d910fd2206219859290ff10941d946838d0a1a0a43ec49d076921ee23286cb8d9621e6366867e90ef212435748758dae1ab2439c0cd05251a6636186988c5f174c31746d78db21b5a438c6990d861b72437c5210a8921b6224846490d71b74314c6c30c5121a636e88678d8619b2311c5d30c452196080861b8c361b342f348638db21b22430c6650c41217e06383b290bb10442c446b98d7215aa42dc0df052d177e25685670545172602e85c90bbd216602a806c90af06fc14348558322068c0364853896613fc2514851838e0a1a427c82f0d9d19962e88664909b067c1ef8478909709d414448498d9a1b2a423c47d0386124c422c4ad10871a24420c6d90d2920fe36c862483c3001400781e0907b000402e85bb0d8e175a2dfc0010b7b16fc2de483b892620e630f88378d6a1a3a41ac273051120ce366865e8d83000419a85bd0d82194a418c4250b1d20be2e5861c905b15e42c3482b8d9a186a15cc2b9046520a63d1879f062e0e7a1a2c3450029) (ReplayFast.packedGroup 6 0x13645224a698386097426e895894cf09f413f85ba90ef23b443b854494cb11d423d844306ea0eec450833094c717a43404a6190ae06fc30f85cd03d9297e135830094af296427388370da2161a50bc4490b41150e2c388770a8519661e884030b121b3c34686610d920c5c48785f314ae0e7c27284d70ad20e4c4c28659142e07242e34a5d909e254252dc26b0609296627389f48be70c5c25ec4910aca0e7a08dc2b5012a0acc15a84bd023617cc32c4a5787220fec523858894ab192c3164895912a118a529c3d3080629242c24a518bc2198a527c3c9130522361e98385030222324f9c291052600a40e889f2949b02841d149eb84f60b8414f886b13d5292e16f82dd0b8929263678661074d291e3678661073d291623f89f494870bfc1828269119121762bc82cf10b928e613d80ed147129062b284ae942b194c24085be922317d45148a1511091a960ec82908c2f1a2c419831f03922442275c61704c10cd627583350d4928fe1c8839e8cab05ec0768102882b195420a4a3d82b20ad251dc40d09be1612513c481144d19d651d85bf007e19d251dc1b303d128e616f82a0946f1fe4009800900221aca361c7e50d85271651789c4946b096c0f84a33937e14043dd4a318a0614345164a2f89f6141c516c7f1002600240088014938b20543f68501002600244e245098a061422515c77309f61dc2514c2e505c6175a513c1b7092528960bf84688a3f152c28f83850bad006e0f4801b03dd288e06480db0d4d142628488149443287c2fa437b86f610042314a1f87420d341d14a1d85b6278a185c30b06120e8a2fdc39107ce0e820abc15502ae16920c2c5fb0309286e1b6836b0b412866185830d04d9285e0db8481130a09b228fc54b0a8a0dec28f4a158a4a168a509c6df0bf212aa508c1d70531283e48c81ea941b24a44f14a0b8886282629085a089a3134423f849290eb21d42a246c380121b0a503c4950d261a443118665051615a44844a05822e0ada501c4fb0b1d280630f85cd13a126fe3d989be93ff14242c7490d8c3624323e2c0090f8927f601a8033020127ee2fc861e923b0abc48e895a93ef02c420289f7119927e6345864693ef179c419890e93eb070c24948a5914a15124f9c0c90d4127c61e980b1080a0e824f7c25d0ec527b62be88ce93d715f44f149e9815602fc36049e78b4221a41dd49e587ea100432c451f8a3e17d24f1c5210b451186077838f07a6186431081e51206199423049e18c921ac24efc47d095d277602381ec88c323c423083a093b70c5c48849d981420a4a37dc0090df5275e28185968f5f00243d749d5888e113444249d38086060408249d1808e07c20d4c1f7090a06a24e7c03f03d9273628d8846939715b43bc49c98ada20224e3c25b009608723eac76b0ee6140400487d4938b004433d49c387260e824e0c56d0f2526fe009801100121a824dcc6090c9d26ce292829f10d6168a3f0c0db01921a8a3eec0b705111f6626e89168c17032414941fb89820006000860b03f51f5600880130cb51f4614f889103d11f36170827b0f930ab414f46fb8026004437d47c58026004434246c380261b0a3e1c56d0f8105ae16e816a8f5f004c00886a28f0307d441e476789ba211a3a6c5930f511cce0d981ec8e43070c489471980c209c238ac1c303e105ae13d829e813b05ac04e80f68e230c94016850f046d1c364d980108e13047c15f470584e61b1c380c2890dff20ac313427784ee09e42df46f786c20d741db46ef8d8a0afa15dc26304d222bc15d806c8dd70fbc16146d981ee0422366c1c70ea91b1e13982a08d8b04941a146c380221aea35fc30f076d1af6119822f09e613fc009800903c501ae032806a802b1c6400a46b58e221ad2359c7210d651a9e37586a68d471c7435146a18dfe1a8234dc6f70d351aee38687c88d0b1bbc342467b8e2a19ea338c7250ce1196e379865a86931c241a4464d8e0e1932320c0310c810c1e38183068caf1c2432b43498e0a0d22009c013069100260048348802300441a440158faa005235ac7cd00291ace3ee80148d4f1ccc00a46a38fb20052350c7af00291a6e3c080148d0b1d3400a467b8fa20052338c7e10029196e3b380148caf1f1400a464d8f860052320c70100290d0e1a18014860f0c1c00a433986720052187c30f0029171e32085c68be719042f943358cf60cd202ec67b00b9000633d80008b831a9c2e045f58d8e17d22ddc6c70b75190e36386a28c731b1c31c45cf8d8a173a0b0c64302c1182632186088c23190c30845dd8d861772324c6c30c91176636685d88bab1b342ea40978d9a025a319c6cd0c65007e342801e8c971a1433846018d0a19322ffc6b50d6517e635a869a8bc31ad432541a98db206a22b5c6bf0ad5177635e856a8bb31aec2b544c58d4213121a8c65b06a10cd632b8334835317fc0d445d58c0206a20b0c5f902c1025e2f0809680bb177402e45cf8baa01722e2c5d900b9007e2e7801e8003171400045c18b8200022e3c5c700012526189894893270f2c1dd4941806a250247cc06111f1251e134899292430c344a348cd87a22482035c06b119923c61e489b891af09ec46b452b86da14aa229c36b08a514d61b988f0864f0c3c1934049806e01221c6c36f07190e2e1b7838a81ef00e407b453386e614ca194c30f0651)) (q (ReplayFast.packedGroup 6 0x2c46155879284a30bec1288ae8961f0ecc1d880cd061d2c36123820a95870b5c14980c90e91285e26d88ee8bdb28a42eb844d0b4914fe2da8573089217b450b853f0a7a2b0a2f6c6db0dc2212434185850a82118a07ec5ed01f92c2e155878c961309ec17082a696072c0c3be4b0780920442582c10d00420442581c2af0e5d2c062088a4e918f0f544634aff902620442d7880c95fb02f4057873892bb0b543df47c58ae625723a7c74f0f892a6e1e5844915352bee3fa84f50a0e1eba280c7f50a0213c43d74105808e0f5c082424b848e092c0d74af985960ad257bc1c704f2028c14543f987f2111c2324a1588fe285257ac52109592bce4a688b88f530ffc3d44165822605940874af1847612b2577c0a705112bb605385ba95d7071c24c4ae98332062c0364ae7832a0c123d3c1770f4d2b9652083ba95c715842c54ae1907e03bc1514adf8d1e23b2432c3c901de09cc05b88650fb917ae41b85ea95bb19dc229432784d613fc25084a30aba076c1a9832682ef05dc56dc2ad15b303bc1e78ad5077e15a42b28ad7854629c42574ad58ce619bc31785f90546159c25749e9855a27a2563ca670bad224e2d2889308c92b0626b81b70d812a0e077897890eb21d42d14a81820227e605280b50b75279e53382a29357278c2908874932f232c4f1498f892227e419648a18aee25bc56c858890f70fdc3d4c5770b111e6e34b8833073d05de0bb872c8f2f0b6c4c7417782ee1e523bdc6c90aca29f237dc4b30ae11be62908ac682ef1bec3d487970df21e7c3cd87a115821be43cf856d0f5605dc069877a82ef1e5c37c879f0f3615b44cb87a1079605dc0ca88a106220ed20bbc7a10df61ea43d589970ae616c41e583b5062222840bb887b13562a0a450c113021a00ec074832f11420f023cdc1a10ae215b43d5879b07e6109c20b877b02260ed4012804900c202241b884788ef71bec3d48573014203643bd82a904e626ac1448619105e20fc42086cf053e12c42ce85888f371bec3d4847b07660ec405080d901a6035c1a9877b06520aa413989ab09660a243d286190e8f148442084b08df31e5c37d87a9071e0f1c37c87a103421e6c1f9841114ca11d43a3803b022622c4061882982e603da3cdc571078e0e3c37d87a910521e8c25987a50ada1eac2b985af0a42279c25884430d2e1a7423c88330c020dd41d08331014200ec08946f9878e0e3c37d87a908ba1be23cbc3c307be1e841ee879f071e1bec3d486f9880620a43d18ad5073e0c4c18886f90cde2a0237cc7a10df61ea437c87970f3617842fc84af0962157c2418ad70f4a12cc2b684a10f56265c26785b10776161456cc8490cd52b5e2da837f11fa148c022844b0cdb19b4231444b889611144424ad5871e19740f28a8195020eea414c48708fa20a42578ad38bf2198a4adc4db038e256c302882b0d162b4635c8286959f136c55748a7816e2b3c36a86cf0c4619844534acf816e19442c487dd0ac22582463c317118d2b362d788ec9597148c2a44ac989a615d42c349b7851e26dc144487b90f61622528ca51066527860228383066227842a44ac793c62b1643884b09587161436584628cdb19b41dd4ac187e6102c1d980d30e8d248e06c892291130dfc23346c791121b1a556c62d0c52192c36e8aac95572aac2504abf8222044c04c80f6957b03641d94abb871e0eea55cc0d105252ade2b284aa956b03bc1e689330ad20ef2559c565092d091625984a106a615742aa82450a6d2ac605785ee955f071c4774aad877a158446749e98ad20a7a200c3f5080227a2555c02d064d1d3623e874c955309cc4284a87883a164a3cec0ef055a2a1c0f881770c06181417f883f0d160b6c249856712651d3633785f9095d1bee3a6856d0f56265c37d874d0f421e743d184b30f4a0f2c2d98521153712c434e86990c961b741dd8561142d1e7623e84af0d2e1a2c55384930362071c148877a8df72a6c3bd874d0ada15c44cb86fa8ec3101454546fb8786164c2c883f30ec21e743cf80bd071e1d1c1dd84210cd61bec41988288f3b0f74219872d015e1d1a3b0c3f3078609cc545879f07ba10743ce872d0df61d8415580ef0f4607341458aa507812a6e3a685710ada0f0c2c983f30526265c05083ab0f3e2a2e1c783a10cba07941dd474d95161e8c3a6879f15362a9e2678590954b192c310474d8b0210943a64aa3884a0f640d0847b0ae2163c1d8887f06ae126c5364aa18cca18b254dc47d071e0f1c54d831707e62a7e2488a9d915a0e7a54dc3c7071e11f418b894b09221a2434881e50c020efc1dd832d065e110c1ba80fb08e20f7c3964a998d2618244e848c7816e231a0b4c16906e12a5e136861890530e3c1cc83c710511e762c8859309f21e7254ac1d505212a4e1ee857094f314841518a7109591e763ce841d14f12a4627d8590951f192c34e4a8d90d6278a545c5930b22106437d4a89884a164a543c1f11236040a542c875142d2a0e149877a950315b44cb4a7f83a6076c1a246fb8f3a13d428386fa94fb21042574a7b893a15c253cc42f0df527ce4f98762940f0c5c48788ad093123c64998a5511e1231e15781c7140e159c2b288c70515281e0e38a0694ef109c53ac0d3076529ce14f84b114e317e43154a6f87620ecc536c02b065102b601f80ad020929ae2b185a2948b) (q (ReplayFast.packedGroup 6 0x1d1406b83b50622077e24a8689035f21044ef40f58ada2c44060c0c11656006a060c01b0ada00b401483b507ba1d1415685ea810b006c2b68325010a07740148793076a0aa42f5408580360c942b684a50ade0ed407080d7167d006e2b6801b01821e4c13982a90bd62b643a280d314ee204c1e5817f01d22314042810c8183030442d801a818315b406081ae81c7080c16140c18ada03d440d847d01c606c400d812b073203e41ee80d3076a0c4424a86890d2620fc311860903be1e4c15480c103d9077e0e8860b0ce1030640d87230fbe1e4c0f18273127e069415180930032030207ac0e30ada006c0e981d90ce21e4c13982a90bd6220c40983cb167a05fa071c56d035e03d42b6877900360f740698a7701c6204c41383cb03be1e4c13982a905a605fc53080e9007623120efc01b01a60a4a07ac01b124e077a071c433076e127c2c7407389f21642038c5b50b19006e2b680f50f2609cc3ae80e3055201cc313882b12fa01cc31585e10c4e20ac2b68071104e03d43c982a90bd609cc3ae80e30036204c1da85cf0622215c1438aa90ef206c440d84f9094612cc4108613879617461bf832c80e715b407a8793055217ac3ae80e300e5173e1da83b306b610745864073855209cc15180ef0e8a266c16d87250ffa1f042b880730ef20bf417f818d125d01ce1548273037e21f440d84b3104209740f4860510560a1a038c56d01ea1e4c15485eb04e61d74071801b10261fec391840b00e2173c30c861f105e20fc2e686cf13360a8c0798073037e1744173857912a2162c2da84e70ae22084259881a8ba309540f440738ada03d43c982a90b9e186441f899b05b609cc15180710eba006c409840b0bd61de42e8807302d61eaa2e8c56d057a07fc59e86708b9f15b43ae801b1026038c07a87930f820aa42f58273051202840578745079605fc074810d021e0674024417f85462b5431583bf0bf22902039c2a904e61fec39186190c3e20bc41f85cd0d9e266c15180f30b9e0b9c30989510b6a15c44108261096624d40f440718ada1d7400d881301c603d43c9840b055205fc31286210c3e17442e68701014204e4039807103dd1c062b680f50f260aa413986250c3220fc15180ef0e8a03a403785eb0092043a312c06f0ada1d7400d881301c603d43c982a90bd609cc14480a1015e0ed43a2831100920f2c087807901d2189432245eb87ba2b643a2424d8d1e162a07ac56d01ea1de4439829103a219c207ac56d01ea209c00d88130eba21cc14982910ce2028406c81b103aa1d1440d80ef079a05f4156847d09ce03fc2f5849281eb15b43ae801b1026164c2c88361083a2c3427c84f10ef220841498291014203640d8874504ba03bc1e6817d055a03fc48d81e881c715b407a879301c61c0207ac56d05aa0b4441387790b26164427c841d085e2c32071c56d05260a440e881ad0ef20b5c16588270f8205dc2c982c3057a0bac2f1401b8ada03d400d87930ada038c0ea829501b206be56d874481c715b41ec8adb0e8a036458e401b81ea003c1ec856d0eba0a1455181af0e8a038c057801b076906be13983d90ada1d743fe8b43076a0ecc43f8a7d104e0b545a282a91676215c259849d09361de410084cd035e093422d4b458ada186441f827305520a8c07487c1034204325a1c3d901422d1400d83b0907b01141ffc0411079006e2b6827307b21fec39187df0ae212cc24d882110620aa441382d516860a241ff84130c32187c41f88410b9a0a7c15184b1095e057407885230a3a2214490825f00352d16050856d07b20fcc212882705aa15c45a1c2730966208415482890c3220bc42086cf096212bc2af858b0a761622551c28501ea003c1ec856d0eba2c740718b4305aa1f045518826968715b443e881a968303dc0884a7d882e108c00940f587b215b433880f514fa2c740638b3f8e8a2c465888ad894fb15b433883d9019a2c7243ec47d04e60aa40e38287109b29f430c470190e619c207ac56d0ce21d7438087c10ada213407a80cd0f260b545448826909b0aa443987928e0315b433883d90f821c0415485710f26033443e82948e0315b407a80a1019a031c3c9874504e603bc38082a281eb15b41ec83b3082e2b643a281a10226043402480f501120dc44264b3d8ada03a40778745018e04340878085810a012259dc857050e1de40d88b3989ee128a4abc3cf12ae03fa441c0cb11052c363fe8013002219c2550caa112650d9e1a9838c843f014c002802d0046087c11282bf011e0d9c09f81268ddf0ba416181ad04150496092800f000a0d1c3778b0d05852ade0f28841156e0efa59bc0dd0d452cd627a859094a329441cf4913839a244a599c2ab0f1d2cc6154878a965f14842d98a9a8cbf05f4202865f165b02c448a4b2b81c20a5218dc38106650c5618a831b0d812ca618b8494964f15cc2d885a0962b1d5406d8b148bab09ec23e81f7037612bc2ea8696898b14740fc84c4964b0e3c20880b112712c8e32586908d970f5c1bf85b50d9512f62c586cf0cc21a3425e4b2185a607341464b1f88062c7c47d497b906621244bd4b1f8d1e163258ec3b507660d6c1944b1b8016000c00686a08d9705f420584690d96163258cc1b105292c5e52083be950b148454249ed85c227b258ac67b01921d52589c3f30b252b7e26d8adf142d) (ReplayFast.packedGroup 6 0x22fc59f89c30be20b6c0c981ff045a092c59d8b47942e2bda5a1cb43115d2d1636e89e2968706641824b3f9386004c2798b3b0f7519a630f882f106e1b3c3344b3b967600340ff82bb06092cee0068ae905d217c2586c0b708060f4c2c286d50d9e188c330893a96072c3458188208c37186c07f4b038b0216d457f4a1785521df20f3c5af0f81064e0c989c303fe08b41258a1703ce201c40c8b03045e07443c88b3b15ce2cf646387429677270c50b81e70f7d2c0e00689c303fe285c0f382bb0f7d285e00681ff045a08cc15d85910f7d26b643085ce926302dc3a048d183d222444cd422d845a17c20c9c1930be10bd64d6878c832722040c988d102da00340a082f490b7205c40e84db10450bd63de892f0609064e00689c303fe08b4125885b011608bc35e81b112620b6c50b82f503261eec58187be942f0b6c3df87bb0f8216bc2b989e30db61a2c50b87b896072c0c57bc77d0f722bdc567424b83a6092c11a4adf83fe0af4161816d045a00344e182650d790bde2b988ce849713dc59e422d83fe00344e1805900aa004c45782f5058605b417b824b049e08b426648598f6e1eec253cb2f0f81079e28684f90025050642d81ff001a270c2b684a7057a0b0c1ec83dd0ade05b442c81e715be2cec35e814502820eda35ec2330a0a1af242dc1d110b5079e0e981e709462cf6285801296772cec405873b0f1203bc4a44b3b80362cae5978b1195b61cfa42cc24310b12c362d88afe95ef09cc49f829e90b30aec17b44a783fe00344e185f115ee074c12584a70642004c27b82c3046a05b442c44a783a60ec4253843109ee004a57bc5f103fe001c58e8adf0762050c1614adf83fe0034003832906ba0d6c1af82330116090c15d814d02da15b417b4ad989b6126256bc59115a70d842c94953808a254a565c2e1053d2b1e41588490ca20a22554c0b904ed270e09088d08c2f02d430b47d5814a270a12cc25f04b21f52551c2ed05792a1617482c0914b14844524a8384120b0a53ec403074d29de2d282410b4129960c0804302051aa602e86a8840f0ba410382bc897b139c18b84bc94c320cc49d4a31875e1282517c1fd045d28ae09082be9447132415e49e1833201440a849d58842164a4c9c4f10b2124de208838f078e24da4bec1c5036a16fa4b0c4fd09de28da4afc1d103ae1aca4a4c2a908fa09cc56b493f8c5e1a4a426c47d109a173a49ac121029d244620280bd071e0f144b1471184be2782122c4fd04890c8e1548710807f0c8c01f48fd85522aa2092c00b024922a620185b10ae6162436481e50a330e3c22489928a23144419e851890ef286c488451f8b66147a33ac2ad0ce91c461398a60807f009c3884033806600fa18ac309062921962d98a848d8f0aac363444b86d6112a228c36b08a1214e2d788768fab0dac4ea465f87aa197a3d7c2af15ed1eae2d78ade8e4b0b3c4af46ab84b22b2a34ac2ab10c917461e38a828b9f0aa449f41a9850206a20f3c4f703cd171e2a387d480d7018403545b987b629da2b5c0d11445151e27c8a308a1313d451744bf8a1228aa11cc7f50f5d079e0e988a881eb1ff40048b0c80372b6c00d403f808600fc5634021926618bc2b5401b8ada03d43c98021003606c40e381bf1036214c3bc401b804214e42b6801b101203d43c982730b9e0e3c3fd872303ce094c2a382870c32187c41f88410b9a0a7c15181ed047203cc03b85c90d5612fc241852b096112fe420826d095a12fc29545478ada03d43c987450e4a1ff43e082fd060a06540ce875d115e0b1c3d541e78ada006c40480f50f2609cc2e78745131207a405e86030eba20fc14f82db0f82065e0ca82fe804315b4410801b101203d43c982730b9e1d143fd87230fbe00841e183df10260dfc0bf80e901e603c40cb85b913720a2c01d80a1017a25f408441978ada0f0c2e780f50f2609cc3a2817f01e203cc1ef8813003620243fd87230fbe071c0da81c5103616fc2e381e6804315b441080f50f26173c3a2801b1012065c49a856d01ea1e4c00d88090e8a173c0cb81c50e461f7c1e3827302fe03c40da85bf0b8e03cc3fd81e70042204a0f3c3c7071e079c322864703ca2104419896f0962252428e89e5073d079e1bf81b10ba223f4188804503ce129c2e284cf0a46151c34a84b0804315b400d8809078e173c07a879304e605fc0748745071e258408681110076008402480610112299423c8a4187da0dc24b0c1a10f81065e1e3827302fe03c407980e90ff61c8c3ef8961102616e40cb828a8b73186430f883f1082173414f84af03d207b42dc848504be01042df8a4a92c30f1c139817f01e203a41bf89b90076043c0508961051526e60f689b9066125f63ae81950f8123de41588f692c3186431081e5108218044b789490ba1065e05080bd021a065c3ae491b862e16442c984cf07e62a7447d40f58ada03d414848c588fa0e3c1e38317095e0e8e56983a291070f1c1c7847d062e1254344869103ca180433283bf065e0e8c43ec0e90076028408740f58e8a06c42b6801b01ea2022380c69f0c4b18240f445eb92c20a322e7c56d0e8a0aa43c982910ada006c40482a90f2606c407ac0f51036059623e831703bd03d62b681d503ba227433840c184da1a22042c16501ed006e2b68085103603043c9847d00360aa40e385eb01ea)))) (q (q (ReplayFast.packedGroup 6 0x211e20e842f166a26fa324c62b0c5a16762fc864b0a3f0f2c57243f58fb615cc50c437b857a2e0416141ad8c9206b42d985b10b3a1eec3df88a3152216443b187b9099e211a0d6c64905c21e5416d81ad0f6a0dec3df84030ae6192417182e50dfa1ec407c8273055223a422483c516be2d6433e439d8f7e1d8c4ae8a430b1106b60d6877c86f71924170879505b606b43be8a1704e60dec3dd88a31522164c2c887630f72133c519823508420b443a4437b8f6a192416d82e10f2a06b43be8a1705c60b9407c83c508921bf43d687b116da186433e86890d5a24ec1bd83f307ea0e743dc859513fe133c4f7851e927719f432e861908c62d7c1c2893b0b892db62908b6c94ab2ae43a446498c921ed41e58b7890b314e442c46498e922dcc15487b5078a295203cc64900f12e060b6812696ff0354508440187a210025bec11f01c600421cec1c70b9e02ac05f839d142a125211dc23b14d729ac14f431f83920c7a5bac29703aa07743514acb883a2b2a233cb750f6e119c1e187b50e922de65bc865d16b307945ac4b7b83ae03140e886a0835b0a4c14882bd018a03540d686a096f30e3c2028b5d074227643be493b817a24ec1d0839312f92dde05e883488cf119c5bac3dd0f79009e013832888cf1edc23382a916e5119e07c846716e72ae43be44678f6a1bf43d687b102560f0c2338a5496bf11945af8462953b16442c984cf07e62a74575446785c60b942248b590cde07942f085f90cfa254c258818314521674293846694ab266c52a8b58914f198c2af88a6863f0c7c24a4b71862e1dc25b7cb1d005a0ed2225c95308952db642086d7095a157c504436f86de0ef25b5c0d70d4520ee2b1855f10752da60d8888296cf2cbc3ab4aef965e1dca0c4c11d031115562aa827915dd2b1e2058ac696cb11f452c43bf8fe21d421cbc39701260efa1d1c38f062e0e8c4de4761817a1d825b1cb2f0f192d8623e8317153a125219ac8a1077619b4335837f06ee21242c4858d0aea0cd25afc07b030506260c48148825304a40b6814896bb101405e898296b7033c34d455592fa1552233c46508ce0fd42fa4b5988922aea4edc03512f115562aa828688030c5c3458833038e12545ab89db08fe12042004b57862e1a2c41989a7121d2d56030816702122d4e0118048947b031406a86a2823728f408d4b51885e2cfe0048013167d23d619288f489c7138c027821c969f0b543ac494d929a161a5a6c19d031a01b25a5c113076a009458e45058eea1414279823889fb13f4277823896932ba43ac4b478c8e0cb25a1c50b09ee08e259fc0110d4d2cee0048011002619ea59bc0cf01861a8a4c7c37f131d291e523899e9487290c36a4af781962cda574c421086a08e256fc839092d2b2e2178aac956f0d3419640f5885e107407a4aad8022002400986b486430c9419083490022004c1874aa991a2164a551c669050d28ce3dd84f114652a3647d880a94db164c27c84210d85040e0ae81029487188c42b47ed87aa1fb2512c425116d092e24d858e8327092c0c946bd84961af20a0c24b0281270e1258ae89347092c521400984960022008c24b00211c36125870c925f092c49742bb84960aea009c24b0025022e125808a9193092c464426584960992479c24b11e5215612588549183092c46048af849622ba036c24b00d920ee41d8286825305240a883ef0251258602c822f06c600a40a8495d8f7e0b4c3b1490992ba1d2246cc025065100ae1d8802b0765234620e842f047122de1d883b3117a29b2453c8370921187630e82868ffb240c2f747f58fea20523fcc91909291fd6463880288cf11941a584668fe310cc20e842f0e9d1fb618b89088fd3112455647e58d16244a3d9c3cf01de2ada3cbc38514491dae12982fc8e6f100c45346ef89be1632125c24b0fe9104e26f84130b1904d637782be826304d409884648aab2aa41474373951a14c21b7c56114110cde18b84db073e23642c2424b80361ecc56d8737066e1fa4597824a866f0f7c19b424b84960dbc2c887f886df1fc41b9836f04961ecc2aa87ed0ab209ac3b5847d116e29622aac7f504961fc41b78373096615523c2c1bf051d195e22483c0868309ec565433f8892233c3cb84648497092c3fa43378342268a125c7f1067e0d041b7837311a21fb44e284ff12c212cc3b5856d0ffa092c3c281bf05a60aa4139855b050e094c4c3424b896615c455187e5049622a43f488bb1385092e19f8341066e0b5c125829305221d3c014860b0cad2a8e1ee89c395b61cda46ac68b11f52346267847d11a22b6c39b84af0d2e1a2c55788ef0f0a06c446a497f838e0aa40f648d1899e1f94459c47d116e23ea452c8b311f514c6154899a84a30aa44bf424b85a62a543c240eb84fe03ac1514235838e237c55741e783ce1eea116c8a511dd06ae40080b70e79064e57b833d001a07fc116819305762a8c11985050a622d0c0ff822d001a0aec11781ab04a1064e0ff800d0326092c11a82c1023a09943dd424b83262bdc0ff822d049608ca11ac19315ee07fc11688d1049608d2468c25305b6064c0d881d1142e2b7c468424b8a0a1eea0c9c8bf138607fc116824b032617c416d8b4695ef064c00689c303fe08b412585f105860b6c08e8b3b046a08cc0d881d104a60aec1328a1715ee2346468878c9677) (ReplayFast.packedGroup 6 0x255c2b68b44907b09cc14386190c3e20fc42085cd053e0a8c25781ed05ca0b8c07884851079211623e8845155d1f0e0f389568ba32a942e846d18cba07942e8412982ce04a231cc0ef079a112413983c10ce618bc15145ff8c720b6224bc91f0b09079e24b87b501b20f7456081e712761eea0f3c1e70da21ee20f3cac10bfe1efc24b87b512461d8c27081e68da32b042ff87bf092e1ed426d81e6810b009404245ff892e1ed406c856d10fe027a24bcac1092e17fa350c97b168d17fe3dc85ff15820f7c5b482948bff028446287b8892f15b43e083df151e1eec290890901d2125c06280d5152a1a8224bc295021a043c0ee819f0091079e1ef87c30d9e1a3406c8295076a06c418881e70f7211f424b41e78ada1f043e186d10bfe248c54787630f76079c12e886e8f8729543e1801b0b3215cc2d881e70b161edc54783f307be1ee44598abd0f691f0e52a88ed0f8529565bd876305ae29525bdc29316f60a425c3c57509ae16124ddc833109226ea5c2c1930e51261e0df82730552261c31f4b838326016402a8057115e1afc515ca2b0e192d4620e8b50835b139c0d64b6d8a3a2db25c0c275039a0b141434b43915e288a580c203057608ca542c9c303fa2a1239bc3d30e6d082610482bc958315b404f4847908e164a421c84313792aa6154895c94db0cec1a3851292af2b6c39748ad915a0cf2474c4250761177e420883f0a42177a354c27311d10216042810e82070554081452b86da1aa429546df8dbe29b42c841af835e191249ac0ef12ad00fe20f8934805f015c017803f040608ba54bc4db100129c60398aa88d97136c365484f92a2213c4254a2193262aa24e2c41f145923fe218841f155923c61ec83b08d8f139c0e688ee8cef083c159461b8c3620d22e3c0db019219c20a7c14f00fe052a2a3c5470b8e13c43b9453381de1b1a284c8ff0b09130e0588b0088a7073448b42a18a1227142788814834f15e454b415f82be114a0adc29f14e2277a010c57907920e3c077827b054223c401086270c5a0dac18686331066192c15982b513b60fac0ad84c3034e114c33b89f91441132e13a89628493132c1248532836706cc0d4490d816e24343ee461b81de186a312cb65038618943494a3f96861dd2377c40d0ddd27fe2bb89fe9437286c2b987f685030a040fb88e2942b28fc50a849515821242555caab09452a5e13a8a97109509de2df8277037218fa51fc3fb147d2df62b3849690db0f344364b7990e628c4148485981de0f342248858956b00540e8877290b31fa4499885915692dce26482c296df13d4361492d815e24b41474af3839a2bca1d6c295075a12925b6c4830955147e224851e96bb2d741d94b6b81ba05425afc0cb01ba1ad24afc95f0eed2c3e0158b0e96bb0ec401580cb061d033607080cd00290e561f3839507752bce2738af296b7031c5b54b5996b2217c3514b59864a035c1dc4a09805a0c3a2a4c2750f4d134e290857310821a6435686dd0a8a152450484d309be0e0c2284b5591fa1bfc2984b4587be027a58cc0cb01ba1a9a581c431083e2df249dca8f127529ae17b844903bd238607080cd0d4d227e27284908a4b2cdc44f44d58dae20fc2928a6a82b31b5c41f815b02b22384150421f8676087a116c25d0459131626a84c495cb0f145ae421f80c2087a450c3f711410e8e1e383a293670b8c4d94a15861a28523b0c3c50ec115fe0b88b54898b15fc26247c58b621f1217bc5b105ed28ce0688a3295971094565435f8b022c0a013c35f004d2b562b283a4958702ac13cc27905112ace06a80c50d65227e0a880570d4521861e3883510c2227a3eec2730fb90cf61e3889e848b0cf41224a8f87be1bea3bdc75b01921dea53dc04703dd298614882930c162a54014801494871a645a2413382660e7a519c0c316b528c60eb81d10d4528660ea81dd0029280e1c783c7077527fe1fd858893df13844cac52110a524261e3897911a72a3c258422d83861374116486988fa27d23bdc77b0eb51f863f087588f2b1dd43ca875890b321a4470479583261f823bdc0db0d6506b618b81ad0b09165621a85948cbf0dfc32f47098192036c00a45958a0e1652370c43508422cfa36fc435120d16964158a608af709dc143434f8af6111c2d2434d869a0d3c24c409f813e1f022cec0d508cf077414c439d88fa176434b84ae86b7031414a4335913a1ad20d6c6cf0d1a1984559839e828328f4149409f8f6e21643df85b1035a119c0a0877d01b20ecc1da835b0622027c3dc847d066a0bdc36d868b1632125219ac2db05c21e5455c89990879027e06c87bf0b620ed41d9835b07e623d4491829503aa1d8c350844907962b0c04f81df05ee0a6c1e0866b1092267a0efc6e10b3a1b7a04fc44901b22ae421e83ef013e03a456a83c0828321643df81ad0f7a119c154827311a60b6c1708795066a0ed418881df0f7223d40a043358f7e16c4069899508161d220a0c4490f7e15cc2d887ad0f620ecc1f9839d041a0f2c0a08909133e1dec19a414182821c2435049958142034c484899492bb213c41a48d38b620bdc435899a90b306b43de846710b21df406c83b511a624ee5b7829491a729ec14a4859835a1ef449d80a1109a1ee442c87bb11a612cc5188a029277119c0d683b5062224ec3dc81df838e11f40ef493b8766)) (q (ReplayFast.packedGroup 6 0x91c4d44223905e1b3c1ab40d7864a20842b984c9099e0894111850b052228b43c682d506ae1b2436a86d30dae188c34180d7076e0ed41f98417078620341af833e86af15cc476858b06be0fcc478413b903a207c2648821099e144428781fd044a0d841ab82910f1a0b5409d882f0d9e23b41af83d9088a11ea09dc6f701af028406b883505561cfa001c003027523060018aa484cf000c133426f800609ba458c003142522be001890090ab000c580479980062d0a3c2c00315091e060018b828e3b000c50445d580061752383c00316b91c0e0018b0e8d7f000c35f46f380062d32362c00313851a6e0018a7e8cb7000c4d1464980061b122dcc003125d0c3e001830e8687000c1a1434580060d1215dc00305750ce600183388117000c045453580062322132c00304c914760018534892f000c479444580062152036c003118100be00188ae805b000c036402580060374192802d004a1444497802e866f1bdc51642b98036207210fc56d1039055e16585b8820f0aa441a40e785a21e12064c0db01922ad41484067952e200a032c00306aa0d8402b811d027e24bc4b08237057207f410f806c80bf11340ab8464807302bc01bc2d51069003620880bd05aa00341468621105e199436780319286162a006c5630ad224e2005c4030b6a0c5c26d83370ac2159424b4003801a002c001805f002a00c438e803700722b6c35383dd152612cc087888f0cf60284426869a80bf0034005800311622d1c35a403196360034001800b11621ad402f806700ca1e6456d86a707a200dc01c89ad0cf628cc34d82a904e6039c0188109032a1a1448882d505a21acc44d865a806309cc154817f01e203cc0068003001622c435a87030e0e00c40508107060a0bfc12986f305b6262400a899b14e606d431586490a4614742f084450f01039e01b80030072002c08880e7021d28ce0068003001622c435a828514661a14202871d001a000c00588b10d6a0f4400d82930892028454549ad801a000c00588b10d6a017c03380650f320f441c789ad0d3628cc3428405052206c45b049ad806e0034001803900162d144d6833c8b4b07b42d286049163003400580030e3a00e401b8b1b11622b6c3534b7384ba261a5b5c4b50ae12d1e006800300162cbc5a38670866f0c5c1e885b508060cdc453c8a7073d039e0ca80e696d302844264b478ada1c72379c27304a609ac37981bf13110d661ac838c8c7716fc31d4a33832a00dc0068039146604220c0c18108d118ee31d82d8968b028405e8109032a1a12010c2ad00412d0604d889682e705cc2d34b1d82e2169a583c24f0a6d2c1616984e115990e161c2825f0a952b0636986910a112af63328942916b100c45a413b82762a12552c30505fe09a44574aa38b66006a24dc5710b1e126c1d84a6b959a006a52cc27505920a1a133c26f0332270c457826684df0bfc182826f115d2896581814a9427270c54281fd027a08ca496c3d7008e24b2456c3dd1117036404247d98aee0fdc2c244d585c61352047c023011d12762be888a852b0a541da802d093a2c722f1c8ad0fb104d6149829105d6178c5b98134931701840438b4084cf099c17e4947831a0bfa431c2b510c6161a492c05716d52406542814c84f3136c24841f18d162124480407d8302010c234807d03e1028e0518278917b21f43de489787e22492438c2750afa09b23c0c953110a175c1bb85bb00820cc2126c24d16c9175618282fd033a22ba2dcc57d056a238c08a81170f010ffe2dc81a507fe200425988bb0ada006c3ff824508922aac0ef84fb05ee201a1ffc3ff0ada20244ef86970d321a2c36e830503421ffc17b8807114616443b684cf10d10ffe13782670f3206340a9806504d61db4129856d10120bfc45781710f3e0ffc2d3cb05160d0ffe2be847d03861c2c3e387e307860f7c3ff86ff0892277c58485a70baa1a7c34e80f10a52182430081eb12a60ffa418c19d060906961ee85710966021406c81a48caf2964126c4e704990ebe47187a6834b0f7400d85710966284c04283af0762031c06b80a1106211f4426869b13be1a5c34e868b0c96069443887910342296452d875e834b06943c186f5084a228c217841d0f121d7c00983cb038612ec32b896f01e20c5424a48318f162cc43aa853104e6189c37f882b101628944c58818875f035c0508329075e22f41a9889710e220643c587551062202a438c871109a1e42438c84d0f12277c43882f6810b2c741da8005010916e62dc880290630bdc16a86db10921f122dcc56d10420f742dc8571096a223c3c685310dfe2034418849b11d11bfe22486488b7315b441083dd103e15c425a86ff0eae16e4535880c8dff23d441087170fde1f4c37f83b5093a0a543c682d5055214c441e8627037e21243b987c5101a06844a3804902251bfe05080d90f1a0b5415485310dfe20d2509c0d3032a2d2a086c0d90219169e50985a6951f151c2c8496792ce162a1a4c34900260024008830f07610dbe0f286d706dd2536551883b0ace253252ac523096127c6022897b84be07ba49dc1bf03d11fe623e83170ff207b2491c57904d921f63dd886f90de15c425987b90f861df40e38a1715b6277c397887d0d3d247e4ef896503d921f613986230c5e182449e82a310fa07b243fc38f119a179c41989f090df) (q (ReplayFast.packedGroup 6 0xda444a8561077506261b5836908c60fcc2c987f6821f0b4c475409f86da12aa036c4a710f90096597887c8047168c2d082e308a1005e00b880d0046203c259864315b62a4c39d40238c86248c4058023101e19243c481c7129203a456d891f0e7600ec1ee810e804721c4050892e802f0cd441688710f6e14e4321833f066a1604142809f05aa0b243a987a103262d7c03680170046078c35a89370d5223ba011c35f124a062c4588025076d005e19f8335013e0b243d082d50ea61edc32188ff04060aec00b881305da26bc1604017867e0cd404f82c90f420b543a981930c862c0c35a87b711fe080c15d8057045e008c00b83f300da202c26d8b5f12461f9c3e5870f0ae6161436486d50d9e20fc31186090d1a289c12f873b032a062436c425f84e6071c3d789d10b76097c51487c880db190c19f806d11fe2c0c10184f70d360aec11841db89b6071c4a6406d8c860cfc0c98b5f0f02054403681db0d51027e407801b013e1cec19a85730a4212c434f86970d3a182442486010a82161a04fc3350ada204c04f880b038e1eaa04fc64307ba027a2a0c923008e20442a081ee90230f3c198457b936e25f405f857a8c87190c40847ff857608ba354c18b0d8a16e4517464391e21e8419f87b70c8624043a946438c921e243ff8643101a0cd42d7857312461aa249bc33f00b224da480c8c103161b142dc82e905f923c6321880d11e2204c19a858115fe248c4f546438c8624ec3db8753067e09ac480493b8c861ffc39d87b70ea6203c3248789016e24ec13387a0927719243c48923066a212c30c883f0682006a49bc33f0326015c02a86b5005e28aa321c8710ffe248c19a82d516ee188433280bd0822203c3218571096624be426880a9247192415487888e0b253c382490191b60c12479c0bd126d0e9618b83a50aca09e2478c56d101d23be08f8a249193136c566487592a21b240a7c83f068101b619f81930d6a047c581814f00da052a19fc33f10e319243c44857909220cc16b8411006119d633a81ef008617123b7c27b1245181e303828e818311f406088ee867f1dbc42b8871101e0cd416982510c3e20dc3db833f09662d94405433f866a0b4c154887504e62a4c2b887ff07860e3c457875304ce1e84170833e915f02f4208896290eb1cec155833505a606fc128861f0b9a277439d4871901e0cd43b782d304a220bc36783350ede0b4c40684e114d5215e154899b066a1dbc16982730c4e20ac42b482d8b5e204600d880e86bf0aec2dc8221023a22ba04fc6490f120cd438787cb0ae212cc2b6801b101a0d7c04f85730a4209cc1548a73136612c416d876b09a51e66164882c8e0b172c146464985222b6c39d888f0ffe227419a81b10c921ad455c8293152a22fc3a980a110161dbc20886f785ae139c18b84990d221a3433286cf15c60e92324cadb0e76035414946438786260a31cc38f073917c62b984e104ba14842d7887486bb099c3d343358be20cd4405847d06ba1e24408888f052616443ff80a1099e252a2f8cadb0e7517ae0ba82fe8a670ab454c891688cf063424b433586ba1e2444e8a950d6a119c1ae878901aa0cd21aec35d101d145613a82c7050d144601782be8a17094c0f4449b84ba24ea1aec35d1022006c3db87ff0936142c39d80b710160c5c1ea859307e60e9c3318837154e2a32285c59310160fcc285876f027605dc1c78317078e0e7c32e847d10e1143e163828c8a170e3c0e683c716c113b61548a6889371ffc2c983f30b22226c56b84f50ede2ab42108753017a0b4413987ff071e0f1c0df85ea86bb20441ae801a888b0f7424d435d86ba2b2c2c9437b81de235a1aec0730ede22043a982d10e1e1f2c3f382a9037e20f21abc1bf04ba2804073433f8ada204a19bc979164623ea17ac2d50f890a5e0f28841162d035e16480d70f49084e1428165890e0bd40b241638c8613b209dc8c10baa06342dc405181aa227400a403f83da084c0f74007843e1e940938006801f003c0ff819306f5001e3dd8007007e014400a813b0a1e14540e981ff0be200bc134822f00fe230209dc00702761e340b18821052e20741ee83d90e7e18e4406429786ba0d841d840d785aa0b4c3ab81930ee5014609d878d02c600fc410800f01ae207440f8399057e0b6c1928297145a1454161822700a2107c20b8757101a0b54057895d0f8901464578050852f0d841ae86f70762028406583c307b21d5c299817d1019058e09d82a90f1904ee148887314322ad41068510824f1e943dd803f0415035e00a864901360cda028c757015e0b540778704807f0e6451182db064a03e4588400781ae0b0c3dd80d7000e0d1c002803f00a2049c0b1816d0275088e544880c82770bfc3dd40518866037409d403f899e207c01f88210ae60014028813b07e6109c406835f0b0a1b2436b881f14460b6c17b413b93c21e62028c34706f500fe1a3800501ba0dea003c0d70f76082c15e80070f1a0b6c017813b0eae037402889e1007e0d845164007800e001406682971432075c288413b8276207c1cc8821099e0a1416a881d064a2c2c057822310690c9640e83ff0e7d035e26480d70417164c217841d1459035e26480d704160d844e2420b81ba13241db813b864a0d7428740d78eae207c2648007000a1eec40e813b01ae1454105833b00d2) (ReplayFast.packedGroup 6 0x16d422045cb855a070c5b2891913b907160e280b31279048e288812300590c7e5c38a270b0a157c248831f063a1b0221fc5cb11f90fbe21d8191034616e4017802d03fa0d8c16083ef087d04fe09f87848f6f16d43db47cb80aa14423dbc2af07a6100c05b81c709b6161c55e8b0c81eb01cc07a85928f4307244e7479f839a25323cec04312f51e2616d85308d77006c412458f884a163a2cec7b71005019e033878915b61ce444e859d0d751e2654a806780ce201239ac41908521b0a29ac4290b1d019e3c48066845b07a44b289de80cf019c40287b5045a201c29a879d05220a4c0f080290ada1cd44d28305048609c23cec22d100e1ed403382ff05220a4c0f080290e6b164c2c88ad7028e144c07283470872068229ac7b5045a201c03385910a6a2b5c51185128dbf2724402422d90061e8440485af1002019c116876c8d97011c3ce453580ce201c2c881350b25045e08b81190d8101ae28983470871019e402878900d614d440386a500cd14d6553806b8456201403587b50e76200c36588090b22196c40385b50322068c2dc853505f91b2e2d786ca80d701ac45f87cb055a1ce2035c80500d61e7c3d088090f6a1cec4f588028d971644403407f846e08c403f854182ce1cd2115c22b100e143427c86c30dbe1d442c9841907e6140c401806b0f3e201436585410e7222fc3e546cb8b6627222a0c17d0a8219f443689c88a831b5c4f689c884571a9445f822b0d76075c148422b8f6a22fc3e587390f6e200c400806b0f3e1c2c048860b05221d440d8822b059e0bf418282db0d9620242d788c90d9e1a3456c849309a2289c2b3831502321502365c5350d96068a3e5cb7f113a1aea3dbc8050f131cec3da406b8f6a01ac39d880480d7200c3da813b0e721a9448087510f6a01ac17585b90f1220043d088090b5e1ed414882930d2a06c405082ad08161ff42c3406b8f6a230417e806b0b711e2640387890b22164c1f782c3044a0a42132c2650ab11ec60c881a300591e862b688048f13201c2c88ad709f21b0a3c1c04713ba29ec39981c104aa096c32147198b621c623c0c947092d0f060e382af078214c23a9c27b055a2774448829e8e7715b440485390ea61da43cf82e10e751da613782fd00d6125a3a9c53905b61cee1ff8adb0e711cd6123802c8e330b54205861c8d2b230417e81a3005d11e6044801688c315e41264357815e0d5a0c2c2750512186441f8a3908c224cc23c869505ba01d603a81848ceb0e3c1e383a0813f027c33a461b813e186a0aac09f02a9055e04f81568e1f027c50a46c1813e1b020c1c09f030500ce04f8032862b027c18a46b5813e27922f6c09f0bd9046e04f811a85cf027c1734659813e1962354c09f1495061604f81848d3f027c5144653813e221220ac09f0829170e04f85c28beb027c2fa45c9813e17222edc09f0bb5175e04f85d680bb027c02e464d813e194a2e2c09f0b89192604f89208c87027c4a045eb92622012238c38708dd0f0644889dc86db0d0415180ef0e590dae034871886bf186436b89ec86af0abc1ab424b8a7222f20c4c1910059027e04f87e306d60db44698a02813f027c3fb81890fe6092c15dc5b10035092e3f9818906da2a6c00d418985761fcc1ec81890f06222c12542bb86be1fbc15d87f286bf1fcc1ec86fb0fe50cfe1c3842308e10aee04f836d09621a6436e833f14360aea19fc09f06be1fda04fc09f0fde1fcc19f83bb965e006a04fca91067e0f2c19f87eb08fa027c34e864b07761f8c3f981890f060dac1e080ef115a1cd21ddc36b078a2aea19fc7f3067e1ec40c487830bd61cd41ef889d034215c400b830505fe262c12185530b220eec27c82708bd706243c1836b0526164c05083f3084a1f8c1e48a8a867f0cfc3d88593083211b42f583708777164c56b84190775186e154883c89a716bc26945a3855e24b22c3c4db158115062bc886282ab05540c144f78556186a200c189080112ae16a88ae894f0b4c579447b85562ac2229c4dd08a511e6155890c88bb0aac3ee443d88ba10f221cc45d087110de22e843687c311741f0438b88ba0e2a22cc45d08b110ee22e843a802f11e400b447388e6005a23bc477002d11d623a801688e311c400b446f88f6005a0cfc19f002d068e0d18016831f063c00b41918322005a20dc41b002d106620c8016882f105c00b41a18342005a1c4c389002d11b6237801688d711b400b445788ae005a22ac455002d0e1e1c380168847108c00b442b8856005a214c429002d109e2138016885b10b400b445188d6005a1edc3db002d1096212801687bf0f7c00b43d987b2005a0cdc19b002d0eee0098011001219320c4c2a903110d7e2d782bb8ada1fea0c4c24b03120db43d8835f0fd60aec42281c70d3e139c311876914b20da609d87a686bf1fcc125833f0ff606241b68ac50b020dac1b68b271436005c2d783df0df61fba19fc56d0fe50cd645d801684bf23f44fd88e484972b6c39a41898312092c1e7873484971fcc12f88bb04be06241e187f704960f1c3f1424b884a23a412588b684bf06241e580168313062412f87e2857711f404f425f86d60db44698aba83131fcc00d87f703122a2400b85b30fde097c54887ea84bf0db4553884483131fdc0c4822f9512005a0c4c7f70b26062433e81e50fe60fcc00d836b06da))))) (q (q (q (ReplayFast.packedGroup 6 0xb6c439888f117e0a4c07088e10452068c34a854106ca05dc0d8875281b721cc45f85b90322062c1d5402194b6196c18288c105fe23e42dc817502da008406d843d08460f641c68016887b21cc45f83ab852608a607083ab0879036e06f822880430bfc18285b902da22fc010843b0c1608a406d812986720d0c21b40218252019c45f830505fe16e40b682db118205dc32d8a5b004204ac30582ad0d3a08a42e384790ef508a614c822902911a763848a11002900860bb827b07e6008440f8757055a2a84261402182ee00843ad875d055a11e62d789ea8043008423c8826804305dc167869d0b5e008234ec177016221743678661149d04a617f8305118204a421d869c825316e445f860b0ad604a411482988d3b0bfc18285b91182196c47c8779117e19dc34e841b0856182c2b58129167e015c1a2469d9182196c3bc88f90cee1d0c52d873f0e8a16bc0bb872713d6230432d88f90ef204ac21d86770d3a0ab43a1469d9182196c3bc88f905fe19dc16d817707e60ab42bc82cf0e8a16bc4cb899e8cef0f7c2d344c589061312325c1310f1d12a613d82e111c50e7653b807b0bad09fe2428af4835f06bc4da41318c9615b43c981310f160e7413f83dd0f0e11163a6851882631bec1e1869d0ada1e4c222878d09661bd456d872b152601343c3879108920e3c2b985b11152077c50188cf14ee07941728130807f011c2be827b05c20d043a986270c5606c431985cd095229ec042803f0ced1bee22286fb0f191a76222878d096615c41ef864a888b1114325cadb0e5511e629080ef121111162b687930a421df43d4877f0dea0e741ef81a11342134c34e87910c9611143c38909140603a4221811108f2169a222c42508891ea62b68b2f0f251dae20185848ecb279c34f45f1808e0f5418b8a510666191c419868b0c2e1db2135c26b0109153e02387f8873b0f7c13f43698f3a1e84321418d85b61daa0b9c061031a05ca13fc39d00361df42b8827f0f2217c417087a70b22153c2ea427f8f161df44ef86970d162d9413f808505c20da21cec39d00361df45b18776873b0b6c1ce8791138217c63c5877d0be214e445183ff010a070c44145f18f161e345b18aa7137a13ec34b88d50f0d0e7616d878b0efa09fe00d847d0ae609fc3c68af50b5e290a13fc47d0efe1bd429c83ff062e0f1c1c7888313be0e740e4869704fe1d92019c5d30c5e2994019410188920f3407782a3054a040433985d30c1229943d08a670d3d00ce15182a504fa0b8c172869f00662a0204fc52109c209742f8854505c60b9435686b7107e1824075809e863f100c419868b10921f543ec831e8ecb20cc34587648f3716c42b983d10806070c0d6477985fe0c144d28171048600b23bbc1a105fd0cde1ea80ef066d1dd62c980730fe11dce2df80f30b8916561c983910d81152e12084ac85030b2c2be8af90502045a22cc881010a1ed40338787100a1cec40184591002152c3f286ae8a97021439d88031002137412e8593085a0dfc551854a88b3164c2ca859108422dba226c28502f72ccc3a0416f87ae1d02076c17b05ca03b20b0c40b121505661f8816f08b103b60768159089a05823b8c42d0b25165e2a385968edb15941c98765913e1c3a00cc019003a07b231dc27d0c751d8e0cd83048aab0bfc17e8191092d104e20982d50f521554564864c8e53210c567453f85b61da225fc5730a7e2192227c4db0b6a20ac34588490f5e289c57584d10fb20c52049c4190b25021656d8775003612fc3ba8093010a1664227804d15dd113e3b68b13078a113a035c5930b220d8403544bf81261ca4042876d0b22133c45984be8e531dd44e587290eea0f7c042876d0ec60684290890909621d7e074869d0b4e044432580890fd6280a378c4870969024e39487750ebe024c3bb87650de21d8c0d084d300351d7e3ba80930a722bbc00d40938eea1ca40498777010a1db41ef840307861dcc3b286f1089e0cbc188831906261d7c3648771096615b43bc8573133a12823b8c5b113951d7e0f28841052e25bc25780f10c910cbe1c7839f0cba198c0f28841052e17844b784af01e20cb4197848509060ddc02086c0889f0e3c3b88b710f36277a049c7730eea1ddc042876d0e521d9437885710966006c1e387710e9a23144598883140625e400e809309ca135c0db844f0d810216394877507ba1fcc3fb877309661dc404288ad014221343af47f78fee1ddc3ba856d0ef208bc29c8aee8fef14e439487750ec615b43bc8aef0ada1de43b286f10df30684269c5210b5e15cc25886f905b60b8c181825309a51fce54987748fdf094c49444fb884a22da026c4fb09660914555404b809a012c0abc27b02ad06263f7818906051fbe0d183028fd7110c00b40fd82fa03f43e247e78a0e13d400847e38e42070c50745fb943e17ec2b3c5f515b9046608c81150ca5157e2b3855f05691f760d083db0225143e13a850e8e5b11f4594443d868a0d0c19c843d069113c65b3875c82af0a040ab436796b620120cfc3b906ce0224089418f833e063c016446388521064516418380f6060c23243bd8e5a1c9c5c28b188263100c32e867d128a01ec232813103050a762c9859113320a8203dc07b08c904062b4829d077903fe2c8859309e22d4203dc07b08c501d607f807502011e7e273879e8883) (ReplayFast.packedGroup 6 0x1cb434886010d12079418b8883078e0e3c50183df065a117c5b0415b855209cc0e3815b031a08b2100c0bd0379075e05e884c83a300840e1854e820b1fd439f40d585aa0b243ab877f02ed033610084cc818b164c56b8b35083226fa054c39301520e82010c02100ce0e8c1498105018a13fc56d856b01aa1a1420283c50c820c1c0668317065d0416066829309fe2b6c2b5802100ce02841d18727052206c448a866301eb20dc39640cd95b613fc14982910b72075c39e80c50cf5030612986d7143a0bf202dc8ab14c60412010c56d004203d44478399074601cc399820b0b66016c1f98433077e2d440be8449079a21b433e80ef06dd016e2c9802187460a440d881d903ae074402d8021111e21cc35f870312be19ec338834306720d143538927078615cc2d8874f02fa102c224886d11261a0c16d8587019a09ac17e405b852207641d187c100b61efc3dc80c1081627cc3a440c1879a030443e45ef82fa21b453185ee8c732b6c3a1439795b61c9a0d7c31713be22cc4628697035e1d34272839710661a2c020870e87471f0c31c829301421c7400d84ff090e2dac39980210f0a0e8a31cc29307b20f7c31c454f855a153a3c2c3d90e051c7638e85b90f0a1e1e56d873c8f0b0f7c0d0822316d51c762dc87b88747019c19e8663106e0e8c47d872d002a133c0d8826b044601fc2aa463989fe019c0508adb0bb61d0c2b58727082219d432e884113be16e439e435b83a21c72035c81d00d6006a080c1e106b501ae40f806b0eae040455c873e820301ac3ab8a61102a164426785950e2e1f4c1568101127e21a2035c39902561e1403587a5102a09ec2be86388f0b014439f8085855a21fa001c0030109171e2e38084887710ec042402180420212106c20d14d9116610684588eeb1dd4042426584ca02123c1c90701091a5634a8084845708ac04240f581ea021203fc07f01090dae106836a8eff2404042413b82760212007c00f010904d6106813480e701cc042477b91820212032c06501091d1642a808483c308340f0473391460212397ca7101091c3659c80848d972de404240e381c60212292c52501091af651880848327064c04246a58d7a0212092c20d02490c9e19380848d371a6c042469d94be02122dcc6a50109145e38680848a2716e4042450d93ae02121b1c3630109140e106897480ab0154042405380a60212113c22701090886110808484c7098c042420384060212100c201010913e627c808489e7083428b44c3841a144a02bc057010907fe0ff808484e3083413842338466021202cc05901090a962868084846308c40424237846e0212134c4f30109087e281808483a3074404241d783ae0212064c26901090056401881f0136100c10f88210b620054530875705261a9402880a1010a1cfc16b82ad07a626ec2f388cc802b0a4c40a82a5010a032400a87570e7e0ac615689f6854b1e6c40a409b903a15b440e887d10061cbc39f83c901de0ab415887a705220a4c014869d0eae0394261809b0cba0afc41f82db05491a7614881b1052629843b180c9102a25dc12986ca85630ab407788210562235c313883309861d5c0cd860b0ec60bfc12189a504e222fc34e472f904215cc00a808515721d5c20882d7049a1cae02888148b3707944208a030b3612c238cc40310661a2c4d38a7c802b22745bf88bf002907060218a348207011c4ee878314f61ccc0e082a504b609542df81030b891c263b282a48b7b02944b5459f9492162a2cac9d5151d06f62bc8411074e199c33086230d9e06f428740ab815616f2245c3df002e11d41aa838c8427226c04241bd837a122c43c41cf903a073c32e801b107e07944208a030a62167c25841cf839e2b9410941cf882202f433a41bd8cc21b3c32e81bd039e15e413a887904da135c27285948e03199c311845c8df7011c19146f3899e139c2c8881e8dd705f42d141fd83fa021206bc0d70029084e109881e8133044404c811288c70684111ca5b0109084e1118803042620542c98b3508c513ae0338786853b0a743d144138de60c0a02ec05d09d50896424841280d70a4403585910b26143411286eb08711b1613d826c8bb7176c3a0445388a620e45c045db8b261bec39e86c50e7e10b421285db0e4e1ce403980850e021cac2b68745052602841d1470184e62bf40e6891305a224aa37dc593166a176a362c5931326176a2fec01b0e81176e20c8429167d07660ec808489ff22fc042418789fe021209fc5db0bfa061a001c193027e1b143c2800303fa047c09e87ff0e3a0eda14ec29d10311bd620c8b3a80a3227454a8a1900a20a62370c73b1005196e21e83ee8c7f1b8439345c783262bdc49288ef0d450fbe52c887507ee0fba2a0c57309ce162a25fc419085208e221ec2730e3110ee0cd841b02421f2c0a643ef905e1b3c30c8631107e09cc2d8857305c20b244a8879911ae101c08d410f89c2043c31f41d383a602121d5ca95113a28f45ba436594ba2962123c7e1052508a62b6881682db09740df870113410386597881e81b709744f740c189b612fa02dc1e70e5d008601080db00ce2604070843b07de06440d187b102ee16e417e801b05b6091c14886a50afa0d8c0d881d700b608cc26787530e7a0e3c13d80c081c322fc0cd860b028e0a640eb812881b7249c01080db05fa)) (q (ReplayFast.packedGroup 6 0x15520dec395082a0d2c55b41af958627fc3778ac90af61932081c047055a16f40814193805615b427881930eb606bc1178750835f15b43ae874900561d5c290839707be06b60d089090ebe26820c9c02b0ada1d741cb84f10e9200ac3ab874b0dda1be2092c591024a1f9a04fc5210ae60ab42a289ab013e1ab435b82e3004221042ef86230c1204c413f81c50f3a190a071c02b169d019616982c900561d043d38195032606b459b80e30d46015c0a4812100ca0024134874481c7047c071814900aa01640178999047106b60c98b3712e614920d2c1c7089d056e2ff869e82ab00ac51040918386139c16b81f080f71a2c41986170b7a1c3a03cc3e308dd01361708b54807f16c416a8736806702dc20882d50e020e9a015c01b006600ac2d884490a7221f40ef82f713da0b6c3b48176805700fc03d8033003615cc29c887d0ada0554026873907b215c4259873d005611f40ad83f30262195c010404d82aa00fc03d856d0e621ba4019801b0ae614e443e8399009a1cf42598327048a2aac26784ef167e0f9403c831106260c6425281b10c3604c40ee81d50d4e024430586490e4e12bc208896680f30e3c1e387310dd201e432e8a4d034901e61c783c71082166c14b84af0962291c47680f3090614a420686cf00f2194a0d2c61904a20a4c098404d878e1cc437481ae807f14e443e80330036013423e803f0b62069409884a704d60bf416d83c0834b14e443e81a50e76249c019803f035a102c03d8396835b00cc026802109ce006c01f85b10ae61614367868d16c90696019804d003600fc2d885730a7221f420181a50262008427388a4834b0c5c20185b10ae602dc07f890f14a609ac33184cf106e1cb40d8807f860a01fc17e404d808e00cc01f853910fa01ec3c384b30ae20f8402681a508160e5c13389270f4e04c420c8322834b013401f807b0a7221f4259857107c2006c01981a50262249c1cb82d7075a0ab40d881ad13ba180c41f829f0a7e0db20d6c5b10ca21b5430489dc834b16c415582d3037e0636139861c809b14e443e84b3003600cc01f85b104d6061c2ab851b153500fe29c887d00f600fc39d83d90ae212cc3c3853910fa00fc39d856d07b215c4259802b084e0fcc0aa801b006601ec026802102620e5c0b4c0af109901362b9824c80570ec4015832906760e1c19f816908dd00fe019803f031a013207fc4e7062e02dc0e680ff0fda15a42b28adf164103fe0e684e70cce198c311883716fa2c82026c03f062e121c29c887d07aa00cc00d8581004209ac02680ff02621a5405b87a7067a197433381e507ea188c4ed8971037a1b3201fc155007e174422e4185816e0aac0c2403f835a14e443e81a502620e6400d807b0ada1e1c1cb82ad048a2aac13387a70522127c01f41ad834a0554019856d07aa0e6400d857300f61e1c1228aab099e2c920d2c07b09661e1c4638033026200840c6c4e7066d0556019853910fa10642aa817702a700bc0d1826e81ff14e443e826b0ec5013629c887d004209ac34a8549026100ce03d86390a7221f40a9804d090e00cc03d85db09f61b841ea80fe82a714e443e803307b21b8403d86390066013403d85db118e074409840ff871e246a026c03300f615b407f84b30ae20f64026863881ff01ec3c3403381fe0554019818d0a7221f40ce875500f61cf4370801b0b22087c0a9829d055a1f3444388cc833b27541508590831b15b402640338a7221f40aa86e1003601ec3a1871f0fb60f4c077844911ce19cc156803282ab01ec31c80ff00f605542b884b30f0d05562c980ff0a7201ec20e83a9054205520a9c1bf02a505562b784a10f0d03fe00d807b15b61d0c22280ff0e71054e0be82d10b4501ee29c887d031a12cc2b6853915261b842b8804d07860f7c00d8245155613bc0ce849702a601ec38f87db146e11241f28a030cde17842fc8953096214a429385c90ca61ad4189832e80f715b40c684b30ae20f7c1228a931556133c193801b078614e437080f90b6215cc20185850d921b4c0f286d70d06276c20185730b62112445488cf08ca01ec53b82d702a906760c684b30ada09142b883df034a0e2c0318061033a104c13782f8834b15b40c684b3048a2a4c55584ef0ab62c1c17e418d8ada14e41a1886f031a06943d3845f035a209c170844507fd06b62b6853908320e8c09881ad04d60c1417e819505b60ce41ff87230fbe08043ae43a388320e8c010445f9036206417083ff1152106616482cd077f008409843a38a72139c00d82e10b622c7c1ff4201862e0f44100433985c216c41ff88b50daa188c47e41ad839a14e42bc801b05c216c41ff840307a206b20d2c32d10dd0036273800c831b21bc0c681a500360b6c170833902ed063643783430ada14e437083cb031a206c38987cf08921bfc501866f0bc217e44a984af09621214241852907460a7458480f301e2175c2e485bb0d6a0c64197429d826200842c08177053a04d62c981350b210e8e2b6881b08920aa43b083410eaa099c0bb418d8a7221bc37083430746063409843a38a721b8401081c30e5a1a44332859307e6276448743438a7221f41ef81a10ae20d0c1824005800a012404c43a180c22c721a1c1a1092e154c0b9801686730bfc23385d4865b17543b4808b04dd08b611f852a841702bc563418d838e) (q (ReplayFast.packedGroup 6 0x9743f1432587922c9218dc3d116ad00e615580388273101409c40e38056038a0b3c167074108061688200853b137437941c5855e071214ac2d30f3d039e15780e6851f0aa44aa428980421b2a115c4cf04550a0e0108794850300ac2824119850a046213bc02b09f909be01086bc84cf00ac280414180420502130c6e10f69020e0418358800b15b4002423f89ea1332114c3db11310676402864b017a06720fdc23f03f50846415826e83ef080c16041f58e3600ac38b41e788aa1aea0efc74100561cfa0d7c7d700561f4a0d6c42f0f05058e13081630c29067613982a9037e09744c44139816205f409c4035806a25520cdc0770635008e40b856d0045065e11486ba816f02bc05b829c81cf02bc07341898b8a194c2df81f905062812000c27b0abe0adc16e8000828313fc0a0415182a2064a071c4050806064c411899315d2164a032c0f900ca038a0c1c9270325000e0c985b10fae192c46e82a907de060c00187a6821f15cc0df810e830710f40c985b10fae0fbc2e387a682e70b343d341718842064a0b6c35b076903fe20f81928113163c28384f5011103d6169825081470b54164835d032500ce16980a3051e02cc13b400d80560e640068619006602842f580bd0326236c20d80f508ee0e243de80ff0f4e048428840ff9702118a07ac41b07e2052a019c61900560384411884b0f4e09cc41a8b2101c610ec3de400d8056003420d8193017a038441180e310c1003601580330e82079407a87a70496068400682670325003601580e1104600342218a02801b11dc23a8389078600bc006869c81eb00ac3de82750056038441182c900661d0407a8b81051209ac05e8ae7032503d60158285090e237407a861e806720fc18b802b01c2208c07f83d50f7a00cc0c9819b0d3a0b6c4cd4127805612dc2ae40e18126038208cc02b166504461bd87a2807b07dc0fc86c0803f0c5c2be821109d20a0404c80bb007a007a070c993005608e4214896881bf11fc26c849281ab109439a409985662be40fa8118811310941ed834880db037c0c94069805e0b02030c029052501262b682f8801b073400640058d7600ac04487bb0092008c0028131039e064c06a881f032a01a40308099027601b204cc049011200ac3dd80050262073c0c9819501320dac35d802b01121eec02480050262073c0c981950046035440f80e100d20ce4030848b071a0cec1b8409980560c143dd40618d760124044802b0f76008c0028131039e064c06a881f00d203840ca806101320ce2070c02b0f7601a41ef40d5832a00ac2ca82ff060a090c1c78271011a03541e28317153903561ef842d08dd001601580890f7601241cc80150b0201ac1ef8004818f1dc40c940898d762cbc011802b07be1bc42b8406d8ef219da011c02300da0f7c35d802b165e1caa036c02307be0f0c02486bb005603e4098806d0e2e073c22481930a320794433867d0dba067440f85730576100c53b805f030501b6011832f07bd018e30c86c9035d009603981df0dea164a011c049073200ac0318581004a008c00a87bb02620684139806d05520f1c0b9837102fe0fb4074846f022202242d3402380c6009402483c70045031655c819280471aec02480c50f5a1bf40f3877d0a4216bc3888022818b00ac0d0806d02e60dc419d83ed08de0e3404cc08d060901b60d0802b0916005c0308089157d008e1c785210b5e15cc13989a10d2e1a6442485d90dba28ec2418022804b1aec012804900c61aec59780698b020e640158015026222a416980d480c7012435d806300d22cbc015806b02621bfc0e7853103260b6c0cb406980da018e0638063018a1ee2031c0c7000b06842b8802b096a084c070806901ee0264002812500c6021c4d2818880d301a40b8836b031103860d085a70222021c18240c780921aec015881f0f7e148407081ac809305b41ee8295064a05b4063802b01f21aec024833f0552049c19a8212809305b41ee80c706520124070c02b01c21aea19fc285102a2cc419a80730b262b5c20e8b3a866b0a8424d860510560942194c7bf108e1ee2193c09d05850c960b6848707ba0c660158b6a824f00ac3dd8325103e0b84093859082db031c35d8807005613ac4018b2f066a12d410982a902d9031e35d802b018e0f7419383de818f1aec18c8329018e1ed419f842714e90cfe0f38a170d76079c3be81930dfa1eb42d7833d843e1a5c4d040c78632068435d83290092031a19cc46f1482005a063c7c70e16134a024c571034200ac25a88f50672031c024811101ee01840b9848a80930124030808908de005c20b8370867306843ee83b30092105c030808906e2005a14ac571026213ac06c8294865300ac07c88030f760c940d082db06060b8412987a70276223c4c3813086331aec01580f905760ca419787bb064a0c6417087a70276223c098833784e60aa416981bf0c390cbe59786ba86531aec0158327965e200a18cc3f3081629d40c940d381a6064a17bc707032501c626f840700e10a86168829d88b2064a14bc427032509fe5a0847684df21240d7424584ba1384220422585aa104405e8704843f0b544158224840309740df84e283931a2c41984030e320e7c0e4876c83e3066c0c941df88521e0a0eec7a7038e14520c9c1930eb10756289830083a31ec434e415382a6) (ReplayFast.packedGroup 6 0x7fc09442238a260bf20d5c195030b0c1417f82f10a2505d608e83a882cf0a5c1ed80d30445044640b82a10f721e8c0158815004620640f88167000a0f6414b873d08ea0d6422181750602144c1a485af093a21ac08841758f46059c1ec81f1052e11d40ba81aa82cf027c40081f100462064024878b05921c4c0b381850e79059e1ef830502ce144a150c7b904e307c43bd42278692144a011c0230f71083609083ad029a00bc11382c082870e9c40b4025881e013c1898a1f06f219841a8402380921e2c011873d055e00940df8143102e00ac40a825d13a202dc30340258092050c59880490f1609cc2c884f9054a2cec5438801004a244419c41ab8a260c120a1c0491662205c015859100921e2c16382c505420834168859307320fcc1b48b3b09920c9c0a1873d03561b445274143805606542ea82ff048609c40438109019e030c0a18a8306890b1e2c880490f1601cc1528b3b150e009419c8801017a0b1c57287a70cce188c2e9893d119a04ec4d843a780560eec40a435980921e2c15580050e790d560ca8151021205240b88904868f125c4184343810e2d4a00bc01708dd0cee0ca82ff060a0bc424b40498092205a179c15b03de03ec38441ef847607ba0adc9d3128a1f340ad89e8847708ec02e42498696092415e4027804e0eda0acc159069501661b6805902a1051e288811d0059027e17e82ff04c61ec2024c02b00422054024881912ee0974002873d005620543e78713003616bc04f412b8b26164456b820d025501262c9829307e6001439e804906760bcc050801b055a17ba024c7b9005600841498b150b2605c41b48143028e2cec17f830515060dac12180488677031c010822f000a00a2179c59306760bcc002802100520e2a19dc02b15462052179c02b102a2a8c117427785e609da19cc5910b262b5c27c81711675023e1f9815080a7014c1b08355011e08da177c005104509de0fe82bc84470e54013c02702a1005e00680170ab20fb41ac8338831f0b8404c4031905e1a34568400d80561ef4018802b001a09dc40b836104720a04070882307e611f405487a702e615e432b40a985da288a018c0e10056208c006827705020fcc3de80310c960b4c1ee400d879e00ac0c787bd015200c440b800d0c95063e1f6818f05de0d2a0c7c02b082e20141c7837b07da038441183cf0a9a088c1a1864b04e612ac1e18017031e0f22177c41707da0cec1a3824b08c60bba1a3c34701c20d8427980a904950e7e0798566815300ac0708823079e0fcc0c3827707da105c1bd8805073e192c111803101520bba1cfc2d7017a20d4081c6210cca19d2006c02b082e00344024031873e0a141f980e1006213ac20b82970056208c015857304ee205c140847d05ae195a018c4cf07e60384015853907920e9c0c388230fae1c6c13b81df06f60b5c05880310c4e179c3028102874f0f2426783f301c200ac29c882303be205c47d83170d2219941d380b106f6172c1404325805614e41e2424f87b6222a018c833109200c2111c02b0f7a00ac1b084c70472105c033837b07da088c12780a90e81093e26780e10056208c16b81530f4e15e41924223849e088c125424f8056093c2aa87bc84471ec411142ef80560d2c17783e10f620e241f1801687cb07c418243e185e20bbc01643dd9046205c32585410d1e1b1a1cfc1a106c203841cf43cf80561ef407083dd06c20684154864b073f050407480a907da114413b898d021a040441440e98342155418283cf092d02a60d0836101c202a413b898d07b603645a540a981c200ac411832d0f4e15e40a081730342133c1f98417100a162c36486cf107e198405480170aa20e2418185a702ce03a40168b0905dd02a6070802b10460f9438d83c301520e3c33a876f073e02ec189864887bb00ac1568740879f03442bf8298879314e41e481de878b1f5c38d88170be2077a0b9c17310450b163d382c50c950f0646381de80530a4414981e1005203921dac2a90c950ece0e680bd122a0b4446143ad80aa05321d4c14d04420b021d1c3970f790e860e388df15d50e760e3843e872f00144ab439581a60a5c1dc42c383fe003c09082c2871b0f3c4b6409187e6024414b425987ae011c0e385b3015e05f423d891d00b6179c2f484090d161a04268825911110dbe1b8859284230dbc2f2406387a20dfc20186a106260e3c3368063042221043238b6d14aa112a0c9c26904c904ae095843881cb04ac07241498292064a0a6c14d0325052e0a58192871710b40c943878856064a1bdc41b0325062e0c5819280ab01540c9405780ae064a0a1c1430325033e067819281bb03740c94147828e064a0ccc199032506560ca819286e310cc0c940c38186064a065c0cb03250346068819280b301640c9436d8862064a1b4c435032504860908192828b05140c9411d823a064a09ec13d0325047e08f819285f3166417c435d8b32116a1adc5990a6d0d662cc8370869716b435d434988ae1aea179c2f30d750bc617886ba85df0bbc35d42ed85da1aea1a1c52f0d750cfe29686ba867716a435d43398b561aea081c3d5020502661658098866b017c1ce429b85360da20abc2cb02ad0c2e18585fa80eb27f403a432f85521692171c2a90669012e165804a815702f4055423b85c608ea087c5af021d082e16a820a8653)))) (q (q (ReplayFast.packedGroup 6 0x1d0c1578191004504360aa81890219064623e8273038e173c4c486190c3e210441b88e50a7a124a0c4c03b00361cba0aac1550c96008c0eb86de82cb0594401415982e21b0a0aac03b0746008c3258155100e06ac59e41558c9600ec01181470b220a9427c859302e22cfc46386c2828f00ec0d583a2828701cc5a485928153208c015881e80cf00ac0e782608077008c01d806701520ae412e85fd055a189408640eb898a1a645b640a980ce00ec1d18031004614e401581df1046139c5b286890d26182405481890f4e0bb415f89cd02b102a641f81c30a7207d40d782ad12b2070407587a104a6051c3d381b30b7e09ec354829e810b0bf4182819907c1019e1d1859115ae00ec01185fd00ce130c05487a70572097415681c304f607a4570860280cf008c0188143007617f40c88155010a019a0c8c5930b020dc405d806700d60ab4534414785da0c0415f8199057a05640a382050a05050e01d80230c96050c00d8190833700ac39f881f055e0aec14a41919046113427382d304e608d20a1c64b0076008c0a1819109da00ac325847d0e7e039c30f8837154e27d20c8c2d1039a1c6c3a0844d01ce186430f883f0b9a20dc0e08a4512262d5412f828f0482057429541438c96008c00d84ed0257207405dc5910b2605c4133403b80460e8c018803b0036208c5b2868d0d62091440e833b065a06243d3403b874602ec01880230b0216442c983610272130c054888f00ce04ac01d806a8273050c3c082fc8177008c05d864b000a208c068c1390d8d02ee011864b074600c400d84ed0c96207405d8081011b073420283b30ad2023205dc19503ea06bc32581cd103a055440282a9080202ec302850b060102060aa88048077065406882ff060a0ca41f0808100760d520c4c2cb081611820a1c2f1068e0f8209cc693025f188c07a40bb8c960b6c17682c516a9013e23e8b2d062e199c33185f7106e1cb42488217042a04e201ec317080a11f447d8a9f0d121a4c348868d0ac20e441c986310c22199448a80bb009e00f415b82b3028604bc08a854b037608640cd8188809f013c1bb83508287086c09782b68267033c06186a28227015c35140f780421cba046c3d116c100ce2c8859302e2151a018c3a300660384046803107c2068c18280c90036094c2c9838b045e019c17680230f4e20741658132811b0bfc07b834b08da164a018c3b5074600cc17683e103460c1404680810226032400d806f05b6038401187a705961f5c38d881d0c9609cc01841138716054413f814c821b006c4114101816210441ea83170b3d03de17f82fd0322147204cc1f1060100c626e81c3006220ec31a860f056608040fc8098802f0bc424b80168123108c238401783420bc400b83e080bb00d44cd81e903da0b7c02e40178712005a019c0330036208c0e8809105ae008c38d87d7055a03bc23e8a6916ca1a24349883f0c120a8c3d0856314ce295c37285b68123074400d8823028600cc3a083db0746068401181c3037a192c08680d90202044c01d80910c0a07ac0d0825306060bc407b409189ce070c345809109320c4411441bd8046139c0de41d195b600cc00d88230326192c16a88dd0e36008c15488fd0c32187c41f88410b9a074426d847d16aa0a3c0f4854b12fe057402ec07700b907460c9864b037b008c16a88fd0c3e20dc55741438066008c00d8823100a10440de8143016207440e186f683a300cc00d8823100a06f40a180f908220e8c01181d10f4e0894267885b074609ac1928375024d08962bc82cf100a02c407c84110b161b3c330868d074a207440283c90be5074617682770f62074418082270491050e20883a30046064c3a081c309ce0b5c0d081430f4e15e42c582218d9e1a3448b41bd8822192c46e82d5017a008c47e86210c3e199441b8110830b073c047c1c709b60892019c3a303e2023c14b803300da009a019c08f030a0e8c011864b039a006c3eb871b104607843a0844d037a0a542db86e70066187c41b8b6483c30a5c0f883db01a60e5423787dd06a623620dec2d304ba011c4ad410f918e008a047c1850746008c0de808f021e1d0401185cb1045043e0f880d105320f9417f81e10afe0d0c36c408f80ce07c40158005002a0f9411082ff0386137412e87a707c2020404785330091023e0e182cd0bc6043c050808e837b0614011864b04e606f4411880505520b4c273821d843a008a0dec02b0c9606141d18023037a201c40f82a90442114c3d341bd8046139c32582d304e60a843e38261055209441ce825d07421864310861f12b607943008837065629140de42a189ce0b4c13982a9043b0c5c1d04185874607c40c241978592076a0c9c02102821d02099c4dd03861c8434986910c22199410e8317071e178c1e38132821f0e3c1e3810e8223008c18b8ad50929043e2738317114e12f2084c33f069211ac0c940498bb61d0a011c81700922cc40cb802310321e2c08487cf0e2600ac40a85af043e00142f3873d015e011c1c6410980922cc40cb811100921e2c13980231032043c084422183e2050e17682fe821320540158816813b048408e8437005a07f41b1408780aa014c0a48087013a0422088c1430221014e02a81510292048408f843706c6014c1504129832a0bec289811d058207fc1108149029a033c06181288543) (ReplayFast.packedGroup 6 0x2c2d780810e72005401081310746008c157819703b61e9c16a8270810300c400680051009003600a8081004204c4154800c810302043a082ad00190206006801502820ed2006c00d000a005400683a3010206843bd4081802a00340a087a70c96022c41182c90101022e0638015001a05043d3864b0046077430c883f002a00340a0864b00160b84298400d874600540458271001901ae0f8807b0131003600a800b006200340108131005601ac01187a704e61064428882f0d9e2324082408d801615cc01185af09b6161436a86cf0c461a3435c828a80f705d4289400d8746022c0f880150ef6003203cc1510296015c08f8121001e1a8a006c7a7011a026c006806b00620e8c04581f1079201e41ba807a811b01ac0058023103a02342d781970c95026e03583c900f60dd404d407b8e82011c01183170e361f5c1928333081a193c32385d300f5026e1d1801504d6049a047c5830235023603580310136002c23c806a811700541d1808d0d2a027c045877a811b008c035808d0c96023c1e0408d8f4e01ac167800b0afa008c00a819302020054010800b0f4e01ac2c084cf10b6023431a86290681023600a8193059e002c1d1808d0cba1044058868904d612a40f9823103620442046c14f001501ae0248015021e01363258021104601cc25f859280630e8c01881a102ce008c00a8031000a01ac1ed804d0c96068404680750c3220fc40e87890d390256017869c811b002c00a804d0c960b5400288dd0f56008a03ac2d511f9013606c889d02da0a62018c01500620a2432540318046002c04680310f4e0b24026403180ea03140f8829701760f640184075811a025416487a7018a005406880a1077a0abc03a40d183e20a5c0a8814b00aa047401781d480eb008c00585af0ae609cc4d984db052e071c2c083990b9e1864310861f105e1b5c1fa89030b9a20dc36784d115b2289c2c28311069a10541f3899105ca0a6c03a83c307610316011808d05aa02540b481de8177054c40e40958046071c046800b09b616bc33488fc811b005403583bf002a01ac015809507b202ec0464095812a207a05dc049015e08bc0aa8822815b03c43b94095884a2a1c2cb405d85860172046c29703e200c6018846e80d708bc411405d82a20ee40a58057023e0c3a02dc0cb01b9013e1b48158809700b40fe82c0807b1fa4153403187620d4c5374029805204d43bb40158046005400585210ecd00a60d08777060a0dac12182f8802b00f40188029002a026c40e83d9063100f6014803d0b96008a01ec015049600ac0188741007a005401880e9005600a401181c30b020cb40b9800b09ce10441108540807b093c4024029802a00c405480e1103a00141178029002a031a00fc57d0d890056018800b004607d400f81df038600540be803d09ce16c416b840b0f8a1b5436786d3052617dc34686830142011c1eb80df144e126409b80fd07f2025418a403d803e077c00a817d004600f40e1800b006207d40d78285015201ac2c884eb099e001c1e682cb055a09ec17089330c4e18b430686331206271c0568156802b00c401e804b0b02060c00a404b850a02a4035836f09d500f60058023007a15cc02582d708160932025c02b0062012c0c188048097002c02e803d8056007c0ef8023015200ec02780ba803f007c002881c803f016c00f80a9005622f401881f5035e00f44478804807b0b5c00585b10046102c2b985890d9e1a3427381c30932037c4a786d50c22271c3648631063a063c19687a6803f016c01581f5035e002c45e80230076070c196847d01c61e9c165827b05c20f44396831b0d121a4434b86470c6212b401e84a90096149c00f405b818a00c6018864b01a2008a018c0310046192c02d802b053a00140ef80e70c3e20dc434405b80b600ec054408180160134011405b815200c4325839900ce008c40e80e10c960234018c0230c9622f4018805b000a077c157808104e603d430c861f107e173402387150f92094c07bc2db0131020600280230b02066a02dc05b0c9600c401188bd100a02040f881e103be011c325844d04e603d430c861f107e173438a87ef0f91020601182d3001616c445c812f0da9016e325805b006101763cd802280b70b4c01184e7055209cc10e403b81022072018c03106de02a2018c0a9004604ac0158164801700c40c4814901ee0454011803b00ba0084005880503460ab40be840b0b6a028402d406d80da068e14c887304dd04561d1803b00ba008440e826b004603dc0c481a305fa0084156871b05b60bb41f087a700de0b3c2bc827b053e189c31586330bf20acc15a88e50982045411641a380760174010881d028e0e8a0c4c03b032601720b5c31703910176325805d029203dc16a80310046071c375413d827a0b0206ec0dd0d4500d615786ad0d5e20fc01a81a4829300ec1d18085810a0bfc0c58222810b0bc42898084828f09ac042414381fe28b2091c8490d16142202ec5fd0c96051c02e802301ee136c01885b508160b542c686cf0d1a2b3a02ec0050c96051c154864b00760e8c40e826b00ba1e9c17682fc80bb00ec01180f705aa23f430f85cd0c3220fc0e3816b00b9044e064851304c6047409181130291043600581de81ef00ec0868021104600ec2c880210062008c07b819302860ac41154155800a)) (q (ReplayFast.packedGroup 6 0xafa030c29900c21aca029c0530139012e090820d0332062c017804a800701cc001407587e60d9200ec2c90af209d42da840b0e4a087c1b2884f0d9219fc00e81b5014e18c43cb84690b7e04b40bc82b7056a08f42e2407383ce105c23a406d822608c2001c089000501a611f800280cf0494001405f8d36000a02ec1d90005016e109800280b328fc00140578756000a028c1d30005013e0288002806b2cd400140339522000a018c70d000500b65ac800280470c84001401f952a000a00acafb0005004e25080028023128c001400d830e000a005c1a107b6034c14b814b10be017444b819f08e5000e00a801f00061f1c005804f150e01cc00980090021002e00187d7005a06ba001c01f0062000c01987388007007c4028003001600540108131001a0aa4011859d0b660e8c09d81dd06be1e9a019c01f0062000c0058015100a0084098800d0552008c2ce870b04b100c6018864b002a00cc015800500ae013c5438073167e00d451640578006002c154800d0046071c21e80a90e8602bc0c8404f802a06b201ac00b001a16cc00183cd089211ec0778210806700c4325801500661cbc41140338046002c001800d05ea1b5431180748063005414440038746007c00a802300061f1c3eb81af0eea1f6c26d8023000a1cc41868309001a0f5c4c7401180220c1a016c015004204c4139802300160c3418487db07ea1a2413c40038066000a013c1b100aa08da007c2c300b6003c0c58199008600b4017828103fa0484160400f84d601e40038269040608cc02a814500d1001e03c805901fe08e2001c031002a002c0118003104602a41568021026209cc23e80ef14f1000e0188035002a013c01181c700620abc142800d001616c4394865b0f4e000c5b48015001a002c2d88023038e00c4157865b0e5200ac0038043004e005410182af001a002c2d8885905b60af2001c015001a002c001881d06da03fc135800e809f01b4325404383160664289802f005a07f409e8232804f00ac00a802700b2050a01ac01f001a005400580230e16201c402859d055a15cc2d880210262136c0e38273006a26cc1c2804307ee101c02781a5038a173c31386050f921d9407d897e809f003400580230c32187c36b88370bda13442fa4043801a002c2d882ad0ae609cc4d98023038e136c0468585024602cc36786270c0a1a343e48765144e0a6a018c033006200340058b2f03bd00c60218015032600c4006800b0b62192c00a819501a60164002802305521ca446e8003103a196c07f826b0f4e003e11c82810406003c11886a500ae078a021c01f100e007c00a800b0046064c32587290b3900ce1b7801f002a164c039804e80630bbc3a1401f803e0e6400a8043005600840988031103e019c0194031808600c400a80210262017c05e800d080a008c0e38aa7140d017e01180150086008409888c7002a010c010813100160e8c018805f001a16cc15489ea80bf01cc3d38593027618fa018c01500860084098801f0e3e1f6c0184043801a007c00580151046010c2d9805e8087007c41180150086017e399881c8087010c006805f0cbe008a02fc01500be192c27f824680bf008c4638043802a064c325804303ae008a021c0150326192c15487410746065400a81930c96007c46e8823004609cc021881d04d614345a4847d060212ec16d87d10a62189c315868b0b9a17e4557849512fe2bc418e807702c5010e3eb871b002a064c3258031801a002c01184010d2e26f200fc0150046007c0108131118e008c00a801f004204c4015800d030a043400a801f004204c4154800b0732007c1cb8195004600540108131038e00ac00684030b6216041b287a7025200bc04380a1019e030c04680d70319007e1d180310e82003400f82b10045007e0068403001615cc2d8801f0b121b5431186c9107e00c43a082ad08ba01f4325401f8fae00c43a0805f01461c6c29c82ad001600341e984030b620054011801f008605ac02385f10702189c2f386050115017e0188741055a002c00683d30e361f5c20185b10ae61604011881d10b61edc18f876b0c4e179c33f86db0d921b3c040805f111a135434680b5014a171451385be811719540f7407d802a002c1a0829305061e9a021c2ad001a0f4c00580150dc61b6c2e9862f1066056a00fc01f055a002c00683d30b62008c00a80b500fa19f4343867f107e1b5c2e9860901da20cc0e482f3091e010c0f6407d814a02d400f800b001a0f4c2b98023002a01f437186db0dba18bc0e48489073617743e6863a80fb002c00683d3080616c42b9802300be022c24081b704fa01f42ec868b1309022e05280b50046139426b800d07a6100c00585b10ae627e43608447066901f63028627055a002c006801500fa08ec0f4401f855a002c00683d3080616c42b98023002a0c7c3b586270bce181433f86db0d9e017c3308081016a007c179837d03010206006800b0b6215cc3b586cf0cc20ab41e9801502b5007e011800d001616c42b9876b0d9e1a3451383d3080619843ea831f0db619fc02f86c90c0a179c31382ad002a02d438782f30b820e6c03e863d091a007c16c40318f7a00540a0864b00620b5416481950ef61e9a018c71b0fae003400585b10ae61964011400d802a00c40068081100e164c03980d4810300c4006880504c2) (q (ReplayFast.packedGroup 6 0x4c4001800f000e004401c80488023003c0008131000e000c008863906ae031a008c007001e000409885730b5e0b4c2708b05132a03043644007801e000400181310022001c57e801300921ce42b985af05aa104455485888027016c31c800f000204c40138007801e00040018131000e01242b985af05520dcc4f582db02ee02640358513070e0dec08e81f7167d001e02d8639001e00040988003055611e40034011801e0004001813100560f64008801300921cc4374803e80270004015800307b2004402d800f0262009c31c401183e20a5c23a846f010605440a680cb112e0b0c17b400f8002002e0158b10800f09c40bb4003800200ac5954001805e003c32587d70e36001c1398001002e00441688003100a02f41c783c70026208c00a87a701d6007430c865d051a006433a8a1f03720ff42e181170d8219e4078800b012e19aa00ec3c701d60e3c05e81e5108212c44bc8a030a36148c079844306960c2c25783e10cce12140378623003202b2009c3c7071e13842088857004a24e4545866b0aea15dc1cf89788007004400b81a100062dcc4114011802e000402d882305aa004440280bd08220e3c1e386750cba198442084b10d9e04ec3d3857910ba14ec49c40118002016c41182d5002e14e413981a107320f6c0398059055212e400883670026008c01881b1050e186430f883f0b9a0a3c08581ec802f00043eb871b103a0384154882305aa00742ce801701ea261c191861904b60954020883f10820a3c25784850159007616a80bd0822040c5bb4017801a06841ed801700e6024411c833f06960334084802c8003031c411801d16e60002005c07b1575000600e8539018e208c13987d70e3601b400582a90f4e2014164838f078e05fc0798001020e069c265861909060fec20681e50ace2aea000c273008e0f1c0bf80f101e615e416480bf0002180c30c89f114b206d40564001817e0e3c139863103ca21041368abb16da12140308000803b031c41181a10fae1c6c40e80a3055200ec12881bf130e0c8c30c825b04aa010441f828f0a62057417381a90159003e003802f0342192c00e80370086003c41182e307320672007c64b05a2148407c871b0ae616bc58284e1010e1b24429838306f21b5c12b89e305ca04fc01e871b0b5e15cc58286c90dae278c34f82e50a42168436a85f70d9e0b4413987d707b6003c1f98423082e08e425d887707d20fac2ee8137090a02e45764043803a1f5c38d805b104600fe2d782a9067900f64798804806f001c325802f003a1f5c38d881d01c2208c16a803d003a2074070882305aa09cc0d087d70e36003413582a9006e1e9c34e809505b60ba417583890a620994313835b1056080c14381b1046100de16a827306820b84313882b0c6600dc28a84a90172029c0da81fb14e500760d080c7104615cc00e85210b5e00fc58282d309c21b2442986d704a6283201fc0c7104601e400ec01d018e208c4c380f504a6186441f80f70a61007640e80c7104609cc0d0800d04d6007405182db055214c4313882b0c660a1c0d88237046201540f98095075d00e616980da805f2b6c3a040278a4200e43d9861880070f6c001401d84d60262007c5210ae613841698087159a0dd436484730dae282a003c00f004e1c6c3eb864b06fe001c02d80150f4e0f2c0df8275055226e4023849b02fe01040228603036602b200cc0b9005d001e01f80270c96003c1548007104616d41bf87d70e36087c31386050d5e0a3c29889f10d56057417383cb0039001e4118b730a7212e441185b50fae1c6c00387a70592018c40280d307960b2413985b502fe228407880430c8a193c32388410c46182442484af106a00640388648808709cc0bf80470b6a0dfc198861312a6010418880430159011e16e852314e5010e0da8075076d001e0ca805305da012c069836d01fe001c28b805f006100fe3258741007e016c03b80b705a205f40bd82731269005617685910b26266400a403f804e208c2da864b02de1d041bf800f02f600fc0238081010900fe105867f02c100be0e5850e804f009c40e800f027200ba01dc273001a09ac18082db07c214c402a862711ee08da017c64b0e8205bc411802f05aa02bc0be84f6805f1d04411881d0c96003c0a382d30df5003e597800f004f00cc40e400f965e003c411864b004e100c2d88336804f003c411864b004e019440e4027903a09ac006800f07a2208c20185b10c960e643a085eb023200fc42787a70e82011c021864b073217ac17d832f004e00ba008c0510021003e402800f0c9600ec29c85b3055227ac17187a70b262344101820706ba01a201dc03b001f003c411864b05ea1b240f288410a3d003e411864b100a02240078b2f103902263eb871b05a600f60df861a801f09cc3eb800f0f4e0b2401e408185a60c8a01ec2e1010216c42b983cb119e00f437186db0c6e21244cf88ed080e023a043c4e105a6150a040c5b1069e232c43d406d83e20bb403640798b5e15cc0f882a908f20dcc3d382db00db012c1c3837b0472016428b82090406017c099806c809701e4025805880cb0194454407b82be25e203cc07900f604cc0ff8051046101f6569853480c30fac055401f913a007c559806080f70324017807a80ef164400a81710b25014e0ca82ed058604cc089807900a6) (ReplayFast.packedGroup 3 0x1d1800f0002006c01740018006001c1778007000205040028539165e00a2003c005000600041428b2f00920134156825d14f6180c41f87cd0f4e18e4063807d045e024c0338293006a0024072400580060014000801f0066013a002c003015200cc5884003800616bc2908001000a0174270825d0a8a1d1c356400585220002001c0010006001402b4003800e16040ef800d001620740a98002801b0004010881d0002003402e826b00fd001e003800f800a015c0004007965e2b6c0ef4003855a1e9c0b987cd05c2189c31587530c661734254820f14f50006000801b0006001400040038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h32 h36 h43 h51 h58 h60 h92 h94 h100 h122 h123 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u19 := (R u51 (R u27 (R u20 Z926 20) 27) 51)
  have u84 := (R u20 Z970 20)
  have u91 := (R u27 Z1341 27)
  have u35 := (R u51 (R u43 (R u36 Z1773 36) 43) 51)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u115 := (R u51 Z2594 51)
  have u52 := (R u51 (R u36 (R u20 Z2657 20) 36) 51)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4134,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1056,Z2340,Z3479⟩,⟨(R u71 Z363 71),(R u57 Z1253 57),(R u57 Z2497 57),Z3760⟩,⟨Z570,(R (R Z1656 u94 94) u128 128),Z2793,Z3912⟩,⟨Z776,(R u36 Z2029 36),Z3158,Z4021⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4164,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1105,Z2365,Z3569⟩,⟨Z440,(R (R u27 Z1364 27) u59 59),(R (R Z2588 u113 113) u122 122),Z3805⟩,⟨Z635,Z1755,(R u51 Z2811 51),Z3936⟩,⟨Z803,(R Z2140 u58 58),(R Z3232 u59 59),Z4058⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),(R u7 Z1149 7),Z2381,Z3613⟩,⟨Z462,(R (R Z1497 u94 94) u125 125),(R u37 Z2716 37),Z3854⟩,⟨Z683,(R u101 Z1896 101),Z2875,(R Z3957 u60 60)⟩,⟨(R u20 Z876 20),(R (R u43 (R Z2195 u35 35) 43) u59 59),Z3323,(R Z4078 u32 32)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1206 u32 32),Z2439,Z3710⟩,⟨Z486,(R u27 Z1566 27),Z2768,Z3885⟩,⟨Z728,(R u101 Z1939 101),(R u57 Z2924 57),Z4001⟩,⟨(R Z913 u84 84),(R (R Z2271 u100 100) u107 107),Z3403,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4139,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1067,Z2344,Z3515⟩,⟨(R u71 Z367 71),(R Z1311 u58 58),Z2547,Z3775⟩,⟨(R Z593 u92 92),(R u37 (R u1 Z1666 1) 37),Z2797,Z3920⟩,⟨Z785,Z2057,(R Z3181 u58 58),Z4027⟩⟩,⟨⟨(R u65 Z69 65),Z1114,Z2369,Z3575⟩,⟨Z447,(R u27 (R u20 Z1396 20) 27),(R Z2593 u122 122),Z3824⟩,⟨(R Z651 u69 69),(R Z1761 u100 100),(R u51 Z2824 51),Z3941⟩,⟨(R Z833 u19 19),Z2154,(R u123 Z3255 123),Z4063⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R u71 Z1171 71),(R u43 Z2388 43),Z3654⟩,⟨Z472,Z1507,(R u101 Z2736 101),Z3873⟩,⟨(R Z699 u94 94),(R u101 (R Z1904 u69 69) 101),(R Z2884 u52 52),(R Z3965 u32 32)⟩,⟨(R u20 Z880 20),(R u43 Z2227 43),Z3328,Z4086⟩⟩,⟨⟨(R u71 Z330 71),Z1222,Z2461,Z3716⟩,⟨Z493,Z1581,Z2772,Z3895⟩,⟨(R u71 Z740 71),(R u37 (R u7 Z1962 7) 37),(R u57 Z2928 57),Z4006⟩,⟨(R (R u20 (R Z992 u19 19) 20) u52 52),(R u37 Z2287 37),Z3434,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4151,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1083,Z2348,Z3534⟩,⟨Z387,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R Z2562 u52 52) u58 58),Z3782⟩,⟨(R Z597 u92 92),Z1712,Z2801,Z3926⟩,⟨Z794,(R u57 Z2070 57),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z4032⟩⟩,⟨⟨Z88,(R Z1124 u94 94),Z2373,Z3589⟩,⟨Z453,Z1447,(R (R (R u51 (R (R Z2619 u19 19) u35 35) 51) u52 52) u59 59),Z3828⟩,⟨Z664,(R (R u36 (R Z1843 u35 35) 36) u52 52),(R Z2853 u115 115),Z3946⟩,⟨Z864,(R (R Z2164 u105 105) u122 122),Z3267,(R Z4068 u32 32)⟩⟩,⟨⟨Z284,Z1177,(R u43 Z2401 43),Z3663⟩,⟨Z478,Z1517,Z2754,Z3877⟩,⟨(R Z704 u94 94),Z1931,Z2901,Z3971⟩,⟨Z895,(R u36 Z2234 36),Z3337,Z4092⟩⟩,⟨⟨(R u7 Z335 7),(R Z1231 u84 84),(R Z2482 u128 128),Z3722⟩,⟨(R u43 (R u27 Z509 27) 43),Z1589,Z2781,Z3901⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3104 u92 92) u122 122) u128 128),Z4011⟩,⟨(R (R u20 Z996 20) u52 52),(R u101 Z2317 101),Z3445,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4156,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1100,Z2358,Z3563⟩,⟨(R u65 Z415 65),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z2567 u52 52) u58 58),Z3787⟩,⟨Z609,(R u36 Z1727 36),Z2805,Z3932⟩,⟨Z798,Z2117,Z3211,Z4052⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1137 7),Z2377,Z3599⟩,⟨Z457,Z1487,(R (R (R Z2698 u84 84) u100 100) u115 115),Z3833⟩,⟨Z678,(R u101 Z1890 101),Z2859,Z3951⟩,⟨Z869,(R Z2169 u122 122),Z3317,(R Z4073 u32 32)⟩⟩,⟨⟨Z293,(R u20 Z1189 20),(R Z2430 u107 107),Z3670⟩,⟨Z482,(R Z1521 u32 32),Z2760,Z3881⟩,⟨(R u7 Z716 7),(R u101 Z1935 101),(R Z2909 u128 128),(R Z3977 u60 60)⟩,⟨Z908,Z2261,Z3385,(R Z4098 u60 60)⟩⟩,⟨⟨(R u7 Z341 7),(R u57 Z1245 57),(R Z2486 u128 128),Z3754⟩,⟨Z546,(R Z1605 u91 91),Z2788,Z3907⟩,⟨Z762,(R u36 Z2023 36),(R u57 Z3112 57),Z4016⟩,⟨Z1032,Z2333,Z3467,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4136,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1058,Z2341,Z3508⟩,⟨(R u71 Z364 71),(R u57 Z1254 57),(R u57 (R u51 Z2499 51) 57),Z3762⟩,⟨Z571,(R (R Z1657 u92 92) u128 128),Z2794,Z3913⟩,⟨(R Z779 u32 32),(R u36 Z2030 36),Z3178,Z4023⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4165 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1106,Z2366,Z3570⟩,⟨Z443,(R (R u27 (R Z1365 u19 19) 27) u59 59),(R (R Z2589 u113 113) u122 122),Z3811⟩,⟨Z637,Z1756,(R u51 Z2813 51),Z3937⟩,⟨Z804,(R Z2141 u58 58),(R Z3233 u59 59),Z4059⟩⟩,⟨⟨(R u20 Z158 20),(R u71 Z1163 71),Z2382,Z3620⟩,⟨Z467,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u37 Z2719 37),Z3861⟩,⟨Z685,(R u101 Z1898 101),(R Z2880 u52 52),Z3958⟩,⟨(R u20 Z877 20),Z2223,Z3324,Z4083⟩⟩,⟨⟨(R u71 Z321 71),Z1210,Z2456,Z3712⟩,⟨Z487,(R u27 Z1571 27),Z2769,Z3886⟩,⟨(R u71 Z733 71),(R u101 Z1940 101),(R u57 Z2925 57),(R Z4002 u32 32)⟩,⟨(R Z914 u84 84),(R (R Z2273 u100 100) u107 107),Z3412,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4147,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1072 u69 69),Z2345,Z3524⟩,⟨(R u71 Z368 71),(R Z1312 u58 58),Z2548,Z3776⟩,⟨Z594,(R u37 (R u1 Z1677 1) 37),Z2798,Z3921⟩,⟨Z787,(R Z2059 u100 100),(R Z3183 u58 58),Z4028⟩⟩,⟨⟨(R u65 Z70 65),Z1115,Z2370,Z3577⟩,⟨Z450,(R u27 Z1397 27),(R (R (R u51 (R Z2615 u35 35) 51) u52 52) u59 59),Z3825⟩,⟨Z652,(R u36 Z1833 36),Z2830,Z3942⟩,⟨(R u65 Z840 65),Z2156,Z3257,Z4064⟩⟩,⟨⟨Z261,(R u71 Z1172 71),(R u43 Z2389 43),Z3656⟩,⟨Z473,Z1508,(R u101 Z2742 101),Z3874⟩,⟨(R Z701 u94 94),(R u37 Z1907 37),(R Z2885 u52 52),Z3966⟩,⟨Z881,(R u43 (R u36 Z2228 36) 43),Z3333,Z4089⟩⟩,⟨⟨(R u71 Z331 71),Z1223,Z2462,Z3718⟩,⟨(R u27 Z496 27),Z1582,Z2776,Z3896⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1973 7) 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4007⟩,⟨(R (R u20 (R Z993 u19 19) 20) u52 52),(R u37 Z2291 37),Z3436,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4152,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1087,Z2349,Z3545⟩,⟨(R u1 Z389 1),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R Z2563 u52 52) u58 58),Z3783⟩,⟨(R Z598 u92 92),(R u36 Z1723 36),Z2802,Z3927⟩,⟨Z795,(R u57 Z2074 57),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z4033⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1126 u94 94),Z2374,Z3591⟩,⟨Z454,Z1469,Z2684,Z3829⟩,⟨Z670,(R (R u36 Z1844 36) u52 52),(R Z2855 u115 115),Z3947⟩,⟨(R u20 Z865 20),(R (R Z2166 u105 105) u122 122),Z3272,(R Z4069 u32 32)⟩⟩,⟨⟨Z285,Z1182,Z2406,Z3665⟩,⟨Z479,Z1518,Z2755,Z3878⟩,⟨Z705,(R u101 Z1932 101),Z2904,Z3973⟩,⟨Z897,Z2236,Z3339,Z4095⟩⟩,⟨⟨(R u7 Z337 7),(R u57 (R u27 Z1239 27) 57),Z2483,Z3724⟩,⟨(R u43 (R u27 Z512 27) 43),Z1594,Z2783,Z3902⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z2000 71) 101),(R u57 Z3106 57),Z4013⟩,⟨Z1023,Z2329,Z3449,(R Z4126 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4157,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1101,Z2359,Z3564⟩,⟨(R u65 Z418 65),(R u27 Z1347 27),Z2579,Z3789⟩,⟨(R Z621 u5 5),(R u36 Z1728 36),Z2806,(R Z3933 u60 60)⟩,⟨Z800,Z2126,Z3219,Z4054⟩⟩,⟨⟨Z141,(R u7 Z1139 7),Z2378,Z3601⟩,⟨Z458,(R (R Z1494 u89 89) u94 94),Z2700,Z3835⟩,⟨Z679,(R u101 Z1891 101),Z2861,Z3953⟩,⟨Z871,(R (R u43 (R Z2191 u35 35) 43) u59 59),Z3319,(R Z4075 u32 32)⟩⟩,⟨⟨(R Z295 u69 69),(R u20 Z1194 20),(R Z2434 u107 107),Z3674⟩,⟨Z483,Z1553,Z2764,Z3882⟩,⟨(R u7 Z720 7),(R u101 Z1936 101),(R Z2910 u128 128),Z3978⟩,⟨Z909,Z2262,Z3386,Z4099⟩⟩,⟨⟨(R u7 Z343 7),(R u57 (R u27 Z1248 27) 57),(R Z2487 u128 128),Z3756⟩,⟨Z548,(R (R Z1653 u92 92) u94 94),Z2790,Z3908⟩,⟨Z765,Z2025,(R u57 Z3117 57),Z4018⟩,⟨(R Z1046 u5 5),Z2335,Z3469,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4137 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1060,Z2342,Z3509⟩,⟨(R u71 Z365 71),Z1288,(R u57 (R u51 Z2503 51) 57),Z3763⟩,⟨Z572,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2795,Z3914⟩,⟨(R Z782 u32 32),Z2031,(R Z3179 u58 58),Z4024⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4166 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1109,Z2367,Z3572⟩,⟨Z444,(R (R u27 (R Z1366 u19 19) 27) u59 59),(R (R Z2591 u113 113) u122 122),Z3816⟩,⟨Z644,Z1758,Z2815,Z3938⟩,⟨Z811,(R Z2142 u58 58),(R Z3234 u59 59),Z4061⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R u71 Z1165 71),(R u43 Z2383 43),Z3652⟩,⟨Z469,Z1505,Z2722,Z3866⟩,⟨Z687,(R u101 Z1899 101),(R Z2881 u52 52),Z3959⟩,⟨(R u20 Z878 20),(R u43 Z2224 43),Z3325,Z4084⟩⟩,⟨⟨(R u71 Z327 71),Z1212,Z2458,Z3713⟩,⟨Z488,(R u27 Z1572 27),Z2770,Z3888⟩,⟨(R u71 Z736 71),(R u101 Z1941 101),(R u57 Z2926 57),Z4003⟩,⟨(R Z916 u84 84),Z2276,Z3432,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4149,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,Z2346,Z3528⟩,⟨(R u71 Z370 71),(R Z1313 u58 58),Z2551,Z3778⟩,⟨(R Z595 u92 92),(R u37 (R u1 Z1678 1) 37),Z2799,Z3922⟩,⟨Z790,(R Z2060 u100 100),(R Z3184 u58 58),Z4030⟩⟩,⟨⟨(R u65 Z71 65),Z1121,Z2371,Z3578⟩,⟨Z451,(R u27 (R u20 Z1402 20) 27),(R (R (R u51 (R Z2616 u19 19) 51) u52 52) u59 59),Z3826⟩,⟨Z653,(R (R u36 (R Z1839 u35 35) 36) u52 52),Z2834,Z3944⟩,⟨(R u65 Z843 65),Z2158,(R (R Z3261 u125 125) u128 128),(R Z4065 u32 32)⟩⟩,⟨⟨Z264,(R u71 Z1174 71),Z2392,Z3658⟩,⟨Z476,Z1509,(R (R Z2748 u113 113) u125 125),Z3875⟩,⟨(R Z702 u94 94),(R u37 Z1910 37),Z2888,Z3967⟩,⟨Z882,(R u43 Z2230 43),Z3335,Z4090⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1224,Z2463,Z3719⟩,⟨(R u27 Z499 27),Z1583,Z2777,Z3897⟩,⟨(R u71 Z745 71),(R u37 (R u7 Z1974 7) 37),(R u123 (R u121 Z3026 121) 123),Z4008⟩,⟨(R (R u20 (R Z994 u19 19) 20) u52 52),(R u101 Z2304 101),Z3437,Z4121⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4154,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1094,Z2351,Z3546⟩,⟨(R u1 Z398 1),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R Z2565 u52 52) u58 58),Z3784⟩,⟨Z602,(R u36 Z1724 36),Z2803,Z3928⟩,⟨Z796,(R u57 (R u43 Z2076 43) 57),(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z4050 u32 32)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1127 u94 94),Z2375,Z3593⟩,⟨Z455,Z1470,(R (R (R Z2696 u84 84) u100 100) u115 115),Z3830⟩,⟨Z671,(R u37 (R Z1888 u5 5) 37),(R Z2857 u115 115),Z3949⟩,⟨(R u20 Z866 20),(R (R Z2167 u105 105) u122 122),Z3278,(R Z4070 u32 32)⟩⟩,⟨⟨Z287,(R u20 Z1183 20),Z2411,Z3666⟩,⟨Z480,Z1519,Z2757,Z3879⟩,⟨(R u7 Z713 7),(R u101 Z1933 101),(R Z2906 u128 128),Z3974⟩,⟨Z899,(R u36 Z2238 36),Z3382,Z4096⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z1242 57),(R Z2484 u128 128),Z3746⟩,⟨Z520,Z1595,Z2784,Z3903⟩,⟨(R u71 Z751 71),Z2011,(R u57 Z3110 57),(R Z4014 u60 60)⟩,⟨Z1025,Z2330,Z3456,(R Z4127 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4162 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1102,Z2361,Z3566⟩,⟨(R u65 Z424 65),(R u27 Z1353 27),Z2583,Z3791⟩,⟨Z628,Z1729,(R u51 Z2807 51),(R Z3934 u60 60)⟩,⟨Z801,Z2135,Z3220,Z4055⟩⟩,⟨⟨(R u36 Z154 36),(R u7 Z1143 7),Z2379,Z3602⟩,⟨Z459,(R (R (R Z1495 u89 89) u94 94) u125 125),(R u37 Z2710 37),Z3837⟩,⟨Z680,(R u101 Z1892 101),Z2863,Z3954⟩,⟨Z873,(R (R u43 Z2193 43) u59 59),Z3321,(R (R Z4076 u32 32) u60 60)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u20 Z1195 20),Z2435,Z3707⟩,⟨Z484,(R u27 Z1564 27),Z2766,Z3883⟩,⟨(R u7 Z722 7),(R u101 Z1937 101),(R Z2911 u128 128),Z3979⟩,⟨Z910,Z2265,Z3388,Z4100⟩⟩,⟨⟨(R u7 Z344 7),(R u57 (R u27 Z1250 27) 57),(R u57 (R u51 Z2490 51) 57),Z3758⟩,⟨Z568,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2791,(R Z3909 u32 32)⟩,⟨Z771,Z2026,(R u57 Z3118 57),(R Z4019 u32 32)⟩,⟨Z1051,Z2336,Z3472,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4138,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1064,Z2343,Z3512⟩,⟨(R u71 Z366 71),(R Z1310 u58 58),Z2541,Z3764⟩,⟨Z585,Z1659,Z2796,Z3919⟩,⟨(R Z783 u32 32),Z2051,(R Z3180 u58 58),Z4025⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4167,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1112,Z2368,Z3574⟩,⟨Z446,(R (R u27 (R Z1367 u19 19) 27) u59 59),(R (R Z2592 u113 113) u122 122),Z3823⟩,⟨(R Z647 u69 69),(R Z1760 u100 100),(R u51 Z2817 51),Z3939⟩,⟨(R u1 Z830 1),(R Z2143 u58 58),(R Z3237 u59 59),(R Z4062 u60 60)⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R u71 Z1169 71),Z2385,Z3653⟩,⟨Z470,Z1506,(R u101 Z2729 101),Z3868⟩,⟨Z691,(R u101 Z1901 101),(R Z2882 u52 52),Z3964⟩,⟨(R u20 Z879 20),(R u43 (R u36 Z2225 36) 43),Z3327,Z4085⟩⟩,⟨⟨(R u71 Z328 71),Z1217,Z2460,Z3715⟩,⟨Z491,(R Z1577 u32 32),Z2771,Z3889⟩,⟨(R u71 Z739 71),Z1957,(R u57 Z2927 57),Z4004⟩,⟨(R u20 Z982 20),(R u37 Z2278 37),Z3433,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4150 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1077,Z2347,Z3530⟩,⟨Z386,(R Z1314 u58 58),Z2560,Z3780⟩,⟨(R Z596 u92 92),(R u101 (R u65 Z1692 65) 101),Z2800,Z3925⟩,⟨Z791,(R u57 (R u43 Z2067 43) 57),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4031 u60 60)⟩⟩,⟨⟨Z87,(R Z1123 u94 94),Z2372,Z3579⟩,⟨Z452,(R u20 Z1408 20),(R (R (R u51 (R (R Z2618 u19 19) u35 35) 51) u52 52) u59 59),Z3827⟩,⟨Z657,(R (R u36 (R Z1842 u35 35) 36) u52 52),Z2841,(R Z3945 u32 32)⟩,⟨(R (R Z859 u89 89) u113 113),Z2161,Z3266,(R Z4066 u32 32)⟩⟩,⟨⟨Z267,(R u71 Z1175 71),(R u43 Z2394 43),Z3660⟩,⟨Z477,Z1510,Z2753,Z3876⟩,⟨(R Z703 u94 94),(R u37 Z1913 37),Z2898,Z3970⟩,⟨Z884,(R u43 (R u36 Z2232 36) 43),Z3336,Z4091⟩⟩,⟨⟨Z334,Z1228,Z2465,Z3721⟩,⟨(R u43 (R u27 Z503 27) 43),Z1588,Z2780,Z3898⟩,⟨(R u71 Z746 71),(R u101 (R u71 Z1988 71) 101),(R u123 Z3086 123),Z4010⟩,⟨(R (R u20 (R Z995 u19 19) 20) u52 52),(R u101 Z2311 101),Z3439,Z4124⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4155 u60 60),Z35,Z35⟩,Z1095,Z2356,Z3550⟩,⟨Z410,(R (R (R Z1339 u89 89) u94 94) u122 122),(R Z2566 u58 58),Z3786⟩,⟨Z605,(R u36 Z1726 36),Z2804,Z3931⟩,⟨Z797,(R u57 (R u43 Z2080 43) 57),(R (R (R Z3210 u94 94) u122 122) u128 128),Z4051⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1128 u94 94),Z2376,Z3596⟩,⟨Z456,Z1472,(R (R (R Z2697 u84 84) u100 100) u115 115),Z3832⟩,⟨Z675,(R u101 Z1889 101),(R Z2858 u115 115),Z3950⟩,⟨(R u20 Z868 20),(R (R Z2168 u105 105) u122 122),(R (R Z3289 u32 32) u60 60),(R Z4072 u32 32)⟩⟩,⟨⟨Z290,Z1186,Z2418,Z3668⟩,⟨Z481,Z1520,Z2758,Z3880⟩,⟨(R u7 Z714 7),(R u101 Z1934 101),(R Z2907 u128 128),Z3976⟩,⟨Z907,(R u36 Z2241 36),Z3384,(R Z4097 u60 60)⟩⟩,⟨⟨(R u7 Z340 7),(R u57 Z1244 57),(R Z2485 u128 128),Z3752⟩,⟨(R (R Z545 u91 91) u107 107),(R Z1604 u91 91),Z2786,Z3904⟩,⟨Z758,(R u36 Z2022 36),(R u57 Z3111 57),Z4015⟩,⟨Z1028,Z2332,Z3458,Z4128⟩⟩⟩,⟨⟨⟨⟨Z61,Z4163,Z61,Z61⟩,Z1103,Z2362,Z3568⟩,⟨(R (R Z436 u89 89) u105 105),(R (R u27 (R Z1363 u19 19) 27) u59 59),Z2586,Z3792⟩,⟨Z631,Z1732,Z2808,Z3935⟩,⟨Z802,(R Z2138 u58 58),Z3231,Z4056⟩⟩,⟨⟨(R u20 Z155 20),(R u7 Z1145 7),Z2380,Z3610⟩,⟨Z460,(R (R (R Z1496 u89 89) u94 94) u125 125),(R u37 Z2714 37),Z3841⟩,⟨Z682,(R u101 Z1895 101),Z2869,Z3956⟩,⟨(R u20 Z875 20),(R (R u43 (R Z2194 u35 35) 43) u59 59),Z3322,(R Z4077 u32 32)⟩⟩,⟨⟨(R u71 Z319 71),(R u20 Z1201 20),Z2437,Z3708⟩,⟨Z485,(R u27 Z1565 27),Z2767,Z3884⟩,⟨(R u7 Z723 7),(R u101 Z1938 101),(R u57 Z2923 57),Z3999⟩,⟨(R Z912 u84 84),Z2268,Z3390,Z4101⟩⟩,⟨⟨(R u71 Z362 71),(R u57 (R u27 Z1251 27) 57),(R u57 Z2493 57),Z3759⟩,⟨Z569,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2792,(R Z3910 u32 32)⟩,⟨Z773,(R u36 Z2028 36),(R u57 Z3123 57),Z4020⟩,⟨Z1054,Z2339,Z3477,Z4133⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
