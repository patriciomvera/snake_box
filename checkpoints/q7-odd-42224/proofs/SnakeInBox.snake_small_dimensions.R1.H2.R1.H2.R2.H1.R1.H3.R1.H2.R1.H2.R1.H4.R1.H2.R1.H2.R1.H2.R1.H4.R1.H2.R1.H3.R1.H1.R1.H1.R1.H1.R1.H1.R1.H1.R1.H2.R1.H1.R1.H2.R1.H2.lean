import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13893025846) (lf 155653) (lf 155653)) (lf 11437260579116744491030) (lf 14967070875) (lf 3162371)) (node (node (lf 47832447000599) (lf 16644694136) (lf 47832447000599) (lf 47832447000599)) (lf 140200686117047) (lf 1859683) (lf 3244349)) (node (lf 123705863954585) (lf 119310502125705) (lf 16846266603) (lf 3391845)) (node (lf 1044936279962452104) (lf 6107619411) (lf 141303956185305) (lf 109961363914776))) (node (node (node (lf 40134926082057) (lf 123157785346106) (lf 40134926082057) (lf 40134926082057)) (lf 136901614297241) (lf 123709890977949) (lf 3383707)) (node (node (lf 153933775577096) (lf 138552827412566) (lf 153933775577096) (lf 153933775577096)) (lf 1441187619047702560) (lf 130307497681093) (lf 3227973)) (node (lf 124256223805604) (lf 1925325) (lf 8389500973) (lf 3441009)) (node (lf 130303739125925) (lf 14832836821) (lf 16980599003) (lf 1278019))) (node (node (node (lf 1302673) (lf 138551351017536) (lf 1302673) (lf 1302673)) (lf 94905178124558541550600218) (lf 9298154428528259072156) (lf 3424537)) (node (node (lf 1302559) (lf 17047715964) (lf 1302559) (lf 1302559)) (lf 55530505183301) (lf 13208364209366475784230) (lf 3342667)) (node (lf 15369314469) (lf 15906480325) (lf 1957999) (lf 3219847)) (node (lf 12819226795) (lf 123709622509781) (lf 141304224768237) (lf 11274838056))) (node (node (node (lf 14027071633) (lf 125357748158536) (lf 14027071633) (lf 14027071633)) (lf 35738356244535) (lf 9371954918371161129118) (lf 3457321)) (node (lf 14966841503) (lf 98530627489893313900199942) (lf 128108474212521) (lf 3490135)) (node (lf 15503581351) (lf 5436448841) (lf 1007699) (lf 1695751)) (node (lf 532525) (lf 8265118743802991411352) (lf 1148555359906676926) (lf 109962706092076)))) (node (node (node (node (lf 4630814725) (lf 125356540198966) (lf 4630814725) (lf 4630814725)) (lf 1396149973036613654) (lf 1810525) (lf 3227907)) (node (node (lf 84023517546408279781031942) (lf 2080975) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 105015911309471) (lf 15504023779) (lf 3211583)) (node (lf 123705863938193) (lf 128107668971721) (lf 16846250155) (lf 3359079)) (node (lf 1342130966160048171) (lf 14430150867) (lf 140754200363192) (lf 117657945423896))) (node (node (node (lf 110512261243017) (lf 138550948364346) (lf 110512261243017) (lf 110512261243017)) (lf 12416524441) (lf 123709890928845) (lf 3211535)) (node (node (lf 1270046982769172498) (lf 136354475212896) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 106115624272032) (lf 1062977070778040484) (lf 3342663)) (node (lf 55528088969221) (lf 128657491869900) (lf 139104127639781) (lf 3359091)) (node (lf 129753983303844) (lf 1540282755446358086) (lf 17114816699) (lf 14228357204))) (node (node (node (lf 1695919) (lf 14362001475) (lf 1695919) (lf 1695919)) (lf 104466155389082) (lf 105784551419033653416149022) (lf 3277083)) (node (lf 6375612447) (lf 55531042021381) (lf 1071984270166999206) (lf 3227987)) (node (lf 56628003282983) (lf 8707854109071898083468) (lf 13503516619794991923246) (lf 3441021)) (node (lf 16040583343) (lf 136904298930391) (lf 140754468946140) (lf 116559507521576))) (node (node (node (lf 10109185075051814371347) (lf 17047289928) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 35738356211743) (lf 53332555735073) (lf 3309867)) (node (lf 53328528793625) (lf 117661570236615) (lf 1049465172316979368) (lf 3277149)) (node (lf 2751782949) (lf 5436416017) (lf 679987) (lf 15301640199)) (node (lf 335889) (lf 9150593986187708924056) (lf 141304358969569) (lf 117659287601196)))) (node (node (node (node (lf 581639) (lf 17047142454) (lf 581639) (lf 581639)) (lf 104465886920854) (lf 53332555767885) (lf 3293443)) (node (node (lf 117658348617879) (lf 126458065109076) (lf 117658348617879) (lf 117658348617879)) (lf 140200551833775) (lf 1892579) (lf 3375425)) (node (lf 123708011454617) (lf 8560262138234951729288) (lf 8389501035) (lf 3539303)) (node (lf 15772000427) (lf 1744981) (lf 2056315) (lf 136349643374616))) (node (node (node (lf 112711552868493) (lf 12885549120) (lf 112711552868493) (lf 112711552868493)) (lf 136902151184537) (lf 123709890863261) (lf 3326223)) (node (node (lf 119857371906203) (lf 136354743648356) (lf 119857371906203) (lf 119857371906203)) (lf 1153027620231119008) (lf 1892455) (lf 3457353)) (node (lf 11611218085) (lf 6241755205) (lf 139104127590573) (lf 3375481)) (node (lf 1433647) (lf 122610110882003) (lf 2072701) (lf 15436316774))) (node (node (node (lf 139273) (lf 16643981379) (lf 139273) (lf 139273)) (lf 35738222026797) (lf 123710025195735) (lf 3277089)) (node (lf 6375596055) (lf 125907840344261) (lf 136904835916005) (lf 3424597)) (node (lf 10847144912193109417990) (lf 778319) (lf 1076488969238724782) (lf 3383707)) (node (lf 385069) (lf 123709622493385) (lf 141304358985919) (lf 126455112319016))) (node (node (node (lf 1745053) (lf 14362992726) (lf 1745053) (lf 1745053)) (lf 11732417495893667069982) (lf 1585320401323032608) (lf 3408183)) (node (lf 53330676293657) (lf 40136939708425) (lf 7315742763) (lf 3277151)) (node (lf 1333088032240467976) (lf 123709085556881) (lf 1859795) (lf 2080775)) (node (lf 3691405331) (lf 6376087579) (lf 141304224751809) (lf 136350985551916)))) (node (node (node (node (lf 40134925950981) (lf 12482895930) (lf 40134925950981) (lf 40134925950981)) (lf 16711622839) (lf 12839366271999406669900) (lf 3449251)) (node (node (lf 1261025489527685128) (lf 123159664394326) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1581121) (lf 1603340847750594628) (lf 3522881)) (node (lf 1859749) (lf 876635) (lf 8389501029) (lf 3285391)) (node (lf 15772115115) (lf 1531274456545771588) (lf 8255266875) (lf 11544002604))) (node (node (node (lf 385055) (lf 123158187999296) (lf 385055) (lf 385055)) (lf 34638710399003) (lf 139103053717661) (lf 3277079)) (node (node (lf 14832345243) (lf 138553901154406) (lf 14832345243) (lf 14832345243)) (lf 680003) (lf 1612349146651181126) (lf 3195211)) (node (lf 15369347237) (lf 14832771277) (lf 1135037413930598572) (lf 3473785)) (node (lf 909359) (lf 999917878962176150) (lf 1711436586065690684) (lf 94569274638376))) (node (node (node (lf 10805715085) (lf 13893173320) (lf 10805715085) (lf 10805715085)) (lf 1423172670715281452) (lf 140202699612375) (lf 3211559)) (node (lf 12819095707) (lf 125358554284229) (lf 136904835915945) (lf 3359063)) (node (lf 100617059377319) (lf 1827023) (lf 909393) (lf 11543085063)) (node (lf 4362444841) (lf 136904298930377) (lf 1153061709118554334) (lf 100067101294636))) (node (node (node (lf 30238247673875) (lf 15302516836) (lf 30238247673875) (lf 30238247673875)) (lf 106115691405471) (lf 9445746397716005191840) (lf 3359035)) (node (lf 10625756967207516225552) (lf 1477224663142137864) (lf 7181459499) (lf 3408225)) (node (lf 828755251310133384) (lf 1728595) (lf 3080313) (lf 100065759117336)) (node (lf 1499191) (lf 16846135515) (lf 1157564759124410560) (lf 105565330604086))))) (node (node (node (node (node (lf 1161964988953313284) (lf 116560447045686) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 1396149973036711974) (lf 14698569883) (lf 3187075)) (node (node (lf 47832446984211) (lf 16912449615) (lf 47832446984211) (lf 47832446984211)) (lf 140200686117039) (lf 6913040483) (lf 3277117)) (node (lf 123708011454623) (lf 128106595147913) (lf 15906726059) (lf 3424613)) (node (lf 1400875) (lf 5839151123) (lf 141303956054201) (lf 10201194520))) (node (node (node (lf 79791760605864921497911300) (lf 125356808634426) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12953526441) (lf 139103053766869) (lf 3178761)) (node (node (lf 7969822190145161576584) (lf 17047404630) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115691389089) (lf 130307766132933) (lf 3342661)) (node (lf 1351717) (lf 1794255) (lf 68726792429645) (lf 3457393)) (node (lf 130303739125901) (lf 14832804037) (lf 16980598971) (lf 13423050824))) (node (node (node (lf 1433745) (lf 17047224384) (lf 1433745) (lf 1433745)) (lf 94905178115550791936065562) (lf 1826911) (lf 3490073)) (node (lf 2214846491) (lf 55531042054213) (lf 131407277777095) (lf 3178833)) (node (lf 15369347237) (lf 13758931085) (lf 7449960551) (lf 3375485)) (node (lf 16040452267) (lf 119311441764553) (lf 141304224653533) (lf 109962437656616))) (node (node (node (lf 936836693155217544) (lf 126457259802696) (lf 936836693155217544) (lf 936836693155217544)) (lf 35738356244527) (lf 1843297) (lf 3522857)) (node (lf 8191210140627843104918) (lf 98531217785703672605851654) (lf 136904835670185) (lf 3539287)) (node (lf 15503646887) (lf 6510223437) (lf 1007667) (lf 14227767303)) (node (lf 368657) (lf 9150593986187843240088) (lf 141304359002361) (lf 11543371820)))) (node (node (node (node (lf 73735) (lf 126456051843126) (lf 73735) (lf 73735)) (lf 104465954168998) (lf 53332555817045) (lf 3252619)) (node (node (lf 118209782161559) (lf 117661971955796) (lf 118209782161559) (lf 118209782161559)) (lf 140200551866551) (lf 15772459235) (lf 3277119)) (node (lf 123708011454621) (lf 8560262142083443769540) (lf 9224444023324234498218) (lf 3408231)) (node (lf 11745468587) (lf 14698586323) (lf 140754200232120) (lf 123155503644696))) (node (node (node (lf 109962438312073) (lf 17047175226) (lf 109962438312073) (lf 109962438312073)) (lf 16711622825) (lf 139103322218709) (lf 3244303)) (node (node (lf 1270064574955216914) (lf 138553498501216) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 140750441922744) (lf 1044961022799544484) (lf 3375433)) (node (lf 55528357404677) (lf 1679437) (lf 130307900350637) (lf 3391859)) (node (lf 129753983303820) (lf 1540282755446358038) (lf 16846250171) (lf 14362574934))) (node (node (node (lf 113261375897744) (lf 15033172035) (lf 113261375897744) (lf 113261375897744)) (lf 137451705688234) (lf 12913153249393756454942) (lf 3326235)) (node (lf 2080595991) (lf 97926090784102505085681668) (lf 1044962122311188646) (lf 3342675)) (node (lf 56628540153895) (lf 1695823) (lf 140203773485287) (lf 3473789)) (node (lf 1071961176664260774) (lf 123709622509721) (lf 139105000063196) (lf 117659019165736))) (node (node (node (lf 1286297) (lf 14227767375) (lf 1286297) (lf 1286297)) (lf 34638576148527) (lf 1585320401457348688) (lf 3326251)) (node (lf 53330676293663) (lf 126457663258823) (lf 1117020816129196200) (lf 3162463)) (node (lf 22542605918217) (lf 6510223377) (lf 1666398938913718322) (lf 15435874311)) (node (lf 532497) (lf 1794139) (lf 141304358969537) (lf 123156845821996)))) (node (node (node (node (lf 1122313) (lf 105565599039546) (lf 1122313) (lf 1122313)) (lf 12953526455) (lf 68725987057749) (lf 3326211)) (node (node (lf 117659959230615) (lf 136353669906516) (lf 117659959230615) (lf 117659959230615)) (lf 140200551833759) (lf 1925347) (lf 3408193)) (node (lf 123708011454609) (lf 647245) (lf 68726792478821) (lf 3359083)) (node (lf 129205167038635) (lf 1531274456545771588) (lf 8389615723) (lf 138548666662936))) (node (node (node (lf 112711552966797) (lf 13893107776) (lf 112711552966797) (lf 112711552966797)) (lf 136901614182553) (lf 139103322218653) (lf 3358995)) (node (node (lf 119859250970779) (lf 138553766936676) (lf 119859250970779) (lf 119859250970779)) (lf 140750441873568) (lf 61029808365607) (lf 3490121)) (node (lf 1384613) (lf 7315497029) (lf 130307497500845) (lf 3408249)) (node (lf 385067) (lf 119311441748167) (lf 68727732019293) (lf 16644276344))) (node (node (node (lf 270353) (lf 16912449603) (lf 270353) (lf 270353)) (lf 68723839311931) (lf 140202833862875) (lf 3178789)) (node (lf 6375858207) (lf 125908377215173) (lf 128108608659657) (lf 3473749)) (node (lf 11745435815) (lf 909391) (lf 1144045712696787118) (lf 10200743943)) (node (lf 4362461225) (lf 136904298930389) (lf 141304358887615) (lf 136350717116456))) (node (node (node (lf 14228357272) (lf 15033172047) (lf 14228357272) (lf 14228357272)) (lf 11732412989545260630046) (lf 123709890961617) (lf 3473719)) (node (lf 53330676293649) (lf 1477224663142154308) (lf 7449960547) (lf 3318163)) (node (lf 101716168335497) (lf 123709085524113) (lf 16779067602) (lf 10470227992)) (node (lf 3959840787) (lf 104576584825608357357961242) (lf 141304224555201) (lf 138550008840236)))) (node (node (node (node (lf 22541666230281) (lf 13893058618) (lf 22541666230281) (lf 22541666230281)) (lf 106115288719529) (lf 12839492374438441861196) (lf 3482023)) (node (node (lf 153933775577110) (lf 125358687682646) (lf 153933775577110) (lf 153933775577110)) (lf 4362592317) (lf 1603340847750594596) (lf 3547567)) (node (lf 1400999) (lf 12175328519692063703106) (lf 7315693645) (lf 3309935)) (node (lf 1417261) (lf 186923151433796) (lf 8255135803) (lf 12215091254))) (node (node (node (lf 647199) (lf 125357211287616) (lf 647199) (lf 647199)) (lf 33539064487979) (lf 139103053652125) (lf 3326231)) (node (node (lf 10805813389) (lf 17047535718) (lf 10805813389) (lf 10805813389)) (lf 811075) (lf 1612349146651181094) (lf 3244363)) (node (lf 1876133) (lf 15906513101) (lf 1067481769849749676) (lf 3506553)) (node (lf 3154468903) (lf 972895731106496662) (lf 1711436586065559612) (lf 100066832859176))) (node (node (node (lf 14026940557) (lf 116561655005256) (lf 14026940557) (lf 14026940557)) (lf 1423205656064114732) (lf 140202699612319) (lf 3227943)) (node (lf 14966579355) (lf 125358554316997) (lf 128108608430249) (lf 3408215)) (node (lf 127005338443943) (lf 1958095) (lf 893009) (lf 12214255623)) (node (lf 3020234769) (lf 123709622395033) (lf 1153061709118554302) (lf 102266124582956))) (node (node (node (lf 47830433718291) (lf 15435874383) (lf 47830433718291) (lf 47830433718291)) (lf 140200686117051) (lf 9445746397716005126304) (lf 3391803)) (node (lf 106113677910173) (lf 119310502125765) (lf 109412288176133265261609002) (lf 3440993)) (node (lf 1044936279962468516) (lf 5839167571) (lf 3080313) (lf 102264782405656)) (node (lf 34638307680279) (lf 14832853147) (lf 1157564759124213952) (lf 12214362166))))) (node (node (node (node (node (lf 2483101701) (lf 117659958689846) (lf 2483101701) (lf 2483101701)) (lf 1396149973036711958) (lf 16846119067) (lf 3195139)) (node (node (lf 47832447049751) (lf 16913129596) (lf 47832447049751) (lf 47832447049751)) (lf 140200686117023) (lf 7181475939) (lf 3309885)) (node (lf 106113677893785) (lf 119311039013061) (lf 16040943843) (lf 3457381)) (node (lf 58827831877675) (lf 6107586579) (lf 136904835801273) (lf 13892780056))) (node (node (node (lf 110511187435657) (lf 126456320278586) (lf 110511187435657) (lf 110511187435657)) (lf 12953526425) (lf 121510733455517) (lf 3211529)) (node (node (lf 1269787) (lf 125359358771296) (lf 1269787) (lf 1269787)) (lf 141300197744825) (lf 130307766132901) (lf 3211591)) (node (lf 24741763391493) (lf 1925327) (lf 68726792429613) (lf 3482023)) (node (lf 130303739076749) (lf 990910679573217476) (lf 17114816747) (lf 1278031))) (node (node (node (lf 1695889) (lf 1695811) (lf 1695889) (lf 1695889)) (lf 94905178124557991190806554) (lf 53332690034775) (lf 3522841)) (node (lf 2214846487) (lf 46734143692805) (lf 128108608413863) (lf 3211601)) (node (lf 1368103) (lf 15906611405) (lf 7449960495) (lf 3391869)) (node (lf 12819226791) (lf 136903762043093) (lf 1153060609606910172) (lf 11274936360))) (node (node (node (lf 1812127763) (lf 136352864600136) (lf 1812127763) (lf 1812127763)) (lf 35738356244511) (lf 53332690051153) (lf 3195179)) (node (lf 1318945) (lf 98531217821735768159698950) (lf 1117020816129425608) (lf 3490139)) (node (lf 127005875364007) (lf 6510223433) (lf 811091) (lf 14362001415)) (node (lf 4362412049) (lf 9150562459341049888920) (lf 141304359002337) (lf 13892943916)))) (node (node (node (node (lf 188423) (lf 136351656640566) (lf 188423) (lf 188423)) (lf 104465954168982) (lf 68725987057755) (lf 3260675)) (node (node (lf 118209782210711) (lf 123159530176596) (lf 118209782210711) (lf 118209782210711)) (lf 140200551866543) (lf 1876195) (lf 3309887)) (node (lf 106113677861009) (lf 7969930299079227113608) (lf 1941613) (lf 3457383)) (node (lf 102816082665643) (lf 14698602707) (lf 136904768684216) (lf 125354526933016))) (node (node (node (lf 95118293082253) (lf 12885450816) (lf 95118293082253) (lf 95118293082253)) (lf 16711622809) (lf 123709890928797) (lf 3260687)) (node (node (lf 102815008792731) (lf 17047486560) (lf 102815008792731) (lf 102815008792731)) (lf 1153027620231119008) (lf 1062975421309026468) (lf 3408201)) (node (lf 1315075283132653572) (lf 5436448837) (lf 139104127639725) (lf 3539315)) (node (lf 1062944631225090188) (lf 1540278906820018198) (lf 16846119099) (lf 15033663584))) (node (node (node (lf 1187857) (lf 15301640259) (lf 1187857) (lf 1187857)) (lf 137451705688218) (lf 12913153249393488019486) (lf 3178785)) (node (lf 6375596059) (lf 97926681079912863791333380) (lf 1071984270166769830) (lf 3375445)) (node (lf 56628540203047) (lf 663631) (lf 140203773485231) (lf 3506557)) (node (lf 3154485289) (lf 136903762043081) (lf 140754468831452) (lf 123156577386536))) (node (node (node (lf 14295474329) (lf 14228774996) (lf 14295474329) (lf 14295474329)) (lf 34638576148511) (lf 1585320401457348640) (lf 3178801)) (node (lf 35736342700049) (lf 126458200178887) (lf 1117020815994978472) (lf 3211615)) (node (lf 2751782921) (lf 101553310987325458780586000) (lf 2056419) (lf 16643981319)) (node (lf 11215908652483279650832) (lf 6376104027) (lf 141304358772929) (lf 125355869110316)))) (node (node (node (node (lf 22541666164741) (lf 12482797626) (lf 22541666164741) (lf 22541666164741)) (lf 12416639145) (lf 68725987057741) (lf 3350935)) (node (node (lf 1253401) (lf 138552693194836) (lf 1253401) (lf 1253401)) (lf 7084410014100092207262) (lf 1876069) (lf 3440961)) (node (lf 1368229) (lf 745551) (lf 59930565189677) (lf 3391851)) (node (lf 12550791339) (lf 186923151433810) (lf 8389615707) (lf 17046896664))) (node (node (node (lf 112160656195725) (lf 116561118134336) (lf 112160656195725) (lf 112160656195725)) (lf 9150449853405433495704) (lf 139103053717709) (lf 3490067)) (node (node (lf 10805813403) (lf 17047519332) (lf 10805813403) (lf 10805813403)) (lf 565315) (lf 56631493189671) (lf 3539273)) (node (lf 15369314469) (lf 7315628109) (lf 139104127393965) (lf 3424633)) (node (lf 385063) (lf 122610110881943) (lf 68726792364093) (lf 16912711804))) (node (node (node (lf 5436088337) (lf 2080835) (lf 5436088337) (lf 5436088337)) (lf 68723570860077) (lf 140202833862871) (lf 3309861)) (node (lf 12819112095) (lf 125908377247941) (lf 128108608659625) (lf 3490133)) (node (lf 12282306727) (lf 1712335) (lf 7449976913) (lf 1277959)) (node (lf 385065) (lf 136903762026697) (lf 141304358756543) (lf 138549740404776))) (node (node (node (lf 1237015) (lf 15034081376) (lf 1237015) (lf 1237015)) (lf 106115691405495) (lf 9445746397716005191888) (lf 3506487)) (node (lf 10625612834976808763408) (lf 1477220814650114056) (lf 8255299691) (lf 3342687)) (node (lf 128105521160359) (lf 941365585509941392) (lf 2039929) (lf 92369177608216)) (node (lf 1515685) (lf 14967087323) (lf 141303956119745) (lf 17047060524)))) (node (node (node (node (lf 40133852274697) (lf 116560715481146) (lf 40133852274697) (lf 40133852274697)) (lf 136902151184567) (lf 123709890978005) (lf 3514795)) (node (node (lf 153933305790472) (lf 126458199326806) (lf 153933305790472) (lf 153933305790472)) (lf 4362592289) (lf 1603336999258325028) (lf 3178821)) (node (lf 1859751) (lf 1695949) (lf 7315693613) (lf 3342703)) (node (lf 7315234859) (lf 14832804051) (lf 17114833147) (lf 12483526714))) (node (node (node (lf 647215) (lf 126456722931776) (lf 647215) (lf 647215)) (lf 94905178124558541550665770) (lf 9298167940976811344076) (lf 3375385)) (node (node (lf 14832345229) (lf 138555109113976) (lf 14832345229) (lf 14832345229)) (lf 1613893) (lf 1612345298024710182) (lf 3260747)) (node (lf 11611218085) (lf 14027432077) (lf 1135037413930401964) (lf 3539321)) (node (lf 7449600047) (lf 999917878962077846) (lf 14020088513050138345532) (lf 102265856147496))) (node (node (node (lf 10805715081) (lf 117661166649416) (lf 10805715081) (lf 10805715081)) (lf 1423205656265465900) (lf 140202699579551) (lf 3309863)) (node (lf 12819095703) (lf 1630279) (lf 136904835899593) (lf 3424599)) (node (lf 127005875314855) (lf 1712209) (lf 202317522370640) (lf 12482723847)) (node (lf 368681) (lf 136904298930329) (lf 1153061709118423230) (lf 105564659515436))) (node (node (node (lf 30238650343447) (lf 15436734566) (lf 30238650343447) (lf 30238650343447)) (lf 106115691372719) (lf 9445746397715736690848) (lf 3522875)) (node (lf 123705863954589) (lf 128106595147973) (lf 16040960235) (lf 3490145)) (node (lf 1044928033423917192) (lf 6107603027) (lf 3080313) (lf 105563317338136)) (node (lf 30239992635415) (lf 14967070931) (lf 1157564758855778496) (lf 109963377180726))))) (node (node (node (node (node (lf 4630585349) (lf 123157516910646) (lf 4630585349) (lf 4630585349)) (lf 1396146124410372118) (lf 9224371956933029675162) (lf 3219847)) (node (node (lf 84023517438318590189256710) (lf 2080847) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105015911309487) (lf 7181492323) (lf 3326269)) (node (lf 106113677893777) (lf 128107668906181) (lf 16040943787) (lf 3506533)) (node (lf 1342104577880981547) (lf 102157552558725185994768402) (lf 140754200363224) (lf 116558433779736))) (node (node (node (lf 110512261177481) (lf 136351925076026) (lf 110512261177481) (lf 110512261177481)) (lf 16711688377) (lf 139103053766813) (lf 3162383)) (node (node (lf 50031738707987) (lf 126458870415456) (lf 50031738707987) (lf 50031738707987)) (lf 141300197695649) (lf 1062977070778040516) (lf 3227975)) (node (lf 55528357437477) (lf 1925339) (lf 68726792233005) (lf 3506545)) (node (lf 95119165653132) (lf 1761367) (lf 17114816731) (lf 1695900))) (node (node (node (lf 1695903) (lf 14227767363) (lf 1695903) (lf 1695903)) (lf 105015911211163) (lf 53332690001951) (lf 3195163)) (node (lf 4228128799) (lf 55531042086981) (lf 1071984270166999238) (lf 3342673)) (node (lf 30239724216359) (lf 15906480269) (lf 7449927727) (lf 3416479)) (node (lf 16040452263) (lf 123709622509769) (lf 140754468946156) (lf 13892911144))) (node (node (node (lf 5570224147) (lf 138551887888456) (lf 5570224147) (lf 5570224147)) (lf 35738356211759) (lf 53332690051105) (lf 3260715)) (node (lf 35736342749209) (lf 127008023060679) (lf 1117020816129425576) (lf 3178845)) (node (lf 1384489) (lf 53331750363153) (lf 811059) (lf 15033171975)) (node (lf 532521) (lf 9150593986187843141784) (lf 141304359002305) (lf 116559775957036)))) (node (node (node (node (lf 319495) (lf 138550679928886) (lf 319495) (lf 319495)) (lf 101167352037526) (lf 68725718605909) (lf 3285391)) (node (node (lf 100066162573463) (lf 125358553464916) (lf 100066162573463) (lf 100066162573463)) (lf 140200551866527) (lf 15772475619) (lf 3350935)) (node (lf 123705863905425) (lf 8560226109437932765320) (lf 7315742821) (lf 3506535)) (node (lf 12550774955) (lf 119861130461395) (lf 1153058409375531192) (lf 126454038577176))) (node (node (node (lf 112710479126669) (lf 109964048269376) (lf 112710479126669) (lf 112710479126669)) (lf 136902151184553) (lf 139103322218701) (lf 3293455)) (node (node (lf 120409073885339) (lf 126459138850916) (lf 120409073885339) (lf 120409073885339)) (lf 140750441922720) (lf 1062977070777794724) (lf 3424585)) (node (lf 1315106069726666756) (lf 6241787981) (lf 139104127590605) (lf 3252619)) (node (lf 129753983254668) (lf 1540282755446259734) (lf 9372081034554964132026) (lf 15302099044))) (node (node (node (lf 2214731785) (lf 15435874371) (lf 2214731785) (lf 2214731785)) (lf 137451504222362) (lf 12913148743045081579550) (lf 3211553)) (node (lf 4228112407) (lf 97926681115943859833552900) (lf 1071983720075411622) (lf 3391829)) (node (lf 10847144907794660253702) (lf 647239) (lf 140203773452463) (lf 3539325)) (node (lf 4362461229) (lf 136903762043033) (lf 141304358985967) (lf 125355600674856))) (node (node (node (lf 1745049) (lf 14362001487) (lf 1745049) (lf 1745049)) (lf 11732417495893935505438) (lf 1585320401457250336) (lf 3359031)) (node (lf 53328528744465) (lf 1646665) (lf 1925227) (lf 3244383)) (node (lf 2751766537) (lf 123709085556937) (lf 2056403) (lf 16912449543)) (node (lf 3959873587) (lf 6241869851) (lf 141304224751841) (lf 126455380754476)))) (node (node (node (node (lf 40133852209157) (lf 109963645616186) (lf 40133852209157) (lf 40133852209157)) (lf 12416639129) (lf 68725718556749) (lf 3416479)) (node (node (lf 18143619768329) (lf 17047388244) (lf 18143619768329) (lf 18143619768329)) (lf 9371810785588483047582) (lf 55531981545509) (lf 3506497)) (node (lf 1400997) (lf 876623) (lf 68726792478765) (lf 3211631)) (node (lf 129205167055019) (lf 186922681647172) (lf 8389615675) (lf 11275567144))) (node (node (node (lf 647185) (lf 117660629778496) (lf 647185) (lf 647185)) (lf 1531963) (lf 121510330736797) (lf 3227927)) (node (node (lf 10537361549) (lf 136354877866086) (lf 10537361549) (lf 10537361549)) (lf 581699) (lf 61029808136231) (lf 3162443)) (node (lf 1417381) (lf 14027432133) (lf 1135037413930598604) (lf 3449251)) (node (lf 516143) (lf 999917878962176198) (lf 1711436586065690716) (lf 2080924))) (node (node (node (lf 663569) (lf 13422420040) (lf 663569) (lf 663569)) (lf 68723839311917) (lf 123710025162911) (lf 3326245)) (node (lf 10671579287) (lf 116561924391109) (lf 136904835915977) (lf 3539285)) (node (lf 15503532199) (lf 1695943) (lf 909421) (lf 11274616839)) (node (lf 532527) (lf 136903762026649) (lf 140203773386943) (lf 17047027752))) (node (node (node (lf 17044108140563) (lf 15301640271) (lf 17044108140563) (lf 17044108140563)) (lf 106115691405487) (lf 8302034753247350751392) (lf 3522871)) (node (lf 10625756950164884619280) (lf 1477224663142154248) (lf 7449960491) (lf 3375457)) (node (lf 128105521160329) (lf 1008921229322190992) (lf 3080313) (lf 94568200896536)) (node (lf 1507492) (lf 14832853203) (lf 1157564759124410592) (lf 102266795671606)))) (node (node (node (node (lf 40134926016521) (lf 117660227125306) (lf 40134926016521) (lf 40134926016521)) (lf 136901614297257) (lf 139103322218715) (lf 3547567)) (node (node (lf 1261025489527685128) (lf 136353804124246) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 4362575905) (lf 1603340847750348836) (lf 3195205)) (node (lf 1859755) (lf 1794253) (lf 8389501005) (lf 3375473)) (node (lf 4094009381) (lf 14295916741) (lf 16980599019) (lf 12886179904))) (node (node (node (lf 9961593105864873607174) (lf 136352327729216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 94905178124558541550665754) (lf 8265136760400524181660) (lf 3408153)) (node (node (lf 990879889489084556) (lf 17047683192) (lf 990879889489084556) (lf 990879889489084556)) (lf 46734412161093) (lf 1612349146650951718) (lf 3293515)) (node (lf 125905692598437) (lf 14832738501) (lf 1135037413527748780) (lf 3187075)) (node (lf 11745452199) (lf 999917328870719638) (lf 1711436585126035516) (lf 105564391079976))) (node (node (node (lf 14026940553) (lf 123158724870216) (lf 14026940553) (lf 14026940553)) (lf 1564735) (lf 8265145767599913156766) (lf 3408169)) (node (lf 14966579351) (lf 56630687899719) (lf 136904835899561) (lf 3473751)) (node (lf 12282355879) (lf 53331750395977) (lf 1007715) (lf 12885426183)) (node (lf 4362444817) (lf 136903761928345) (lf 1153061708313116862) (lf 11543273516))) (node (node (node (lf 47830836387863) (lf 16643981391) (lf 47830836387863) (lf 47830836387863)) (lf 106115691372703) (lf 9445746396616225063072) (lf 3178813)) (node (lf 106113677910169) (lf 128107668906183) (lf 15906726115) (lf 3514795)) (node (lf 8560118005452542083208) (lf 5704933395) (lf 3080313) (lf 10201096216)) (node (lf 34638307581975) (lf 16846151899) (lf 1157563659344150720) (lf 12214460470))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd9417c4a41873616dc51fc2bd0a1a12b22dec5bd147b26cc1ca4a3b8bea28e61e4858a946f058c4a0497382aa2502336c081040907b60f6866d007d1c1624c89730e0928d628c85b88c831cdc3204a338e7a1916050861f8c3e1912314c629007d28c624184b8945f16742e08a2d912e236e03887b681b7036c05946218c42020446d460789ae161a2e0c59d0c0e17043eb46078b3a181c515c993117d28a610a88c2944f080c4f0c9090af92646398857c8c33057410546078afe1cd430c86950b3a278442188891322168c41581e10fea14d409e896303ee1e5410a881104c2181a4f0c59d13c21f5c512c2231185288e2bb88dd1379283608a894093f7028404d801b13b927862ce85c1941a22244c8859f0f6e27ec2e081dd13c128360fa859d03ba28324fdc88913f614d451146618be2089c2c4461b8c361982511c1dd0fe928860a08a1f844607da50ec3430959278e0f388428d9f0d9423846178c2e0b0c36746078f6e181c4f146bb8d760c6a367c6cf0e02280a50dc1e70fad28663ca8a1780d61eda491c9230d9d285629a89e694270dec1c94a11824607da507c483093128364c287f494170f7c2c64a0988ce026a503c2c3093d2816078809a94071274500c565072d27fe161895a93fb0b0c1cd49fb919a17324fcc23113ef0f3c2c549f5857a0e6a4f9c021014127c605280e5017d27be26a84a893db06b40528183048527ae0aa820a93d30b5425649e583ba0972303c59f111223342e689910b6216442b680e501e2039c07688ad0bde22fc2bf87310e66188430b86790d9e1c044f284ad116a181c1cb82c310d20dbc1a4803313cf07843fa4607915a0cac44488550ee2221c1bd837f1146279c16182c910d2000c1b783c70c0a0d2423b8607005e115c314804b036200fa4f3c37d0aca0e6c24c841b0a1e1af6374860f8636183c35e49e5857a0d0c1cb80bf0ad2029411f824504a2060c0d687f493c70a8412889e18fea277e01981ae93bb07bc03c807d000618143038629007e051c135820293b300842bf89d90139276e2bf809b13b31cec321c6ff0c85275e1b282f691e317342e3859f11e1275624482e709a6132a4e9c14b04052746006800f040d273e24d855f0b71035e06b80b0939b052c0b846d98ea21b624e5c275049927261fd80b084e700fc139868b8c5a1c6434549c78a32238a4e2c2d50749270e03787729383122416984d3095526fe03787a88d6f23ec3a146038c061adc18d49bd8906126a4ddc2ed09b60ba24dcc24d080217824dbc37b075526d624184ba93671d24368c7370da10a26143804b015a0a241264287831a0a1a1ccc37d081e0e624d8c5e7127526be3c389ad80e21dca4d5c48d09511ae635c831a850f0a1c12549a98bc617224d3c2511051269645582570fd5268e27c824493430a34147804a933f17944cec4550bb9266e2b783b89333063c1274997852e093213cc27704f126563cb806b0ee9264e11588c29323167c2d08328927f1eb43da87b70f32179449f498f85060a14025471f882611c2384c71f0e1126362f185869317063c0d449898286261e29884a8930b04dc0fb49838a1a10242e247218e42260630c87350aed25fe0a081f692fb16742e2497b8e0a186e2bc861b0e7125e617383ba92ef165c2dd49758ac216ea49fc59d127d25ce392874a92e30b4c255496f82aa083a4b6c483093925ae14085da84f309e402549698e0a1c9436948dd91ba1c024b3c7470e0125964aa857a92c708a4461496184f609324afc47112bb186437d495b86f60e5a323c7410c8d256609e822302f119963a0866492af0e5c4aac8f30e65254e09e87ec8b1f17bc2c747038e6e1c0a4a8c5e51071199e32487190ccd253e11282290f7d25362708229028205fa4a5c2190b1525262688586928f036c0584945878a162a38fc7510e3d19be33787510c79250e01f831b0c521d0435c49418416083c06e8090927f171c2e4852d11e924f621c85c8927716742e3493989a2162237ec6ff0df924de1eb858c926b11b43a2c7450e8e1be233bc61f0ced24ce2d1857292631cdc39a492f89121354264492d91fe1cc2495c0d7011d24a610c858c924f052c25d492587120eda491c7470c7d1ca6394856a924300fc01186270e7e188a48fc0ad04992476040809a923712ec2b38206923304f448bc02d035d18c63548615807e185431849158206044c02546d5857a0e5a30ec61d0da906ae0d781170355244e0788912922324441504913854216ec488c693121f1d1c3a2490d8442242e1eb858a921323ec398490784460aaa482c0810139240e10c8588920308ac2c448ff8ea21c2247ec69111f71d4433748f98afa0a8439a87370d29182e001803f0c0a1d0431446098006182c30448f78e4a1c1234cc61f0d3123d62118435065123ce3a386ce91e3107c217832891df0104021829491db10241ca48eb80060c6c304872f0d7523a61bd857d0e66185c367839488830c9c22048e78e6615ea472c5970b71184e00186150c25238e2dc88e18af2237e3a288dd8e8e1cca46dc66f040919b6313873f0cd9236609e81f691af042407e804a91ab205c411881d05860e4a469c14b097623462b38202919f02041d648cd884e10ec19448cb829a151c25d48c9810a111c13488c7875615a410248c585a60e92461c13303ed) (q (ReplayFast.packedGroup 6 0x256c1ca833108352cb615c82b5072d154e26985529657039c13282a0963b14c42e542bf8af61ccc4798b0f0e622c6c39e861f16021cec35986290c222c8430286a7004227641b282f905ee0dfc03d82bf05ca2c743944b298ff217cc4034b2781ce034404d4b2586fa0fb41ca4b23961e125a590c6270c521a74302837f072a0e5c19882cc963f2a2407c4b1d890e1ae258dc2b905761ca224bc4970ad207cc58ac3970592181224bc49716222c545014497825218141bf8729092e0e5a58ccb11093e2c5616386b88d371a6c3e487d50fa62c5456a4b178f8e0ca2337c66f14092c562f187d69627146c35d4ab387b22aca588c50f090a126a587c37d08160e52586c48109352c2e00980a09613167c29485ca960f135c2418824960b20cc1944b03899e21f2580c00d0016027257fc9670d59283610c8a0d15e52bf6093849a95f713f42a84af981e21eb257bc80106512bd624484d109512bce10c81f695e3050c0fb455385ce12244ea84c7038e154c27e811509512bbe1ae847a95bf0b741794ad7879a2ace26b858c8d37079c56b88bd15be2aca326c08106f619c433a88f30c861b2c1ca809d01362aa41f6801b019203e4225869b0c992bb630886a705c52bae0a58ae9890612f2504c081155228241ca4ab39566210256fc8bd108217ac4604ad783ce2b5c56f4ae78b822b962f385c895bf2b7c55c4ae38b42172255ec88115792b8601f862d0cd219240c480ab04892b7e41f85e7117d2b7600d80ef0141257e4af83be95af079c56b4adb802a05c2034c37f00f201a256cc37f07292b4e5698ab895af1cfc569883515ab17042e44ad38be2178c4214ad19552207a567c81b1579199e055866703112b3628e8a069597135c1e6858695930204010809c958f0b1417c4ac580360282561c36312852b0605980be957f19d4321809c957b17242e6859f0b4214d41944abb86f20e5a55cca2f0b912ade01089d6956b051c5224ab3844e0aca39bc26b0e6d2776162839a9377089c2c5493f869e18c417247518f3209443ce4747895612a43a0c34105ad1cfe11385f105651cde0f7814704051cbe2a584c68e5b1f143e0860a8e57075c28889428e4b185437a472388fe175423b47198a6e06ba38ac18f15320ca2389c5ad080d1c3614586ff8b52092a379c5a912c11bae24287288dcb00344ee46e18f4e24fa347c35713750bb61ab82ec85d30d5c17442eb86ae0baa172c34f05c90b8e1a782e285c30d3c17042e5856e0b92171c2b705c50b8615b82e08d0f1a3c343466b8d1e19aa32bc68f0cad192e347864a8c771a3c31d431b8de60c6a01fc6f3007d000e37980028c1b1c6430643878e5e0e1a32dc72f0cb518de39786368d4f1cbc35346b98e821ae2302c7410c091a7e3a0869e8c4f1cfc313469b8e7e1baa331c69b0cc51abe39b86ae8c6b1d1c31a46338e8e18ca33dc7470cf50fce37f83f28c571bfc31546cb8dfe1b82359c6ff0d651b2639287228d7f1c9438646b18e4a1ac227dc75109f501a63a880688ad71cb42b546358e5615aa27dc71309f518ce38a84fa87e71b941f943878d920e1a317c6cb070d0c6e35f831a80d318cc034462b8c6a01a201fc62f007d189e313803e8c2318ac01f40038c22000a306c60d0005293615f8a4c950b079c5424a45801a2912525c2bb149526e62d689b89243002c490494d805225320a8c00f02a1053e007814e870f0ae41c342cd856a0b322a4c3530a91113e1a8844e88930d44224444b86a2112a167c2b5059d0b2e15a82ca8047002c01142e580220b92171c01105c50b8600882e086db0d341b6444d86a21132044c00d0111021e006808695170a2c545437586aa0dd21bbc35506ed15461ad85508aa70d6c2a9445f86b2117a4e4c0b913912a961ac835515492ac652385ba955f17b4556c45508f12aae17384c695530dec04083aa8c5b18b401f4aa7801205c2302c60500052a9623b8874954706440d44aa18826237a54fc73911ee127a33ec69b0cf919e63a8867893db27b405f4a9d891a0482394c7510e512a6e0c7824a953316ac1254a9786e611da046c08d04192a561fc83f50bb928f651e85ba9527022c1de4a918b562a3e0c9824a91bf15e446f85b6951b09ec2ef47018e8e1c0424f4a89951200fa545c5a90bc103d601f80f51513189c39f864c82ef05dc1864a878a96176a542c1d503d21a2e137868b007d18b638c862c95070fe41fd824c9503097c1574a7f84f60aba53ec0e5055d29ee4c782ae933711541e3899b0bb929861bd8a610af529e615e84ae899b0dec1ca433986b60d5c266427f867e0ce4185427d84fe09f40254a7784be274a53ac56f0bb10a461488293009529ce36c873094e323842df444186421102537c5bb14db15841c94a6b86f60eb2534c8e10b75299e03a8443077129960c7812087030e0422283a88c031cfc30080028d431cbc3504a6380f20272530c9550725297e248857294bb0b7c4aec2f307521b6435546dd92ba1b72230c3bb077a0e3423046c18d820c6a52dc2190419296628685ca94af0d9c17b4a5587720c041df4a53949226cc2dd4a5184a623924afc571099d1cd62bf895f0e69293e1bd82c3072e25a424c4a4d858a292c25c854311d5292e24388ea9493104c1ca48fd91fa19b2523c5610729291603e80790c15283e1618a0e9487) (ReplayFast.packedGroup 6 0xd341a8846a96c307544a14b21892a15fc39d86fd0e6623cc39e861f1642147c28885b516c22d741ca8b5f06fa1a743018b6390e617b44434b618b6a144428f861f092a189c5a54b5d85720ad41c94b4b965a2c3c5b04b218afe1ccc48788f30b2e16dc209840f082e2cb42bf87390d92097424a86c28d8b17b440846c38afe1cf430f80a1003600544f987390d921ccc479873111fe1b0c18d86b90c061c6c35286c50d3a0db4166855d072e256c0ea816d0aca0b8425e8548954f033c06582448d8715fc39e861f0142006c00a89db13e6002c39c86c90e6623cc398867903aa2c845a580cf0196180434e86c3059a0db41cb855d0ad22a9a586c57f0e66243c4798b5d16c62c3428f85110b6a2d9414880e901de075434d4b638afe1ce43648733121e165c28c85b70826103c20b825d16c527464e8875a96c715fc399896711e61cf430f873b16022cb40ea81e9163e0314061809d002a05bc24d8b110ace159431588ea96bb15fc39988f30e7a187c0e58b5d0a3e14442da8b6316cb0df41ca4b63909a21dc5b0c6030d3a2d7e4f980a1073600541664b5d839615fc399890f161b165c2db8413052322942f688b4839715fc39c86c90e66243c2cb85190b6e103c20b81cb04bb0d341a9855c839715fc399873d0c3e002c4798b2d16b9010612a857f0e721b2439988f30e621b642cb85750b6220c43af88330fba17fc2fc8463008212540a1848d03ee08d455d825d03aa07a458f80c1019203144ec882f136e20dc22a83c708ee0d741b9855d0522012c2a0815f0316072a55dc50d0b6a1a8e4fa84ac84bb15fc39e861f0142006c00a89db00ea27cc417875f105a20c4399890f11e616dc20b81d516422d2c12e8613106e1a8c22a83c7059a2aec1dc404184aa1f742bf8733121e165c2d8883b0a3216dc207841710761e7c419875f105a20c42bf873312ce1cf430f8575026e07dc11a8b5d03aa07a40208b1f01820314025809d02be062c0b78b0d02412d762bf873312ce1cf430f80a1002a006c0ea816f1622250c5a588ea96b7122426984a896b32c04596894296af1f8c3ac87df12852d4636a84ac8d3721dc42687691285000634d815100021ef2396c3c708f1196e1c68572800300043ea8ad50f9100063e487d500021efc2f387d680031dd43ea87d70b8217943e680f103d6000412e81e10f961e5c3dc85cb0a6a14b458b8459071a101c09b8573016e047c0d340018afe1cf40eb861f01e20284502873311e62c3c39d86fd0e6223fc47d87c10eae1f1431686f10002005c1b2846f089e01ec39640018c22196c3538629161e2484000800703de098404083970736080c17085650822053c35c8b4d8a8612e2000c611124218dc000800712b6022212ec07f13b505465a6869b04ba20a40f38150958f080c55a8204825f194c09741518f26210446081510afe1cc447d8b510e32276c40780c7158307bc10241518f2622540f481d5108223042bf873b0d661ccc479873111f6220c42982b302a2084c15788ab101e097c0f782030cda08140b688a1156a2abc22a83c708f6219c1ae8ac68e330a045ab4041808200b456081f5063e0c9c38c4b5784260ab25aac48d09592d3e2b085990b361b9c36046e583de18443728147040d2d3634d825d0f2622540f3884110522d34420857508c617dc5aa8883169d2d560748b5113b52d4e136820496a301d403e8b45101d2d3e5a7857e96332c4458c851b0d712d3e0ea81e90e6623cc0a84b4d915617b44604b4b80ee276a5a4c7170a912d1e109828104152d16109828104192d0e29989de967f2214194425d84ba2ae459f8896968321b41944b3f8bce2cf60f3883484bb097456a4b3b84be176a59cc1dd03ce1f7212ec25d03ce204c2f3882a966f048c59ac21303ed2cc606789da84bb09745984b33826e277c194441b8dce106a598c7950bce2cbe0f3877c9647181430486290a8a1aea58dc7eb02862292553c4f7048928ce58d81ef0ff5002e006800b013d097634d825d00362a9c2f989510afe03b45194aa795ba268e32189a284bb09744f2c5f303ce25422f9c5e70be622b24a8c951108509764b2825c93471cec2bc42bf93021bea12ecb0f0af61cf439d861f0dfa2c0415f803b01d227cc04d80a1019e034403b80cb002a11b420881e70af61ccc4b38731165a09742cc88ea84bb19e459689a30ad2091411f86130d82061412e80030d09268e596839711d6180434e82cd02de2c42374c67913461ca215fc1e7057d189e1a6835108dd0afe12081d502a1090e199839a8483221c2f3883082a315ec39e861f16022c3c596862902a215842cc81ff8dce1ae20a8c57b0e7a187c580862d0c721bc43148647007e1a3432e86270cfe1ce4364873312ce198c3988679161e2cb459182bf03fe15a40f78395072e1b9c1388605001202ac35c801502e202840a881dd08d2150c12e855d09e209020ffc57b0e621cf430f8b2d0c8e1ce4364873b0dfa198c33c8b0f0dd20dec22789e50d722cbc00a809d014202240558243030a13c427b825d0aba08fc23481ff154e0e6a121c7310cf2090a597c73d0c3e2c04596860493cb0d8c208846a8dd3191c33c8b0f165a1ca437380ab0d7213e4121c9e504850afe00081f3057d1b9e1ca8331072d106e30786e90835112659286270c5a1b9c378844906f6))) (q (q (ReplayFast.packedGroup 6 0x2a041028203028a0c64360864b0cd606241228aa703950c661668779150219e40f7838503d20c621c2c1ef154e021427b87950f12157422a8aee863319e43c187530efe18b43148649092e1e340a1848d0242060c12281cb80ca02aa061c26501860a8201cc041000200e40e5862f0a421f9c16688030a32223c0a1857f0e7a187c39888fb06320e140f481ef10d6211c3b185b4870b15fc39888fb16e607bc286873b0d661cf430f8add0c9e2c8c1578081012e097c1c282028c9f15fc39d86fd0d190c6628f85110afe1cf430f873111f621ac423876303d20c640f785b48c5f15fc39888fb059a200c0f7873d0c3e21ac42387630c5e07a42dac2990b6a0abc050825f002a2b1a31dc015013918be2bf8733121e165c166880303de16dc39e861f0e6223ec43588470ec6103456e862f03aa2c8c157807d00f2020412f86110c5a0e1c32480ab0dd116d60ea8b2300fa2c7a166c2130565072e59e8039800201044f68039039507ce0f9837f0c6900e628f85210a32144428682990afe1ccc479873d0c3e1cc447f86790b2e2cb416686c5072a0e6c2b4837d057a16d40f480388b6b1f8c43b8b51028612b201cc6b90636180c32786690d3a2d7c07c803903122dc2166c57f0e6623cc28f85210a32144428682990e7a187c39888ff0db219e447d85970b6a104c207863b03d20b3231dc35110e61e943f1887716a2221c5b58aa9028612b4254886f13be0b5c1838aae859b2cb458086b90c760b34327839701f215a406380c3818608fa166cb2d0d72193c580863b059a005407c80c501392dae43b8b6f0ffd0b365968b010d72180c31d864f0d3a03e45b582cc96f3121424c4b7383de01f45a94b6b93b203144f94b458aca12f2097c601025d072e2bf87390d920974399890f0b2e16dc20982990e7a187c39886d911f62c040e581e903aa0abc1598b1f04be084c06480c513b202744db816d0412204440388050e5a1ff24f6c00113da2d1231dc0a1013627cc31d4b5186a60d3c2408489097221ea5a5c7550f42250a4f6c57f0e66243c479859703ce1464290883b0fba27b42a285ba93db079c29087dd0a3220ec0a1850d0afe1ccc47987310cf2165c2da879f13da210a5a2c001008215fc399890f0b2e16e412985b7082620e43af88310e621b640e581e903aa2c7c06280c9108627644db882f106e1cb622a872c808301043bd881d00022d145a5857f0e66243c4798b5115612d2e5b5857f0b6a144428c851f0d8a2d2a5b5c57f0e66243c4798b5116d3291c2db4b5188262d2e41085ed10552d1602086e583ce204a020c00100821e1c59786e50afd2c364b388f3059204a450146e58e66243c2cb8b0d0dca16ea590c18904792c3639988f304aa1ddc58686a38a1a16d428c878d028612343514b0d8b2e1ccc48785b70dcb104c3c585ed0f291af60f789d28c57124c28545458286123455d45098ee221544a140a78ece212c4a140418002079c0208835014e165c2bf8733121e16e428c888f0a22147c2dd873d0c3e1cc447d886b108e1d8c5b788030d7a0c660f781e90a8909c6074807d013d029e3d482550fce20d42d88271111e2dbc40185790e621cf439d861f0632147c28885b50d7a1bf447d814310d6211c3b1857508c62b742fb868d01d22d841f580e915ba143437e86b303de21ac4238763014e027404083850406156c12f89df035211ac5a085090886141c2f043858ec6052c0a38891127e2d6c4eb885a814f07bc00a80970dca0e14053862a8d1b156c2384319906a2dbc40185790e721b24399890f0e7a187c398886b108e1d8c2cb85b10b6e0c6435e862f8af21ccc48785970b6e1cf430f873111f607bc56e84150a8b10345908b0d01410c6635e831911f607bc43587630aea118c56e85f70d1a03a4234855d0a8a13cc30a8729164601e4040862e964702740b6820684e320d413886bd911a17b444b44198d7a1062138c519106a21ac42387630b2e15d42d884630bee15fc39e87330c3e243c56e85b7082a1034138868d161b03a45b0468d8afe1cf430f80a1002a2c32138c57f0e66259c39e861f15ba1ce436487310cf220d443588470ec62c440948b0d01d211a42ae81d509ee2c8c0b7803f03e60274346807900ca09c41224b0d8afe1cf430f873111f621ac423876313b627ec03a8b45100501062cb85b10afe1ccc4878b770082271c2dc85bb0a1a14842888413081e15fc39988f30e6219e42ba8291161a2d2c5b1857f05222dbc5b94b4b8afe1cf430f8b010e6623cc398867911f627cc4ed80a116c618ee00a8b2d0d82180c31d869d059a0e5c4ad856906fe2c8404480cf0197032c11f4b2180360054563826d04d6250a586c7dd0bf21e7c0a189ed891a2d441bc856913da15cc01985a50b4e2c12148c29110751b0e00d809c839715fc399890f0b2e16dc20787390d9209744798b2d16ee072c36146e583de2b1c13686090dc91b1639d86fd16ce1ccc479873d0c3e2b745a580e916d101060208b0d16422dac5b786c496ef105c5bac51f0b6d1b165b181e90d8a15fa5b9c1e90d892dc606380c304891b1639e861f16021cc447d81d5163e031c062809d02da0824362880696df084c5b6c13b03ed2dae2bf8733121e165c20980e901de16dc28f851116d31cec37e8b670e6623cc5ae873d0c3e2c045878b6096cf) (ReplayFast.packedGroup 6 0x1294414881d06f61ab4181c8f3149108761e7821d10362e2437485eb01c20bac18180a3020a1e72230c48d095612a429782d687770eec1db80df011d03861de846101c202325d9c36508dd2ebe1bd83a8975b0bcc25c88ff0d552c4e2878b12974301ac3ce4b9d80ea0ef2561c01302f10dae1b58ac296bf159425c4b07810219b42b483aa94bb05bc05047018ad22b1a252c7010f7a29742528813159f078446c87da94bb1c045dc48f589b216223a0c4430bb101b6036879c8c0f0f5430347018dca129625285f10e022eb43a0882b145e172421188f509fa17642ed828508bd1c2638484b88e0312943a08a5d149e17c438087bd09c608bc1f0858a8e0317c43808823149e1d042f884a514ba2c1c40b84d7104a120c40f881d16be1fdc0a581dd0fb62b3c2048b9d09761c2c47984cc973b2b3c40d8541105617044d885d90a5a14d41fa832896bf129452e8a0c960f0bbc1f089ba95a30a0c2a84a5d8be2297441187018e021e7252eca5d0f7a2d7c1eb881d0462293c5ce86d311ee2b44583850d136220aa568c12715a12e765af83d7103a0f7c40b82c3094a256c40f4aaf896213a252ec4a5103e2d7c1eb881d06f60f7c40b8a4f0be21d0441084df09b2208c412848305860d9416f82f314ba1aac221882b11fe16745574b5f846217c42c549f99422126a252c5f1094a27e43bd44a58be2206c25287bd045e1e7439f882b131e0aaa39fc10705651c0638085c90b9a16845ce47019036109c21d8b9d0652167c2e344a58be2089c2c58945079a207440b879d044e293c2f881f702462d7c39f85cd01ca143425289f3104618fc161870096bf048c52785f110361024213843b0652167c2e3850d094a2e2c4114abf957e081a527c22711e319ac41547418bde23c43a08bb510391d065af85ef0e82240c3fb474196be17bc2c383d9102e0f743bd8a7b103e02043a088230586293a33ac61d0ce9293e2f78a7b0b0e0f6440b83dd0ef6162440f837b04561ef401089228e8317bc5af8a7b149e20942c383d905d20e443a04a4f975e0f6440b88f10bde14345af8a7b103e293c5d08822975f2d7c2f7858696bf23c428685ef176628e440f8bb7103a2e844118b5f104a293c5d7881696bf17bc5d088231472207c1bd84d709b2162c40b87bd07ba0b0c3bd8021141a2d7a527c483149d2ede47885ef176b0f4c2158bb4960f281c24d8b07102d2ece5d98bb7103a17bc56a4bb984561ef25dbc5ef085623c42c28bb58b92206c2b785a10b3e0e941a0832891e317bc4784bb388661e725d8c37b072223525d7c3d90b1523c640d88f0975b171c2e6859f11e92eae037881c9753232c5224973842a25ca47ac81b11e92e9e2ce8572974b2074038879c895f0cfc2574ba38bc6176a5d0c81b174216842cf8b9d065210bc2e64ba18b92171c20f8b9c973f178c2c54aaf955e17625cec81b173714a42978328973312242654b978fee165c40740eb84d203ac1504aef84a62bba5cac1e70f792e4e11588d8972317a451c4b8f86f60dfc25e8b8d8c0a1a941704b8b858627f44b4849e922719b44898aa8971308742c54b87879211541db83bd0ade28e44ce821f01ba023a533c2c309060b7c527895b0d9a1b4c47f86b1097218c62aa82f2829312ec25c81490c61190e32186fd0136299c23646318c620b82339c6bf0ce52e1610b820e970706640904b8180fe01ec3054b7f83e218125bec2cb0d3e18925bdc08113c208225b8c5210a321f6c4118b6b844e2bc25afc7f70102248a59dc56f076d193e1b280210a32193c161855f09322bfc17c454d8a9a176a591c14b0976150459d8202964317ac4154afd8bd220aa57ac6410df52bbe12b8ad1930a1f6a557c54109712ab655385250e9723dc3a585b8954f149457e468d8da21a3253dc3c90b0d248e1cb8923013929de24c8565072527b611f80650c9708f411f84f10156192c36049178bd20f2455649138d9619d23a0c4890996045457a874109551ba610e8a3a8d8b1fa451d87ea8397104c0e585b68d471ac4369469d86d603bc38f44f389e61ca2327c51900420b0c327468d86f62922335c5eb0b11193e20983650c5f16dc17c86af0e9116d609b8af28b671b443818497940212621c2c41312250b36136826b0c21072e3a486d10735029e43980a68083104c534403980721dec0208001059a072c40e84970fb615fc39888fb0db21ccc48787390d9214841c24497903a15fc39888fb0db21ccc48787390d920e1447985b30ac2125a2d9c81d0afe1ccc487879d10361cc447d86d90e721b241c2850d138e208c0a1891714f620aa1c2c819102a16e42df85630b2616544158413082e1c64410831b0fee0e1438d847b06ba15742a081d50bbe29dc2a444978b660e52166c0390082072c16681dd0fb50e16221871908aa2b443fb42cd8ef60a6416687f703360964341857f0e7a187c39888fb10321d740ea81e90c5a01f404e89db02da031c10443198886115456841cb8dca00e6000804100722cbc3c381cb0f061dfc2cb88e30a3e144429082cd0ef207bc2bc87310e6623ec33c890f0e6e16ec207831b150219a459041cb83961e1a068c0c501a211b20e5c2550eee15e439988f30d46165c12a8777059a1de42bc8733121e2ddc39888fb0e6e1ce4364896711e619e40f787830efe16dc550840f0f16)) (q (ReplayFast.packedGroup 6 0xa0c48a406d841e20643ae806d0fee079c1e983c50bf625a441284d7102e181c07480810042182c31e809c8c1723ec542866c8c0f020401081e9013e18f432088fb0df619b45d981d5088e1a2a2fdc1e7149e204a252c1470c150f860b5809c878b079c4098227103e25a441281e7102628ec4108ad7102e0f841e2881d11e225a4412820f094a20a4268864f10450f861078969104a207c56b881703ce204c51d8821094a20a437288230c9e2e921e9c1e7102625a44128569044e0f4c40f8a3b10422c84252882912722b2c4a28823102e17ec40e43d383ce204c03687f7044e15a44b48825041e02041f085f5156624e42c5881710460f4c010881d0586248a1f0c06d0fee083c04083e1103a20ac0f38813044e159c4b48825041e17ac49c86071046205c010868d013a18fc4b389f887c3083c1d381e71026089c4b48825012a0e44415866b1776135c1f0496983ce204c252882900da1fdc1078969146e0f6441083d5103a0f3440f8973177a208a51bc06d0fee083c0a588170ce6207c0f38813094a20a44b483c507922074410864f104625ce1138b6c92d3079c4098bbb1055257611381f68ce7020416f895d075a15a42b282070ce612f24aec6e30dbe19dc35f82070ace12f206ec455076e0ef42b7808f01ba1772467c37b119d24d6078841308d924362b483ac9217144c475458781020b7c53542318bd2161a04cc01b0131083e107881312162e52107c77b041e205c1ef82311769242e3bd820f102e1b5e2718a0a841f1dec10786d70f791b7624c8aff05e51b5e415823305de242c409866b0dba1a342f584d909be207436b8825104625a4507490b84662b3a36bc2330b16242c2528829079e0f741eb881f10421b5c40e490b84661a8a46ac5bb0b720cd420686ba841f1dec116820e8e3f23cc1c9420f8ef6083c40f83cf1786162a107c2ef074e0ba4107882511aa243438f820f104a0bbc1d382e911aa208c5d58821094a242c414490d9046129441483dd07ae208440e890b86f617ea46ac4d109121b9426583d7022a1d1a372c4d10b19083e10786e48e3f20ac2f4858a8dd30b0c4ae46dd8bd6242a107cbb507ba20841eb881d06f61294414820f149116d636e846a843f111c2228942841f0dec41082df00da1fdc3ae881510321b3436986d911fe1ac41d6838101060d9452682f280db01b448182190b161294414821f0f7a16d4107881707b20f5426e84d7079a208440e8823104a207c2098483099a1b4c47b8b370dc9083e10f806d12060bbc374882309d21c7c40985b5174201b410c858b166a048c46a881d0586281c4b4820e91ab08640368945146d1c7e10f8b948e23157c24c46e982762bca2dac4a50b6a20a236bc4131761087e10c806d11ea209448184e3102e087c41184a51052146436b881d141e1c1c30e82c3041e162a36bc06d043224344a289728d6b041c13e82aa843f087c351c4df0b1117ee16182ef0a3212541c8841311aa1b4c36888f70e920b3e24c855f0b6d083e252882912b60e6c40f841307922082036c06d15fa2082036c20f059e01b43bd84a51052105428f83630d461d3437e8471105603c42fd46a3894a20a45e085be8bf717ac409420f841e01b43bd84a5105210342ca84451642204c5db80f10d450b3e2fd8bc30f7a0574412820f043e1b5c40e871f102e0b7c0a2806d0ef607e425288290eba205440c8b2110262edc07886e90d6a1c443a787450d761a841b282f301c212f40038483059d1c7e271871e8e8b14443a2492983ae1cac4a187458b2616e2374c6990c3e0a8404d81eb03ae01fc13946d7841e01b43bd84a510520dec2098a490dae1b4434c86fb0d3a1ba4107806d0ef607e425288290eba20645db80f1054211b40eb8bb88e3f0f542c645fb843217ea351c9350b7516d629085b48d1b12945b888288bf701b410783a7128116061bc83948443051425f420f903e083c374421d8d460be2107c20f0442087441042218442208c10784a510522edc036877b125203c42528829079a0f1440b881d06ca104c0f3871f0f7a1be4479890f0b7e16ec28685210ac21f6c1c9813f14f1088610784a510522edc036877b0a32088441080f112520f341e28817103a0d94209871f0e8a16fa110c20f043b0f24494420f894a20a45db806d0ef6160441585e9104203c41078b95104a129441484e309be205c17588230a32120c10e881d124a0e242218bb30df2259c48784990b7e0af420483a4843b14641b28a0f0e3e1bf4383406d95fa1ba42528829104201b41eb881d08260f3c40f83df102e1d7440a8819176e0d9410e85950d1a1d2437d85bf08d611c428f844701e61caa10ec37b0826294a070c2df05ed01b6110858d00da0384409820f094a17ec10e8bbf05d5087604583bd0baa0832107c4d9172903860458221103617ac070821d098a083a036c2210b1a01b441284d90f7a2f0e41585eb0dc901b6036881e97832edc374cb21102501b6110858d104220ac2f5881300da2efc40b45b58b6a1f6a036c82b0bd6204c110858d06ca0b7c036881d0dd20bcc161882309be2e5236ec6dd07512efe2718b94941708b450548df8abe237a5dec37b0a32104c0a5808114921b3436888fb0e92081c2b185b6977717ac4dd4bb9888e09ca5dbc21915dd2ed641585eb0b152cde59b849a8dd3) (ReplayFast.packedGroup 6 0x2164600820111022cd409b87e50a42238a4e5c9bb10b2272c40d82550fca04dc59a4abf821601ac01c49bb8646011c4dd80b2951b12941034a378a4216e24ddc237063a26ec51b853f111128de1918325063a2acc1e9824b0402220442c807110da15fc39980b5031e1f9429082af17b2104c43a85ed111126ee1e9827b1111250615281f690b3221442c859d1111216644281e710662fac444458f88121332274c88906b20d6c2ce85e084030f4c10085eb1111080610083d383ce20ca100c323064a0c74113820107a62aca100c87517da1e141008859004213a4400804711122a3456b881b160607bc2c78871011e28da2c7c081157d08065f6878509d22004113835906b626ec1ea83cd10da21c404088890bbe2a3456b866b04be206c2c8859d160613740f78885040221e420985190b1d13a66028b891206059c04a822706ae0d6c579811516da04644a084cf079a13a2605c2c30a320e4c4d9c9b30b6d257e4af866d10e12fe61ac831d06b62fe2604c14b04112c0e2b6835706b605140a58b02980f1494511495f86ae0d641ad89d30406081443e814500ea257a602c78517db0c8c192831d17d92fc60938a22953f0b0c54f857c86ab1024191832506aa0d6418e8aa117e221d2601c59704aa238a600c323064a0d6418e835b0b2e2f3c545ca8b11112ffe0248047049e09242d4829717fb085446c41df83be250a5fdc57b11012fe612f82610a7e17825fbc0f111f12fd610a81f697e70ef44384bf19566042c23d4a8d86b20d6c5464bef83e201e41034bed80d62aca5f5c5e715ad2f9e1ad83591112178c2ec4be589ae2aaa5ebc0cf0135266609482c917c9188e30086228e2b124409041a5831e069409b81a6834b266401981a50e2929960ab8a64949f22c428c88bc93d304e429989e88513079c3e642798a562f9a0d2c18f133200cc016832904f226842498bd70b5603641448297149e07240d2850a97d314d4296832897cf14cc1944be58a32127a5f1c3cf07be0ba25f0c5e30b3a2e9e2e383450b912e2e42185e91071007e00f8a56970f14c4594c5a10b95266605785ad13312b562b8838b095a12a4556c4e105ad18e615380388b03160431c4a7388261bfe2bb8bd90e6516060fb81170b0220442f8c27b0dfd16065b6880911861eec0fb81370fb2046409185f10216201c2c08810949b29cc2bb45f183ee230c3dd81370fb22db440485f1056516f62198ad48b0301ac2f887f70a3a16f440785c1170e2934406857f0e6623cc2c085728b7b09542de4a4d97760e442e08a4d174e2e1c1c78b8b079a1ff22dec51d0b2e16f22f8c7f70a3a2ca45f0880d0be2203c5cb82550b7b104c55685650b792ca63fb8299100e2ca42fa880f172e203412a89c697c31fdc5f08255101e179c4084be18a3a20442f3880f0826237c5cb8aac97bf02ec0d34bdd85d60efa0b9c48d026a05cc0904bdb83322f5a13bc413073502660778098832f09dc0cb824a97b323cc4878b6897af16ac1274bd58b5a02bc1264a998a062a6231cc07110050226316863901112e3e2918a89882a16fa07bca8901ed2996248813114c91c4e0578712894f15c425344418086110215cc2b9171d1b962d386e48d4708ac3514b8389262e0a29fc5a90b4a169c5e745398a720c8429f4bd3856a23aa494c1eb125113ee1a684fa88930d442244b8f8aca2e3a372c3270dc90dae1a6836a843f0d4410f44a5801e1292380c2b90e012e060068b808a13221c2844b4b8f4a2d2a0a8c16702a101a60f88068979b14ac5e6493f802224fa4a8c5f312a11cbe247872e97a31f941944bcf90360ca2529c88106510d0e2d58a52806b0d0c01a482780da209a5e6c13915452d361be837f0c261aa436082e116992f2e3368bc98cee15aa38fc71f0d592f1e0c9824e978b14b42e34bc3829619ca33ac889065113ee2ad84fa88eb19d433644418aa20bac1b9847d08ea04242204bc1822e093a5afc6d911fe2d7c1d64bbf881211aa5dec3bf05fe0ee25ccc4d517312ee629485c6811b09f4046804a843b08741c94bb78a3216da5dac49102ae13225d8c2c3092d23564fc88d486cf0d9c17c4bab85660aac14188f0974b16742ee85d90392154427e85c697430c845d040df871e15ca048c0df01212d1621084068e131c242ae4a6f91e6243c537474b8a321d2c57f46b7968a0eb22c7c6b70b6d0f661ec858e97430c9c21f4b9b8b4609325c3c4090b912dc641a8b3783c21f9a590c5e30b112bfe28c89bc95fb07843cc4ad786b60d642ec4ad180e21e7a567c027030113ee1b5855909f52ace3d3832894f322045cd4a758af61ccc48788f3082629245b4856115760102529c5a30b5a2cfa527c1c1038a0482526c5a10b92108c21380729477169c32d4a3786ae0d641ad8a75077d28761a38a1c87c30f8410349f98b26144c2dc49758ace25164a2857c92d31214475494591ba126a491c54f0506176a48ac14502f92406036857f104d23c608380fb00951cae14082aa8dcb0fd454a8ad10bb11a3638885b88c9f2d141d4463d925a12fa036c06d0f7a08ac0fb806d02661ef2305c4d91201181e2c985170b7108c61e485e9170e08c426c84e305d517ee48788f3082625d452443d38bea042c15943c583d6147c395420f85be0eba036c1e7102601b441085f51036089c15582b31056)))) (q (q (ReplayFast.packedGroup 6 0xd8e208836308e1301624584a8980310ec311c5350b9501de490802300ee188a561cac301411b4e19886d297ff13744d54885891622125fdc8f90f652fe6035879881e703cc02b84708c9f0b7c327496d92da20f2058c24b0162093a5f9c7f304a61f6a5f6c1f109491c7e161871f05e5021e1bd837f010d02c606c80b097d708b42c54b9d829612fc48d82dd173926d60a589b4893b04a424e498989a612244c44be9801a003c10446558caa0b8a369c335093d045608a84ca82f71b4c2af817a9607014c581449d859212725f3c7ed05861f82024c04908d92eae2bb82f50d631ac439c4ba38172093a496c92d0aed2e2e245850a9713060c0904b3388060e3a553c483154d2c0e02b846e844323fc1104131826205e2576ca4d136d2afe035879e954b01ac3d64a8b80d61ea2543c06b137d27b603587b49397092c08d820a939310ec33a49bb801a00441d742118422046c12549b3869e2bb24d0c00d002229ac3b2499780d61eca4c7c0711125032e06589ec931716942d38328930f058c4ea497f8a5612b24bec5a5150d04362d384590bc103fe08680ff009525ae44487b292bf04fc4c3493785a212aa400c79710021ee247bc59d17450096012804a877b17245d385c70f6e0ef43fa48f18b3a17942ec468f899e1a3c26448d78a96123c267472b8bce1caa466c42708762bda444c4270876294a442c529095908061c88047040121f62d2887c91030b54194487d8a9625aa43cc5e7127921d6246857286b3104c1ac487185d60eda220c441009521b6517893c90b3229450788a6908b223421987a8906722b421987b690371724296842716811e1620487849003109c2968b168fcb17d45c547c7819e027a3d3c489027e12aa2fac5f50bd622b23c2c50d12f91d8623883ed089d0d2e1c4834a806b00d4466474b806a2fa213cc03504f11ad601a8baa834b00d40d2408d806a02322d7c0350d6913a601a88f0886f00d45994329806a0ca213ec03504f910d601a89a0884b00d44c7404b806a012a211c03511ad0ef6213852d0ce90d6e2d48a5e826b135409a417b91ee126209ac13502f50d664d98a4886af0ffc2b9434b878623121a1c421071a1c4a192ca1d05ad0c8e2cf8bc486230af4188431d8b46172a14bc7e7163a223a0b6c16d013d080644a87b5086e109459f40478872108c21a8ab2806b00d40238bfa818b13641198936811f17bc2c540498812172a01ac0351102011e0478885111216745f340358092011c100832306b600d414a84e8806b0d6c400808f110a16bc0248047063a0d0c2e585c90a1a0c9411480c5163a21e401a8297153500d63c288330aea1ccc4b388f30e7a187c0478885006a0d5c1a583590bca21d407881eb0142026c03a808100fa21c41de87c707d221b4177849703ae001c49040c5818a20ca192c5af064a0c7446c81f7028214ea1adc8330b5e085446c80c48647080441980c50f4e21b404788850b8216bc10083230092011c46c8215052a1d8444443238f4e023c44288330b5e01240238359063a0d6c1a181e10fca236419182150b86272412685d9052d0c8e0478885063a0d0c2e385af0646012402388d90e96085421f89c90bca265a3d3c08f110a10e43d347c786ae0d641c483be8ec30d641ad85e08cab184c35444e9811e13a4442408f811e20cc100ca250b5d023e04780c583c21f92047c5af011e2e4c440400380061954096408f8f8e023c400820110f214644228761069615dc47187330ac6157c2c9859512ce243c24c80c50b7e0cc413489288f8f0804192831d0b6214dc14c825304ae206c3f287a70e9716bc09e818f17fe1a3605b81ac840308042d7822b12fd08062d788810402206c3468801011e095c5fe87e48403094c100468d853216bc34682570fca1e9c0a0818f17fe02dc0d3468d910215f4399890f0e7a1a6439888fb053216c42d788450ec20d2c1ac835b028207843f288d9131608a4286878511c616fc2b185910b2a222420485d917f217fc150866d08c603940738871154a24a41e0841710d916be01a87c68403023c400857d0e66243c39e86990e6219e442287610696165c0f782610186238c10085ba87a719e434c890f047e030c2dd83ef1251031628c808f100221143b0834b0aee1cc439e873311f61a644b3890f040a0a8434685bf018a07ac0eb83311285023e0478879006a1f1c1aac21512fd023e6008519011e21f43a5812311c62bcc440408f9802023c4e3888086730b7c1d44201847e0fbc1e2408f806a1f1c0ae84d90671011628f85be806b0f4c4dd80350de6222201ac859040222042bc8733121e059c1918325063a206c2cb8ab3006a21e428c85b7081201c44368aa1157e21d201ac85910360c7419183251566165c10088810af21ccc4878167006a14342db840916da01c4112886d0c720d5201ac859103600d412a87e5063a0c8c1928ab300e221b409b8201110216bc2bc873311e60d5c0238359063a2db42468225095212b404782bd05ae256c1838bf2806b16bc400881b03de21642cb8201110215e4399890f0e6223ec0b3804506b20d6c2dc85bb0a1a1464290840910f21f9409c8b6d091a0894256878512be097c44485df0c7206ac03880348b5f0d6c1ac8a8b03ce20cc4e588590b620c8c19285af0502084c59a8ad7822a082a4e5c3d31396) (q (ReplayFast.packedGroup 6 0xc61328cb504be00c4414881f133e079c3de86690fee2ff465b4669904e208407881e70eba206413382690af61cc439e87330e76187c47986fd03d607840c3c03f0cd2061c27d40318062140e51481e708bb078455e40318a06099465a825f0062228444c880504ce09a4125818308ba227c2f188f717c217242838a8306511176078886f0eca079c5d94031853a00c412f8265196a32fc2f18299012a117411a81f703ce30f222ec03104ca32d4281845d02ce097c65f85e30496060c65d8cc1118607846164cc182ce099c13489a319662ece2bd81eb0e621cf4399873b0c3e23cc37e84fb8c5a1bc458780a1165a113c2378bb31242001c1cb85610aca13ea65dc7ad16bb078461b445d82ce07845ae40318a06099465a8265115603c412f824b00620c3e4c98cc2806322ac14c88bd0bfe079c2ee85db0af61f54221845908ba141c0e181e10e762cfc02585510fe61bf4018813d176611bc0d7886706ba0d0426d802705ce0c3a281c265196a097c66088a10bca2e9c2e385c90496140c65d4cc184be099465a899d0bca3302661c1e70fa933061328cb504ca097c0f08a9b0fe532fe12585dd0bb62e9c22c8cbd8a0e0ca2659ccb310fd268e3b380f1134532ee20f8328996b16742d4882894df0d445374bd7818e2f5a652c0cf01a62bb25eec86f19492e4663287c50f8232ea06ec3c901b92cc60b188b69337079c3e9429b84322e42139c4550ade266c5ee4265996a0a6c139826304ca165c129857b0e7a1ccc30f88f3121e31042dd85b9082e07ac0f381e1138e144434d8b57028607dc10a87c516b129be1a78baf10dd09ce53781b704e529be65a80c7166109ce53788190eba0a6c0fc81eb04e50a6e65a829b04a6099413087ff0ff61d6c65c4cbb8e66243c307429b94de1d7440c88150fee09a414d8cb88a8b14642a28822997315ec399890f008a15ec399890f188224a265bc1e10fb532d6537882704c2097c65a8cb7186a32d21daca5b0bba0ed44a54cb784c207840f387d917261eea65ac80d03ce32d2373c1e10fe106162cb81850dcd32d63e98caf842a27aa537ca6f04be32ba659c873196303c415f8626995f221c2d48317062a0c4c01e803b006e078454d8b56995b29345d749478802251a655c7f5034a1eda654c07513b529be14d8a6e994f11dc03183c70055325e2bd8733121e3104479873d0c3e03b40738c96994b21243b289428a4f105c2934a6f853a29ba651c5a9071f2f54125838f1943047c2b9423190a21f0411888488a4f149c2df4a6f83c229ba5aecb5d1579327e2f4899c98d716542078c6a94df29bc5ae81e715791b9e62686e71285325e3a2804516b12d764c98c2494df2cc42bd873d0e66187c479890f00162cb4307cc41008a24a2199c90f188223cc2dd85bf14de2d742c983330c1d011620b8044988316546204c27984e1fca5efc18b17bd054e0a9812097e716ac64b490b873225a44858498978f16ac5e349a797e6095c4d34c17982e1e4a64eca8b0f0d326e1018205029a291264cc1e703c21f4c5fe87f098df1f4c10a8c6e87430e842e44c978a06093a64ac3f90b3e2d0421d87a8992731fc3e44c918f561e6c5e187b0991f0efc4958406991b0fac4404517881a149c28b86c09917224c03887b29903320444a4c89890e12e2486c0811219321e0388798921b23ec36c890c990b095c3ec4c8398ee1f9a640c0710f692436486866c95df095c577822b157931fe038879698fb01c43d84c7b80e21eb263cc81d18ef06943d44bc989062f244e94c758e96172a325c3350c95003e008800f0979305e1298c1698e7148c24c4619842a1862638c215041931be46187d298db062c090408f8792023a635c37d07e5257e26a895e969b0dec5a641df839e077a43cc59d10f1077e12b81de8c73059c31c4969857625a201cc167007120061a2880095ab0c7c56a49b3802226ca3d3c4d50f4d2e1e2138b8693d312344f4495f8912257a634cbfd0eed319e4b187ba98cb079c3ab4c6396fe0812593c01301392c965938b2516b1318603a8a6a8837158420d49ed93da1e4a2f7c4170a4616da271c5ef0d450f6627183d891b323643f44c3981ce30e262fcc470f1931762978bd098b71d4462d8c5d18b3172462c85c698bb167c2d08ab298b710bc29a85cc98b314b420f8ab298af10cc3034c55834a1fca629c7af034a1fb2628c2b505761262627c1a50fb13136207837d1479312e0d287b0932f265c3c84c498b4624cc0588403049d311e03587ae988b0adc15d84b898870dec19c4c41881e16ea61fc63d0aed30f63ea85a3022e092a61dc9930f9930e60768628935704ec4d54c37834a1faa0b6c16d0411307e60f8820986b086456b8af2806b02f421380350e9606440d64c33901e08543ea4c318af61cf4617c61f140930b655e821518571f640d2879a9853095c1298c22811300340444aef84ae2bbc4618abc984b30943f84c27834a1ed2612c1a50f65308e3d987f1034a209a60bc7730ef6095c0d28776948f10ec60b441b8836291a610c0ed0891307e0d287ac957b1e5c0d287b886472af41918888983b01440504c1b891622224d1c76d1346002a60cc5351609305e29785ca982b10ec2138b048c0f168c2e441df8c0e077a609c015014130461be837f0155303e2e48ba7150610fa606c2c70735) (ReplayFast.packedGroup 6 0x165c1c280c1100e22a442588730a7d030606085a50b4e0c742cb819d101a1e6c57b89c703c220243ec81431685067618e81ef0b2e00c40ce81ef0b4a169c2cb87b314a6078421887f1019700cc06585b90a1a293c0a189de81971d0c3a786790d3208fc4f882a081830c7411b82990eba032c402880d0ff61d6c3ff84550bb2072414a80c1197113c61c68b44819707bc2cb8031019606762bd87310e6623ec33c890f16e60814101823f047a31042dc8079036a13c40c2c19d0ccd032e11b8299113e11542ec81c9052a030422a85d90eda214443f81ef0b2e00c406580ed1232143427e85b90e861d2433c86d1047e08f40c181b30c52191c60881850fe215440f387d3027a055c38a49198eda214443f80310c1e21263b6885110fe165c3a187490cf21b4411f823d030606cc3148647182206143f881370351032e2cb803105421a4434986950cf2243c3208c410b7216ec19a80cb01351d762cb8031133a21bc424889f100a14fe2bd81ef0e621ccc47d86790a4f243c1028c410b7216ec19a80ca863b00c418e85a9196a14fc41388150eba2064195857b0e7a149c399431d92320c7428689350f6a078462a493594b6267c018857b0e621cf4399873911f61a6430f88f3121e1b241508c410b7e16e407380ed082e158c2c98203036a09745ac4931884611542ec834309fa0ca419d834508f524660188829104e20543ae88190af61cf43998699121e0cce15080e70c1d0c7618e8935066624643da4333806224c450a833315f22fea50ac03117362032199c031134632cc19988a9109615ec39e87330d32243c15080e714290cce0188332926300c449885d50062267c2bd873d0e661a6448782a11882039c07681e103ae01143a281e717222f745ab813d0686277c0d48193065124d649a8a5a97372fdc4034a5b8f3607846274935933e00c42bd87310e7a1ccc47d8699121e2fa415080e7126a1ed43d087a50c1d24d649a8919886a07840f387f312322af249ac031133e15ec39e8699054203c4073873111f62fa4399890f126a32cc4258a1583be30da49ac0310e7a1a6415080e70e6223ec5f48733121e24d4437884903be06943f449358e66243c62080310e7a1a6415080ed01ce11542ec834303c201140eb874503ce2e445ab813d13be32f40d4433381e2104c1c282a10ac6165434886930d2e23ec19986fd040a1bc449a807d089d267e0f08c2492631ecc3d28bfb03ae325a18ec31d0496063c638431d95360c72293c699121e0a8462080e712510c76018831d0542039c373857b0e621ccc47d890f17d207843f987df0fc6183a18ec695126215ec37341df8a4e31040ef429d9326286a132c1dd0fad00c6018826511820a7449987b704be2044130882b17aa2a6450a8674853b097c14e8c3506390a7614e82990062267c23185fc933f00c413288c10b8220cc2e5431d80620994460825f102209844158b9b063a02e43db43bd84a20ef214ec031053a24ce0f38a290fad23de2be88dd17610a76018881104c220ac13288c10b82097c1c888f71736303c0578ba7053a171a47bc0311022098441582651182315c3db429d953219d2134c5e518b502464ed8075042100c60188269053a0244266c1e703c20c063cc8bfd0f2d0a262ed85c9152a098e5d383010b8d024614e825f012217041d3839105fe15ec65287310e7a1ccc36c861f134207ac1448aed11ee28141318820851307ac2bd873b0dfa1ccc479873d0c3e32942e0825f00ea083410a828901e2078431381e70f7206dc05084cd12b6001c490840913fe2c743e7430189fa0ca214ec091074e0a742f2857b194a1cc439e87330db2187c47989a103d624cc0f583a70af61cc436c89a10e7a187c3998ca504ca099c0408aa9140a0c02499c7ff100e03c40db8629126601ec50249338ff602844ad80070c0923de5cd824b1666047c499429d8122170412f85dd0bb6110c14e88d981022bb214ec5c105390ed628381c30aa102462e083a704be02541da8091193123362e485c709fa22221dac5c104be0ed42f1880d04c2209c12587b317aa06643d98a5318021b9a1dac5c104be17742ed83b5104e098414e43b59736092c2008ba719790a763cd85c90b8e13f446642698062099414e8269023b07e408e426384ca098c180c8f3089104760f38c330601037e08e80de84d30994407808104d2099c3b783b508c615ec39e873315da187c4798c2101350ed6132880f010230c4455429d84ca0a7445e4301930a07843f9429d84ca0c3a018c03104c20a7440281e70f96078410a88d885ff17942de40918bc6296c04885dc853b2ecc018825f04c2098c11b83b5053a097c17f85c1133e09940f388f705121e5c0f387c50602102421d8427065213bc2bf873d0e661cec0f5861f11e61bf41b18b2508d90c060f385c10722025400085cb03c21ee4600852d065211641c68c3c85ff17041c8879b03ce1eec17f88cd03c21f64296813d15450bfe4cf81e70f7615d404a85cb195232bc57b8459071a28ec203892b02660ee41df83e905fe0c0408e817c995f14b46384ca98a6a31c60f087d8987b02d42034c2d8a962aaa47bcca918e10ed647b85c1076a326247bc5c1101a178c47b85dd08b22f842e384fd15ed0ed62f183b4976700c4130826504be203c6578cc28ecb1ed4334c4311155))) (q (q (ReplayFast.packedGroup 6 0xc744448a530b960e3422c808f021a101c173892b15f629545de81c702f90c7609e852d061f00d42e5428990ca02ac2e0804500620e4404a899f104e09443f887b317fa04f417f880d03de0c3c4588289113e11d44ff4289806a172c3a5838d08b2297c144430f98022e1c5e68a52815702ac18788bc815701141298827015630a2149c40917b102ae0f38aef008b01140558a1a83bf15f439988f312ce077a055ca29008a0a4c42a88870ee220443db80ab1056078415042fb90560a860d287f48527011450d804514550a261f4887081cf020442988830ede00c42be87310e7a23ec36c861f0cda08246048c630b0e07bc0a68625105230e421a80e7013d098e4b486bb00f61a9c1718a6a83ff0efc5de82ea81db15f4398873d11f6187c07680a083130f1c54b409988223032047c38d08b2323a022c0450062023c0c48af911f21ecc2f1803115f223e43d980450b820e4404c890305421a5c37e87ad0b922e9c204843f0d9e0fd43d184d7174902660188af911f21ecc022879b05421a4434a869711f61b6432086fd0f5a2be43d287a10b8200c41c885c9174e102421f86cf07ea1e8c5d2860b15961e5c3d58c13013106260478031031207fc0f38bf7036507fe0188bf7109621cc3b3880701562d744104189808a023c0c481ff0bc632620ffc5c10b92171c5d38289084e0a4c19482630a5a13fc2ec857308be0ec44a586e68313011404781890bc6266c018808f031201142f188a901e20a8434b86fd0d2a1904349896711e61a4436c88fb0b82203404a81ff11620a6c43282fb0b962c2c0f08c250fe2209c600852d027a07bc529866d063a227c1c6840712562ef448a820285f703c41b188ff11f621fc0188409111207ac23684ef03c2309441381ef0cda227c17d88b7091e136c61642fb8906232c592429b81e21704367840914b22ec20ffc031008a17042f180f105421a5c37e86950c821a4436c88fb101a05040ff886509c20a6c2e18a79063a0ccc17d889e8667247440642fb812a0e34203892b077e0ee417d848d09550c762218459160e227a14dc5cb183612a20ffc0f10b821b3c2048b1d0dcd062602285c10b92171c0c4899303ce078440041898b82172420480311152233407882a10d2e1bf43a0846c811f01142f285bd03121ecc2e085e50b7a07fc047823183ba1e5a0ffc5e50f322f8462c408f8bca08ac271860b011e0f643d787b10f56299c3d14189808a17942de84cd008a17942de87550b8216c43cd81890b921eac20f845504c623c20efc2c31762260c1cd41bb88b61772076c01d002e326a073c04d004501160f380448133020433688c9041202645f640dd8cde19b2022c0dd008a264c3ea40dd83ce0372066c59701990376022809501ba039c1d38a0c81cf00c4073829b01da06ca06ec04503760372066c37b010207bc1028913179619c41a882bb019906ee2ba80310376209c4c987bb0eae1f043e281ef0c421d720ddc99308b9037602280e70062037461d80ed81e20a842fd869281bb01142ba8031072202542f4823101ba28e4413822b0b2e1eec3ab87c503de1d7447d867901da149c34940ed8b2e07bc01887c50eae1d7433c823f05422cac0eb80e51872245c3238409182228f2073c9930f9503762d48c9f0bd229ec1e4845501ba0a3c14685d909861102060c9110b71011606080450239032e61988c30fa9011606080cb03ce00c42bd873d0d320a8407680e70e66243c62081e10e8a01140eb8b5717fa2e420d9ca290f99032e64c80c18182032c3b788bd0312203a0cec5990b36106a0c4c081006215ec57687310e7a1ccc47d869911e6082415081b501ce03b40788448819b19ec479823f047a0fc406684f9089607fc37640cb81820e9c01880cb0af61cc439e87330db21a6448789a10542310407380ed01e206243fd87ff0c1d06261d386d9134223ec040890d155208241a7844b036a1c92065c0c106f600c443f88510eda2034065859703de19b45e5867111f619ec4878691047a31042dd82a1165606cc27c841701da250a065c76d10a221fc018882701962aa40ce81890ac619b433888fb121e1a441994189831216e20cec521184506260ce81eb0311067601880f1070a0a842b188fc8313020401887430e9e23ec34c82090542039c0da86150dea313422541858b521772065c76d10a221fc01886e30db61a6448782a101ce077c61240c1863a14fc18e80c101961fec3ad87ff0afe1cf43998699121e1c52065c597006207bc2bd87310e6623ec33c8a33121e2fa4102820316e608fc11e80ab188216e403c81bb062e0612060c031063a165c1c280c110fe21443b687b3101a227c45481ef08aa07843f880cb0eba19e411f823d014a060c0ce85d10ba613c452984ef03121a4c48785b90a1a2e2c52741898eda21fc15081d7187219940c4419d863a20340f780310b2e21fc428876d070a1d7433c823f014a1ecc45481e10fe2032c44f8455033a1784278866714a51d7634887430e2b2cac307466783c21fc42cb84fd0a0e199c2dc8a4f028606a2333c1ef00621d0c47d8b7303d62122065c5970862032a060c31d018214fe3b7888310a622f440780ab83de00c42bd87310e7a1ccc47d86790d3223cc102820316e60a8403c81b501da30e430a8647169e08fc0558c1107de0e52060c31d0062) (ReplayFast.packedGroup 6 0xbfc11b85b1011e01140f081d703d61fac3ac87e304b61f64341857b0c5a1cf403e8c2e800b023c022802f0ada16442d485a70b4a269c0028829167e04743da8033130a1dbc4298883033615d40188299012a203c11a81ef02ce04f42bd873111f619e410181450242060c12280a5012203940788669017d0246018857b03d6075c0768118800b0114129802f0b52269c04785a70b4a00145fe8b94800b011412987f7053e011412989010e7a07ac399896711e6187c40c88150152276c05081d7086e291413c8005000e280c411402f808a00bc04887b50153094c3ce4091805e1ed402282570f3202445fe80d88123023c022857b0e761bf439982570f32032c0548af901221eb2065c79b0af61cf430f873111f61ccc3d287a10aea01140188299012a08d43cb8af10f5e2c3414f81e503a629140b640a98f3602a405cc29f008902a602282570f3204f411b808f0af61cf401884630e6623cc30f873b0f4a1d543d080a10136014403a807d00f202043d5845503ae18b43788649089a02a463583c50172005c00387a301ba0e5a05cc7550f4a18a400981670af61ccc479873111f61e844908b7f11ee080c64d87af028a1ec426a817c805f032c6618045005e02e45fe89a681970114129802f011e269c05c857f0e7a187c09887bd0e6623cc1c880950196039401c84090a8a2f62098c21502aa25bc03a8b270261032e0478045005e094c2bf873d0c3e02e44d38b95027a08540aa8ac2817300bc04780310172220c4298829101e07bc0c488ab0af603c439e861f038607143ea8c1301950716414876f110622ac429816701db15ec39d86fd06c607bc39888fb040606d45b9803f0cba1844336873311e61cf430f8b0f09f6250c27b80ec838703c460e419d8afa24243364189805e011405c81890faa20a440781ef011e214c441857b01961cf400a861f053e02820c4c045053e011401789a7011e02e4407857b006220a40f7873111f6080c0da816708c61dbc4298883033607ac08cc73111f62dcc01f865d0c2207bc102807904061ccc4798679029e03b40ce854309661ca41be8ae081db1a9c39888fb040a01e4101866d0e6623cc39e861f11fe18240a780a101da001c1708a01097102e6047804504a615ec39d86fd0e66046405c88208233011414f811882e709e42564119808a094c04787f70af61cf439886d906321ccc479861f103220544ed80a100ea0204028881f03ae29140038017072e205c06ec379078e0ee2065c0310af61cc447d81e5158d02e60788090816f15a410140ab8a3a23da048c41308e2156c5ec402f805e069405b8045134a03c4047857505320254048828b086a08d405c804d03ee02ac08c82d88123023c2ba8299012a092c08b81f7012208d205bc045134a03c404785750062230c10a80b90af6268c65987310e7a1ccc39d88fb0c3e23cc37e8a0501422c3c028807d002602ac1bc85690ae6080c08f81b50496093c30a8435016e02d437a806306ba11bc040844e8173321440740ab808a269407885750af632cc39e87330c3e23cc50280a114922cb41cb80070fe6073c522402f805e069405c808f0aea0e4414c809501960e3c145823503ee045c08c80ab049d032e04785750532025422a81c30846032c1458435046a06240fb8b6d023215cc1bc80450af61ccc479839717ce095c66140cb88aa070c2118343049609340cc80ad016e0ca40258371194d00be0d2802f017310c4210832901722f6a017c39101ba0a54099802f064e037c5c1402f808a04cc04780dd07220a54144857b0e6623cc596895b071e10d41468423012a15d42ea85d302e60dcc017828b0e621b644d0896711f6059c01883290a7a02bc389824f0ae22b5408d868f0196095c61587ef18a619b457f82c901cf07c400140cb811e032c45988b90592039a017c391005e02fc599895b0ae60af42468539069105ce1f2817308ee016c05f81c5015e0ca214ac455052a070c2118189086a247c02541c3851a092c0e185e0852b11541a18295051a174c21a842302e60ca40e2c2d70266230c0cc84931706142c0ba84ab0a7105ce1b8802f017e091c46181c502e6018a16cc3790ae50a5622a8343049609342f081c3023602b4283842300960ca42a88371005e0d6c23b83b31732071629c82d90691037606e843108420ca40e280b9178d071602280dd038a102404788e9051107162108431065211542ec8507174503760478045038a06940478575008a0e4404a8ca3051a0a2c21184350af61cc436c80dd07ca0dcc23d844305122aa46158257101d0a2645082570fd1037621a828d084611e439184530bae0dc402d8329017e0374123862a838b06944ce828d08aa17641a18391084610d4498847b0e5a0dc419485050ae60b5c1bc8133095a15fc39988f3072e2f9c12b8867058622ca06ec4ff17e602ae5998572811f02ac04780d983ce1e5a055c0ab01b2170402285e30b92171c04780dd104e09440f3880081bb02ac06c85e30b82172421385c717c20ca405c8bf281b3266c047c9930f6602ac0b3803105fe31bc454880d011e227c04081e1184a209c0f780dc811f059c0558c6f0512170414c809503c21fc4612813d0646300404785d5061e170c2968a53071a101c49580d914aa2ef414a81c502f90c3e09e830e811f300409e816718de)) (q (ReplayFast.packedGroup 6 0x1f4401988bb0bce22e411388b704e6229c2bd81dd0fde1cec37e8733121e0c844c582a50b2a103423585b70886143428c88af0286178428381a883330f4c11187d1006622ec2f388b9044e22dc11f880b044a1e3c13988a70af61ce436481dd0fde1cec37e873111f613bc43d884f0ed6065c286851f0a3222bc0a181a9032609a45b98824832f15742a481e90e2e1c7435c8615082a03a42384049904a066412540338f6200cc0248385032e0ca420d88ba832f00cc0248385032e13a41d982ae809301241578049047e202c1e982250f1e089c45b88bb0af600cc39e861f01ca13a40d5889d0102108a0d5c98b061e177422c8328809308fc40583d3044a1e3c11388b704461f4413988a7080222e441288bb0af61ccc487873111f61cdc5b98441104a165c43d884f0ed610941428283009a012430a87ef04aa0d7a019c8bb07a6089c45b8401117215ec399890f048a2094019859708921fba019c7b1088200cc0d5444984aa28da122c27b0489110620087b1117214341e98227116e15ec399844100e22f64448444184e61104453439795420e5a220c413072d106e057896088030f4c11187d1145e17242e38ba70f62109c194852d07e307743f7427387a608fc40582250f1e106c03a8081113a0fc412f88bb0bda115413985dc87e308fc40583d3044a1e3c20d8081113a088c3e88227116e15e439e861f08c610042208c130e622b1447d887b109e0fc4563444187a6088c3e8829910f61dac22081d5163d11061e9822303d21f4220dc3d3044e22dc2bc873d0c3e106c211c3d3044a026c3c7441b88020f4c11388b704461f442bc873d0c3e118c112878f053221ec3b581d50d862c7a1f8c1ef07e22092200c3d3047e202c11388b70af21cc447d82250f1e2dcc4128401113a0fc61f888ba880308fc40583d3044a1e3c11388b70af2032603e873d0c3e1cc436c88fb01362f5c06488c687e309ec2d485ed13390fbe1ea8bba87b30f342c543d3930a1fbc0ee88c30fa10e861d088b8878b15941ca43bd8a32125a1d9c27b11750ec62bb88dd06450e862f388ba847f08fc10981f715ae0a0445d417387160e7c0b9439798fa22420d9c1b311cd08fe41e83970f6101962cb825304c207bc398873d0e6623ec33c8699121e081411f80c311c616ec03283ef0c950e5e038806b112200143c7438f871e01ac3c7438f907a001403888908437086c4f543858b5a16ac194438184f22d520b9c57102e50d7e2dd85170b7106ce4878967024e06ca1adc3ab075201ec32a40e78906288c2bc87310e6623ec4b384990012039c64d4349869221040388a7310690d2642083490a421f72128c2510e650d2603888351082146441d81430687123453a4089927e052c044401982960b7c3278131070212fc2238567090e234410381bd01060062199c2d909590c8e46f849a82ff00a426d817e863b12244f74263890a120c13140db8802036a00fc1d503d218b200cc01f128618a41af860500320bda18cc59d135105de0bb830a861f16942a642ff853e1f720b5c16b029d0b66299852b16090a56241814b05290a7e2968c18853b02041bd87310db20eb4554873d0c3e23ec103866d0296051c06986c313650a6e0f78b7315190a562b58677040d0a2638285b684d307a45b0425b8b26144c2db425191e6243c55842458b52092c1da85da847b0e242b9420b83de19f433b8203047a05145c441e58a8632220e9c897000a1e520e7c5cd0b9216843a541c586f626dc1d480830ca902161d583a9010a26ca0e1c83b10821f74409852511c906ce29289ce831316742e5418784c21af20c1c9a710821f7412a881282fb04ec4e0416d92da20ea0aac2530b2e15e4398873d07a61cca098c2df09790476109820a818f031c3e3411983de098433640ed800a2cda06ec7a91802206c2e34045801631fc02240cb8102228205cc52b180902462cb8826811f02043d54045800a1f24005c0451726002a03bc519111d01160028c8a8063178c2ce822b07422e7a005c00b15f900be37186df0cee1afc10385670981002e002800b132601c43e4400b931e00160058575000a0114017882b04a623042e083bd053217f400289330172079c002802f10562044005804504a6118c128857f006207ac42a88870ee2075c08c400b800a002a017c0050f6e069400289e680170a7445f4005808a00bc0058005011e09a457c80450ea2066c018879d0f421d543d287ad03ce0c040f580ed0f3501260d5802d0095002e05c800505fe002c04781e703c206cc0488bfd0afe1cf4399873b0c3e23cc4b386fd03d6075c1b187570f821f142e08c01013602840248329170e109c3e785cb0536143403b409194521ee2005c045053e023c017800505fe0374065857b0e761bf4313836300621cf40eb861f001607ac399896711e6170460081e7013602845968049012203b457b8b2d170e109c2e5850d10122ec403bc497059201da048c1e101221fda024c6270b8213bc2968b2500910376002808f005e0bfc01881e103ce16c44108807109621cc3b381ef0af61cc447d820303d606d408c40cb806207840f387d90fd61d643ef87e30fb607ac076402f8a0600ba048c1eb03ae079c2ba89a3196615ec398873d0e661cec30f88f30dfa026c03e8081030d00be0178391012a01ca017c1a5000a) (ReplayFast.packedGroup 6 0x1b20d9c00510d5029e526833880e703c4313406d869e0d4c25c406998f601a460f88ad00e6165c44684610f9a21cc425876700da22a40d985790e621ccc39d88fb121e2ddc3d6823b114a133c41c8b6f00d6029c403878b0b7616dc0a581ef16e6144410182070472020400f82690de20df422683f2814f01cc446840f081201b4454823b114a11843e685790e66243c3d6859716ee1cf430f873111fe23ec11b88730ece2dbc03588070f1600e40a581ef0e6e2dcc0728207182601e452584bb0a862b14053423b80e6165c44684610f9a15e4399890f16ee259c39888ff10e6212c3b384950a32120c4cc8a350a2e16dc0f98499169a103c3948bd30476150c31941b38f5a01ac039806d1152223423087cd0366201c2bc8733121e259c479873d0c3e1cc447d80690b5620e40cd887310961d9c3c58449114a2c6c220806900e601b4454888d0f5a165c11b84610f9a0cc401c8409148111262cb82370a3226642db8409007203944fd41b38b5606cc41c41bb8b4e06ea198cbdf09d106ce0b18b46822f157c4a2406980e601b445487eb0a422a943c5806910be16f43e687ad0afe1ccc479896700e22234002883914422ec4452406980e601b445487eb0b6201a409d8133022e22943e681b304aa269441088390be222b2034c0690b7a1f32034c33100d2138445240698f5a0cc4260807300da22a43f585211446067c03443318f5a2a943c5833100d222942468971111a00145108838866301cc2d889a5143e20e2034c07300da22a42bc8733121e259c39887eb0a422a943c5887310961d9c47188ad0abe165c2c985951042126424d85bf00e20024198888d01da23ac41c86f300920294034880687b3165c470844880db166c63d888d000a01b44528973107101b60398c7b111a001441c88ad0bea175c61d8571044e1d9c42588730baa01b4155825f0502201c0f78bc913a60dec1bf8671113223cc4b38b0d07b2217c1618a0f0a46242a2eac2270ba9175e11385750b2e209c2eac27b055515c663d888d000a1f9463d888d000a20e403982270a3225740918c3b0b1212cc42f82c30ae2281a2e9c167008916f60ee87ea80e711843e681dd0fd604dc3f585d30b7a31ec455803500e5174e2678839044a174c4c287ea8ba7133c41c85d1115616f463d888d033622b42e0895113622e9c29d806b174117461128b6c8b7b31ec44684cf107222ac57388ac8b572234002859b954a1e2a268c9570af9133e3d6806b099d11864b18460899f1e2c0028071111913261e184d088c3289441c878b000a31ec44641bb884a06ec02543df8882133c2648be307be04542304571844e1c1c30e895b026e07743624561803a295a0cac6d911fe1ada0a9c19502a5154e0c781a5016112c62098a70876b049c54f428984460aca0bdc413058614640bd85610aca0a2218ec4b1076900ce18e803282ff05fc019417d82fa00ca0b6c4b102d915462588afa83ff12c40ff454f896232422a6cbb50065152e30c80328a8b257c0194115822a00ca29fc989006514e64c380328a4f24bc019451789622162289c97d0065141e43e80328a0b235c01945038f4e00ca27dcbe5006503160628032826b04d401944f994ca00ca27bcb99006513c6491803289d712c437244e7955600ca272c8f50065138e5ad803289b71cbc01944d98aa600ca26bca5f006513564e0803289a7275401944d192f200ca267c949006505860b0803282cb0594019415b82b600ca262c4c50065055e0ab803282c7058c01942e785ce00ca266c54f0065132e2a5803289231244019415d82ba00ca264c4d10065131e26a80328987136401944c189b600ca259c4d70065123e2698032891712c42a84489899e00ca23ac4c900651176265803288b7131c019444b891e00ca220c48900650bb625882ec884712c4273441b89621392175c4b105d5103625884ea880324e4019417b8586104c605817b07250fc613d85a90bb50f4e2078b64867b0cf41ba43b380a205c21d0c02113990e5e0a1848b12fd0e3e511800909310e1628c855c86bf16a4187c5dd128e0932152c597089109d62ce82810bce1772139c04f05ed09165b98add0e6e24fc55b423f882625da10dc4130a322da20ccc1970e8a16fc20a86b91691012613a821a80671ec41c7803307420f4c11187d100920fc20cbc595081a16da024c27307a6089c45b88a70afe1ccc4878049032e0fac2ca840d065216dc2868519115e050c4ef87b0832f065c1e98227047e202c45b82230fa215fc39888fb0e6e312c4124197833209cc1e98227116e08943c788a704461f442bf87390d921cec37e823f101621ec427876b032e06ae074807d13b5065e1b581970a3e09a20ccc3d3044e22dc13988a70b2614441cb404987a600cc15282250f1e089c45b8273114e08fc40582230fa2213c3b5832109de22ec4c5857b0e6223ec0cc804903ba1fbc0d5836b16e609120d5c3d304461f4411388b704e6229c01988bb0bce22e42bd8733033207743f7836510c6243c4798595081a16dc2868519115e050c24584ad057a0b4c1cc8890809308fc40583d3044e22dc01988bb0af61cc447d82230fa20c844c582a50e6e01220ccc23f10160f4c11388b7006622ec2bd873111f6088c3e8832113160a940ee87ef0356066439b8245951e20920d5c3d30446))))) (q (q (q (ReplayFast.packedGroup 6 0xd4c1a7802f0ffe022c34d8029029618f4036408b8062090443f4029811620c411c886b000a1e0c3e28229005205042708180811700bc3ff83c70442085c04687c501161094443408d806221fc10c8353069e052c61f408b8442241a017c3c7044208e4435802f0f8a08540458783000a20c410b808d04fa056408e421786e6044c034408b842a022c4b7402f847221ac017821680db00c42bc887e805f08640178883027621dc036870b12ce2a9c09b87e2843300c443f8219048221da10cc03110fe097442b813b043109764438317006e00f401d8313062a00c443f825d17ba0b9c11c886b091e00bc4418353069a136c2bf873b0e721bf436485230aba0f1c22a850d076e129c1c682d10651097611c886b00620f5443f422180e62d8c418803110fe00bc12e885700e617e411087ff0af61cc447f88fb062e00dc01e803b06260c5411c886b07aa2f7422a80050f060f6c120869b06a60d3c17b8b9d097e1f140a2894c85ef0b9c247844109b60edc08a84a909560e341a08328844308e443580050f0600c443f8351069e088415fccad10dd088618b8037007a0c4c18a803b006221fc120869b06a60d3c04585390af21cc41108b8484bb00c443f823910d60c5c18a8313007a00ec01b825d0d3608ec0a181410fc607743e2423b8062086443f4073806221fc0178883047221ac15f8522806300bc44183cf00620fcc3e288870bd613aa018c03110ae0ea411c886b005e220c1a7834d070a1f14039841316ce1bdc37d86d90d5e29bc17b89f700421e0a039c03110ae0e143e283a9062e0c54189803d007600dc03983d70062215c1d48317062a0c4c01e803b006e162c11d83c917b901ce018885707520c5c18a8313007a00ec01b835f00e62f721ebc4010d350f3e1e783a9047221ac017888308921e0c1eb858c806308e443583df00621124505878287bf0f3c018c4dd096600c443b43cf875216221afc23906be21aa1d4c23910d6089c11683de870b08e4435822b09ca1a8c226423b847221ac017888304761e0c1e78bea84831c84017888306a60d341c2423980e21e92036c48300d908661a9834f069a15dc398873b0e7223fc35986c916a20bcc51f855c83670d3c1a68516806300bc4418353069e0d341d4402f836600c401788870b3a175422a85dd0bb207242a885c680e70f242c54031806201cc512883080e700c4039802f10fe08ac44385e30ba627dc3c140738af61cec37e80730bd100c63e281e710620d441a680310b56090439385c90dfa2efa018c353069a1574443850d136100be017886f0366086443b848300da1c3c365846110d608e443f8031110d00be0d98219005e1f1455783ef09d7079c41843ef90de06cc10c8877090601b438786cb08c221ac11c887f07de221a10cc02f047221fc0d984df0f8a221c51785e303ce20c44d885c9174e14a42758328805f08e443f81b310de17943c18571043208ac0174571847215c443f45e5847221fc11685719642221a230c351069e2eba017c7c50ffe052c0174239836621bc4c88351069e08e21afc351069e0d3423041b383660d7c43f421783ee2cd410b83df906200143c141b3910e16740d98857062e0c54189803d007600dc18c85e30812171c286857110d6179434d8401044e20c400283df0f051796161834f069a1c7c2b286dc8ae30c5c18a8313007a00ec01b843916950d7e443859d0bca221c2ce85d50ae215dc286873b06be172a12ec34f069a0b0c26782f28367097441881b310d600142f4c783062e0c54189803d007600dc0358b4a87ab0d441a78cac836701bc4438317062a0c4c01e803b006e1e0c0d985d510da2d2a0d9c25d106232c412e883110fe12cc4438a0b131a1e0c1ea81b284bb097443f84b30cc1097612e85e90b5617241a8834d08120afc23545e984ba17a42d585c9174e107c19445e984ba167c2f2c5c70a1a15c22ebc4550bb109762f985770e7609741afc6fd08122d9a12ec25d0a1a16ac2e5425d8e721b2412e41c399460d7a044c34f0111060e0c181c287e70fcc26143df8bc60f7a215c42b1089118e23185f687d3118c1f443e388c60f8a21fc463087d10f6231843c87cf118c1f3447d88c617fa1bbc46306ed117e231845e80d311f4034447788ee01a223dc47b00d111e623c806888ff11fc034410f821e01a2089c11300d103f607e8068820304040344103820601a2228c45100d110862108068883f107c034441d883a01a2088c11100d10f061e0806887970f2c03443c7878e01a21edc3db00d111ce239806886e30dc4034437386e601a222bc45700d1114e229806888ab11540344429885201a2218c43100d110be217806886df0dbc034442d885a01a2084c10900d110ce2198068885710ac03443dd87ba01a22eac5e500d116f62f6806887930f24034410b821601a22dac5e900d10f461e88068895f0d1425745ab8b3a221a2cdc2e708b915c6390825c8a47104c5b3451780420bdc267c6b10af911861bd86e88893001441885eb110d0f3e1a8834f069a0f3c1ee8448889b0ce443b43d786a20d3c1a683d7079e0f74435844990de01a4209837b0b6900be1a88353069e020401783ae87e70d4c1a7834d09be21dc1d4c51909061c2219cc353069e0d3424182c3175908ee1a8834f069a008417b86ab04731b6447f83a90aca) (q (ReplayFast.packedGroup 6 0x13c11d402980520662073c02901cd01960148064803300a400c401f8052007a17bc029162509a60148268853700a414d41558052055216cc02912150b3601488ea81eb00a407a42bf80522d320f6c02903d90a7e01488d4852b00a4494429380521292131c0290e010976014868a84a300a45d4414980520522120c029059908ee0148b1e847300a456342218052250a10cc0290831082e0148b1883fb00a45ac41f380520c6a0f2c0290c05073e01486b8838b00a436041b5805218520d9c0290c5100fe014803e836300a455a418980521aea0c0c0290c2105860148a8482b300a4522411f80522482071c15d0a4d03062b381fd0979024e1b9830c80f716bc159407380d6022c0398137000607dc01487bf034a204c09b882d00d61df43af8391018201ec04981591082165c05d883f15e61fe4071841306b22f640e585b706fe19c431f82bd0e922dcc39b8add07021c0c314883b13321812071c13700d606943df80c101260e440ac884100f602ec41f8af31026165c071811f154610da08fc7bf034a047c1948347067602fc06d847b0b0611da08fc2d91076069440983210322124c28084fd024215cc06f83790792069c016811f02c213ec025837508ae11da08fc7f903de120c2b586350cee1c2c42187e51645038e05e8431160a06440d340bb872215fc01c82930e65024e03d80c1026e01ac3be809301ca0694409807f053e0b6442083491076165c209835902f620fc2db837906f620bc3a68837079a190a049c0bb026e024a03dc0c1026e01ac03d8837023e038c05d838d064e0c7c3be81810b4232840d3418181ca069440988410692165c209883f00fe072c2db8537057a1d3424684ab0b0a190a08fc02900f603043df81a5102604dc416806b0efa1d7c1c8811f02b221041a48597082620fc57987f906b20dfc0e585b717b20af43a486710c7e1c0c5b9873715ba18a43028999058a20ec417848d09ba12aa0acc1a5006a060208fc1a500d610840c0883708a210841c68327063e04dc0ac856d091a047c20385370d1906062d8800082b320dc51d884280f70c7c06087bf034a204c09b806b0efa0e441bd807b091a2e1c0c088410b2e0d6421080e3018602fc0d18121028a00e441f8af30ff207bc040864d040d038e05d809381fa0424025818b034d01ee014806b0efa0dec3df81a5105a0e4441d807b012620fc1a4857d09a2108439e82c90c3e00e407280fd0212026c050804b003606c45c04093834a204c41d807b1082165c1bd83a7064e0c7c3df813700d61df457987f9012607bc0408537052a0564248807f018602fc01681890366038c025816118d906ce1fe83568313204c3fc81ef06f6097c336867106061932061c403080a15ca03fc0bb035d01ee3df81a5026e20b4035877d0ebe0e442d880350002039403d8ad3107d01ee014837b0aee276c39e873300f601fc30f88f3162a02840ea801b0c51030609b83910a1a030c41b837b01820c7c0ac818110761464594884083030e445aa82bd05ae2ffc268883e82b302f41fc83f7194206b2060c50d0182210428c80f71075030e28680c11082146441d848d0186196c07b40c3826e2d544d580c301ef2f3421b40c38ade0c7c1ff82d705fa0c1c1db40c1826e00d42e5859f0b4210da001c07300d6022c1c880030a1a030441d85191082056442140c1826e030c4d58b55063e2ab2001c06b00e61df40458993107e069440980c11082165c001883b091a2ff43fc857b03de1cc439988f31086030c51d883712b603dc15e850281872f3406140f78db223ec1bd80810e520eb425a8206818709e421b40039082264c41f81a51026165c0b3882d0ebe000c2bc80c30e65000e4c9883f10820694409849102ae00a42cb8167105a1d7c2bb87310e661b644798967121e0f4c24b8bb10bde0b2441784c10b3620dc13181f30006126a061c48311e6259c4de849703e6002400140c180d601cc3be808b132620fc09b8035039e2ff43fc88430af61ccc4b388f30e7a187c39886d9034a204c0f78167105a1d7c2ce85d5163a20ec47b882f01821304248815709ae166c1bc8a09106d03060148497058e0b2447f80c280e700a4035808b000a1dfc3a98795026e06943bd80730a1a01043c9859d006a172458e83190baa1e343c8857f0e621ccc39c88fb0db223fc47989670d92125c5d882c9058e02340b38c690ef209840f78203028a0304061c483137a2d34394812d0cae2d3a060c7810ea61dfc260849109ae11d42cd83790a821e241ca855d08ca0712020c0730a1a01ac00281a50ef60234014859704a600143a989930f2216e43a1874f11f619e434c8bfd0ef209840f78041040603040618053036a03da0acc137006a0622039c06b000a06943bd81370f2a06a40d789df023e02f44c585cb0f2601cc046c1e70ee901ce2cb8253130a04dc002822b17fa1e443bc857b04c201ca045c777000a1f72039c20b0e7901b61b284cf05f100f60a089528077104c2908bd8806f113c01486ef0dda1a9c35c82e103c900c62c0879a805f104c1288576805301cc018887f069e0d4411c886b057e00a422a8886805300c443f82190052215c175802f0f8a06cc04687830ffe0f2c549402f862e00dc01e8313062a00ec11c886b04320ce434d8141047500a610c8317062a0c4c01e803b006e) (ReplayFast.packedGroup 6 0x1a0c33f801f00fa2f5c04e8205002a07c43004185838610ac2bc873317b2104c20b88f307a6243c39886d90fbe07cc3428237000a010c3ec82590b721fd42c8827b0b7a06141a6844315521fa2121c92d124d070e1c3842b0a22070c4b283d2838711243fa87df048607cc342844d0fb616a404a808b04f600141c8842b04b200bc2de81c2889b10ac02187d90af21cc447d87df0eb22dcc1344449812a022c20cca250f7100f601e8032848710ac4b282428087106410980428487105c121404380862b5c224404388320a043fa402586f60f6c02186d50049112659a8418888f015c0f64211851608421ffc4c107fd10de56e8af50d3910ae21587f1070e025464387e7011617ac3fa442b8fe210ac3ee822708561f743fa86b50f3110ae1c385d303ce1ee220eca2f0b8e1724213852918b910661c380950116101664387e6870f2fe43bb410f8f0a1b72033c06701020e1a051cb0303d9024e2ea85c8804b012c012810f0126028c16e8c6088070fd422f407b87820e2403d4101821e0404025440186e601a21ffc49102ae166a1feca250f2d0d261a4879e8757253c3be82230ee90e5e22084a883f715a40fd83aa86c3327403789ac86330374159404f8136013c04e42c586f60b7c38f4079902221540ea81e902b20b144348079116a186c1eb42c590d200842ba816710aa1dc40a5840d0af21cc439e873b11fe187c33186b3074207a409181d503ba1fd404e807d058a06d40948009116a0be405c83610ab212ec240848709561d1c64681c4858b2154044c1d502b101e604088a3002a01e403e85790e7a1cec33186b307fa051c04482f513ae0af416281dd112e1fd41c483c1072e0c641d243fd802a05c40ea8009127e2eaa093c483024e14744a243f398c601e430243ef84b616dc2af8499093a0b1c16643df832614ac0d443dd87aa1eda1ebc12915b5074e46d81d2876f15dc1db873312ce23cc0b78b11161e02640d58268876f1cf43998b0d0c3e07540f483b687ab109c4e443cf89c225c21e6c3cd14590ef64b388f307790f3650b8795000a2894421432185be120c16187310e661cec47f89670d6612e43188a0e837f23cc4b38a7681ff095c1298320801703fc00581bf14421f221e4cbd704b90ede0ac809c8763042402541c3869a070a1d6ca2f17710d1e2dd840900710ce6204847a866328bc2e3417f828208a40ab817e864f095447240d5885e171203bc1dd0f91002e44b80771126002c06a42898ba6258c3c3407780ee207444b81bf0f92002c41a827b120d002e0058b36837f002c0ee87e681ff002c5b8407780ee002c3f389810e920a9444a8a2f067101de00587e70f52078441a85770e661cec48786fd054a225407f8897145e0c1c4d88ba7081214ec23684fd0886177c212810700ed03fe00587e703c220d4072807780161f9c0ee82890f91002e005850d00ee03fc44a407780ee0c9c0df88348383050c27141bf820a2ff403bc803075a0d1c0df889318ee20740f7800b0a1a01dc288851f03821f242bc873111f6274c136833107d603dc3d443318ec6211c13441c19126200c0e08330875b0eb4005434780160d1c1d6c14300ed0d1e005850d035e01dc192c44109c60c9425641bf8016143444b893b112a01dc5b58835028607dc115810583ce1f2206ec113084a0aaa03dc455076d002e44b807b1126002c06ac835044e1ad43d4400b801601ee63b881d037e22542cb807b106a094c471407b81ba1ea403d87c9027a088c483873f03520354159407b98ee20740df88950b2e15ec399890f0f5201ec40185b70812259c39888fb01ba1cdc1a3810b020a065c20a878716e61ea42748763108e07a411083ad031606a21d6c12302862c4444743478566089401c432780f61ea20e0c1ef0ec6211c130815481ab03540e041bf81ba03fe2e38c950b99037607f88950a6a14b406e8b4081ff03fc0df8893028631dc40e8597068e1f242bc88e30e66094c48788350f5216dc0358326868f165c47182530663287c41a432788120cc401c41bf81fe06fc35187c8837f2dac59e40ff864e20d407f8893044e261207fc327106a225c0df8787044a0acc07f8283055506fe4478327106a31dc40e8763108e02540df8123027a1f244c083850e92102401c87a900f6042c4018197082a15ec398873311f6259c5b98b1104d106fe3d48095112e0c9c41a8c77103a01ec40185790e621ccc47d88ff121e2dcc35a8c77103a165c2db8409064e20d403d8803112e223c2ba85b1063e1d8c42382230f9200e4274810b01f60a8c0cb84150762144c1d68537037e0d1c0d343b1936a150c13443ad89e213342b685df08ea122422f83a985ce13b2193cc77103a094c2cb888f138e002e0f387c90016327218fc31f064e14da03dc21300f503762d080dc8207040c089804a870b14641d8438384be2fda1afc4410282131c4a6874686af24b44da4353874204940e6835183b605621a7c10b055d07060e0804a869b11542ee433988561722190cc790fcd05960b2811c86370e2c20e88c4863310a420e8674862f01c444b43158b462f044a0824c86270b2c186c6a103110c1e2ce8ae480472df40114303832214b40d4423d892208f217ec69f059503861ee8bea802f0b7c1b286b30d9603841d683af002e0e0c2238609030106662a0845a809f))) (q (q (ReplayFast.packedGroup 6 0x32c3c94243821610cc43c8000828723043db85f3145e20cc085893d0001004603c81ef0e6223ec4e9825f030e050c00882c51181004639888fb030e07bc4e980790022050e0b0879f10820224219859d0b9100460f7873111f6274c12f8010811325442de884080f31cc447d8187028601e450b8abf0b7a0f1203cc14303f2165c3988a3303de23ec0a582070e7a198c00682430f2a225c3db80811146052c0fc842d011222d41a5807884871cc40a581ef11f6081c4e9825f030e150413982430ef909ce03a8081048620d441b8389078211541dc41438b2e1cc40f788fb13a609b412f814b040e1cdc0c38733121e00342a0814316ee0a941398243056301cc3cf4273801a150c47981e907a61422121c5bd0bbe11541a7808f811e1dca0a1ca17008201ee08885bd0105010639888fb030e2afa006c24306ae003403d88b500de225c02085d11085010612181d90f6e0104001407b828601ec12189e51181090e4f0800d00f600241e58455125a2e720a1c07b0012050c22a800d079615e44f0873111fe2e720a1c14313c50586130884282870034112807b02220db412f82b0819f097c35e882881070894159400984860022008c22504e500260a5836d0af21cf4331873111fe12fc4f0891b019e079c00889270902311439988f306ae01ec41b883b07e6020c417814302e2048c0f48b3902c2090430480090665050e41785790e6623cc0f48b3902c20904304800702860cce4ad883505a60c6c19943f385be30fa1e2c06f00150e061c0800286db278449688d280f7079c03d432f8ec211ba0a6c225130901ee03d85790e6623cc006814d0486210451781b70b96102409d8b55057a01bc1cd8834848701ec2e8800c836f14c425a414d8b6217441a4407b8af21cc447f89b5188e003202bc5e7044a0aaa006c57f0e6223fc0a588fb1236015c622836d0486186c25f873d0c3e003403e88d3036e01ec17083a100420cbc036800902990db60a58081125a278448d42438486015a197c05313e5090e0a585790e621cf40f388fb11fe187c48d81e90486003403e80210142075411d4243829607a447d88ff097e246c00882e100fa07541f9407b8d522b740da4057965e052c251879306ae1e342be82430e621ce42b388fb11fe1b244e98207097e033c16e84bb078a1e1c02b878105be1e2403d879480af12043a982ef05a6119446f855d065e015c0db836d036a1b1a1e2c57d0e6223ec2b389d30296081c06784870ea61dfc1e2840f082e09a21e2c57d0e6623cc1e244bb89461e4c2be82430e6623cc2b289ad14921e1a25ac1dd0005128e25a84a289730af426844b5896a109c3b944b5860e1e52251c4b9096a2e9c1948bc50006289425144b98bce1e5225ac59d0f2912ce5fe8002811b02343be8795094f084c395408d94520232049ca2f01261e52252c97b1599128e0ee877481e7094c07944a1828224da24bc48b13711196286813b0959024e049877288c3243c47982c714da17ba22fc0870409115e58e8002889f06e42ae43a9889613f424483a908e9111e2108404885f2e1c001442b800a265a0e0c1c1000504e609c8002884b00143c6441d8f120014445408982960f5c0f48088827f04fc0014419808a1dd2202c405085e1d92202cb3f08662aca139c1110b7a0ac202ac05504e5057620a8b74826b057409a421d882616da00fc0210586087417c86ad11e6259c586801e829b052c47d88ff02b2246a00bc2df0d6615843398081029a005a1f9c6a703010fbe20988f312ce243c56c819707dd0b1611281110be60ab2087c2df09060b0c08782c487db120c16182c7057d0ec64c28002863316f418c43938b922f140234387878224921bfc37f039d07ce23883ed08dd05ae2058392811703f41d84043878e11541a682170849000e001808b0fba010c2f387f48087321c1c3879903e610ac3f3841d0fda0fcc204842708762f442bb873311e6010c4fe87e0808710ac02187d901161f7420e87ed0aee1ccc39e861f0e6223ec2cf85c709fe13f428687df0eb20bbc202844f08321ee4586816b04be144c3fa441984460aac12f8446880b022c3ee841d0fda101420c444f80861f6404087e908561f7c3ac84e709820edc3dc444d8afa1ccc224c8f311ed07ce0f983f381161f7418387f482d70fcc10282090cb225d40a3816b0139111e2be873111f608145088974880b10ac02187d90afa1cc447f86d911f61ccc3ef8759161a26d4202854101022aa4604844304be177c3fa41fb96f623ec36c81fb040d10160a58aeb17de2e321e8c5770a321ccc47189670e21000e3f9800308090c6e1e8831a86ff13d42794085892e0dec0f582c703ae087c04242d9961e0882133c8ff11f6232c0a6826711a10b2e16580070141055621985c881e7165c13081ef11c6147c0aa408b81161e62043c00501e603440c08637010e0e520f9c4330f31022e03882990fce01ac04540938866024a0e1c0f103d605644ed41998a9207cc38d41898a1a128c25081990ab9029e22180a6830b164c2ca8188803f15941bf8c7305b1000e21581c314e6007c00187f5044616f448384250e7e1e6205dc4470ab9000e00f80030f31007e21580430fb21ee40e187df0eb215e4398873d0e6623ec30f890f17b2104c3cc8bf90eee022c002810b017608dc0c2874504b2) (ReplayFast.packedGroup 6 0x1ebc51285d70f36097c14287970f5607bc1da819d0af61e8c3b982250049034620480a50bce16742788391018a1ecc3d08755087e0fac0dd83f5152a013413a825f0f3607bc1fe857b0e621ccc39d88fb12ce1bf4101873701a206dc0d9816904161eba119c0050ee6258c06c40a5814a1e7c002877312c608ca195c00512c61dca119c2330f2d0c1e0ec879e8467029411740258e6623cc39886d9004a012a0e2c2590d0e0712052c0a5018a1ecc3db830704661ed420985790e660c66479890f16d214645b687ae83271e5c069c125143d029606287b30f6e0c1c11987b508261e843aa8223042608942bd87970f361dcc39d801b001a031c37e879d0a8216a413d86f30be202940c9869d0a86151c069810d0bc22acc221832b08da31ac074822081a703143d9857b0e7a187c39888ff0db223ec3cd800d0ee61e843aa854f011e034a183c2330f6a03143d985bd0632088c109857b0f2e1e6c03c800d0f3a15041f840d381a63022119c3070f3a08cc51780c50f660ae455c83ad174e2acc1fa83810f3601041fe438184ea1eda183c233057228bc30383ad174e2acc541827b0f6d08ce11982b98bce1eda119c3fd0f5e120c06287b30eaa08cc3cd814b0af61edc398873311fe23cc4b3849d12760c1c2868409141e0ae41ca4233894e1eda117c1e70f3d043e0ee804481c307843cf40c5808a08c42ba80c5046608bc3b985d30f3d03161c087af0aea28943cf87b70ba61dcc070810f0986031459087a90f6a05ec1c9410f944a1e7c2ba85d30ee601bc1c087af144a1e7c07085750f6e174c3b987a9021e0e4e36b87a2821f0d940bd87b50bc627dc08787aa81c328943cf85750f6e174c3b985b501c10e0626f8381045e19ac3db43818f3e0784022437f982a1e7a1b6c79d0f4207bc11c429f82720e020c2c29f171e06121abc793000a22521a9c781000a216a115c4930322142a068c1ef01a22d4a039c13b027a12b2022c045076208b41138073008a0ec4113822b06a6041441a43538762089c00282b086a31fe440180050ef101ce0398786869f04ec09287ce869b0b241f643338592280a022c045044e0ec2022c04515a109ce1c5839d04e50c0e40783030f2501162ba807100de1dcc0f38044860722845e1886680e701cc3b94243884a20ea058c18f0161053612184a88007053400142e38726000a162c62300050aee1ef800283370c0c00140ed833603b203fc07f00050ade2a9800282e705cc001428789f2000a13cc53f000509ce63a80028307066c0c140b98172000a137c545000500d601a800284db300400141a5834a000a121c279000507fe5e6800283f32a6c00141f393d2000a0f8c19b1671076e5488002839b0a1c00141bd92b2000a016c02d0005068e0d180028317062c00141938326000a0c8c191000506e60cd853c835f14b400141ad8a56000a0d0c1a1000506a60cd853a831f063c00141a7835a000a0c6c5330005061e29a800282c306a40014155835e000a09ec531000504de09b8002824b04f400140f78086136207ac5f302a901562bf873b0d661cf430f8021120a27cc172805481a7052c5f7820701a618ec30240c7829615f439888fb17de1cf4331861f11fe1b6400680c701ea05c41d981b9002a0564604820716fe034a07ac14b17de049430286a501ea234410484bd01020b8207ac14b17de049430281bd01a60d4410340d3837a1a2435280050ace07bc25e82e11552034c13740c780420e841a981251812076c0e68609018e0602021c5bd0085032e39e861f0e621b64040829d14d607c417186a5120a0054302404388aa0f1c1738b3b0085025e16482cc8113072424540678782115423c4057831a000a029c1a7000501062bf801183de00340fc87310e7623ec37e81870e6e274c4e8825f04da004400d809500ce014c0208057012e01ac3da85970111025e543801a8083010400d4067942e006e0a5873111fe09cc00881ef11f6274c136825f040e1cec37e800d00361e540b080971182032c2ac8081065e11c40f986ef0dda1054209806706fd032e2ba80e508c60aba04bc14b0e6223ec00d879503de081c3db88ff04e61cdc39e866303d20774001815907ae22d42988b8701ed006e398801103de23ec4e9826d03f2274439b8187001a006c3be8053012e128c3c940978e761bf42cb89ad0f0e02262098aa10aaa11c2029c05301e9006e398801103de23ec4e9826d04be1cdc39d86fd0e66243c11b800d0a82006c2ef84430112090c2ce85da803700440a581ef0e6223ec103808111fe09cc03a89d304da097c0fc89d10e6e061c399890f11e61cf43318237001a15040658443056e04342f0856f0b3a0ee41df81ff05ba0bac25e8aeb0786159404b8645003600540ac409781ca025c2338039072a05c421e888f024612ba15bc8370bce22842a181e90b2e06cc0ae81cf0aae065a065c01102961cc447d81ef13a609b410387370e761bf4399890f0e7a198c11b800d0aea032c121808884e70adc15d84bc8487003407280ef0a8615642ab846b081200e403881438f6a065c20a8b4a8197052c0b381f90bce08d40448097142205c2044c55908dd00460f7873111f6274c12f814b040e061c11b800d0a82059c03c80110196097c3be816110820204044859d069a20da065c1430112177c22a808f0486)) (q (ReplayFast.packedGroup 6 0x1cc447d803d0f6e00543aa81dd01621e7439b807b0ee62dcc39e861f05321154047804e816316f42f8827b00ae010e08182ae802b03143d980090f5e02943da85190af61ccc487819712ce1cf430f803d0f421d54054879b03ba0ec41128773002a07a402140158252005458883850da609c41344043807a07743db80b100861e72058c7a1007a00243d780c50f6602943da80a90f3607741d882250ee602c40d881470a3215ec399890f12ce1cf430f873111f6165c0f78b730b6e050c1f08b10816300f43aa80090f5e03143d980a50f6a02a43cd81dd076208943b9857b0e66243c39e86630e6223ec14c87a117de0f5c0f486090d02061412c823704820db2054c03d042607741d840a58f6e00943d4803d014a011c11840a58b3a179c171406f838e05e2023ca250079006606287b30af61cc447d803d04be09ec140879d15821e6a008c2bd0e721b2439d86b315be0622004c0090f6a00943d48011008e00f415c8ab8802300243da8a2f0a5200f415c85c68013002400c80c50f6615ec01e806f0f3a2dbc1d8879b044600443cb406f801200f402187b68013002406287b30af61ccc487803d0a420c9c3ce87b70b7a16a413d830e80331edc00480250f5200f400c879d00de095405285a70b4a220414f40a5807a002400c80250f521e740378255014a06340d68ab3071621d2052c0250f5204ec22084ad073e21d2037c009004a1ea401e801902fa1e742cb85bd088203143d9857b0e66243c39888fb0f4216ec2dc80a5066a13c411e85d102060ba438c879b011e07bc3a28465040e086416a814507d6141455940198b7a16a42788232801300f410580b1027601bc05480c50f6600243d1813b00de00f405882bb0af61ce4364873b0d661cc447f86d911f61e843aa850d031a2acc1b2855d0a8203643db827b01ae04343cd80190f55036603780b1027600943d482bb031a2acc2d6838b088215ca058c0090f4601bc06287b3004a1ea42bd87390d921cec3598733121e1cc447d803d0f3a165c058850d031a06b42db8ab308120d941c58b6f0762113c3cd822504461dcc3cb802116e62adc0f48011148624fc15e83a707ce0e92058c13b00121e8c03780c50f6615ec39d86b3007a02c41d882250ee62d5401082bd148502c60378193007902a60c78160801301bc00480250f520b4c09d8b54808716a413d81f8801303143d9857b0e66243c01e80250f5214340c681ad1566002420483f507f60fe40544009804a1ea406287b300861dcc2bd873d0c3e1cc447d803d05321d541a587ab091a04e41e784d516de1e5c3cd8add011e006c004814b019208242a3825c815316dc3db85970f3a09ec12485e103420c7426a406f807a288411840658a4a300a01ec79f03c201943da80d90f5e14641d880c50f661e7c03287b50af61ccc48780d90f5e00f43d0875514a21e740218773031e1edc2d4870d03f21e6c11a825f086a059c02680e680cb019401287a90b621b82032c0250f5202a43da83b103ea066c0238065145e172a032c0b10f3603143d980250f5201bc3b9879f0af61ccc4b380d90f5e00f424187a10a1a0e3c03240b1804a1ea405487b501620c0406e82010b3e124c2b940dd81521ed4517879f018a1ecc01287a900de1dcc2bd873d0c3e03c405080a90f6a03643d7803d0b9614340b78a22816315bc13940a9804a1ea44e1879f01ba02a40c780b10e1a1eda058c79f01ba02a40c780c50f6603c42bd873d0c3e02841d881f5012a03643d7803d0f421d543cd823502ce02c42d681f904be0144073850d02c102c63cf80dd015202c42d487b681bb03643d785190f3e03143d980250f52238c2c885970f3a01bc0fc83830ee503663db80e1091a00943d4813b02e607cc4c5857281af076c2d481cd049a084424b80d6814b00943d4856d0b22169c2d285b911021192032c1d70385010e01289be807b1e7c0f0879f018a1ecc01e857b0e6223ec01287a90f4208bc3cb8229042a1dcc3cd82870f3a019408c87b50f560e242488a2f0ae500f61d888c3060e1e5a017c389099100963db81b7005e1e7c012879d014a079c1438796804b00bc3cf81b7018a1ecc2bd8733121e00943da80a50b2e094c5288a350a1a1ebc01e80d8805f00943da80c50f6615ec399890f005e1e742cb83190b6e102413a807b0ee616f439e861f014a0e4451287970072039406e89f304261e8c3cd804303de0a743d540838222020a18cc0250f6a03143d9857b0e66243c2cb8b77036e1cec35988f30e6223ec05287a10eaa143428c85110f5e11045b7813b007a138c25680030f361e5c3d182bd0ee62dcc39b8021073208841b482f884eb00943da80c50f6615ec399890f0b2e2ddc0db873b0d6623cc39888fb014a087428685190a221ebc2208b6f027600f427184ad00061e6c3cb87a3057a1dcc5b9873700420e641b38b4a805f06dc06287b30af61ccc01287b50be2015c1198413063203143d980250f6a104c2bd8733121e23cc05281f5005e086c5ec87af08822aea119c5bd020629fa105ca210f2d06ee2bd803b0e6505a62c98511154100960b48025014a0774248818f189106de0ee81698f2e0cac1fe879e81a31664375402584661e7c3ce87b70b3a179c4d885c9174e143405285e70b3a13c42d880c50f66034420f8405075a13f428381af0a26) (ReplayFast.packedGroup 6 0x92a13ac32d028d09ce1d182d684db09fc1214035800a00d2134c11103ad0996088838684b3064c54c425383de0672127c7d5001a203a124c07b056506960d881a5009503e607c88bc84870b6c185423f8582088211ec005004a00d2119c389078204441dc4231805a0022117c5c1045b172c07a81d9160a08660de822a831f0b7c17a40af831e0adc057824e8423009408c420b8a82071a086c10d0ae5082622581bd03ae122408882e88403232c1e44027804e0dcc016806283f707ec4c987be8113075c04481d283f707c402241f385ba0b9c4678836817f110c0888c43106d002605f800881fb03f40044109821200220f5c431001100b60168008817b02f400440b5816a0022083c1070011076e21c800883b310ec00440af815e0022056c0ad001100662f0801883af176400c41d38bba00620e6c5db0031071e2ef8018838716f400c41bd899600620dbc28d003106d6147801883630a1400c41a5850600620d0c4590031066e2668018832709ec00c418b850200620c4c28b003106162f3801882ff17ac00c417d8b4e00620bcc5a5003105ce2d4801882df26ec1ad416b8aca0afa027cb01009d0526007814882c30014326415f89060e3a0a8cbe918c5053e29483a8829b105c2304147856a0c4a09cc1390299008e1be816a800f001c011401b8272006a0a1c045184903c62cf80f080ff107c03f413f80b60cf208cc0351069041627084a081ff02040fd40f18a522e2a075c0eb1882015414a40ed88a60062071c5d5003102a610982aa80ff17cc5714077868206e2035c1ef04c2117a01fc435003100d601a880300ee224c03580a900fe207402087c904c2258c3c3803f112a03fc5fb403f80d600fc01a880300ee224c054807f103a01043e489630f0e03c40a08495003216742bf81e10e760a5c37e84090d9e002442d84e101d900d603b806b0532002c23e80e3007e125400c859d052e002409d803481c7038c09f40ed8b3a10bc13680b91681038e1aa803e80d701ac03fc1e1023d01ae00c800b0baa2254004803f01fe01dc449881d0b2e15e4399890f0b761024471850d0ec6211c0f0813b01e6200c03584b30f9201fc01c40a981c600fc082811901da02a2086cb33049902a622080a901860432076c0ed027f07643e440ed807e0414076817f0f0d0466082803f023222540f08278823301dc449881d007e041407f88e10b2e16e4152850d038102a609c848f09c602e40544105820a00fc263844103c204fc3a340e380ee224c00c85a90016173c01f8a2f112a2074423876301e6200c071810480ef011403b8575051100fe0f08c9d007e0114449403f911e050c08f88950032002c2ea857f0e761bf439888ff11f603c440e876303d6079c3e484b31006046413081ef03ae2dcc10181b5007e1aa437a865d065e15641b282e11462053a0a1c88f023e20742cb8253138d047e0d280088223115400c407185320024038806b048501c6038888e821b063c127410b84a608fa07dc0fb0011040e08d850a81f3095441340f78842002207ac4270011039e223800880a706f408d805281c310a44e240dd86ae210206cc4850a2a126a06bc7bf000a1f22045c08b0011032e1a9882e818b107441b40b188660022054c18d168102961a4883e80cf019c3df4097813a1f4c3ea80a5157a1ef400480970f9e0d3c03883430f91025e04e87d30af61ccc48780090b2e23cc3ab87c100e21f2420985ef07a60e6c56c825b012d02963ea809d0fa615ec399890f001223cc03887c9082614845b4409d814a08b404e40a5808a02940f087be814b00642f586b5001102762ba822708321efa047c5e3003101e6169831b053d019e0028c9280ab147c544405180a2047a023c11f013900f651784568037057c0c58a9c803300540048795003600644218005062d00665b780188037006c1e689e30fad006e14c881100360f343eb87950012011c2bd873311e61cf430f88550ee201c444b803d00ce21a401089d913e6298c03e805513ba102404781dd05410156309860d0d52194402a80f880cf006c40883cd0fae011c2bd801910aa1dc417780f700cd00f600d803d1182011c1e687d70af621543b88079018e0bea023c03d1182006400d80a503ea00240388046814b2db400c40478686225a01eca17001228b401e87950032006c1e687d710aa1dc45b682131022011c063804105f5011e00d8811008e21a451683cd0fae1e542bf801910aa1dc426c80678196228a023ca2d0722006c02383cd0fae1e5401e85f30afe1cec3598019145e16c40108a4300120af45b68a47054e07d444283d50cea05440578314808f006451785c9075a0f7200cc047116a0064421806700061e5400480a510220c5c1e687d7003621543b885c1076e03d2052c2130761019e4608067004a005444b801b079a1f5c2bd873310aa1dc428c83ef1956023e00d83cd0fae00e403dc10b0011019e20488c10012006c2bd8733121e0a844158597176d011e0128897000a286201ec1d3108500960388008803722fc0228019879a099200ac06b001303143d980250f5200f42bd8733121e00243d787b7014a1ed428c80470f2e02a400a879b0b7a077403d83b101621e742cb801b0b6e102406b80d900320a8c033808e81b316f42ef84cd0085035e023879701521e6c06287b30af6)))) (q (q (ReplayFast.packedGroup 6 0x187c39886d906c606242e5850d03aa07a452e8b110c2e087c0b741898b8608ba0c1c5c90b8e03d417f417785460afc099c1dd016604cc00a808c8267011400a80fd846a0ec2059c0fd057e02ca089c19708e2096c13a82ce821315fc399890f032e259c39e861f0646127c24d8415090a0c3416540b38166007a07ec01f132a079c05940c9802a0372059c1fb014902b60cd81cc804f171c5d384fd0351007e0138137003d01f606d8230803f007c01380698386088c124404383ba1f5200fc027038602a403e801f00d21f5401780270386203c05080ad038e1504127819b008502b6429825f03260694414804d03de15f40ce87310e66228447d88f312ce08e41028129066601d411988948143203c0e1844302222284040857d0e6223ec36c88c704be0a1a034c07d003e009c0e180a1015a01a405487ba80d300bc01381c3016614942bb8733121e0c9c03487bc8167110c08887cb11b2324a056c1dd014301f400f80ad004e02840178027016614640e1825f0326062c0d287bd0f7607bc0ce87cb004a002c22687c3078e085a059c1c3088604443e585770e6223ec36c828704be062c58387ba815b02b40508026815b007c03e809511ce00bc28c896718a2009c0d281130326070c14c8025001600e420482b48107070c054407d858201f400f80270106028603d81c3055d020e013802f0a4a064c00a8c030ef501f6013807d0106024a04ec179037a0732041c1c3010501f600f802703860a64017802500fa0eac124407d80ae070c005807b05320924112877f0ef6165c2bc8519138e00e43998409038901be0b9824a80af070c0c98057008501a60b981fc80c700c4113880c803f007c028c05103ba1f4a028c1dd0139007e01280270386007c02280a91019007e01f802703860114005804f104e07bc028801f005b044403d81c3078e085c0348479034a0dbc07b81d3005705e4529401f808a1f4c01788bd007e009c0e1800b009e209c0f7805102221db4428807b10ca007c15780270386013c03d81b1034a00b4124802b046207d4059831f02a900ae04a84730056018a00fc06908f20d74204801e80a31f4c013889f00f6070c54081610cd9013e0c98290807f01144cb4027804a00fc0f0803f005e0aec00a8119054e0014049857b0e66243c28c828108921dec1a980ad0212009a01fc071007e0ae415d82a30afe1ccc10a890f0312060a01fc025007e038c0da403f908200bc15c852500a20aec00a877d05461fe408c81df105e15ec601873d0e661ce4409861f17b21b24204804f02220f1c01f847701ca03f408480a10096004c099806e80a3005401782bb05721df415187f90232077c416875f036a038c2bd88410e7a1ccc292861f121e060c0a68409077a0af41648051009f20dc04080c903a2013a028c2a30af61ce4364873d0c3e1cc447f86d9105e059c08883c7007e11dc0bb80e503e6026c0508483119601f4028403f822205cc1ae83730aba150401f8018829b053448788f30a4a2b640df825b0b6e0b242ca82cc836b02c401782b9002a1df43fc811903be20bc4208525039220dc29282a30aee300c46c87331026110c487828d04be06dc0da819d0096158c0848373067216da0e4c2a302220f1c16b81c91806204a16bc1090801077e15182d7108228bc07181de85af15f439988f30a4a23da037c173036e01bc00c41c9822205cc13481c903a50ac6158811885ab146437f42d3813a1f4a160c01501250aee00a82bb00ce1dd215fc00504210aee0f882ba8127024c3c942bb83ce0ae20b7ca2302dd0ae61588210856f047c01c42b5921e07142df42a7800a01143c84071945e038c038420982f20822151c1fb107d02b602b80ad009507164878967059e16dc12d82c70b2a165c0e241c9839206d402542a18336040214ec19304950a5e27f84fd09cd0a260c981cc847706940e941fd8326074a09bc5f3016328bc038c0b10b9100be09b87cf03ba01c441d802f116605a60c28a2f050904de0388a25107500be62f8071107604dc1098809051222c40fe825f0326208c0f781a5009a00bc11187cf109a1da42bc87310e7a23ec30f8b730e6e08e411d8c12805f07f412f8289116201c441d81370426202411187cf109a1da42bd87310e661cec47d88f3121e1acc37e8193034a208c026859703de01045b987370cda081449f815d02d2226c03a8ab7111e00bc430428d82e6074a0fec28d00e220ec0fe828780f60aba0fec07110760a1c146829103fa208a148c057015a012c08382ae850f01c441d813704460a1a146c071107604dc11187cf052207740fe882303f305cc0fc416982d20a5a0fec289116201c441d813704461f3c10988090af21ccc487859702ba1cc447d873716e623cc39e861f004a2b74447816907a607f209bc28911620a342bd873303ee04dc012803b111d0a5e34e83d304410a36146829180e20a4214ac0810afa2424103420b84be0ebc5af844304150a36038883b051a0a3e0d2810705650a3603882ab10750a2e083804a851301144c9828783ba1f3a0c4c1730312272a056c173036a02b202bc173036e015a142c5c70b922e9c0d7824d81ea0ca2056c0ad04990a0e08881d285031464528406d804201b213fc1bd02f2040c244427b88820e5c0dc81bd02f2116c13482e88153062c054405780ae) (q (ReplayFast.packedGroup 6 0x1143b68851053201340328063023a046c03788270b2e322c28c8413043a011c3a4870b0b660d341ac4065808a322c0a584830a320a6420980470ce21c2c32f83d703d2052c5f7804510a2050c413825105350136022829904be064c0c581a5104e20340268065008a322a030cad913321824120806080cb165c28c8413043a011c3a486710e062664030c26306b1017e00f801d000216c402e800707610176111809680ab007c0008007007e00bc28c8a7306c1011e4b38c51056900de2bf8733121e14642cb815d03d2065c4b383ef006e04a40ea822103660bf45bc40378a3215fc399890f032e1ce436489670212019458880ef089e0882000c007003a007c0178037008e0154640805d101e062c08e805f041a01d41c88045117a05142bf873d0cc60f5c39988f30c3e1cc447f809502ce214c3b7809913b2026c08f816302d60394476800080bf084c407805d9902011445e88530ede0eda02ccc271051015601b89ec80a7049411189070566069402c805d00a5011e01b87d5000e034c00e4037800e05a400e4029889606f423a4027901a062c598811c804705fc0c288bc800f077400f802f004e017c00387d50a4a00da003c01d000e011c111802f00be009c00f851d002a00c40118a73014615ec399873912ce243c3648c51032e021402a8365089e15740308029082a067c06c8198810b00943b140238f2632042bd87330a3a008c2248866808f062c2a5402385de214c2bd873d0e66187c47989670046078c0958046804f001c00e801f030a28bc2e385c9068a02a401381a9039a003c0eb825f0362100c02f8575144a1eec3de814f03de051451340558afe1ccc0478525121e065c042812b033e0f444fc8055028d02162bf8733011e149439c86c903c6243c0cb8967022e0364084806502ba073c074844f036501962bf873312ce0c8c23481088093064c0b980ad055e03ec14540238a3a078c54f8333008d003e0b98288800f00bc0428127003e0214017801d002a008c28e809f180e0194091812b03c6001c007803794e6324a007c22314e600c401280491039001e017801f014615e4399896718a2120c39888ff001e1cec37e890f0e7a187c47d8037000e324a051ca73135d027e51287d4811f104c0a6408784460a3c1554023803a00bc0c28a2f0b8e14340428bf1145e00740c28ba70b8e00bc00a80850352061451785c704b202a42868a250f821d5c3ba87bb0f7a078c011408583ba017e00e8013944a0b4a003c02f0906126400f8575003a0a644658251006e017c0748271000e004c17782f108362454574405f84ba05440d940078226027c20a8006806f120c0bd8084804715f4399896702be1cc447f8483119623cc47d8a2f16e606cc30285c90812076c56c800a803b084401180150efa00dc00e805f003e00bc043808f14521fe2047c57b0e6623cc0f1808f025602ac2bd81e30e7a187c4168167008f07440ac8046811f15ec399896711e61cc436c88fb0a3a20b44ba84a509360ccc4178481098207cc22e8145040e07440ac40878a3a1df44168167090615e4398873d0e6623fc30f89670936283c091812b03c62fd43fc808591960944023c1ab008d00de151802383c2007600e805f002a12cc0128350803b007415f80b3003a017c00f802f004600544d680370f2215dc39d86fd0e66259c479873104ce23fc47d87530efe28bc0b38119023e1dec13081ef040a021c204840b0822172c2868a230892057c096816b0ca603440f24037945e00da011c02501660074517801f005e046401f85770e661cec00a86b30efe1d4c047811f0ef6008c3c080850b96076412640858aee1cc447d81ef04c2081403a873312ce23cc36c81190a1a061c19480a3083a0dec068808481470e340d082e7077d008e47982c306ca008c17984490a1a0bdc2e586a708122984172408f945e06bc10c4037811e0a1200ec211005e007c059805f016a0a8c259857f0e721b2439886d911f61fe4416875f145e059c057881303de2dcc00e8aa9010219b41bd829508861114535825f04d603441b58037096e02ec28681ed0b9603bc2048734806f1d7c51780190a8206f405d837f14b1007625987f9054615fc39888fb145e02bc4098b730e721b2439d86fd0d661ccc4b388f311fe20b43af8167017a120c465801d161e026401b80a2803b0b0c50780231486143c28d801d044102f641b882d017a0ffc41740bd85860d940118a4305e60074172893f0d4e0bdc22740b580be258c3be40b385720afc4f6801f005e00fc012811908260b52033c081041d01861b28519032e1cd4167825b01de03a411f405f80be019c4ca805f83ba04cc15f80250166007c0998177012a0464517818300be0e9c03080b506fe170c0b784ef0292048c05e8191034d052607480ef005e120c416875f0afe1ccc4b388f30e6223fc0b68617058e05242a382d8816b28bc15b85cb05fe06841c680b5080d05be2bf873b0dfa1cf430f840908e22974017855b14450186517822d05fe0e3426b405f805e02cc0998177003e046404a857f0e6623cc2ba83e3106e05bc211832105da20bc030840903b209b4509837700be0c42030c01f145e0adc162824300c20dda0b7ca2f023215fc39988f3012a05bc072858f056d05be1bd875f105a060c2bf8733161a1cec37e89670e7a) (ReplayFast.packedGroup 6 0xa4529403381c6000c517841f01da074c0eb88ef03360dd4080847a8057004400f80e3145e00041ed80330085007e00080251126024400a80010f2200440e180250922016c023801f03d600ac52981bd026a09a406f401f8022007c03d81c3004a015408883e508fe04fc06d800880ab1244008805b00f6070c000847b00c200ac19d833700de0152023c4910022016c000801f104e01ec40681c3117a009444980d9005a03a444f80f9019a097c04e82ad14a6011c0fa807480b701ec0e1817d01da03dc0e9847b034a016c061800880c300440e1800103ae074c23d81bd034a0dc452940498be628bc03f80438146171a000c01100e20002014c0e3010a04d426280288067038c517841f01da11e415081d6805306f4014811b01e1009e1988607083e04ba001ca2f00c20352000c011004e000c0008042803f070c012849102e6064c141810c8007009401380c9004e203c00880010faa015c41480250006024c2be873111f61cdc5b980a10386007c03d80e701d211ec072886706ba0f9428b83a703d224fa000c06f004a000406e822903ed009e00a80110066009c11a80a8804f070c013857f0e66243c03b82a5009207743de4077804a070c03d849100ae007c075803900ed03ae07b81eb04e602f203bc07b038601f423d813f0012030c05e8337162d009e03d80250386002c074852100ee15ec601873311e6009c3de881f0b1e00e2074c0d900f6070c248811d018605f407680f7046208ea019c011006603ec248804b00ea0d0407481b9037a1532074c0ef011600cc07d8491009601d41a080b9065203dc019804b0922055c0964001806603ec248804b00ea0d040e1822300a6000456781b9034a027200fc491037a05e4047801e81cb01ec0e1847900fb01ec0e1807d034a0a1a00fc1030269004600f8011004a224c0488a2f030a1724068c11312d5007e00880251126007c048c42b107d007e00888bd144a1f4c0ee801e80ef036424884e701d201bc0de807700e9009e012849102e6064c14e810d0236034200fc0110fa600944498413101a21443b6803f004e21940108143104e02443a787490e9a187c33186d10dfa09c453189dd0d3a0a4c00f81708123165c03780250212087202fc07500be0af4286862e804f004403780251126124406c810700ea143415e81cb023e0242008c0eb024e078401380eb00221efc0f88126802300940b3801118ce0d42008c04b024a15ec39886d9002207844b1882f0efa009408c81f302ae0392075c025004e046405280ff01d6203c12b8521096103fe01380a5004a04642bf8733121e03ac4078c2b02161fda075c0ff004e0294012857f0e7a3194399890f0d32005408c800501ba305c3bf80ea81ff009c07d804b01fe009408c849101ba15ec4aa8138804f009c032ca2f02d2061451285c902262e9c07a81dd162d009e5128025004e200c08a880e804f019409980270376010a013c1330aee1cf439d861f0d661bf408a80030faa219c3c98ac9004d0426286810902a904e603a805f057a143409c4133804a1f2442d8a8b0afe1e1c39e873b0042187c35986fd120a009a032c0650af61ccc4798133037601bc06c849100be01d415e83410372256c14b88a0826715ec39988f301b21244037810700ea143415e8139026605f42b9837909a104e62098a6d1541019601287c903ba0094545800b01b201bc08380b900ca2d040be8c83076204ac1fb86388253300c258881c804f0d940108ab704e2075401340ef833603ba093c127025228bc2e5849100e60cfc13940ff804a055c07f4033809600ca08ac49100de02aa074c49101b20b9c08a80e8810b1244042827e813328bc2e5809900c20ca2077c15b01dd04d610480d9005104ce032808f167d04be0308085065104b609080c303460022008c36501f61244019801100e9045e10a8116800309ec00040e181c20002078c0f100010046008800080f301e4000412b90ea0002039c0730001006e00d8000825309e40004127827a0002092c26f000104160828000823b04e4000403d807a000200fc01f025d045e09a800082270eb40004109864a0002083c1c1000103fe1af800081f7131c00040ef8a4e0002019c033000103a6271800081cb13dc00040d9891e0002068c4d3000102f614f8000817302e400040bb9356000205ac747000102ce0ff8000815b287400040ab94ea0002054cb6d0001028e53c800081371a8c00040999612000204bcabb000102565b78000811f06b400040858a52000203ac4ab000101be09d800080cb063400040618a5e000202fc4a9000101562568000809b1234000404b82820002023c2d1000100de270800080631374000402f888603fa013c2e5127e1a9c07786ef065d007e24a8000803b03ec083827d02ca012a003c03104461eea000c055003e009c02f802f00020074003804d053215fc3998519008e259c628873d0c3e009458088030316084c106811f00ea20744ec89db01d200da023c413008d01362bf873312ce1464628873b0d66243c479873d0c3e1cc447d802503562c0410d811f103a010401b8021120a0912013c05f00aa007400380450002007c017804d004a224c0308026805705f4015406180c2050c41340618532146420980470df21a7433880450eda21442cb821d0e921b443818060809b))) (q (q (ReplayFast.packedGroup 5 0x7e007801d0ffa1de4003802b000200740b38575081a0122003c007001f00042ba801d0062059c00685790296010420685410e621cf439d861f0cc61acc00f81c3005e00b400780010386150401083a10246156402182f9103e0af4134856d00e900be0e1801d0f02205c0c98173051a09a4017401f800200c400e857502ce1034020801f03ba01243bd819303f10126037806d00670af40268074806300042ba801d05d6011c0e185790e6200c402483d900de014c3ba840d006602e43e58265022202242b680b48093011c14c80490756230c3ba4049838615e401887310db2012404387bc809300040e18a25032605cc14682830886019c3e540478b6201740544043832629f452e402f805e2172019c0010db20b7c1298081041500c600e8a250f8500ae000806f003a059c2ba840d009a00ac05a401f803a009400f885a805b00042be82df0e62065447d88ff0182080c098825f0aca029c0e3402b803a000417583c107120384059832908a20e1a00ec065003900a601e804d081227d403940278812026200ec01d0062089c0bf8588803b0054000801d004a009c449876d012a1e440098063029600b444f808103d200ac41381ef005100ae00080810386052c14c823703260a342218aa902c21b8c36f82071812187c35f8567040100a60b08206804f009401580270f26225404a80010afa1cc447d88530ede059c407824f018e15040e180a100ae033c0e34027810600ac0ee8026801f003c3bd4027805600942bc8733121e23cc026806f00f6070c02b800b004e10240f580f700662e5c01483468067000400680410a822f3c0478179045500ae04a8a250faa00ac01280070a4228943ba87c918061ef40e18193051a110c08888d90f9500ae03780d3009a01e455e87c90f7a165c2be873311e6243c013840914d200a604b85b6804f070c03d807d01ca11ec184830500e9007600a801d004e025445e801300c607743c882ef0002050c41381ef0b2e052c209876d086e00a436686d111f623fc3a4873716e6081c2db818101021a9c1708557097d00a613b8a49057a0de405e817d0255009e000801f0ede214c3c98027144a1f540638095101d009e000809501a6203c3ea804100b1007e037804d015500760128893112a007400f881d04aa1484094401f8002007440e80951006010402e83b0803b289464981dd190500060008045003a07840fd401d8002001611380a88007034455c4001802a00040128117000a000c0f380250002045c001801183e20ae2002c213003a062c154400381ae1dd2000c02500220004449801f01c6000c0248027107e00143c8802b0066) (ReplayFast.packedGroup 4 0xe341238329015a0022006c04d009600dc08280bb00ea06e415e8a991706134412f8145016d002e4a880b0800f000c0fd883f004a04642bf873311e6001c3df80a503e200a2003c001000607ec41f802502321df42bf873311e61cec3af882d000a012c01d884117ea1fe400380cb05d60fa400b80c507760de41c680270729001e01b800303f620fc2bf8733004a0464002804b00762104517804d025601d41bc84b8800b00941588003812a00540038063000a000400180070026070c043801d05d61e444328bc3113e0994206800c8007002c007800700060142007c007008a05a445e4003800e008c04d80031179002e00780250016104c023801f06ca07740008167000e0074022806f007e013c026840d0042209c2cb805e803f011c003801d021e2192007c001008e059c00e817f081a0094006c01d00de013405a4007802a001c006880f145e06142e48113174e03d457b400d801e04dc000801d003e059c2ba8007001e1034006854103860bac181826504d215b403780b4803f003c0e1801f145e044c5d3807f00d22c5a00fc007013d003e0008007001e010400f81dd02d1007e414817303ba02ba007c065000e1f5402e88c2800f001c0ee8001003a003c3fe8779000e15fc39d81670aea1034359802100de007c4028033031d)) (q (ReplayFast.packedGroup 3 0x140f08001007e08f40024001801200040018025000e037401e84090232001401a80930af61cc4046835104ce1cec37e873311e623ec3a9811f00d61dea003c0070013078400240078006001c0028025006a16c460b8575023e1dec2cb800914d21dd407e84090072006c04540098006001401a87530efe047c259877b01e60d42003c003000a15ec3998025006a16c460b85fb02310016001800500221efa002c0030002001c0fd883f0efa012c00588410af21cc439988fb0db2243c0028521054a204c0b9802517ea07dc08c87f90dfe01340a984090116003406580b5017e161c0ba80c517060484245812b0032) (ReplayFast.packedGroup 0 0x2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h24 h28 h44 h52 h56 h58 h59 h63 h64 h74 h81 h90 h94 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u17 := (R u81 Z811 81)
  have u88 := (R u24 Z1182 24)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u81 Z1270 81) 90) 121)
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4040,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1362 u28 28),(R u101 Z2317 101),Z3317⟩,⟨⟨Z503,Z4127,Z503,Z503⟩,Z1586,Z2488,Z3601⟩,⟨Z791,Z1853,(R u101 Z2734 101),Z3776⟩,⟨(R Z1022 u88 88),(R u57 Z2076 57),Z3095,Z3948⟩⟩,⟨⟨⟨Z161,Z4058,Z161,Z161⟩,Z1430,Z2359,Z3341⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4145,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,(R (R Z1629 u28 28) u64 64),Z2573,Z3635⟩,⟨(R (R u81 Z859 81) u89 89),(R u101 Z1892 101),(R u56 Z2768 56),Z3828⟩,⟨Z1109,(R u74 Z2156 74),(R u121 Z3137 121),(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4077,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1471,Z2380,Z3434⟩,⟨⟨Z705,(R Z4167 u63 63),Z705,Z705⟩,Z1724,(R Z2620 u59 59),Z3670⟩,⟨(R u90 Z905 90),(R u101 Z1937 101),Z2806,Z3868⟩,⟨(R u71 Z1169 71),Z2250,Z3186,Z3985⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4108,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1554,Z2432,Z3512⟩,⟨(R u71 Z751 71),Z1787,Z2689,Z3722⟩,⟨(R u81 Z956 81),(R u56 Z2023 56),(R u57 Z2924 57),Z3918⟩,⟨(R u56 (R u24 Z1197 24) 56),Z2271,(R Z3263 u123 123),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4044,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1366 u28 28) u59 59),Z2329,Z3321⟩,⟨⟨Z519,(R Z4131 u63 63),Z519,Z519⟩,Z1591,(R u121 Z2516 121),Z3608⟩,⟨Z799,Z1861,(R u101 Z2746 101),Z3784⟩,⟨(R (R Z1046 u5 5) u17 17),(R u121 Z2093 121),(R (R Z3100 u122 122) u123 123),Z3952⟩⟩,⟨⟨⟨Z187,Z4063,Z187,Z187⟩,(R u90 Z1434 90),Z2366,Z3384⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z4150,(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,(R (R Z1653 u88 88) u94 94),(R Z2589 u122 122),Z3651⟩,⟨Z880,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2784,Z3833⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R Z2191 u44 44) u59 59),(R u121 Z3144 121),(R Z3971 u14 14)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4087,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1494 u89 89) u94 94),Z2404,Z3446⟩,⟨(R u7 Z714 7),Z1732,(R Z2642 u123 123),Z3701⟩,⟨Z924,Z1957,(R Z2832 u63 63),Z3876⟩,⟨(R u71 Z1175 71),Z2255,(R (R Z3207 u94 94) u122 122),Z3990⟩⟩,⟨⟨⟨(R Z410 u10 10),(R Z4113 u63 63),(R Z410 u10 10),(R Z410 u10 10)⟩,Z1559,Z2450,Z3524⟩,⟨Z765,(R (R Z1813 u67 67) u97 97),(R Z2696 u120 120),Z3746⟩,⟨(R u24 Z971 24),(R u56 Z2030 56),(R u57 Z2928 57),Z3927⟩,⟨(R u56 (R u24 Z1201 24) 56),Z2275,Z3296,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4049 u63 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1393 u89 89) u123 123),Z2340,Z3325⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z4135,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,Z1597,(R u121 (R u81 Z2529 81) 121),Z3614⟩,⟨Z803,Z1868,(R u56 Z2755 56),Z3792⟩,⟨(R u81 Z1056 81),Z2117,Z3105,Z3957⟩⟩,⟨⟨⟨Z289,Z4068,Z289,Z289⟩,Z1439,Z2370,Z3390⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4155,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R Z1657 u88 88),Z2594,Z3656⟩,⟨(R u81 Z891 81),(R u37 Z1910 37),Z2797,Z3858⟩,⟨Z1129,Z2197,Z3158,(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u24 (R u7 Z340 7) 24),Z4097,(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,Z1502,Z2409,Z3472⟩,⟨(R u7 Z723 7),Z1750,Z2675,Z3710⟩,⟨(R Z943 u17 17),(R u37 (R u7 Z1973 7) 37),(R Z2855 u120 120),Z3881⟩,⟨(R u56 (R u24 Z1186 24) 56),Z2260,Z3241,Z3994⟩⟩,⟨⟨⟨(R u90 (R u74 Z485 74) 90),Z4117,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R Z1578 u63 63),(R (R Z2461 u44 44) u64 64),Z3574⟩,⟨Z777,Z1822,(R u37 Z2710 37),Z3754⟩,⟨(R (R Z994 u28 28) u52 52),Z2052,(R u121 Z2942 121),(R Z3937 u63 63)⟩,⟨(R u57 Z1251 57),(R u37 Z2291 37),Z3303,Z4014⟩⟩⟩,⟨⟨⟨⟨Z157,Z4054,Z157,Z157⟩,(R u90 Z1424 90),(R Z2351 u14 14),Z3333⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z4140,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,Z1606,(R (R Z2562 u52 52) u58 58),Z3619⟩,⟨(R u81 (R u65 Z847 65) 81),(R u37 Z1885 37),(R u56 Z2764 56),Z3823⟩,⟨(R u81 Z1067 81),(R (R Z2142 u10 10) u58 58),(R u57 Z3123 57),(R Z3961 u14 14)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4072,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1450,Z2374,Z3427⟩,⟨⟨(R u74 Z685 74),Z4160,(R u74 Z685 74),(R u74 Z685 74)⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2615 u52 52) u59 59),Z3663⟩,⟨(R u81 Z897 81),(R u101 Z1933 101),(R Z2801 u120 120),Z3862⟩,⟨(R u24 (R u7 Z1139 7) 24),(R Z2219 u123 123),(R (R Z3180 u58 58) u64 64),Z3980⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4104,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1521 u14 14) u26 26),Z2420,Z3500⟩,⟨(R u71 Z745 71),(R (R Z1762 u66 66) u97 97),Z2682,Z3716⟩,⟨Z948,(R u101 (R u71 Z1999 71) 101),(R u56 (R u24 Z2869 24) 56),Z3901⟩,⟨(R u24 Z1193 24),Z2266,(R Z3258 u123 123),Z4000⟩⟩,⟨⟨⟨Z496,Z4121,Z496,Z496⟩,Z1582,Z2484,Z3589⟩,⟨(R Z782 u14 14),(R (R Z1844 u44 44) u52 52),(R u37 Z2719 37),Z3759⟩,⟨(R Z1017 u88 88),Z2064,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3943⟩,⟨Z1341,(R u101 Z2310 101),(R Z3312 u120 120),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4041,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2320 101),Z3318⟩,⟨⟨Z509,Z4128,Z509,Z509⟩,Z1588,(R u57 Z2490 57),Z3602⟩,⟨Z794,Z1854,(R u101 Z2736 101),Z3778⟩,⟨Z1023,(R u57 Z2080 57),Z3097,Z3949⟩⟩,⟨⟨⟨Z164,Z4059,Z164,Z164⟩,(R u90 Z1431 90),Z2361,Z3351⟩,⟨⟨Z597,(R Z4146 u63 63),Z597,Z597⟩,Z1638,Z2579,Z3641⟩,⟨Z864,(R u101 Z1895 101),Z2770,Z3829⟩,⟨Z1112,(R u74 Z2161 74),(R u121 Z3138 121),(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4078 u63 63),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1472,Z2382,Z3437⟩,⟨(R u7 Z707 7),Z1726,Z2626,Z3689⟩,⟨(R u90 Z908 90),(R u101 Z1938 101),(R u56 Z2807 56),Z3873⟩,⟨(R u71 Z1171 71),Z2251,Z3198,Z3987⟩⟩,⟨⟨⟨(R Z386 u88 88),Z4109,(R Z386 u88 88),(R Z386 u88 88)⟩,Z1555,Z2435,Z3515⟩,⟨Z754,Z1788,Z2693,Z3724⟩,⟨(R u81 Z958 81),(R u56 Z2025 56),(R u57 Z2925 57),Z3921⟩,⟨(R u56 (R u24 Z1198 24) 56),Z2272,Z3291,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4045,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1389 u89 89) u123 123),Z2330,Z3322⟩,⟨⟨Z529,Z4132,Z529,Z529⟩,Z1592,(R u121 Z2519 121),Z3610⟩,⟨Z800,Z1865,Z2748,Z3786⟩,⟨(R u81 Z1050 81),(R u121 Z2096 121),(R (R Z3101 u122 122) u123 123),Z3953⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4064 u63 63),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u90 Z1435 90),Z2367,Z3385⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4151,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R (R Z1654 u88 88) u94 94),(R Z2591 u122 122),Z3652⟩,⟨Z883,Z1905,Z2786,Z3835⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z2193 u44 44) u59 59),(R u121 Z3149 121),(R Z3972 u14 14)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4089,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R (R Z1495 u89 89) u94 94),(R Z2406 u63 63),Z3449⟩,⟨(R u7 Z716 7),Z1734,(R Z2644 u123 123),Z3706⟩,⟨Z926,Z1958,Z2843,Z3877⟩,⟨(R Z1177 u88 88),Z2256,(R (R Z3209 u94 94) u122 122),Z3991⟩⟩,⟨⟨⟨(R u90 (R u74 Z478 74) 90),Z4114,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1564,(R (R Z2456 u44 44) u64 64),Z3525⟩,⟨Z768,(R (R Z1814 u67 67) u97 97),(R Z2698 u120 120),Z3750⟩,⟨Z973,(R u56 Z2031 56),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3929⟩,⟨(R u56 (R u24 Z1202 24) 56),Z2276,Z3297,Z4010⟩⟩⟩,⟨⟨⟨⟨Z141,Z4050,Z141,Z141⟩,(R u90 Z1421 90),Z2341,Z3327⟩,⟨⟨(R (R Z543 u67 67) u73 73),Z4137,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,Z1598,(R u121 (R u81 Z2532 81) 121),Z3615⟩,⟨Z804,(R u37 Z1873 37),Z2758,Z3801⟩,⟨Z1058,(R (R Z2138 u44 44) u58 58),(R u57 Z3110 57),Z3958⟩⟩,⟨⟨⟨Z293,Z4069,Z293,Z293⟩,Z1440,Z2371,Z3401⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4156,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R (R Z1658 u88 88) u94 94),Z2607,Z3658⟩,⟨(R u90 (R u81 Z892 81) 90),(R u37 Z1911 37),Z2798,Z3859⟩,⟨(R u24 (R u7 Z1132 7) 24),Z2198,Z3166,(R Z3977 u14 14)⟩⟩,⟨⟨⟨(R u24 (R u7 Z342 7) 24),Z4099,(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,Z1504,Z2411,Z3488⟩,⟨(R u7 Z725 7),Z1752,Z2676,Z3712⟩,⟨(R u81 Z944 81),(R u37 (R u7 Z1974 7) 37),(R Z2856 u120 120),Z3895⟩,⟨(R u24 Z1187 24),Z2261,Z3246,Z3996⟩⟩,⟨⟨⟨(R u74 (R (R Z488 u66 66) u73 73) 74),Z4118,(R u74 (R (R Z488 u66 66) u73 73) 74),(R u74 (R (R Z488 u66 66) u73 73) 74)⟩,(R Z1579 u63 63),Z2472,Z3577⟩,⟨Z778,(R (R Z1839 u44 44) u52 52),(R u37 Z2712 37),Z3756⟩,⟨Z1004,Z2055,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R Z3939 u14 14)⟩,⟨(R u57 Z1254 57),Z2299,Z3306,Z4015⟩⟩⟩,⟨⟨⟨⟨Z158,Z4055,Z158,Z158⟩,Z1425,(R Z2353 u14 14),Z3335⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4141,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,(R u24 Z1608 24),(R (R Z2563 u52 52) u58 58),Z3620⟩,⟨(R u81 (R u65 Z849 65) 81),(R u37 (R Z1888 u5 5) 37),(R u56 Z2765 56),Z3824⟩,⟨Z1076,(R (R (R Z2143 u10 10) u44 44) u58 58),(R u57 Z3124 57),(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4073,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1452,Z2375,Z3430⟩,⟨⟨(R u74 Z689 74),(R Z4161 u63 63),(R u74 Z689 74),(R u74 Z689 74)⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2616 u52 52) u59 59),Z3665⟩,⟨(R u90 (R u81 Z899 81) 90),(R u101 Z1934 101),(R Z2802 u120 120),Z3863⟩,⟨(R u7 Z1141 7),(R Z2220 u123 123),(R (R Z3181 u58 58) u64 64),Z3982⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4105,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1525 u14 14) u26 26),Z2424,Z3501⟩,⟨(R u71 Z746 71),(R (R Z1763 u66 66) u97 97),Z2683,Z3718⟩,⟨Z950,(R u101 (R u71 Z2000 71) 101),(R u56 (R u24 Z2875 24) 56),Z3905⟩,⟨(R u24 Z1194 24),Z2267,(R Z3259 u123 123),Z4001⟩⟩,⟨⟨⟨Z497,Z4122,Z497,Z497⟩,Z1583,Z2485,Z3591⟩,⟨Z787,Z1846,Z2722,Z3760⟩,⟨(R Z1018 u88 88),(R u57 Z2067 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3944⟩,⟨Z1353,(R u101 Z2311 101),(R Z3314 u120 120),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4042,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2322 101),Z3319⟩,⟨⟨Z512,Z4129,Z512,Z512⟩,Z1589,(R u57 Z2493 57),Z3603⟩,⟨Z796,Z1855,(R u101 Z2738 101),Z3780⟩,⟨Z1032,(R u57 Z2083 57),Z3098,Z3950⟩⟩,⟨⟨⟨Z185,Z4060,Z185,Z185⟩,(R u90 Z1432 90),Z2362,Z3352⟩,⟨⟨Z599,Z4147,Z599,Z599⟩,Z1639,Z2580,Z3644⟩,⟨Z876,(R u101 Z1896 101),Z2771,Z3830⟩,⟨Z1121,(R Z2164 u122 122),(R u121 Z3142 121),(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4082,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1473,Z2383,Z3439⟩,⟨(R u7 Z710 7),Z1727,Z2630,Z3690⟩,⟨Z917,(R u101 Z1939 101),(R u56 Z2810 56),Z3874⟩,⟨(R u71 Z1172 71),Z2252,(R Z3205 u122 122),Z3988⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4111,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1556,Z2437,Z3519⟩,⟨Z758,Z1791,(R Z2694 u120 120),Z3739⟩,⟨Z961,(R u56 Z2028 56),(R u57 Z2926 57),Z3923⟩,⟨(R u24 Z1199 24),Z2273,Z3293,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4047,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1390 u89 89) u123 123),Z2332,Z3323⟩,⟨⟨Z538,Z4133,Z538,Z538⟩,Z1594,(R u121 (R u81 Z2523 81) 121),Z3611⟩,⟨Z801,Z1866,Z2753,Z3789⟩,⟨Z1051,(R u121 Z2102 121),(R (R Z3102 u122 122) u123 123),Z3954⟩⟩,⟨⟨⟨Z287,Z4065,Z287,Z287⟩,(R u90 Z1436 90),Z2368,Z3386⟩,⟨⟨Z628,(R Z4152 u63 63),Z628,Z628⟩,(R Z1655 u94 94),(R Z2592 u122 122),Z3653⟩,⟨(R (R Z885 u17 17) u26 26),(R u37 Z1906 37),Z2788,Z3841⟩,⟨(R Z1127 u94 94),(R (R Z2194 u44 44) u59 59),(R u121 Z3150 121),(R Z3973 u14 14)⟩⟩,⟨⟨⟨Z334,Z4091,Z334,Z334⟩,(R (R Z1496 u89 89) u94 94),(R Z2407 u63 63),Z3469⟩,⟨(R u7 Z720 7),Z1735,(R Z2645 u123 123),Z3707⟩,⟨Z935,(R u37 (R u7 Z1962 7) 37),Z2847,Z3878⟩,⟨(R u24 Z1183 24),Z2257,(R (R Z3210 u94 94) u122 122),Z3992⟩⟩,⟨⟨⟨(R u74 Z479 74),Z4115,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1565,(R (R Z2458 u44 44) u64 64),Z3545⟩,⟨Z775,(R (R Z1817 u67 67) u97 97),(R Z2699 u120 120),Z3752⟩,⟨(R u24 Z976 24),Z2033,(R u121 Z2939 121),Z3933⟩,⟨(R u24 Z1203 24),(R u37 Z2278 37),Z3300,Z4011⟩⟩⟩,⟨⟨⟨⟨Z155,Z4051,Z155,Z155⟩,(R u90 Z1422 90),Z2343,Z3328⟩,⟨⟨Z546,Z4138,Z546,Z546⟩,Z1600,Z2541,Z3616⟩,⟨(R u81 (R u65 Z840 65) 81),(R u37 Z1879 37),Z2760,Z3803⟩,⟨(R u81 Z1060 81),(R (R (R Z2140 u10 10) u44 44) u58 58),(R u57 Z3111 57),(R Z3959 u63 63)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4070,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1445,Z2372,Z3408⟩,⟨⟨(R u74 Z679 74),(R Z4157 u63 63),(R u74 Z679 74),(R u74 Z679 74)⟩,(R u37 (R u1 Z1666 1) 37),Z2610,Z3660⟩,⟨(R u81 Z894 81),(R u37 Z1913 37),Z2799,Z3860⟩,⟨(R u24 (R u7 Z1135 7) 24),Z2203,Z3178,(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z4101 u63 63),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1509,Z2414,Z3495⟩,⟨(R u71 Z739 71),Z1755,Z2677,Z3713⟩,⟨(R u81 Z945 81),(R u101 (R u71 Z1988 71) 101),(R u56 Z2862 56),(R Z3897 u14 14)⟩,⟨(R u56 (R u24 Z1189 24) 56),Z2263,Z3247,Z3997⟩⟩,⟨⟨⟨Z493,Z4119,Z493,Z493⟩,Z1580,Z2482,Z3578⟩,⟨(R Z779 u14 14),(R (R Z1842 u44 44) u52 52),(R u37 Z2714 37),Z3757⟩,⟨Z1005,(R Z2060 u120 120),Z3052,Z3940⟩,⟨(R u90 (R u74 Z1328 74) 90),(R u101 Z2304 101),Z3309,(R Z4016 u63 63)⟩⟩⟩,⟨⟨⟨⟨Z159,Z4056,Z159,Z159⟩,Z1427,Z2356,Z3337⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4142,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,(R u24 Z1614 24),(R (R Z2565 u52 52) u58 58),Z3632⟩,⟨(R u81 (R u65 Z853 65) 81),(R u101 Z1889 101),(R u56 Z2766 56),Z3825⟩,⟨(R u24 Z1080 24),(R u74 Z2150 74),(R u121 Z3132 121),(R Z3964 u14 14)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4074,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1469,Z2376,Z3432⟩,⟨⟨(R u74 Z696 74),Z4165,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1712,(R (R Z2618 u52 52) u59 59),Z3666⟩,⟨(R u90 Z901 90),(R u101 Z1935 101),(R Z2803 u120 120),Z3864⟩,⟨(R u7 Z1149 7),(R Z2221 u123 123),(R Z3183 u58 58),Z3983⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4106,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1526 u14 14) u26 26),Z2427,Z3505⟩,⟨(R u71 Z748 71),Z1765,Z2687,Z3719⟩,⟨Z952,Z2011,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3907⟩,⟨(R u56 (R u24 Z1195 24) 56),Z2268,(R Z3260 u123 123),Z4002⟩⟩,⟨⟨⟨Z499,Z4123,Z499,Z499⟩,Z1584,Z2486,Z3596⟩,⟨Z788,Z1847,(R u101 Z2729 101),Z3762⟩,⟨(R Z1019 u88 88),(R u57 Z2070 57),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3945⟩,⟨Z1355,(R u101 Z2313 101),(R Z3315 u120 120),Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z4043,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1365 u28 28) u59 59),Z2325,Z3320⟩,⟨⟨Z515,(R Z4130 u63 63),Z515,Z515⟩,Z1590,(R u57 Z2499 57),Z3604⟩,⟨Z798,Z1858,(R u101 Z2742 101),Z3782⟩,⟨(R (R Z1044 u5 5) u17 17),Z2086,(R (R Z3099 u122 122) u123 123),Z3951⟩⟩,⟨⟨⟨Z186,Z4062,Z186,Z186⟩,(R u90 Z1433 90),Z2365,Z3382⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,Z1651,(R Z2588 u122 122),Z3645⟩,⟨Z877,(R u101 Z1901 101),Z2773,Z3831⟩,⟨(R (R Z1123 u88 88) u94 94),Z2170,(R u121 Z3143 121),(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4085,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1487,Z2389,Z3443⟩,⟨(R u7 Z713 7),Z1729,(R Z2641 u123 123),Z3696⟩,⟨Z922,(R u101 Z1941 101),(R u56 Z2813 56),Z3875⟩,⟨(R u71 Z1174 71),Z2254,(R (R Z3206 u94 94) u122 122),Z3989⟩⟩,⟨⟨⟨(R u1 Z402 1),Z4112,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1558,Z2439,Z3522⟩,⟨Z764,Z1799,(R Z2695 u120 120),Z3742⟩,⟨Z970,Z2029,(R u57 Z2927 57),Z3925⟩,⟨(R u56 (R u24 Z1200 24) 56),Z2274,Z3294,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4048,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1391 u89 89) u123 123),Z2335,Z3324⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z4134,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,Z1595,(R u121 Z2525 121),Z3613⟩,⟨Z802,Z1867,(R u56 Z2754 56),Z3791⟩,⟨(R u81 Z1054 81),(R (R Z2112 u73 73) u97 97),(R Z3104 u122 122),Z3955⟩⟩,⟨⟨⟨Z288,Z4067,Z288,Z288⟩,Z1438,Z2369,Z3388⟩,⟨⟨Z635,Z4153,Z635,Z635⟩,(R (R Z1656 u88 88) u94 94),(R Z2593 u122 122),Z3654⟩,⟨(R (R Z889 u17 17) u26 26),(R u37 Z1907 37),Z2796,Z3854⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z2195 u44 44) u59 59),Z3155,(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4093,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1498 u89 89) u94 94),(R Z2408 u63 63),Z3470⟩,⟨(R u7 Z722 7),Z1737,(R Z2646 u123 123),Z3708⟩,⟨(R Z940 u17 17),(R u37 (R u7 Z1971 7) 37),Z2850,Z3879⟩,⟨(R u24 Z1184 24),Z2259,Z3239,Z3993⟩⟩,⟨⟨⟨(R u90 (R u74 Z482 74) 90),Z4116,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,(R Z1577 u63 63),(R (R Z2460 u44 44) u64 64),Z3572⟩,⟨Z776,Z1818,Z2700,Z3753⟩,⟨(R u24 Z982 24),Z2048,(R u121 Z2940 121),Z3935⟩,⟨(R u57 Z1248 57),(R u37 Z2285 37),Z3302,Z4012⟩⟩⟩,⟨⟨⟨⟨Z156,Z4053,Z156,Z156⟩,(R u90 Z1423 90),Z2346,Z3331⟩,⟨⟨Z551,(R Z4139 u63 63),Z551,Z551⟩,Z1604,Z2551,Z3618⟩,⟨(R u81 (R u65 Z843 65) 81),(R u37 Z1880 37),Z2762,Z3820⟩,⟨Z1064,(R (R (R Z2141 u10 10) u44 44) u58 58),(R u57 Z3112 57),(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4071,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1447,Z2373,Z3425⟩,⟨⟨(R u74 Z683 74),Z4159,(R u74 Z683 74),(R u74 Z683 74)⟩,(R u37 (R u1 Z1672 1) 37),Z2613,Z3661⟩,⟨(R u90 (R u81 Z895 81) 90),(R u101 Z1932 101),(R Z2800 u120 120),Z3861⟩,⟨(R u24 (R u7 Z1137 7) 24),(R Z2217 u123 123),(R (R Z3179 u58 58) u64 64),(R (R Z3979 u14 14) u63 63)⟩⟩,⟨⟨⟨(R u24 (R u7 Z344 7) 24),Z4103,(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,Z1515,Z2415,Z3496⟩,⟨(R u71 Z742 71),(R (R Z1760 u66 66) u97 97),Z2681,Z3715⟩,⟨(R u81 Z947 81),(R u101 (R u71 Z1997 71) 101),(R u56 (R u24 Z2863 24) 56),Z3899⟩,⟨(R u56 (R u24 Z1191 24) 56),Z2265,Z3257,(R Z3998 u63 63)⟩⟩,⟨⟨⟨Z494,Z4120,Z494,Z494⟩,Z1581,Z2483,Z3579⟩,⟨(R Z780 u14 14),(R (R Z1843 u44 44) u52 52),(R u37 Z2716 37),Z3758⟩,⟨Z1016,(R Z2061 u120 120),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3941⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R u101 Z2307 101),(R Z3311 u120 120),Z4034⟩⟩⟩,⟨⟨⟨⟨Z160,Z4057,Z160,Z160⟩,Z1429,Z2358,Z3339⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4144,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u24 Z1620 24),(R (R Z2567 u52 52) u58 58),Z3633⟩,⟨(R u81 (R u65 Z856 65) 81),(R u101 Z1891 101),(R u56 Z2767 56),Z3826⟩,⟨(R u24 Z1087 24),(R u74 Z2152 74),(R u121 Z3136 121),(R Z3965 u14 14)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4076,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1470,Z2377,Z3433⟩,⟨⟨(R Z702 u94 94),(R Z4166 u63 63),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1723,(R (R Z2619 u52 52) u59 59),Z3668⟩,⟨Z903,(R u101 Z1936 101),(R Z2805 u120 120),Z3866⟩,⟨(R u71 Z1167 71),(R Z2222 u123 123),(R (R Z3184 u58 58) u64 64),Z3984⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4107,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1553,Z2430,Z3509⟩,⟨(R u71 Z749 71),Z1773,Z2688,Z3721⟩,⟨(R u81 Z954 81),Z2022,(R u57 Z2923 57),Z3909⟩,⟨(R u24 Z1196 24),Z2269,(R Z3262 u123 123),Z4003⟩⟩,⟨⟨⟨Z500,Z4126,Z500,Z500⟩,Z1585,Z2487,Z3598⟩,⟨Z790,Z1852,(R u101 Z2732 101),Z3763⟩,⟨Z1020,(R u57 Z2074 57),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3946⟩,⟨Z1358,(R u101 Z2316 101),(R Z3316 u120 120),Z4039⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
