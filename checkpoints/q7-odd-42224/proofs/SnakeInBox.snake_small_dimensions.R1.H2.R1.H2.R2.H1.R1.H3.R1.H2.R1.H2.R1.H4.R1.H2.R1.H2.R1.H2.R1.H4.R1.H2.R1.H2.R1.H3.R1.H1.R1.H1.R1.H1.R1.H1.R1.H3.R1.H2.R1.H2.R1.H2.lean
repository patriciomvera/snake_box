import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2296215 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 17046683727) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 130304007577765) (lf 14832853147) (lf 3424537)) (node (lf 5435957261) (lf 1466531) (lf 1892455) (lf 3244363)) (node (lf 88521223397525) (lf 1597507) (lf 1076488969238724782) (lf 3383707)) (node (lf 99517413531813) (lf 13758931085) (lf 141304224768237) (lf 105564659515436))) (node (node (lf 10000375941) (lf 7449600047) (lf 68725718556749) (lf 3375401)) (node (lf 10109185075051814354963) (lf 1531963) (lf 128108608430249) (lf 3375457)) (node (lf 18144022470681) (lf 5704818693) (lf 1007715) (lf 14227767303)) (node (lf 15503532199) (lf 663629) (lf 14093884494345342271550) (lf 116560312827956))) (node (node (lf 79791760605864921497911300) (lf 3288719401) (lf 1826911) (lf 3391797)) (node (lf 46732801122309) (lf 69823350956091) (lf 893035) (lf 3457383)) (node (lf 1335331) (lf 1477224663142154308) (lf 17248887001) (lf 15435874328)) (node (lf 8560081976655523119240) (lf 51132995510293) (lf 3162371) (lf 109964048269376))) (node (node (lf 112711552868493) (lf 97318390276241) (lf 843875) (lf 3522881)) (node (lf 1269787) (lf 17114325167) (lf 139104127639725) (lf 3424627)) (node (lf 29140078338083) (lf 1794255) (lf 16980599019) (lf 139648446742556)) (node (lf 129205167038635) (lf 1777875) (lf 3211529) (lf 16912449603)))) (node (node (node (node (lf 13020446852) (lf 139652204838996) (lf 13020446852) (lf 13020446852)) (lf 1062944631225090188) (lf 1810525) (lf 3195163)) (node (lf 5436088337) (lf 169328347856932) (lf 13208400238163494748198) (lf 3375445)) (node (lf 720662262378037388) (lf 811075) (lf 7449976881) (lf 3506559)) (node (lf 810742502202319010) (lf 8707854109071898083468) (lf 140754468946156) (lf 13892943916))) (node (node (lf 13221666949) (lf 16040468655) (lf 139103053766869) (lf 3506473)) (node (lf 46730922074131) (lf 94905178124557991190806554) (lf 7449976939) (lf 3490145)) (node (lf 4362346527) (lf 117111747289221) (lf 811059) (lf 10469212184)) (node (lf 1035923583082487970) (lf 114912791199944) (lf 141304358756543) (lf 105565599039546))) (node (node (lf 92368641532036) (lf 3288703017) (lf 12913288357382577569822) (lf 3522869)) (node (lf 117110136348821) (lf 69823216705567) (lf 7315742765) (lf 3391851)) (node (lf 3422871587) (lf 128107668906183) (lf 1900760) (lf 94568469331996)) (node (lf 1400875) (lf 12544200348022960848916) (lf 3252619) (lf 126456722931776))) (node (node (lf 918828891648401540) (lf 864788446912544912) (lf 15772475619) (lf 3211591)) (node (lf 50031738724379) (lf 1441187619047604256) (lf 1957999) (lf 3277175)) (node (lf 24741763391493) (lf 1925339) (lf 17114816731) (lf 105564391079976)) (node (lf 1053937981860438178) (lf 14564368585) (lf 3195149) (lf 13422420040)))) (node (node (node (lf 4630585349) (lf 3288719399) (lf 68725718605909) (lf 3490077)) (node (lf 10805715081) (lf 169328347742228) (lf 131407143526599) (lf 3490133)) (node (lf 990879889489035404) (lf 1859779) (lf 1657385143260282928) (lf 11274616839)) (node (lf 1368103) (lf 778319) (lf 2089087) (lf 139649520484396))) (node (node (lf 319495) (lf 12819226791) (lf 121510330736797) (lf 3244331)) (node (lf 15944596496389) (lf 855786745484361882) (lf 16040960235) (lf 3391845)) (node (lf 4362346525) (lf 1630279) (lf 2056403) (lf 12482723864)) (node (lf 26940786647049) (lf 5704933395) (lf 1153061709118423230) (lf 12482895930))) (node (node (lf 24740957921293) (lf 4362477609) (lf 6376103969) (lf 3522875)) (node (lf 116560313417877) (lf 106115691405487) (lf 892973) (lf 3408241)) (node (lf 15235063971) (lf 8560262138234951729288) (lf 8389615723) (lf 10469531676)) (node (lf 58826892337187) (lf 121510599237829) (lf 3326211) (lf 13423370312))) (node (node (lf 1433745) (lf 3557187619) (lf 7315677253) (lf 3375433)) (node (lf 120409073885339) (lf 1441187619047604256) (lf 8523735143) (lf 3375485)) (node (lf 2751766533) (lf 6241787981) (lf 9372081034554964132026) (lf 11274936360)) (node (lf 26941055131685) (lf 6376104027) (lf 3244303) (lf 138551887888456)))) (node (node (node (lf 4630814725) (lf 4228243499) (lf 6241820701) (lf 3211559)) (node (lf 7674638256168252833928) (lf 99517749035156) (lf 1071984270166769830) (lf 3178845)) (node (lf 4228112411) (lf 5704851525) (lf 1007735) (lf 12885426183)) (node (lf 10847144907794593103878) (lf 1827023) (lf 14093884496544902529118) (lf 13087703092))) (node (node (lf 22541666230281) (lf 1450033) (lf 995415378645057692) (lf 3457325)) (node (lf 46730922074117) (lf 1126002723126591642) (lf 16040943787) (lf 3539301)) (node (lf 4362346513) (lf 1035941177416278210) (lf 1728691) (lf 13422362648)) (node (lf 1333091880732491784) (lf 1794259) (lf 141304359002305) (lf 138550948364346))) (node (node (lf 9887797121270329483268) (lf 97318524526761) (lf 1585318752055590944) (lf 3408193)) (node (lf 153933775577108) (lf 140200686117039) (lf 8389501005) (lf 3506545)) (node (lf 8338730055520019054755) (lf 1695949) (lf 8523833435) (lf 13892812828)) (node (lf 10994736874783114616866) (lf 972894631594852500) (lf 3482023) (lf 14227767363))) (node (node (lf 1187857) (lf 1482931) (lf 195720318304292) (lf 3490121)) (node (lf 51129505521685) (lf 140750441922736) (lf 69826438291503) (lf 3473789)) (node (lf 88253503491431971867082756) (lf 7315628109) (lf 208915598884956) (lf 138549740404776)) (node (lf 11068532859376786243596) (lf 104576584825608357357961242) (lf 3358995) (lf 15435874383))))) (node (node (node (node (node (lf 1335429) (lf 17047347326) (lf 1335429) (lf 1335429)) (lf 792728653582860428) (lf 14967070931) (lf 3473689)) (node (lf 2214731785) (lf 12550824099) (lf 61029808136231) (lf 3260747)) (node (lf 88521223397517) (lf 565315) (lf 1144045712696787118) (lf 3408255)) (node (lf 95119098552453) (lf 15906611405) (lf 141304224768221) (lf 13087637548))) (node (node (lf 11074117765) (lf 11879702699) (lf 68725718556701) (lf 3408169)) (node (lf 1220629) (lf 11585104751532957909034) (lf 15638012073) (lf 3408225)) (node (lf 35736342749213) (lf 97926090784102505085681668) (lf 1007699) (lf 15435874311)) (node (lf 127005338427555) (lf 663625) (lf 141304358985951) (lf 126455917625396))) (node (node (lf 92918464454789) (lf 4362477615) (lf 8523604059) (lf 3424565)) (node (lf 83418980732527781374738436) (lf 69823350956079) (lf 8389501035) (lf 3506535)) (node (lf 2617548835) (lf 1477220814650114056) (lf 17181769944) (lf 16912449560)) (node (lf 1044928033423917192) (lf 1531274456545771588) (lf 3187075) (lf 12885549120))) (node (node (lf 95118293049477) (lf 106114751766673) (lf 876643) (lf 3547567)) (node (lf 32437673631771) (lf 1144019871287689390) (lf 139104127393965) (lf 3473779)) (node (lf 3020202019) (lf 1925327) (lf 16980599003) (lf 94569274638376)) (node (lf 102816082649251) (lf 1827033) (lf 3227913) (lf 16913031292)))) (node (node (node (node (lf 1089541) (lf 138553901154406) (lf 1089541) (lf 1089541)) (lf 1062946280693858444) (lf 6241869909) (lf 3277083)) (node (lf 5436219409) (lf 169328347856916) (lf 13208400242012120989734) (lf 3391829)) (node (lf 990879889489084564) (lf 1614019) (lf 7449747505) (lf 3539327)) (node (lf 774711505958748292) (lf 1695823) (lf 140754468946140) (lf 116559775957036))) (node (node (lf 13221798021) (lf 11745452199) (lf 121510733455517) (lf 3522857)) (node (lf 29139004465171) (lf 105015911211163) (lf 7315742763) (lf 3514795)) (node (lf 35736342732825) (lf 918844288368394372) (lf 679987) (lf 11274616856)) (node (lf 1384489) (lf 114912791199888) (lf 140204578824383) (lf 12482797626))) (node (node (lf 109960827576452) (lf 4362477613) (lf 17114587355) (lf 3359035)) (node (lf 117110136283269) (lf 11732417495893935505438) (lf 68726792478765) (lf 3457387)) (node (lf 11208532131) (lf 128107668906121) (lf 17181769944) (lf 98966515908636)) (node (lf 32438747504683) (lf 1531274456545656852) (lf 3260675) (lf 138551351017536))) (node (node (lf 139271) (lf 864788446912512144) (lf 15504007331) (lf 3227975)) (node (lf 50029859659795) (lf 175926223028272) (lf 7449960551) (lf 3449251)) (node (lf 3020234789) (lf 1053962173398220994) (lf 17114816699) (lf 11274838056)) (node (lf 1053944578930204834) (lf 1777877) (lf 3244301) (lf 13893173320)))) (node (node (node (lf 2483134469) (lf 4228259887) (lf 68725718605853) (lf 3522845)) (node (lf 11879456905) (lf 99517816152213) (lf 1071984270166999238) (lf 3539285)) (node (lf 2214846491) (lf 1613893) (lf 1657385143260282928) (lf 11543085063)) (node (lf 56627600613411) (lf 909391) (lf 69827243532351) (lf 102266661453876))) (node (node (lf 581639) (lf 16040452263) (lf 139103053717661) (lf 3309867)) (node (lf 29139004497941) (lf 1126004372998078634) (lf 15906726115) (lf 3424613)) (node (lf 35736342700049) (lf 12027628456416746422278) (lf 2056371) (lf 12885426200)) (node (lf 1333091880732508196) (lf 12470404363979179180050) (lf 1153061708313116862) (lf 13893058618))) (node (node (lf 24740957888517) (lf 3288670225) (lf 6376005665) (lf 3277119)) (node (lf 116560313360516) (lf 140200686117051) (lf 8389501005) (lf 3441009)) (node (lf 11476983971) (lf 8560262142083443769480) (lf 8389615707) (lf 13087506460)) (node (lf 58827831877675) (lf 121510599237781) (lf 3350935) (lf 1695811))) (node (node (lf 1695889) (lf 3557187603) (lf 7315677221) (lf 3408201)) (node (lf 14631010459) (lf 175926222913568) (lf 7449927727) (lf 3391869)) (node (lf 29140078338053) (lf 5436448781) (lf 2072701) (lf 13892911144)) (node (lf 11068262641749675245580) (lf 6241869907) (lf 3260687) (lf 139651399532616)))) (node (node (node (lf 9463472261) (lf 7449468971) (lf 8389369933) (lf 3227943)) (node (lf 1812111379) (lf 99517749035156) (lf 1071983720075411622) (lf 3277151)) (node (lf 6375596059) (lf 46734143692805) (lf 974947) (lf 1597447)) (node (lf 11342766243) (lf 1958095) (lf 14093884496544902529086) (lf 109963242962996))) (node (node (lf 40133852274697) (lf 26941189365801) (lf 1135028616763703452) (lf 3522861)) (node (lf 46732801155093) (lf 1564735) (lf 15772442795) (lf 3359079)) (node (lf 106113677893777) (lf 1646665) (lf 137454121795762) (lf 647192)) (node (lf 128104984289447) (lf 1744981) (lf 17249067201) (lf 139650460008506))) (node (node (lf 95117487743109) (lf 106114751783085) (lf 193520355377184) (lf 3440961)) (node (lf 153933305774088) (lf 12819325103) (lf 8389500973) (lf 3539313)) (node (lf 1351717) (lf 1679555) (lf 8523833403) (lf 116558702215196)) (node (lf 10994736881380318601250) (lf 990909030104334484) (lf 3514795) (lf 14228676692))) (node (node (lf 1140957193) (lf 12550840499) (lf 195719646969892) (lf 3539273)) (node (lf 85837127537679366701088780) (lf 140750441922720) (lf 140203773485287) (lf 3506557)) (node (lf 95119098552483) (lf 15906513101) (lf 1711436586065690716) (lf 139649252048936)) (node (lf 97318390292645) (lf 14967087323) (lf 3490067) (lf 15436734566))))) (node (node (node (node (node (lf 1597573) (lf 126458065109076) (lf 1597573) (lf 1597573)) (lf 1062946280693907620) (lf 14967070875) (lf 3490073)) (node (lf 3288473609) (lf 1482805) (lf 13208400242012121219142) (lf 3342667)) (node (lf 121506840682651) (lf 581699) (lf 1144045712428351662) (lf 3441023)) (node (lf 99517145063557) (lf 14832738445) (lf 141304224653533) (lf 109962706092076))) (node (node (lf 13221601413) (lf 11879702695) (lf 68725718491165) (lf 3424553)) (node (lf 15944596496403) (lf 11585104751532957909018) (lf 128108541313192) (lf 3440993)) (node (lf 35736342749209) (lf 117111747322053) (lf 1007667) (lf 16912449543)) (node (lf 15503515811) (lf 5436416017) (lf 141304358985919) (lf 138550545711156))) (node (node (lf 110512261111941) (lf 35737416605737) (lf 6376087583) (lf 3473717)) (node (lf 99516339626117) (lf 69823350956063) (lf 7315742765) (lf 3539303)) (node (lf 2885984291) (lf 1477224663142154248) (lf 2097384) (lf 17046683672)) (node (lf 1044931881915957384) (lf 1531274456545771540) (lf 3195139) (lf 13893107776))) (node (node (lf 112711552966797) (lf 106114751733905) (lf 811043) (lf 3178821)) (node (lf 50029859676187) (lf 1581121) (lf 138554371817676) (lf 3228023)) (node (lf 3557072931) (lf 1794243) (lf 16980598971) (lf 98967321215016)) (node (lf 129205167055019) (lf 1777863) (lf 3326217) (lf 17046683715)))) (node (node (node (node (lf 872488965) (lf 139653412798566) (lf 872488965) (lf 872488965)) (lf 1433647) (lf 8389369947) (lf 3391773)) (node (lf 10805715085) (lf 1387137825643986964) (lf 128108608643271) (lf 3424597)) (node (lf 990879889489084556) (lf 1630403) (lf 202317522370640) (lf 196615)) (node (lf 810740302977712260) (lf 663631) (lf 139105000063196) (lf 126455380754476))) (node (node (lf 7231862348606289805445) (lf 12819226795) (lf 139103053766813) (lf 3162411)) (node (lf 46731190509587) (lf 138001528610971) (lf 7449960491) (lf 3539297)) (node (lf 2214830105) (lf 954873085387358340) (lf 13651140118577370775602) (lf 11543085080)) (node (lf 26940786663461) (lf 1728595) (lf 1153061709118554334) (lf 13087752250))) (node (node (lf 109962438189188) (lf 3288702993) (lf 139652943790286) (lf 3391803)) (node (lf 98966516703364) (lf 11732696719070832476190) (lf 1024109) (lf 3285391)) (node (lf 11476967587) (lf 8560262142083443769540) (lf 2056315) (lf 102265050841116)) (node (lf 58827026571307) (lf 121510599237843) (lf 3285391) (lf 139650862661696))) (node (node (lf 385031) (lf 1466419) (lf 15772442787) (lf 3260743)) (node (lf 50031738740763) (lf 175926223028256) (lf 8523735147) (lf 3187075)) (node (lf 29139809902597) (lf 1679437) (lf 16846250171) (lf 13087604776)) (node (lf 1053944579064422562) (lf 1777865) (lf 3162383) (lf 116561655005256)))) (node (node (node (lf 4630618117) (lf 7449485359) (lf 6241820749) (lf 3309861)) (node (lf 11879587985) (lf 12148162724) (lf 1071984270166999206) (lf 3359067)) (node (lf 4228128799) (lf 46734412161093) (lf 202317522141232) (lf 12080021511)) (node (lf 56628003282983) (lf 1712335) (lf 69826975227967) (lf 105565196386356))) (node (node (lf 1122313) (lf 16040583343) (lf 139103053652125) (lf 3391789)) (node (lf 46731190542357) (lf 1126004372998078618) (lf 15906726059) (lf 3457381)) (node (lf 2214797329) (lf 12027736546106338197510) (lf 1859795) (lf 548888)) (node (lf 10920688686960707141640) (lf 1745107) (lf 1148555359906676926) (lf 116560715481146))) (node (node (lf 42334217805837) (lf 4362477585) (lf 193520355475536) (lf 3350935)) (node (lf 18143619751945) (lf 12953575599) (lf 8389500973) (lf 3457393)) (node (lf 15235080355) (lf 8560262142083443753096) (lf 8389615675) (lf 109961632350236)) (node (lf 58827831861283) (lf 990910679573217476) (lf 3416479) (lf 1597519))) (node (node (lf 1695919) (lf 3959840803) (lf 7315431461) (lf 3424585)) (node (lf 14631256219) (lf 141300197744817) (lf 8523735087) (lf 3416479)) (node (lf 3557138469) (lf 7315497029) (lf 1711436586065690716) (lf 116559507521576)) (node (lf 11068532859376786292772) (lf 6241869851) (lf 3293455) (lf 14227767375)))) (node (node (node (lf 10000343173) (lf 4228243495) (lf 6241755165) (lf 3309863)) (node (lf 3422724115) (lf 12148048020) (lf 15638257865) (lf 3318163)) (node (lf 6375858207) (lf 4899512325) (lf 974931) (lf 13422362631)) (node (lf 127004935774371) (lf 1712209) (lf 14093884496544902398014) (lf 12080242740))) (node (node (lf 40134926016521) (lf 3288719405) (lf 1135028616763637916) (lf 3178801)) (node (lf 29139004465157) (lf 35738356244527) (lf 9224444023324234498218) (lf 3408231)) (node (lf 12886220956) (lf 44535120453701) (lf 8523800679) (lf 1695768)) (node (lf 792726454291169416) (lf 51132995624981) (lf 17249050817) (lf 12885450816))) (node (node (lf 95118293082253) (lf 106114751783081) (lf 193520221159456) (lf 3473729)) (node (lf 153933775577096) (lf 17114325179) (lf 7315497005) (lf 3359091)) (node (lf 29139809902627) (lf 1794253) (lf 8255135803) (lf 126454307012636)) (node (lf 102816082665643) (lf 990910679573102740) (lf 3547567) (lf 15435874371))) (node (node (lf 2214731789) (lf 12148170915) (lf 1603340847549022244) (lf 3162443)) (node (lf 10478164982626875818004) (lf 1153027620231053472) (lf 140203773452463) (lf 3539325)) (node (lf 99517145063587) (lf 14832738501) (lf 1711436586065690716) (lf 98967589650476)) (node (lf 130303739125925) (lf 14832853203) (lf 3178773) (lf 16912449615))))) (node (node (node (node (node (lf 1597603) (lf 138552693194836) (lf 1597603) (lf 1597603)) (lf 1062946280693907596) (lf 9224371956933029675162) (lf 3522841)) (node (lf 5435957257) (lf 29140480991253) (lf 13208400242012121219110) (lf 3277139)) (node (lf 121506572230805) (lf 680003) (lf 7449976913) (lf 3473791)) (node (lf 99517413499013) (lf 15906480269) (lf 1153060609606910172) (lf 11543371820))) (node (node (lf 11074183301) (lf 12819243183) (lf 105181121517887267174711324) (lf 3457321)) (node (lf 29138736029715) (lf 11585104749883086422042) (lf 1925227) (lf 3473761)) (node (lf 2214846489) (lf 117111478853765) (lf 811091) (lf 17046683655)) (node (lf 15503581351) (lf 663569) (lf 141304358887615) (lf 139650057355316))) (node (node (lf 110512261177481) (lf 26941055115281) (lf 8523603999) (lf 3506485)) (node (lf 117108525670533) (lf 69823216705583) (lf 8389501035) (lf 3359083)) (node (lf 2886000675) (lf 1477224663142137864) (lf 2097368) (lf 92369446043676)) (node (lf 1044931881915941000) (lf 1531270608053633044) (lf 3227907) (lf 116561118134336))) (node (node (lf 918820095555379332) (lf 797232803100295312) (lf 7181492323) (lf 3227973)) (node (lf 32437539397651) (lf 35738356162593) (lf 130307833036972) (lf 3252619)) (node (lf 29140078370853) (lf 1925315) (lf 17114816747) (lf 102265856147496)) (node (lf 129205167022243) (lf 122060287918278) (lf 3178765) (lf 17047249022)))) (node (node (node (node (lf 2483101701) (lf 139654889193596) (lf 2483101701) (lf 2483101701)) (lf 3288719403) (lf 6241869853) (lf 3440925)) (node (lf 11879456909) (lf 1387137825643986964) (lf 131407277777063) (lf 3473749)) (node (lf 990878240020267148) (lf 1728707) (lf 202317522370608) (lf 10469212167)) (node (lf 810742502202318980) (lf 647239) (lf 140754468831452) (lf 138550008840236))) (node (node (lf 73735) (lf 16040452267) (lf 139103053717709) (lf 3195179)) (node (lf 46732801122323) (lf 102816351084699) (lf 109412288176133265261609002) (lf 3375461)) (node (lf 35736342732817) (lf 954875284410613892) (lf 2056419) (lf 12080021528)) (node (lf 26940786663433) (lf 6107603027) (lf 1153061709118554302) (lf 109963645616186))) (node (node (lf 1155085) (lf 35737416572945) (lf 6376104017) (lf 3506491)) (node (lf 116558702747780) (lf 12953575611) (lf 893005) (lf 3375473)) (node (lf 12013838499) (lf 7969930299079227113608) (lf 8523849851) (lf 105563585773596)) (node (lf 32438613270563) (lf 121510330785941) (lf 3293443) (lf 13422362691))) (node (node (lf 9961593105864873607174) (lf 3959857203) (lf 1053968771877191842) (lf 3342663)) (node (lf 10404368998033204142098) (lf 1441187619047604256) (lf 7449960495) (lf 3219847)) (node (lf 3557105701) (lf 5436448837) (lf 16846119099) (lf 109962437656616)) (node (lf 1417261) (lf 14564368585) (lf 3211535) (lf 126457259802696)))) (node (node (node (lf 4630683653) (lf 3154468903) (lf 8389369941) (lf 3162407)) (node (lf 14027202705) (lf 12148162708) (lf 1044962122311188646) (lf 3473755)) (node (lf 6375612447) (lf 5167980613) (lf 202317387923504) (lf 12482723847)) (node (lf 10846892702916925472774) (lf 1695943) (lf 69826438225983) (lf 12080144436))) (node (node (lf 22541666164741) (lf 8781505959783715651750) (lf 1135028616763703500) (lf 3440941)) (node (lf 29138736029701) (lf 1126004372998013082) (lf 16846282987) (lf 3506533)) (node (lf 4362346521) (lf 15503794375) (lf 1859763) (lf 1597464)) (node (lf 1333091880732508168) (lf 14698586323) (lf 17249067261) (lf 126456320278586))) (node (node (lf 9887797112474236461060) (lf 91880723694654925561987088) (lf 193520355475488) (lf 3375425)) (node (lf 1261025489527668744) (lf 17114341567) (lf 7315497005) (lf 3482023)) (node (lf 15235113123) (lf 12175328519692063703106) (lf 8523833451) (lf 10469629980)) (node (lf 10994520702001000833058) (lf 990910679573217428) (lf 3449251) (lf 1695939))) (node (node (lf 13825851536) (lf 3959840787) (lf 195720318304324) (lf 3457353)) (node (lf 1286173) (lf 106115624206496) (lf 69826438324327) (lf 3441021)) (node (lf 3557072901) (lf 5167947789) (lf 208915598884972) (lf 126455112319016)) (node (lf 11068532857727317475340) (lf 6376087579) (lf 3326223) (lf 14228774996)))) (node (node (node (lf 11074084997) (lf 7449468967) (lf 8389369885) (lf 3326247)) (node (lf 5570207763) (lf 12752142502) (lf 15638257833) (lf 3342687)) (node (lf 1318945) (lf 5704884293) (lf 974899) (lf 1695751)) (node (lf 11745435815) (lf 5436448841) (lf 14093884496544365527102) (lf 13893009460))) (node (node (lf 40134926082057) (lf 35737416622121) (lf 1135028616360984732) (lf 3375413)) (node (lf 46732801187861) (lf 35738356244511) (lf 1941613) (lf 3424615)) (node (lf 12886220944) (lf 44535120437257) (lf 205617131085926) (lf 14227767320)) (node (lf 1044931881915957412) (lf 46734814781461) (lf 141304291885248) (lf 13087801408))) (node (node (lf 112710479126669) (lf 106114751766697) (lf 1859683) (lf 3506497)) (node (lf 1261025489527668744) (lf 140200551866543) (lf 68726792233005) (lf 3391859)) (node (lf 2751766563) (lf 1925325) (lf 17114833147) (lf 138548935098396)) (node (lf 102815948431523) (lf 14967054547) (lf 3178761) (lf 15436636262))) (node (node (lf 3288473613) (lf 1532083) (lf 195720318058532) (lf 3195211)) (node (lf 10478164982626875768844) (lf 140750441808032) (lf 1144045712696983758) (lf 3359103)) (node (lf 99517413499043) (lf 15906480325) (lf 208915598770268) (lf 102266124582956)) (node (lf 130303739125901) (lf 16846135515) (lf 3408153) (lf 16913129596))))))
set_option maxRecDepth 524288 in
private def p2296215 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20561d18137068e0bc4345c8370ce9120e18c868b0baa1b4433986230abe20544c3877b0a8a157c40a83190b7a1f3412883a3036614544aa8341090620324c3c5db0abe1f9c2998878930b0e8c22e46818d020d5a4c1c12b05d91a2e34586b112e120562ed855f0a6620543e68297052a028c0ad881b0ef625fc3a24981910e25924bfc13712fd206e3f3881a92ff094401f81b912fb037c4bdc6270dae180a4bcc47f12d322ec311495782b60a524a7c46108ed205618c85db0abe14cc2de8297052a028c0ad88150b1e10244b2868b0d1e17542ec86730d6a11ec230880d093e1dec1d1894f068d205618c87e7097e11fc35885d50ce60e8c1a3874510f200fc3bd45db8abe1e9c3f3880311e2176c25f858109c6255c3c8864502ea176435a894d0fe625bc24e881508f1253618c847e8bb7176c2ea89688bb7157c2ed85830aca1eec3f3880311e21e9c137854d0c821934415828b02b605d405180bf0f2225343b049698abe1e9c4b487cd0bfe1d144bbc0bb12eb04dc06c4973817e254620c8964902b118440645db8abe1e9c4a8855f0ac21f9c40185db102a1d824b6c4610d23134423c45db8abe15943dd87a704de0a2c32385db0d2219042ea865912d225b43e6497188f6149c1e3496d883204c44b287f312da25be1f6854292db128c3bd896b84a20bca4b4c55f0ac215943dd87e710061e9c13785bd102a1d8405f828b0c8217542ff874512cf04b406c496586320f2a40ac8150b1d258e09b895a92c304dc3a2495f85760a7a4aec12d12b700fc06f49598b7a163a4abc5650abe1eec13787e7100623c427188510f2125562af88030ac214bc18c83410662125c24982330a05254e05d83c692a302ec3a2494f807e1d124a6c065021e082407081c9054d1a0e0cd829e82d305a40dc45cd86ae1734341494b80ca082a4a4c531064a0fa41ea49478456054c0f646058d5618124a2c29f0576250e06c82e9128320dc30046438c8619142eb85d90dee1ad449fc57d0a4211e249ec515068213a4198849a92770784104493987460d12379c6b10de624de23c85210aed218e292851f10c524d609b88910aed063e05d829083130624001818e92671004079493184f60a52166c06f059a24be2f986cd0ca517f604a80768187000406185c10dda17f2496c3b707a924ae04a822900ed19f62e1867d06ad24a62308478924f0954492c3a70a2d248e2a78576924309bc147891f909615da48ec4b10a0608d411782b292370d0c0438340923302ec145852b078d1686230853d090d167e2d085190b3d245e2ad82a2922b147c292859c92271484292891188f6243e4178288921b08cc11481c492171bdc346c6eb0d1924262928578920f01dc480c1dd12012416278850c912716e44494903917a145a33fc67f06ad240616d82b28c23176c30848ff8b6e162a47ec3370f4523ee0ef82b891f310cc1da83d691ef13c428a48f585a201da472c2b511ca0ae2479c53507ad23c62b0856306d523be43d86f091db0b6403b48eb838a052c0e3489f882e117235dc89f0d7523a642d83c691cf16dc2a148e5845a01da471c8af05e523860bf82948c1b1bd430648df85e622bc14848dd8abe161a336c6cd0cd9236e2a784db0aed23662aa857891af148c2bc48c383f2230c2bb48d58dae1be2469c6490519234616b85ae919f0a34466c82f08f5232e35a86d70d1d23261138076918f09740cf81c4918b176432246138bba184a461c6f90c731b5c31c48c184ba01da45fc51708fe22f636888bb8dea1ac245cc17d052922de2c4858f0ac220a245ac41f01fd22ce19b84968c131bbc30448b18dea18d2443c45d110e1a2a421c8430d6122be40f86588c5f1bbc31747db8fb60022456c7f700ed1ace37586b28f5b1eb400448ab8f2a16f43d2486390c60baa454c6ff05dd229e2cc88a590f61a82451c2790529228613c829a913f1c04367489d89e613ac44dc06f06ae17bc377867e91330fac2a348978cc20bca44ac4330b15224e2af8588912320fc179488f88ae223632f86a98d561aa2445c45711131bcc443c6f50d45221641e86d09107143c440c59910ff21ec36748638b361bfe43186fe8d7f1bac35f487d883204c422b487b8e021bfa43cc81b052921de2b2853a90eb1aec243487389e2143a438c12b05e521be1da853a90db10cc2c6486b87d61522434c27903420a7c24b849908d208d42814867876e14ea432c4bf0b11218e380865690c30a2c324c5dd0c91217e1da83e690bb190437a85fe90b721243234859884615e236ec6dd0a59215e03780410bda1bb42ef485580ba082a2fbc66f0ba701bc2e985f690a7059c144485182ea0a22427c13b00ed213605182969097208c37b48498bb61a42423c26f051521161058207029a07b2420c1371081210e37a865890830bb42bc883f8cb220f637a86f290771abc41cc7010d7520de375865a906b03fc07e805301ce038c419c00100de171437785ee8b9303fc07e805901ce17ac2e3c0010b92171a418c479105f1914416c6d70d6920ae13782888cc317743304829885210bc1b548278dea1a2a412c00106ae171c37386809047175c32148218aaa15da40fc6f50c8120762f686ed0c79206e0be8185001120663d787b5102f0c641e1436786ce002240ac42d086a0daa409c3a1083a1172408c24b05d5) (q (ReplayFast.packedGroup 6 0x4c407e47e38ee21dac41947df80ba080a3ebc53107ad1f5612184c311351f460ef89ff000d1efe2b7840683ff0a0c1b241fd83fe07f4016479984e209cc2e3478384fe0b743b6c56b05651d4e02180988e6f15fc2bb8413084a1544340471b880215bc1b2870185060ae237ac53107b11bbe3fb81df03c200143ed46ed86160f6a375c1dd03be1a7403b46e9804a019a373c5c709b21a02372c7c503c200140ef86e086d715544904339872e0ce219ac38f06690cce1c78332866b0c1419a4333860a0cca003c00706d50016002836a80131f8c00446e38e6e0022370c7bf00111b7e3cc80088daf1f7c00446d58ea60022366c7e700111b2e3b680088d931e0c00446ab8fa2002234ec7d7001119fe3ea80088cab1c6c004436586ca0022186c30d00110c061808008861f0c3c004435b86b60022185c30b00110c4618880088ba319542e8461f8caa187a2f2c6550bc901be34e806e80031a7400045cb8d9a172a29fc6e70a7d186e373861a8cd71b9c33546638dde19fa2e2c6ef0b8917a637785e88bdb1bb42f6462d8dda18b2315c6630c5518ee331863a8d2b1bac34a46758dd619d2343c6f50d0d17e637a85f88c9b1bd432645f18d5617c233cc6ab0cf117ee36b85fa8d8f1b5c36a46c18dae1b0233bc6d70ced12be38084ae8beb1c042fa40a18e02028229fc6e50a7d1a5e374853e8a5b1b8c29646958dc214b2343c6df0a5912be36384ae8bf71b2c25745f98d9212ba1fcc69707f117d634a83f887671a1c1d940a18bf202822f8c5fb014101be2fa806e8bdb17b403745cf8be201ba000c5cf0001172e2e580008ba31744000490784fe241a48ec39b1239215e01788569277138449d490184fe24020ccc0310331065e018819687670c1c1d9444987221122191c303064501060178040866b00cc19a433380660cca495c2dd142523861cd892a8a0b0e642fe43ab84fa23821cac39507550ea61ca83a88a030e6c280444d87321132195c30b06550cb6185832c89ff0e6c27f45038736140a25cc39b0a0911be188846e86730c3419c422f845e12e22c0c55f0b01286e0838932943313c450bc461090d285619b8492856f0adc0374a138ad616d2508c27304e205b42e34a0f8b36143c12085990a1e047412985f38be60b2a506c0bb108d17162e28000941711042da46518cc61942325c7010c95232604a88c8941314a423c4a078a520a32502c37b01311b7638086dc940703bc1534a0183be0aca4ffc56d056527f622083e693f717fc06c43ff87fe0fec2d848c5918a0a2a1c2c383070a081a4fcc84b052127de25b85b1033e14cc14f48f191e215e24fac27f0ada078415949f382de1caa4f8c25904c201da1dfc3bf078527be27887b693db13a428a49eb8a9e15e24f4c4b5040524be33e86648be724bc03742b78d9a17ca158c2b70a660ac24f3c3ff08020ad2197c30b065d279616982fc90eb1c0443a49e3866e0f9a4f0c28d0c4e06ca4efc063030608221dfc527077e11ea4eec39b072e12621fec3fd07f60f9a4edc2d500ed2766189834c93af099446044b78b6616c41cd8533096e0a7c0d0850093ab028c14549d38a3611e24e8c5790a460f0a4e7c26500ed27361d18516887f14642bc443b887e0d7421d49c18a3e14744e044b9897207a24e5c17b03be080a4e4c1df02b1271e2a7859c8b831bb42e080008ccf1b9c33345e38dce178a4e2c46b0a75270e12f82f893830a2c4dfc85b078926f620f85788d0b02cc42e43578d0a0d5a4ddc0bb10b926e613d829a936f16fc2a349b582de06e24d9c0dd12820bca379c6f50de5217606f885d051526c625f858c935f0e941a249ad8d4a1172042c3a7010a145a4d5c5250a5215f44d4c5d708f1269e4658476934b13ac41249a3882e0f1246ac03511a9268629183c4929f0c644a7499f851a231629583c48c4f231431348f192160f1246ac191036d21e62bb881d910a145a35ac26304b601da320c257103a01ba31ac5d708ed1896096845c8c0f15d42ebc8d50d69175626685768b0314cc3f388031052120c47885d50b02160c40480c901961d843a280090b7a1f34096829510f223840ad814b0ef61e442eb825109a20bb432c865b0cba1bd437586d70c6a189436a81f90372145c027803f073a1fcc19283888c031bac30045d58abe1e9c2af88290b7a1f342b287bb04de028c14586410baa17fc4ba87448bbb177430348b787d60f5a2f7c5ef00dd20a62af88030ac21f9c2418809105223c429888b706fe267a45bc55f090620243f38803116d267e1f583d4933b207c339498788c212124afc82f051d1ac606482968bb703d408644838a66176c24182948c2f12742a145c380ca0822241c5db133a03dc0ad855f130e1dec24187cd0fce200c478836d0aca1eec3938533052e0314004814102fe052c3c882450bae170c2af848305d61f322ebc53312bd170e26886590cb617542eb86350d6218940fa81f908f211fc0dc81b3039601ec00a846100ae179c2e18617033117662ec8626933b176c1dd8533132a0a5a4cdc4a313330fb42a4499783420a7a4cac027019d264e2de85448907157c24187f3132316f44c7c3ed0a8d20de41b81b8931b1bac312498b816a25724aac88d08b9120e24185db014625524c4c1b905e220de41b862492ab14cc14b44838906056c2ed85330529) (ReplayFast.packedGroup 6 0x14bc2a6855f105209bc0b7828d05fe0bec31f823904b6098c15d887b13c2140c4ed8a8503220e5c56fc49b0ff52b7642382c111ed2b6e1f68784946b001451a4ad9805e036a56bc251017604dc0b788de95ab189c0dc4ad391c6211a568c2c1108e2a7e09b88f7915e0bb21aac5bd01762a7c53787190f7a1f0c3d4855b04de0d54120825315a205bc146863f0c8e191443d8849105a25c418c831f0f8212743e4846109e214f447b4ad184de02ec0b7828d0c8e1914424882d12e20c642de89990f810d561378a6f0ab616f43e187bd0e3202ec1aa816f051a278431f86470c8a21ec30288490bb220b453c89b512e200fc18f87c1093a1f2423084f10a7a065447bc4790b32130453d435584de29bc2de80bb02de0a3432386451092176441686c7136a25c401a803f06261f041f6835106aa0cdc1ce88f70f912b3e52d8acd8c8e2b2e30280d8953f16dc05d8251153a2a7c3dd4ac98cae21ec2cf4ac78cd61e64199828d090a1b043224ac582ce237a54fc1370f621eac38b8251017625f401b8039153e1e644a18ac385860b142e74a9f817605bc14686470c0a25d24bec97d13692a76423881f0cb22af2533c8bb0ce51a463488a9f1586299c2a3877d02d60fb454e879a95872a7c532ca650bb709e42c7858b11460a5c2b08563004e139c1c385db019d2a7e2548251153e1e4c2a38abf0cb618044c68ab9007e2b061f687ae957f094455ec13705e52a7e54f84a894db1e7c5364abb82d611e255cc2790372056c14c80a301b52ace2588500954712042524a9f84a2162c299882905822a8c54a87a314ae292c3cd4a41955a2902525c251026e292c178469189522a7c3c985bd0f522acc3484ab7917611e2348c7b708c209e4451829702b6028c01389750f5a17fc1d588bb0d221dfa523c3a30a2a1b6c36986d90bba291a559c7a9026e094454487af1543292c1794a9f89522a7c4558aa10b7a2acc3e44ab5917a143a559ca6f09e209e42de88a3052e056c051802715662a9c15d829f02961b82559c46114de14f42db85bd0e061c1c41388bb0d8225c423c8485063212fc19887c10b1a0fb42988563156311341f34aaf8d521b62554c0b508320f12550c9570b7a2a24550803f0f81255e13c8956954316f454487c1074609e418c83470ce6209c45d8297014625c254fc4a904a22a7c55082791552056c14c813701460bcc556c65b0c0225d2555c003019d2aa6550827904a22aa415d829f032204dc0d985d90cba0bca554caa104f22a8e1288aa305d52a9e2ad8a84954309442db87a7152a1e8a54fc251153e04dc1798a4b15122a82525c65f0d52196c33a860114952a860ad88a30f352a7e12885b70b7a2a8454f849d0f361fcc552c279026e0b041788aa38cb6180414b80a312e92a7e5448a9e9543094401f81b90c52181433c86a914952a7e128879b0fe609e409b82c10a920bc432d898d0366064414f83e505c608d424c4a918926125c119850289531cc42548a91147e1cb42a3816707da1ce454ec319117f092426883a3117d2a6e18c847a9533102c20a8356952f13a42874a958ab60b0417586ff15092a462de85b70e661d14160825105d6196440f89f3105512a639784a915221cba549c3a5073e29ea548c54707da1ce413c83a31522182c4ab8517117a2532548c24904a2299439644a98e6216f42db87330e8a156c16084a8950713d42e744a98b7a16dc13c8a8312ae12a2541c73304a21d1413c84f1150a1c1c363850f09a22a0a254c279109a12a24aac95505dd12a62de85b70e822a2439c83a30e6609443a2873b0e1a1cd418c8a8f0db21adc38485170a2a25c423d84a9099e13d4347851b0cee16741a3803d14f52a3e18c83a30cf221241a0896512e20f1c19a840b082a1abc28e866910f6166c546c4ed0cc52a2e189833106812a261f68a87893a1522542c53d09e2166a541c72d052a05fc0c386e2950319d43694a7f863225c2529c0a3016a1d7c529811100460a7253ec41514f528de0028a368c67127424a460b897e163a037c06f056e18cc30581d901de0aa253dc443088e226a53cc039026a037a53bc03f037129d6123805103f128c63fb8a4d146129ce12481b894e30ec41e2499d851a26741a34a6f8b7a16dc3e64a6d800e001436f4a6b800e00143704a698c5619ea533c79511561e7c4ac858b149a13842718563000e1b7a532c58f0b1614cc53182ff04020a52531c58b0ac6163c27184e10f8a293400386e094c3294406f4a3f8e7a28fa51cc7b31471297e4d68a5d8cb2207c4294a5b81760a2a52cc4d11299295e24e896e94ab00fc128881494a70a5c13e800894a319dc3014a39949a28e251fca4d147d293e1d0889a949b162c2c785610ac6138c0024a478cea1aa45234a4b826e291a524c53507cd291e01f83a312b629161a383c108b9290e25f8516948304dc12882f0935b0914175498b825a10644d6898a947f162c2c785610ac6138c51ec0070dc528ee19b834e9473162c2c785610ac6138c51bc0070f5928d600386d4946700fc49c4a318b16163c2b0856309c628be00387da945b0aec22085b09457072c4194a2982d624a2513c12d12ba26b61d186011359289612485169447145c4c686d294430e3c2fb8334943f05ac4b64a1d8496145a509c4bf08f125064a080de924305ac0dc47e7883e))) (q (q (ReplayFast.packedGroup 6 0x2e3645d8827064205c44b84b8b82222e2603186e2970f093c5c2c13305e52e0e276859a970300fc1a24b7f871a0e4422a4b7d860e0c0c1e14b7b871a0e4c2864b5588ca2d525bcc17f0dc12c9656c8b2511352dde01d80de89d713ac2424169806e05a25bac1330b9d2dce01b817103712dc60dc8143036d06c60d880dc96df06640db461f95f2187c267866296db133c260847506ae17441d880a9078d2dae28784e909792da63ff8007000a00225b3c4410b392d9609b82ec96c70b045b0c25105d528be3fb8a2e947b158c2b0873d000a28f25afc5610ac6098a123c24703712d762b0856314d9298e531878096b713845364b59849209443c04b578f321a025aac15f08f12d4e06287ac96a303dc0674a3d8e7a15842b18a3c951b145c54683a70bdd2d3e09882ec969b19841754b4b818a1b8a5a4c2c113592d1e2b180f4968b102c22b4b43805e03725a0c279052d2cfe1c683930a290dc61b8836f07952cf62ee80d8967725d4302865f05d92ce618783110a752cde120821d044206cc23a850e966b090428a8517043e11d40d94b338bba25d2598c38d0722116a597c8010b721f0a596c3a1082a1152595c5dd14f12ca630c8198932b09e414b899505292c9e15d8a84964b0c1c18183c69647049415f82ec9643049406c4b11875e102c22185f4822f045408b859c95e30e4c1c8859895a70c1c18486dc951f156c2238af0951b145c28783a1151929f62ad82c709ea166a30fcaf908fe0c7c331425b84b6187c3bc4a658ee62c4234ac6950e092136062818705391a2605d8adc8c3f1d9c56987650eea1cac30f8a6515a61d9413c898f0ede1dd43958b07026e1a2230fc2790ece16f42db861f0ede16f43b485b70ef604dc13c8689909a1c4434485270a560e8c16081370ed61c443b88319151e2c7c38587030e121984328882711761aa4177891712ca11dc22d8255048612ac53e4a8f8632149c160855b0ed61dc414a815b08f62a3c35b468987460b0418c83c70d121a4c347882710f6198433b86a3163e0bbc1a0845b04aa090c58ec4471441187e3b3877b0ab61da43b5877106762a243bb8b1f09e214f423087030e0e22ec3608485090e0ccc0c8866f0cd60a7c30f82e3041a065c0a481430d0e11e457c83af1637133c3404ad38eea2b4c3954b11800a001c3654ad381762c443b48b1b15a62c743b74ad396221da43b8833b15a52c7e1608aa695a702ec423881f0cb219144168647109209bc09b8ad313760bb412a8243057e215c008817712e12c7605d8847103e196432386a9026e0e8c56e82ed08b61dec2418a2c963716dc568877a962316f4588823905fd2c4613785bd0a8e1dcc1aa876307da1dbc1d180bb14a61b6c3248175051d294e268851684b7096c5294af585da2a8632d860101b9294e3dc8a5315e92a1e12881371541294e4038a870e86294c5888546962b2abc28a4b1192ae0fb45884a878e862a1c40785bb0f9609e44268251026e0bcc32d898d04f225140c8895703652a1e54382490f1e2c544514b198746260258bc78f162b061c589c17f00112a1e3a18a530e86255c5438b118fe200fc18c83a3068e19cc41388bb14fd2c3e14b8b0b8296009c0044a878ab61ff43f0872507da152424e880b09e214f42308b0b0322121c35e88390d8222ec367870715f211e428a8a870b32133c1d382c714f52c2e1f68549093a202c2308279053e0aec54388a3052e1c0c01388bb001211e40bf84d10f1d2a1e5538a8695eb1ee440387a515ea1d0c5878a0d04de02ec32386450c0a176453c89b502de2c2c01f89e10fe2065452b880a95eb1d0c40387a501761ee457a880f0b761f2c54ec25115392bd63dc87a50e86201c57a8b0f8482094c585c26f01761ff43f0872502de0a3432386450c0a21244168af712e22be418f835715ae174a57ac7b90f4a1d0c403826f01761ff43f0872502de2c2c14684cf0c8e212457b8af4950f0fb4543880a961b000c0694b0b82de0a344f086470c8a212441686c715ee25c457c84790a1e0c7c340846108ca13d4584c61b03312c0e581828a960f120c2c54b0589e214f42cc4b038c8e2c060968aca95ff2b341464afd81a6044257dc45b0a16167a57cc4c108c611e257ac28d0c8e181453c86450d8e18fc43d89e115e60d5c57a80d895ef0ebc20583c495eb049c2e9821d09ea1454229859e95e713b4260850e95e30b242ce4aef889616b2576c6a90c51220e278888295cb018442245db90fe143a12dc25b0f6a1cfc2ed87a104de2b942a287a114621e2c0b3824909a20a2432285d9105a29dc23c87ed08c212744024aeb915e0a22517c005145d2ba615d84e90b5d2b9e059812b15a52b962de87c704a204dc1798659103e1a460b7882a8bb71ed439f86911462176a497c92f06451a462de85b70f8e202409b82c104a20bc432b865b10f618044c68aa7100a2a243f6803f1571096e12d869095c711ec35c86b70c922124146852b12a52b5e09380d8895307e40fa805703a619f42f343558d6a0bfa12dc4a915ae0d5405d825b02de0a443238645109220b4571824914fe2b6e56d854695c712a405d835502de0a4432286c70bb215140b781b30322163c2c584bf0a5e143c274898f094a126c1f2854695c30aec5534a6b8cce17aa131c7c514d5096e1aa80bb0b1e298c2c58a3909c2) (ReplayFast.packedGroup 6 0x226a623c67b0146234a5f9ca7b14420c5c1a0445384a21eec2cf84530f5e317c62386da88a7111c12887170f620cec24e87b70a7a118422985150d9e1b6c41c86610bee04e4178445384a20e9c2298bf30bed31c6128870b188f19846234c6f8d0200f4335833512713196267889a985f1c0c3848707117619e4363847b068e14540ad8035047206f2527c4690a7528e621483d68e0b15642cc46bf8bee156435f87050b3127be1d38a4e92bb02cc4ae49a582de24a248cc731134a1d9c47487a913de092c3bf891917ea1e4a48cc547185e23a43d4813718ca1ebc1d189ef04961dfc18c89190d4611742048a3893df27bc3984c6d893e15124f7cc650f5e0e8c4d2876711d21ea409b8c6d05e6197c354845d081231bc25f85871052151424f89ef0a2931be47487a918ca1ebc1d181370a2e31b64748c190f5131ae620851498d316b42d784410576116c633c88d05e131964d2876718c7128c4b74c6182ea237a62fc3a30a293176457828a98b713442874c59826e1cc262bc5630852162a62ac3ef0c2d30de51c877e934b26943984c11904e0f124d2c8e90f52094409b8c1911d21ea409b8c55097e094438b87ab0f6230442c78589186e1ed420484830e9a02d44c587af0a8a12743db84f10a7a2694230851508ae0e9c22385f715961b0a62ac8e90f5231543988c5112de1eba62ac73111d21ea4128813718a21ebc24e87b708c2306428784e909e21eec41485af0576311432c88bb18a711e40ad816f11461e4a628c13704a2313e1d1803f189b145c625c6db1893177406e4c478e62311609b82f098831aec242498185b21402474c7310b7a23a43b3889913021ed261bc7b30b1e16242168435186d2606620899309461ebc1d185bd0f6623043a6812d08322602460cc4313b6230417c4c438276099417f4c41814602ec5a0879291d316f42a383ed07d61ebc3da88e9017631043c948e993161d3418c88e90f26228c5a9815b117e1dfa620c03f0b7a028c14b829d0a6609f40ad83190b121eb425f818708fe1dfc35c862b14e530fe2848478987b0c6461c4c3b82ea0a4261cc0bb11d12fae0958beb078930de2b08a36986b032c3d64c338882300a610c419074604c46104c118b12163c2b08c10986304dc128803f0746037c30186010d8e196c352851505e2165c22d4c2f87d61ed2616c1550a9206fc0e183ef0126012a615c029062130463d98429182130a612881371496291c15d84e909e21eec2418c278b6e16ba612c15b1141308e0c2817d0f59308622e8aaf0a2d307e2db8546983b19dc3534c1b84a229da60ccc0705e5305e2de8546982b0fac1ec4837906e0bca609c5610a7530462178a36981f04a41764c0d8946152242dc85b0515302e1778c098a2e301e363865c980b20fc2bb4b7996f21e02601c3eb10bd3006334833297ff0c644b288cb08fd250605b88df05e6003c4a04bf984562fe25fec17705192fee0048a01850628025fcc15303d12fde0c0893097eb06044514919903e209c48c4bf385e21b0432e4bf184f20a7a571c8a30f4923a60b78ae30a52149c474828c97df057c5b64ae382de2b8a2fbc487090a06542fb49a5883202d435086a31072209c45d83cb15522bdc1d889a497db106409680b517da1de42518b190fe12fb64c587f1093a202c09680b517da2fac5544bed88c21ff43f087250a3a0ebc1d88acb0d861adc4d2847b08ee05c40af84cf098220924d2c46106420c7c4d283330cd217140af861e934b12242428193134917de2fb833297d72cf43494be987aa0f5c014832a8deb1bd41be87d6816300dc05880de974313245d04be785020c2a5f2c8910afd2ece1d1803f099a2ecc18c852108ee299c1a34be38b322f8643f850c975f16ec3dd854f082e2ebc5efcbb30f5d2ebe2a7849d0f6e133423085750de21bdc37c88390d661b1c5d7847897bb248c442850e970f13340b7818f0c8a207c41186c70cb21bdc5c34bdb8c021a925ecc25105e62f5e32c883d099a15fa5a9c27911460a5c0bf8b5297ab09e414b88a302fe2e725e9cbc709b62f4641686f90aed2f3e2bb88850a192f36266816f179715dc4258288974f13345d34bc987962bdc18a889a978f136c55d4bc5863211dc29383c297870ebc2088ba3974615e25e0c4d5049221e2453c8a708a92efe3ae80c50dad2ef606286aa974b105c5d2857497770e341c78b3f15020d125dcc6770d1d21c61288870976f0e9c09a889e8243038c09080fc913b145c28783a7074222725d4c41717512ece266803f06322eca58ec3a30aea1bdc37c86fb0cea1b1c35489390a2e143422a824104a613c458e4bb58b7615125d8c4170aea1bdc34686b317612ece20b83a30aea0d1c33a86f696f309e44518297004e2de25d8c27911460a5c0ad80a308f2149c4d14baf89e214f428781ad090d2eb616b85bb05f52eae3cd849d0f45210620b88409753155409b8251112215e25d3c55504a224d25d2c6f70d1a0f2a5d1c6f70d1a0f0a5d0c46315752e7e03186de82270afc08982ec973b03143ed468784ea1194343411382260a925cdc46308ed2e6634084650b8d2e5e38787511135280e29583b114052e561228abc847f08fc16182ea97271a043358332972318bc2f74b8f88d6069424a4b8784a2143c5c385770afe0bcc17585510aa6108409282211135)) (q (ReplayFast.packedGroup 6 0x1bea38bc7170f561ed23d6c3cb17720d1a38bc1490f72227c3d485bb0f76153c1f58549175e1ebc1d18717093e1edc19c84cd09e214f442f89050882220238bc89f0f5216ec3dd83eb0a922ebc3d781490e621d9c01f87670f5e0ed43dc87bb0a9e1c5c25284cd163a102420f83d507ae1d34063832b17ce1eb41ae835f08d615c429d4baf82921ee42a787170f62266c24e87670f6e133423084f10a7a314c35786b310f61b4c5074a4598221a8a3d5c1490f72227c3d484170b761eec2a787310e2e1eac3d885790df21bec36386a9176e29143b38baf13361ebc1d1845d08aa049c221887909a6130c44d84f50a292f7e2668878975f1cc444f87a902921ee420b85bb0f76153c2bc8a450ece1be436386f70d661bc441c8239099a2ebc3db8461130e253c482847706621ebc1ce831307da128c1a64baf82921ee4266849f034215240df83ed02b625343d74a4582921ee42dd87bb0a9e2ebc2a483ed17bd28461458a110521227e52281490f721cc426681370a920fb41f587af0f6a0e8c20b889f173722242bf4a4582921ee43988541026e29143db8b9b0ece09441798659117613342308c5297371edc0a487b909461ebc19c84cd08c22e6c3da885f076a110440c86a3117620f423b857f062610241ea4b9b899a0e8c4a7889f0d521ada58dc4cd16352d4e278853d099a166458dc8ef124529160a487b9093a127c3d78767074613341288a4510f12c562ba888908a929160a487b9099a14842a787bb0b761ea412885170da222ec41e8479178e15fc0b7877f083e1e4c5a9874c930f14f4278898692d722840ad84791233175c2bf48e9899a248a44bc4170afd22362308bd291071ad417c48198746116a35fcc5d16c9142e28589ef0aae166a2f3c88d08b516860c082948a5b17b42f3805688cb0ed460183d707aa1134014835d06550fc61788c070a250c761f284968293246418e854111d21ea42db87bb029231641f883a31581114e2ab8c7287e3116c35686a50cc219d41f884e909e21edc22981a112d61d9a229c49906620fb43d7834107d60c643da43f188b61ab435386c70bba1a8441c8515047209443b383f1006a037439843f1838a06440d085a10f6d052618e83ed07d61ebc3da83190f621eac38b89190b6e1eec18e83ed0f5e0fac3da88e90f521cc409b854107e2114c1d18443088e11946148767029219dc41686c7068e145401a82390486071c2f7815b0c3d052629e83a3026e1c5c3d587b10cba1a9c314845d0b9e17bc20a861b0cc6155c2338149090e20e436786be8293180c0cb81490a5a0ef406c48158682121441c867088cb1ec43d5871708a60e8c22384650cba1a9c22e84150c52288453d83410cea1b4c35fc4c10a1918a6161824305e1119633b86c7068214541218a2088a70e8c22384f109ea13b45108a7b082a0c5422e8c1d06810fc61d1813704aa00ec1f885150b2e0c6440a43f18db61b4c36c85dd0cea1aa452280de863b23a43d489190b6e1eec38b87ab0f6215241f8831d0f5e127425187b70ece13c412884530886119409c83a7183214522c9c4c116351196128853d09e2118416182c5158617dc335883906661b3c6358af313dd114e47487a9123216dc2a4831d0f5e128c3b382510f7612743db853d09e211841f882c3058a1c5c3d587b108ca114c2c989ef0aae130444145938a7a1afa229c8e90f52246423282510b6e1eec16182c50e2e1eac3d8851508a61b442cc88bb0aae15646328c5288cb0e9c58a431d87e224642db88e90f5215243dd83a310321edc24f876704a2164c18e8139007a116c35686a50d4e18ac33a86c703720d1c23a8516863b24642db87bb11d21ea42a483f110321edc24f87670b260e8c18e86a318e90c7647487a9123216dc3dd871707e21ec4561854910321edc24f87670b2609441d182c3103e22ec5cd851709a21dfc232831d08b611ce44b86ac863b23a43d4854910321edc24f87670e2e1eac098874d16a61e4c0b7847b05120c743cc44658c3619ac232847108e606640d986290cf20cd41a04b9b91d21ea448c85b70f760fc42a488190f6e127c3b38593074631da2c9c25105860b1438b87ab0f62164c2cb8c5f0d9e1b6c36886d30cc222ec33a8b9b02720bca5cdc3a30bde2fcc3178463174213042578b5503ad206619d89190b6e1eec47487a907e20b0c15d87b30e2e1eac3d8848109e214f419c8c790882300c1f387b50a721cc414f8c2903221d9c0cf80771032118418c807914f6121c26086bd11762e6a63cc53d09e20e8c16182c50e2e1eac3d884530b32155c2ac8b151032226a63bc6d90d5231d662c845a962b04e412a8b1508b5114e38487070d521b1c22d82e70a290fc648c85b711d21ea42a487bb0e2e1eac3d883f10ece127c25187b706721ebc278853d08c20e8c22982550486206463787090e0e1aa436086c7090e14340c884c1185e29ec189831908aa1ed42048c71876a0f52637c4f1150a167c2ab8a7a90330e8c23084cf062e241445e847688a71ebc1d184f10a2a1b3c36d86d110f619844138a850b3e0bc4291844108a2300c40c43f191d21ea448c82510b6e15243dd87170f561ec4638845309e213d427687b7093a1ebc1d18c7505e2196c32e865f0cea1b1c354851708ba116c26783f1088e31bc5f94c7591d231643d44c738ab2) (ReplayFast.packedGroup 6 0xebc1d885d109d506a60a981a889d719bc1ab833309d52fae2118bea8c4f189c1444d4994a203726a3c1e105713516537858a9a8713842c44ce5847233926a0c803000e1b32566cacd141934fe45c8cef0d99244e26689129a7b0b4415c814d03d134ee499858c9a7312bc3574d378176331e18c83c689430b3c2504be197c2167a5c9c9b10a1d128613f829e808f275c0d084a1008e22ca29bc4431725011e29b81a10942011a658c4d1047a143a5f9c5bd11312a2e1d1854f099a15d458a86f70df21bec22386750d8e1aa4286845d09da13d409a8bf2918f12fc4ac446586760fac1da846515160f52232c3eb08c909760b28cb0803f231c0cf825d198e007c0df4d3589a225b445e8904998f01c402588c68387331c02581c285b709fc0cf82db053d34ce06386de98570f5461583d69a631b4c33a8347063234be1f587a09a5b10d42c74d2b853e14e41f3496d82ea25b2694c5bd1181349e43583b507d6127c19c8d2598062ac41ae83fb17d133ee5538c2f88c21c1c61786c119f5348e17c82fb04ba213a690c12d0832221c4a8c0b512a1347e20c845c91df23bc5534d1d8882229a58ecb1d0a910e961d2813908b9346e1f5873e9a33314c3d74d178a9e1662475c04b11d50b6617f82f905b2213a3d6c31907461eb268ac55f0b6216b411a850109621622689c1850011344609b83a31815257e268817512be24a2687c5190aed343606586e2988331042864d0b91321cfa684cd090a720a62684c17d030a0c3a5cdc41f02622e6a4e8c827107a2742683c3b512330f641eb83130812246423b4d0587b20f5c1be832a9a070e8c6814ab78a422ada681c12d083e2e6e5cd845c84d306fc66382689a0313345e88cce99ff06fc00f81c499af09840218183038d1a0e1408682808f0a7c0e2804713b5227e0d08495113e0a7a4e7c27f059e0a7c0cf89cf19ad33f629e84f1099a33d428782bb0d9e0a7c41c8cfb8322285a67cc4cd082e143c442c8850ae913e629e82c309f2166a67bc3e50a910e561bd8394948b04c420c8a4499eb153c2668ac099e70a74678c17d030a1b8a45cc27d117133be0628ce899db13345ee4ceb97aa1e2a674c1850539339e204858a99cb00d40e34ce386fe0cba670ccdf049629bc3e54cdf8f1e16dc3c84cdd8f8e092c3c54cdb8f92092c3c64cb9899a333c35b86b310921bdc65c4cd9899a32046674cd7909e0bda66ac17b0dbd334e3e385bd100d33462db8544999f13344944ccd888e1672522ca4508ad3326266854f1991332e29e8a18999315d4419c53d09e21f563788839142d15ee12a80fd0af603a43ea42e7860e0c0c1e4420f82720b9c1518145041e20ca1a4c4950692126a47bc8f70521331e0df80930385331607982b8998702fc059873e997f31b40d08cbe946b153c4de490d893e152458e8c6d146a24340d08cc1863a32fe29b8469053e169c2814b1d83420f9458e4cbd863214543688827117625c251ac49f0a920f940d0849f13ba2c7424b852f0a6e11ac14f8b39046a010c03b47598eb228d25b3c49f0a91101e1d6852316ce101a65dc5650ade2da265cc9a10ae932de0b78273014e0a3265ac3c71967149c23b4cb188ea2db41d783c687671a041d985570db932be204845c995b0e8c22a4b9988c62e624b3c0b312cd32ae4d488da98f70a4414480ab017a149413889090b8e15dc209842518f532a60ba84db051214942bb4ca788861152503c3d507ae0c4c0518a0708f517062e08665064523361eb83d501460c4c4668290994b084c22e8457011604742e74ca3842a08442434ca182ca05dc3cc85c5193f02ac1454c9d8512326e294847a993305942e34c9782de11fa64ac3370931324e16b88e185f6238417c498187f60ffc4c085ac992308e40e248b7876a22da647c551099615da646c49f09460ce2282c69b089112de132825d0b7623b417d8505096d32062eb892291af20f4413841711ae268a3eac4d30fa9313609a8253189931fe363860298f304dc628c41708ad22962ce88a508ad176e2ed859a986b02a405c85c4984b145c540834695832a1427885da94cf20f4311488188ee299c1a047af8af215dc1bc840d0d011dfe41383c28e2f16ec2a3448f814630920a4c7170a8e2b043d78c7f0f261c5c2a2827902921ee419d84a511021ea424787310f5e1d9c63f879302921ee41d18bb30f6a2f043bf8b41114605fc61a448f8a9a153c3dd82d711a2123c14f488191021cc43d78c510ecd22060a484cd0f712076124881c8f5f31fc3c9871718da1edc2a284a30f5e05243dc84cd19021ed44a786b710920c644408c7899170a4414480b70f3132262f785cf0b8a321e3cc80a70515321645d8a0994120a22641c4cd134931fe63f87b519031c5c44c48838276276c441481d903a15fa63fc73102921ee463ec417137f02ec4df86fd0dee192434688c4937f02ec484857914b6148c4df4c7b898e1a0263cc1490f72105c1e54c7785ae0f8c2d84c75899a11e2489c16f08fe244c5e84c7382de0a42635c16f036531962518c2898a7130c6294c5984861f5444d8c538aa215da614c3ef0a91308e27a84ed1135222e4458578983319241444889911215e2608c03503892ee61d18904975f060c031820b040612d40f64b1d893e126244fc5a7046a0b8a440cc23014622823d5c5791596)))) (q (q (q (ReplayFast.packedGroup 6 0x1f64303840d0bb602dc05385d10b8e0d5c3188af908c6075c69c45db8bb60e8c4ad8c7f0a19181e3fa87210fb2120454585db94761fb224ac0bb082e15d437e86f70c921a344cf432d897e1284459832d07121dfc3e3438983be362415d8a010a9a15dc5e686f70a521acc6c0432d8f2a1e843cd894d0d7218ac60d872e812f041c00188fb03be1bd40bf817b02a2056c049820704721ad43c184cd07121e843d3854f092a089c135809711661e8426680030f360cb44a680070d6615b43698b6a892b077c3c18239090205ec0bf815b13ea0cbc5c7849d17562724380438983be1e0c0ad8151040e133411c817b0ae60e241978b8f093a12546c482bb140215342bb8bcd0b4f1bdc29486b308f112563e387c1063225e21c4c783099a15b44fa84bd057613a46c5850f0a9e1b442ed88bb13a50cb63d084cd065a1e6c1c4894d04531024303409383be1bd411482030296128400188fb01260df40ef86f50452080c0bf87a513961de425f87cb04a2125440587830c42203a24ac5a7000623ec049837d03be1bd4114820302fe1e940a8814b13961de4083880705061e0c48e8495093a353a310cd671349169e37a8107000623ec049837d03be08a4101817f1396201c25f87790f4a15ac3e585bf0e8630f43f880bb12ea295c2ff880b11762692114c00311f61bd4049837d097e08046c7823915c6077c141816f045206cc6c881910d660564369846b10161e0c439880e845305bc31188bb134a11e4405845f1b19024e08381df0dea0824103815b02fe05ec11c86b50126201c39287fd0fc21e943bc87cb0b4e202c1148783101e13c46cb82bb140214c42a68743017630f43f883ed1b3218844fec83910f6261c582833113f9366629e846103722dcc01c8ac71585365e0ef86f5040e08e435a87cb1b2e195c1754d978dea077c104800311f605ec3bc8783101e14f427887e10e4a054441c887b142e2a142cf81950a9a155c48384bd00f2001c1b68a7a845308a46cac7830971169e37a81df041205440a585a7116712744594d938ada15ac28145a781261bd40ef820902f61de40bf87a5020e353c403432f8452140a049c1df0dea081c35a820902f605fc0a88107000623ec14185650566089c1358093012e169c3ca87690f8e16242c685b7086a0cbc00384bd097228ec3bfc733187a1f022d3c1df0dea081c2b2820905060acc4648107000605fc57e81df0dea081c35a8565041205ec14182b3044e09ac04b8093057608e40bf815102b6041c00188fb0282102421a832f000e129c25e84e90b12169c25c853b075a28ec3bf87a70ef620243a28c3d0fe51dfe3bf872b0ede1d943ba83a3017632f23bfc77f0e5e1e6c52587a08eff364c39f873918be0c643bf86d094770fb451d4d93988a195c32c865b0cba21ec40f8827131a1b1c2cf8cb703722dcc59f850f088600bc2678d6b0fb220926c8c1b308f2064422f81589b1f360c3bc4d8d834a05626c5c7cd1b132d843798658838306740e04d87847236162788cec9b0727c44e54d81840e080c25f815b08f135fe6be87cd1aee1e9a6bec54f150a1c0c45d8cce9af71de43bd8cd90eed35e63bd8cf50eed35de5b086591176320a503c2510ec9244e1d18bde8e031cbc3cd8a770ec9041e1da83eb020d1bd600188fb00ca0174003856d120d0df627184e1000d041e00188fb0506041c0d1800708da15b429d42ad950a1e8a083c6f503be000c47d8d05055a0f5421881070e02001a156c1df0506000c195837f06fa0e042e1820702a2232408682ad0a751bd60ef800311f628043e885650dea10c403280a301920f54189837f0b86081c0ad817b04721ad44bc89130ef21d0c3f887a51836188c40f88bb140d244e48987651aea20bc14849139aee244c3974d779aee188c60d89130f3535de45d8d75899a11fa4bcc7330f821f2c3b484cd12f229da0d1c32508620f520a9c14b02a6068c3ef80769ae702cc09588de9ae316dc2af8d6f8b120e0c2c540698216043c04680689213207c41e8909051535b613d829697fb02f43cc48fb81e215bc0ff88fa84bb02ec5fe825d051935ae05d83c4971b02e45c64a71815229c26b4c253048229ea283c5590886166428384548edb0b4c3b64d6789e22ad26b2c319117d358e078810c9187136c0b588c29ac3018c1054d5f8b3a08842cc4d5d904e267a380c56d0e01356e0ee82029ab315bc6abc0f1056927fe25a89fe89b3153c62989230af21364206889a9aab19845b2457196720d9c1b285709aa705b40ae85c69aa322e46778008939325a44a641c1850611ac0bd89c8812302440e04d4f8fe230f43a14d4d81e2043a62cc0f10f7d15ee2aa857a8a170e342854c4d807231325f5c0b517d530b60018c2c94070ebc50148bf82d622fa4c0c569130114de1828536963b127c58e4a0f95e2283a5e4c25518b10b9e1738bc8989b0e9c626489d967e2272652cb31194930b60a88c2c9407148c50144078a3a101a549c391152526061b4898098470e4c61149ef871a27ba53dc39114f514de1c88536985714d461545c1860617025d7c003175d2e5e3ab8b9684b706ac12d47e38e221f8a3e8c2830fa12f0e2a98bc2962315645884a21806628825cec0c9173928de3d98a36997715b465d46e987021ba26a5c2eb05e60af409c85ce9a83200c0028d4089d7) (ReplayFast.packedGroup 6 0x200c2de87ff0a9e0e5c1cd8789049233f45e98bc10ff6117c1d188730925262e013815b072e0e6c0c58d010296054456f4979829612821c2c73d0a8e0fb41ac836106c606ac4bc879f0a8a151c4e98759072e0e643f5898b0709274e1cb839b1682228c062869d0296054424d89c987da12924bdc3191745242e485857492f3151c1cb839918061fdc39e83ed187a1faa495c7af014e354a487c86314ba0baa481c4d7041923ee603851491b735cc39e48c9899e0d5a439c49d0fd51a1609686848fa30e5c1cc838518fa1cf23bfc16705211bd609c85d28dd7060c6b0462180e61a74375817b0409181e0648b40897b047c06c44b99176253a1efc8a3030e05fc34e438785820bb21c2cc030fed08261b0836307320d641cd85550a9e082451b426b921e11e2113c1850d390836122816703e90826495880283870e5c1cc8c02833b20bc415415982de243c4d24155886a10b4003410580760d1a048c409086635ac3fb406985060674135856500d202441ac83630f8a16f42c4858b09ce077c12f82b9020a0bfa048c09102aa0f7c3e64155917202443ca87bd0f861c6404187810f9213c4104868300f20aec4b6832d1a6a1abc11e887b041902462de822680d309ac0ce83850b22159445c8283012216342048433086a0564034846d03ce12f40aa82b282b31e7c3fb899b0e7a1fac09b80bb1631024625f80910ff6056421985850fee151425186f50fd505662b2858b06b20d8c1c3839707320a0c001819b09ce077c0ac853507ce266c2a081c2870f05ec2734155846a12e2048c083117212fc048899b0c0d0246048806905061594236886e8123020c2b288b9050635bc21a858d097e0e1c1bf86210a7605540a88157056602441ea85411859024617286070006128c0698111027e232404846219172266c1da860785ca181c2788621049633743c286f5929e1acc3698bb88c43143c36888bb0c420cb43c5894f0f0918863d0894f0f35181e3c687a319b620143f78175129a176e1d1890280d3020c2b288b90506000c00380f1085a0ae4034815710ce034a1c2c26b0aca0e24041838487bf15941c482830b6e35c42c4858b085a001c23684b1072b14ec2d683df0a8d0e261cd8399100616dc2d6438584d615940ce8385101a16dc6b8858909ce079c3c14385833622e4141829f05760b743d38791049625b45a686b8865b1344196426b870a09ac3e54385833a202c45c87a50ffe020c3c7828305ca066c14f82dd0f96092c268880f09e20cb655a896c84d71ffc4e74227988623d4691420d874231ba104c2db00ed075e2df8c6c8383253435986d3074614320cec46b033a127c67b8496836f105c5f240d585d620fc46d4097893a2852041c09700930eac04981df0f061bd4024835f09fe089c106823903ae0aec500854d1b06041c1508385036e09ac20481c1065a04542bc86fd0df2192431586c7052206e40d98b3f01aa00bc041821d059a33643a041b783be000c37a87831b060124106810706be13fc11381d705762804297828302b608240db8383012a2bf21c2c77b1b0e1dda135c2390ae635ec00180d30382047c08841c184d60702196c7a30f4e1334168cd67125109ae1798659107a17520e0c7c90f9a07043ca420d83be1bd402481d7057628042a6835f0f0613fc1138d83012615cc0838203070a056c0bf8d7b161a044408f81df040605fc0ad8207097e08343e38795092a1cca106c1df040605fc0ad8207097e09445f2841707121e820ebc6f503be360c3c1804906be024c27f82270756075c26682d083af056c101823903ae083413542d18ae635ec6c482d0844f0b3c11342d19afe1f22113c1df0dea1ad4101817f029601241c28107000608dc4278afc83af08e46bc41c1899a1882024c00311f6077c37a80070fa211b42b68049040e12f411380971b29012637a81df000623ec6c187d10576024c14181d703821da435a876d0092080c3bd877702b635f20e0c6f503be07040bf82030d6a0a0c0ef800311f6001c23681c102fe056437a82030472075c04982830f0606943e68cfd0f91070637a81df03ae0704135c15b04061ad40b787948383075c00188fb0fa20aec04981df04d6025c0e087c884d7000c47d82cf0fa1075e00188fb0dea360c3e8809303ae025c2b981df04d6056c3c18d7a84d70aec0ef820304721e0c6bc41d78126000c47d84bf03be1f4415d8251012e075c3c188a31b1208361008d7719ea1e9a100c16f0f45075e00188fb012612fc3e882bb02b636220e0c7831afd06de1018159044a09aa06dc03f036e25ec06d41538c8a208c41686f7126d025e23581a51166077c0a9828308d606940ac8201020e056c3c181c10126025c26681d682a7024c08386f502a607040ef8783050611ac0d2815902b605fc10384bf065a075e3ba877b0ede32044a6415388d606944594049820e1bd40ef800311f61ad4101817f00920b3c3e880d3070a0442024c00311f6077c35a81c10dea080c0bf8107040e338c0a982830eda024c1508141023e213c09d839500920834168823714021f44274854d06da080c0ad8207097e075c3ba8765092a1caa0ebc20302b6081c25f81ef03ae1c343a2873f0e6a105c67c85750de21bdc43d86b315f236046b4851b0b31075e0eb87a1176628ec3cd41d7892a202424a87f50e42)) (q (ReplayFast.packedGroup 6 0x1de41f587750d3b02ec33bc41711e1070e34287c5093e0fac4c9851d0a3e070c05d83ed163a13a418e81490d3a1f0418c83a31a6e1a4c34786490cee1b1c14683470a2a056c672469d8176147c16086be863b068458e849f05b632fc18e41c3893e06843fa87210fb21f1c1f68b1d026e1fb427483a303861ab436d88190a2a143422184470486095426784c11135070e33081c3070e1a723e2c3590d0a0fb43b783eb0eea147428d83a30f8a1da42de8d37063234843478747105a11dc25f88c71a5a1624216856114c91f161ac813710061a2420487c50ecd233e12588b391c6296a454cc7d10151fee48589a28d0b14f43fd8685100a02ec1ac87770a3a146c2a3899b0fde0c6469b86930d1e1774416897508ee1f2426685bd101520c628e851b0eea1dbc3bc84cd1a6e0c644d347fb86b21a1428e851916ce1dd43fd840910061da42a385bd15121de44bd876e900714746b586930bba25da3fdc35916ce1a143ba80bb0a3a146c2a48465093a34dc18c868f105a11dc25f84cd0ef225643e2876915a21d9a3e2c76f0aca147428d8d3706321a3c41689b108ed1a16342853d06b20ed42c8860b06761f1419c8c0307f62ac23e2cb670a7a0d64305868508120d6429e851f0ee21dac3888a8b0ef210cc3a380b316051a162c8853d06b2182c19d86851a4e1dda342c53d06b222dc1da83d500521644305833b06560d745588be706620c4c051851b10d6127c246853b07460d04440867b099a19243bc8565108e1d9a305c60b0eee31943f7460b90d6119624f849d0edd0e6e1f583b50a36147c45b83d501460c4c46743598c160d6428d851902de1ecc26680a308f208a611488b686b3182c1c4853d0ff6200c01f846507461f141f5851f0a8e16f40b786850fc20ed420483a30776164428d839b04122ac42538331146619ec33986750c5622ec3528a7708f611541298241062e0d623e2c51f07d622dc63880a306260d1c3e2867a88cb16441c4860b0a7a1fec40183a30a3e1f2c0b7846508661d3c059812d15fd119628f8465188e22da3fdc7fb0f91200e3ff849d18511ffe3e08bf30fe11fee5f9880a8c1714f43fd860b100a02ec61e87b30fde2644405460b8c161f643fa83890a7a2a243f6803f074605bc1b0880719a61ffc33d86ad0d7224e41a387d315f20cd418b878b0cd228c43318409194d1ffe0b7851f18311ece28d851f02de1334418828c8c1702ec28f87b30ff614743238645109220b46b58409151212f42de851b02de182c23c47fb871214f43e487c7187a2a243e047f7877231623f5c0bb082e270225ec16f0a3a147c05d8c3d051a1fc432388491345096e25e825a8fa7146c2688aba8f8b19243d9c16f05191ad600d86b48f3f0fac2df85428f131a4c3248a5a8e7b25a460d469d84fe0522313c1911165188628f8627037112e628f80b318ba21c21cdc369085208221ccc02917cd0e260b78388872f22dc4024389826e09441b1c51f15d60bca1b0c5190a3e2f321acc443088e29ec5cb872508661c82104c8070ebe10c42158b68838f10cc214842f0eb1070e2ee8661053e0aec06e82f1006a3242048c4a311321fbc69b88048037006c1c4853d0fa5006e1cb839918061fdc1c480910736006c58e87fb13361fac27884bf00eb0e8c039c50d09721b4200dc803071208243e287d309e2070c3ff809113361fac1d1873d026e0e24039801b0472145447d86d911521aa4657858c80e70e8c09b809100ea0d8c3c4824b11f60aec45482c10d061ecc0f4827f0565006e1cc83970122266c39e8c03071216441b0807306b22ac42a0801b11d61a7200dc0910306071c00d820a86b304dc3fb81c30ffe02441b083590a7214c42d0879f0d121ecc2c686210dd610e247dc8fb05e1200e048880318da1fea401c09113361fac1d183970732300c3fb838909e208243e281c30ffe02441ac8319185e2c7c3d98cbb0b1108261c481c30ffe02442de8c6d0ff6266c3f583a310060aec4e18789041234d43cf480390061ecc1c481c30ffe16f40488c6d0ff613c41cb839918061fdc18c83a319f5262e12a82430982133c53d480383861ffc04881bb8b7a1284167899303760be21c4c1c30ffe200c2af838891b7186c56148a983861ffc2af856510060b043d947d182ca32223b9c4ed0bf5185609c825505e5089e00788568413228c048817d044d05e6000861502f1024604887728387082426685770dee1acc04887730fa21fec230847703861fdc18c899b0fd521ce1218c888fa71fec3e8c0910ee6068424f89dc8a6b134c2bf43df9a7a0ad21c5cbfd05210e166a98799015e0a2a048c3df0f3e0e1404887c50b7a1f443ff40918e7a0e5c1cc8c030fee0e141ef879f0fa6200c05d838b06c20e6c1728251026e30c42df86890fd605241f68565156214d41d68975012e17fc30187fb104e1b1c278809117251f4e2db8c7d0ffd1c7e2b2858c88e704dc12884731031169e0c884a087170f7c3cf835906c20d8c3ac88730ffe1f4c38f838b02de13340a98c7b0b4e0a22439c35906c20d8c3ac83df0f3e0e142de87c504a205bc46d4493858222a455343df83560f7c24987ff04f2228c104898b052d124e1c285b707be124c0d5836306b2139c03a827911460a5c013818b029a052c14f82e30aca0ae450d858c89270f7c13c83850b76) (ReplayFast.packedGroup 6 0x27cc12882890c8a208c54486c70cb61ce462f859516c124ae3a2853d0e8123c61da89d691bb29ac19148d18b72157c34b47d18fa20a22459c1c9040508261dd81c704111f1601d80dc87d303c43e241a3876a0fa40d1488388122612430c42f08523502418c007000a1b5a401c5b911291fee28d8802864f0f74193830a865310c419447eb82a60a2230ec61d033112f62b584bc8b67001c35544bd84fe14ea25ccc490df90d8e20b87fa845314642ea401f897a12e41b182290a8e226400f892b04670b5c63b85330ace0a7c1f185b30466140200fc01f101e1fac40444bd906212f4114801f10521a5a418c229003e20a41b188990f8e02ec67389c0897b08a400f88290972151c44c83ed0fe6219425e469d85ae2eb417c80950d2e14cc14f822500ed1a5e64988d08cef220c1aa44bd803e147425e466d8fe6128c3bd44bd901a20244a788cb1a6d12e61148545093e127425c866d106212f434e466d8452151425c801f093e218433b84810a3a23743238679109219b469b87748cdb007c51983350cda1a5a430c2290a8a12741b1801f0a32147c23287f3179a2ac234ec361100d19de3bd8c3d10111886414889486c708a42a283630d3a128c25c88b30c4204dc28c83a310c231f43fa87d90e4219dc402486195c6201a310c69d0452151425184b9116618842af886111bb157c114851f14b60a2c14480b302ea1d6c3c585891ae2162c270842d145d22ce57187ec90c304dc32388230d52196c40c8a2d05d91a761b182290a8a1a7425247b38812237234ec229131d1886114801f11322b8c404439b885a138453243638452151c2a2849d093e0e6c25c83630ae618845718774897308a444c439b803e1dec3f98c3d07d62022114c4b90ae608a41cd85bb0d3a24ac2dd851918ca0e2419c87c107460fac1da8c03088216a434184cd0dc22c5420481c28d3b08a425c869d0a3204dc63e87f50fb21c843d9880513361fb41d186768f6704dc28c849f0342133468789350dfa08e46088c488d3b12e428d851f07d6218233bc4cd1a022f7c687817702ca095412186fd0df6198432486a905da276c644439b897208a400f851d0a320e6c34e88088973007c25c8afd045219dc2db85bb15c61f2a33bc01f1336203c3f98a6f026e02ec28e8b3d0d2634da25cc229073616dc25c85bb0f9512e600f8229073616dc1c4880b07d60ed46328339180616a434180090386002c22087f107461ff43f087250776146c09b88190d5a1a8c33086490bba22ec06c80dd12da028c059803b19be0f64104831313ea11ec0a481651646179c55e821319110e6e6328d2687130fac5b34229873631f425c85bb073608a428c851f0cee15041c48bcd0ed10e262b98519026e0d8c1c4876f074613345268d0f179e14c437e86fb09d2198435482ed0f66206233bc4b90b7619dc1cd857310d60d8a3d9c2bb141519de43587c689730e6c00f88f0873708a41cd85b70b7622cc3e542298a3a146411480bb0cee08a41dd839b0b6e16ec1b187ca8737007c3bd880f071229ba114c39b0972150424e82290b761ecc4e987688f6715cc28d851f10c20d8a114c01f0a321dec404880d099a1ecc64180a3045112e62b9801f185220245da83630f8d0e6e00f8afd073616dc2dd87cb07121de21cdc01f0ef6203c537816f09721d84219839a95fb20242db880691bb12fc46e4aeb84962af2574cb090bd52b8e28f8a5b0c8e18144bb4adf90ca0562310c25115be00fc0b7862095bf147428d851f0fda1fc452d816f0abe191c3228849105a11e425f8587081235aa4e9c51f13a61f22568c55f10c92ad621782629563147c0b78289105e146c3f887c108f2297625f889290c30ed44304a4d8a36147c430c4cd1a1e246437e80a310c128ee32288230d8e196c28a8ae905d5179e09b85e705d927c62af889493cf05d40b78762939f102422c48b3939e1de21b1c363116524ae28e85190f961a743e348b38ef231f43ba43638a32147c09b88b318fa09443fa87210fb224d455e83630986196440f883d12560a2a459c80704a222ca4eecbcd0f95276e08e8818939f04dc4e787f093af10cc2c681c307aa138c19549d3899a05624e7c251007e26ca4dec4830b02160c3eb880882ab14644de401b80360552041c01b0105011e00d804686fb006c1be42d980360b62049c01b0125041e00d81068bfb006c2fe49b18036348a4d3c01b1a51268e00d89ce9183006c46048838036220a25bc01b096d213e00d884e86ab006c1aa4005803600124b4c01b149924e600d89f0800f006c003490b8036276a476c01b11d9239600d88e4920f006c48348f5803623d2434c01b10d101de00d807691e30d843bd48eb98fa2022471c51d0a32105c4bd48cf89c23502200c1090222100407a480382de31d2194c0c706520f72342c01b13ce1a123e2c01b13ea1a160028b3886b30c4c1ee41c387aa00a41eb40918036275a024c82d08ed007e342853d003e0fac40280bb0122012440540918a3a146433b40498a7a007c34283eb100a0d643bb851d0a3e01242a087890121012600d853d003e1a141f5880506b21ddc28f89930f9204dc34488cf100605243c6841904fe15943ae8049120e335c59c401f8f8a127c0e186850b2231b41f68b1d034216fc00f8cc0918f13345e747c583861a141ac851d0a32))) (q (q (ReplayFast.packedGroup 6 0x174422184ed06ee0d5a000c6310002277c5c58b890146047c17686570cb221ec40f828b0a4a2d8a000c70d0e6a1cac4f98b6104a2195c32c865b10f6207c4c68291051231ac06080af0a4a09c4431821f00022a1430e46318e5a18c4408873096c72a142cd8b630e812046505872b0ab6092c4088a950cae1d0443d859b16c713a458e46318c621ca46618419169e291e46286588c631cb44088659103e092c38687350e7618c4462828b052209c4139886302e6174452346318e5a05d4060870d0e6a1cec318812902722a0e12588110cb2207c14487991506218a318c56505421c3439a82ed16c6195c32c865f088621ec458881f104e1aa414485250a5609c43cc859b0c6231ec2c684bf049613b427a81db03e931ee39a873b081210d4216845d0786152c1b784a70d01114e229889b1846118c2fc4c77886a31d6271858c971315942b980930b1a138c270854b01e22e24086410b81e2042c087805d027d31be40f8d5c971715942b980930b1a2e2c27184e1027e152c02e8d4c98cf17fc4ba450b8a16166a62fc435085a28bc37784e1040d277e2b98093086a10b42a586e309c207844ef4c5d8ab2110c2ce4307860e0c0c3ec89530e69048e091838a94730edc51c406789c2078449d820504c2019a62cc29d1172344a624c5bf1131194632883b51336300c226835d08522fa21c5c5ef0b9e32841c54651991a1522107c6610c9219441074c4793361f0250ec4d107462872618c99b0f3530be4cd87549537111c54d420f8ab60e1c107882a8a170bc422e82150a1530b609c82f101161172614c24b184f319c4c2432d89e20cb22edc4d10496176c52c4c1984b2356a2ebc79902c20a22194c4cd0aea175c64b4107820e14e429883b7061e0acc19481e1000930461bf84e697fb2d3c3a54be7850621da37fcb4f0dfe2a9a37ac4190262229429186f4978b308c229859a92370954178865b0cea246a5d9c59f0b3a15646114ac989e2094422382f111f6195c1d183a7074220e443d85f70a4213e21c2c25109e22b24178423f8a9e105c2bc86fd0cc208fc32485cf070a02725d6c6310d02076c4814b938ab605220b8c1711725021e043845c948b094463388188deb156c5228149014635b2195c1290de90096012832a974710245e2410b81e2042a5cbc27b10ed0126347852100912e4e190847a97230c643c2402b9a0a00ac1ec4a4f8262293a135c5250a4209aa2b8c17f0ae12dae3e58bd30f012d8e17686570cb221ec40f891505112b7e1288912956b10a455a424f8cc2192409741c78776238c0e383d6825f04bc56f8273193d04be11f812f05da093c1794b4d88c22f1a5a4c3750b81071e0e3875a968b110c5a248e599762392457c8af070d2cfe20c8760963305ec49c81bc961b098403b4b0992da1e42527c419149e25ca581c17d030a1b8257fc17d030a1f6a57ec0a305311bb618786ec89f3166c27c84f714f52bbe37f838695bb2b740a448c5903e209c4624ae3848a0bac32b865910f6207c48a8852845709fc159829f035308ac0d4410b885a042a153c6a91309076632586dd054a0a9c23182bd17220762127c24f158504be091812f0b9d2b7e6a9838a958b0b14607438b87160a221e6c429085e0f34471853b000a001c1884ab180c61f6a107c20f05d50efe18c88bb104e0efc4b24a9b8252115a535c5650b11293e34686a5130929365b188af915e20aa523c4ed153128fe1db8c58947709145624a0b82ce282a04ec54f082e15e437e86490de221ec1448291013a09c406085c50b8e17bc5618447138d282e41588af1691270614c81851a092446215843114d9238e2b08a4e9123032447c4881875635943964817826e007c3b28a071496165452347fb81962ce202fc05f0221152e00280070dc50b3611082cc8467105c46c405589ae01540fc4229935215da00fc2290a96007c3fd892b0466151a3fdc01f1132151c1f6873f0e721fec3a18417102e1a3c4168c6d13e6282a3fdc01f0a8e226439f83ed0e720c6428e8c6d0e5627cc50588bf0d6e1cb442483c3081228fa2a5c229003e16ec2a5892a8f67203c29e880a8a97007c11485bd0a960fac3d987428a97152c11447b38e7e2a243d9454b8b7616f42a4849f0ff6007c3a2854b0e551fee00f87428a971fec2668c808a7f15a45774155826222440aa439b8e8e0e6c3b1451f8abe309a1b0c3a3110108a64e083610452226400f851f0e7e152c25187390632238c3a1855f0a7e2444145817519861cb4394858b1ae21624216882f89c20df400286e28a97226400f873f19a2152c3a183ed0f67238c39c42298b6e007c28d851f0e861ecc25185410e7208a426688e30dfa1cfc32483b50516028c48c47b3803e21ac39f88e30a87266c39c453f8a3a146c3238645109220b41e187b308ed0d864e0853f06c2007c28f85b70abe1cac56f87408a7f007c39989c10a7e12741b085b7147514fe4e08591090214fc2a1801f0a32147c39d87350e8627cc144884b1a31150e00f851f0b6e25bc2a183eb13e61ce439f8289105e282a488c51b0a3e244251dc55f003e147c39589f30e720a2412883a31475083e094820e945b094462f48178a3a205a4e0c9c1003e24344954a0b8a362a6a4edc2c10291274e0988adc86c3007c39583610e85270600f892b003e147c39587450e66) (ReplayFast.packedGroup 6 0x296c2928271122a166c223813d09ea1da40b6816081a716342b1856104c601942e1894b044607b400180d30bfa04421c3c01b0082155c33e85de870b2c043a741e78002079c3e343578aca162a106c7c914ae1f020f3c20d0ed21ccc0c786470c7e212443d813d0a46079a143c55b027908fe4a68c46841b1ccc05d818f0c8e1aa431f887b1092016c20a840915ee191441686050e321ef453c801b0a42156c3d48a130e3d079e69b8c4680b72bdc38c87bd0f860f14291859d0b36111c27a84ed00b627bc3e0845d026a0b9a09ec59b150a13a458e87c88037166c00d859c80b70f141d685230b3a2a141f6844113c61f22000c05b00021cfc40381e70582052413f82bb0a9e1fd43ec87210b7e083411f8775053e31b40c884cd027a201211fc25102da2af449a86590986207c41e87af190e354a106c2c3058a153c3fa87d90e42083412a8ac31916208c37b84d8841b2af449a86590986207c41e8c8b0f5d079e5b28659107a23a20aec5ff12ed026601b80de80b7000404c81490582016a09ec4f10faa248a04ec81f12120a2c2088b568133000404c82bb058a0b0c04e80bb0b7e31f43f087250ffa09fc0ae877918da0a7c09e880a82bb04dc1288abd11be250432c865b02ba207c300816194f2322209ec19109e225dc50b86c10c0502762df873b0e6a1c343a1841704fe27ac37e866102c21cac30a813d01390586636829f0e820644664413d82da08fa04cc00100b7150c3a1854f082e27ac37886fd10f619842cd8a8516c213a43a08b1d0e55000600081610eb6016c1ab814880b71d6c09e873f0aca079c15d827f056a08345008901050e1dd44cd87db115a03cc49c804300b602641ae83a8850f09440b78d72841b1e2c66e860e83cf1d6c0598b4f0cb2207c148816f0eea1d6c5a78659103e195c43d890d03ce0a2a0f9cac9070905860b081f305760b041f4814883e7000439f813703e605242ad83870cae21ec58f859b100a13a41068b1d0ee908360b78a4c83e707cc000873f16ca197c354865d0d8e196440f865710f605842b28c77041a08e4143858d09c228bc07883b90f7e110448a89d50215083610683b393361fb20f9c0010e7e2d9432e86c70cb6263432c88bb103e195c43d877504a205bc0f98290850f020c5588c5e841b159409b83a3130a1024521858c83e702dc60d87ed0fea1f646358af3032207cc542859b100a13a424e8c9483e714842ac847b08f2133c49741e58cce0c8a0b0c0010e7e04dc2b9878b19ba2bac32f86a902c20aec16082c50586052413f8565056a0acc07881e50eea01a416d81e913fe266c38f88830fd907960e48aeb0cb222c407b81370fea1c840b38a3b041a240c0f980b7097e14b438f8079086a22b40f28a2e82c3000439f878b15d6195c43d8cdd02c205242ad8a950b3613a44028b1d14161dd20b0c2a100021cfc13f86310eea0b6c45680790f162bac32b887b19ba04dc4a08161128a1afc0d081e78a4a2a1440241618f162bac32c881f0cae21ec09b87f50fb21c840538161050e24542238a8282c321ec3c58cdd0fea1f64390828902b605840f385c70b9620142788a850a4215641d984d707420fc2318c78b15d6196440f88b119ba1fd43ec872102ce243c27684f514be2b8c645827108862eb2307c1751ae517e627081e104090c1e2168d628003183c15d8001026e1a240a480bb0c62319c2b280bb103e209c4628a5b031e0c1c57b84090832105413685250a5214ac2c6870f0eae0acc4a984bf039200643cc85f90d0118c600080bb18ce000405d8631155a2baa3c3c5d3151a2bcc46446318c1e0aec00081370d12052431883e90e2518c600081370d12052430782bb104e0c1c31883a707d21e1a2fcc4ed0bf11e1e2b280bb04fe0acc3c3813708ba2ccc3564787881216344ff8bf9053d18c609b868902920aec16182c50c620fa62b28c77010609fc1f482b48c6304dc34481490aca209c05d85730f0e174c13f82b3039218c40b7876300d20b6c0f484a713362a6417387848c63209c57b881f18de0a34204841515321494294858d184612fc2fc460f8002150e09b80bb1675131618f83ca84d310541d0845c841f127c0d081be83c7308c5e281e31765079e24f81a104d1078e121844f07e104be31482f1178a111c57d401b888e308a000c01b0001017e46286a280370b040a4827f0aca0aec38687350e760ad4070801b13ea017c3948cc30262106407e860f0c1a208c32c86a3025e26142a1872a80bf159463b80f10a95006e16081490aca09fc15d82b501c21cb400d8729198604c420c80fd0c1a196412582f280371cb415d82c1029209fc125801b0e560a7c0d0832d0e81006e2b2827f05760ad407880f701c20acc0e4870d0e6a1cec142820f0016030406986e31476079c0f1811f0036152c02f8076841f059c125820f0c2a195c32c8b111162207c0fa8903051213145ab420f82ce092c16182c515861e6442986450c7207cc481852c80030004107873086af330c4e9420f86ae27cc10788470c7e21ec318420f8e1a1cd439d80c1015e083c3858630841f09bc10746318ab62d8a30ec435085a152a1abc55b1056293431f872b10f62d8a000c70d0e6a1cec0008729198604c420c8b4f0cae196443d860d103e209c07f82910516004c292852b04e209cc48a859b0792)) (q (ReplayFast.packedGroup 6 0x216e13d8bf7052a0a5c013885382fe1b2a408c3ed136d1c06128870089ef15e441f8abc85cf105c2a7859105ca0eec00081050f7e1bd438681d50e7615e437886fd0dee1bec4cd887b0cc21a3435487390b3630b41758ac509d2085413c8b1d0e8213dc6788afd05cd026605c80988fab2d04451814b16951efe3d284170f7e0aec160814904fe1f5414f8191034233243d147f7882e153c44447d58f4a1cbc50387008f7f1e942a788410e5d1ebe06280088f13235c6334701882e153c266857519f21bec2cb86a918f11bd62a788408a172a6c2854689883202d416086888d83106405a8689826e1a222edc3a31a410ea62ed876e82db11f43b187470756141c5a0410582da041430183a88d132d3c043c08706e10ea609b83a905d918c6122894286e3197c354813706e1180e15d82c1029217c613d85650bcb0acc5a088a3004e053459c43a98cb618041d480d88b97025409f459f8e8e1d8c0418507818a1b2a043c65b0cbe1804354808701bd136612a83a712a9135e181801104a2308c18a804088fb11f445c88a317ea009c364447d91720a740c281810d91114e2ad88a5088609a45be801a87e3111c54d88a50d460ee641389a086e311745a286570cb2196c43d88270c022d0c1e589a106e20c0c00d43a981462d021c2c00d0a590c6e2c58565186d02c62ee86130162016407d41c986120c0c23e4105800207243b2816d020a0aec160814918620e8c18d832b9a421d2a18dcc3107d2176c3be4105800205b40e48765020a1d2c14386ad0cc22ff2143c41906350416000816d03921d9409b879d0f2e1c5419584150816041435086ad0d4621ec33088bb05e218a412a8bc50036111c2908c3f0b3d041600081c90eca30c4000816d03921d94195840b082a102409b879d0f2e1c541d188190882111c18c85db0efa0a1c0a4855b070a195c32d887b0cea041400d438585e218a4097825511361c0c45d8af8850f159438f828718ee2d6a195c31b1aaa1ab218dc137060f2614618412f85e209540974287885a1fda11fc79b0292156c1608aa707da166c156859d175613a419b8a15088229220e4c16d0356000409b81c90e961064503828703e60aec16081491512159413f82b50f460b4425f8d3a83e7000411f41c982da06ac000879d0f2e1c5450383070812105420581f305760b0416282c30292159438f827f097e0acc0e48c4d151a114c36841f38356281c09b879d0f2e1c546228a4b0cae196c3cd887b131a07cc3d18bab066e06cc0c8849909d223ec227859e860f00040b6813703560a1c503823f05760b040a483e90efa13441688a890f450a1e503879b0e022bb44c2423f8356281c09b879d0f2e1c546228a4b0cae196432f879b10f6209c3548b4508ba115c1ce83a1074e2b2400d87a31756148c1f6833713b20f0a0f3c279052a2d2c0bf872d16b22204268873905a2079a0b6c0010e5e096c0b684190e5207b40eac1d50e5507b611f8cf283ab0004397825b02da1c3439a873b03aa028c0f68251081610541d18319197a13d427884ed15321a04195866b148a29ec19a891a84b70aec13c829f052e0a540a580270dc505b6000872f0e1a1cd439d81d5014605b4395823f0e5204c437a8443088e266c39c89850d421ab4351887b0cc2209c17886290796095418a8bc4847f22e45a5416d83aa0004397816d03db1ce44518251004e2a243a082d109a21cb40bf86e283cf2a243a041d580022d04397416d84a20efc022c65905d5000600087330f8e011463e87ca80b708742434045808a016c000816d0f520b240b7826f0ab61ccc3e381d503ce207c52d41e78816105405d87190f7a17fc38180d9026a1144611859883ab1da413780bb0f12079a0b6c7330f8e02ec0b6874f025a106446289fa82db0aec0ba83e90f01034e2718262808b016c15d80010f8e1ccc022840908321d3c0c78645105a07b43b481d5047e12fc142858d01a614cc3c0816d053d07b600087330f8e063c32286c7105a17643238605008a102c20a840900b615cc05d825b0e6602ec3028a7910921c643de87c30e3e12fc23c8c3915f22d54294852706422cdc59286810b8e04642f840d38d06034c0c186e083ab15cc034871f0aca09fc15989ff07d20b6c0f4413d89da1a02022c00100b61f1c39980bb18de1af43518703031e18fc323864b109204f43b483850ae603dc0ea87a900d2011437041d594e20f2c1e287190f7a1f0c53e82c913361f041d1831b08ba04d42f782e70c1217140ea8a02827b04f439941e792ca311a0b6c1a112da1f22022c3cb12ca0c4c3e084a3008a0fb41a8816186620cdc4c387c8827b02ec63785ff14f21c0c36886a30c461c643de87c318720c8418f8b37027a1a4c3478649105a0a3457c85290f3211e42838680827b02ec38c87bd0f862bdc4cf86470c8a20b430f8acb024e17ba02dc00103ce1ccc3e3816f0ed2016c3d48a0d0c7e21ec143405b8ed2016c20c874f081215cc05d856500d2163425f817702ea1e0463b84e104c603c409e852510b6058209ec40b082a1c643de87c3027a1c2c383864914b609b4294879905721a040e4877282c305d43c0817708321d3c05d87bd0f8614942918557051634dc54c86450bca1b1c3708063060e047c42e80850081016e05d87190f7a1f0c46285ff0d461c0c02d86930c92) (ReplayFast.packedGroup 6 0x2f3c378825504860e3441c887b1432166c0188143044d07ce0f9815b02f10ee600285b286e309441b8439f897e29aa049c12b012504960928b74870f2dc45b7437186e2196c17543718c02263455c432b8162167c4dc430782de063a162c303061211da154c083173e0442153ccbb1aae2da214cc0b1052a0a7413e8506850f04cc01d89b2813b20f4629809c84eb094413c88a316822efc0bf814b0f1a0a7c15d80d4847f21c441f8858844f236c0cb41f38532028c0f4c4cd06322e920f1c76f099a0c640bc857702b61bdc450868d0d66028c65a41d599660f220bec24b18b505e618c84cd17a235d20afc30506121212097c4110af1042e5cb89311ada009c187410582d6134416840ef8e8e061436a40b1816206040be81850d9102c63b1818710a5024e21180b50f55021e1bf802c80370b942c883bb0002075439781370f3a1e5c38a81050f4a024c058815f0eca021c5b286570cb6197c43d86010d522d14134830709a203bc06f800f003600ec618401b8036078c2ab84470cfa20642ef804081df0b942c883bb0002075439780b9015204dc08280930f4a02c40af8765010e2d9432f86a9060e1974363824b0f3a1e5c38a810b074e144c27680ee82170b942c883bb0002075439780b9015204dc08280930f4a02c40af8765010e2d9432b865f0d520c1c1348b4510f61e743cb87150036155c077ca9902c61742043c1d50b220b941dd8001020a1e94397815f012602c409b879d0f2e1c5407780870292156c085840b082a04bc32b865b10f6180411f8b77003504be2ad81370f2e1c54178825500362cf4385410b826e0fc4113408781de07542c882e5077600043be80930e5e04143d280b102be07a43a581370f3a1e5c38a856518ee021c204840b082a1c7c25f84e114da03c45b286570cb2196c32e887b104e1804363840701be0f1c0078319124e0e1a043c08716c903be0ea859105ca0eec000877d01261cbc08287a50162057c0f481370f3a1e5c38a80a3015202e408581490ab603bc2058415077a05e434386590d461c0c09740ef826e136407786570cb2197c43d88270d52114a077c55b026e2294221844709b202a431485ef0c1230d40778275028a0aa4327864d0d521c0c285410b83aa164417283bb0002024c39781050f4a02c40af81e90e96159463b81f308121c7c270810b14d907ce082859105ca0eec00081d50f4a024c39780b102be1d940f4874b0aca31dc09b815b03e6197c354830683e71d2c39781370f4a0b9417882390bf229b4216810a83d31d9409b879d0f2e1c5405a8419050e0fc435183b9044d057e0ea859105ca0eec00081050f4a1cbc04980b1035604dc3ce87970e2a281c622865b0cba07cc30086c70132057c5798a990ba202a44a140b18e5e02c43b282c10f2609fc15d829f03421e8c278868305b6159416282c30e5e04dc3ce87970e2a0acc03b80791862174c1d1832b03de092c0f48515094e1b6454c82a686570e8c3be83e9065502c60b582bb05821e4c2b2827f056a03840d582c505861e743cb87150efa0fa43a58a07016a02c435086ad0d4e2c442ee86c714f21e1a058c0b508320b1416181370f3a1e5c38a8b4504d211741d389ef0bde17a405886db15e5021e09b8086844f04dc26c83710c5217b42ef82f1114a110c11386a10d5a1a8c43d85dd104e166c06f84d70795089e09b84d906e218a44c28269025e1c2c2ee822701bd0c563d7875e83ab255c04941b18b7e1512082c1050b220b941dd80010e5e1bd42c882e50776000408282c10f2609fc15d829f01261cbc0d8876503421e8c0c8813708c2105c2a789eb11161bc42cb8874836304dc20b89eb0dfa19842ee81b1157904162a7809302b6041442082c1029209ec14c81d181461e22082c4170ae6024c0ad859105ca1c3439a89eb0de2204443d87391142028c08281490582271c20b89eb0de221ec2a782c108861bec35483a50dee1a341e58315003504160ad89308127164417283bb020a00043df82790b220b941dd810503a2024c3bc874303aa05242ad82c116ca195c32d887b0c0220443f8839f082a166c274859d026e1f843928b1d10161f1427c439f8582156c5b2865710f6166c27481370cbe1aa42ce87e10e4a11741d2839f09f22c7440541d58b220b941dd810503a2024c3bc80010f7e1d0c6a8875f0d8207442c882e50776041400087bf05760752173c29509ee0a5a049c59105ca0eec08281d10e8600043df809302921a243af82e710221fc401f85710f1e132c13e884d001115c609b8aa11359132e14a8297004e15c2049c59105ca0eec08280010f7e07443a182e7026e09ec26584190ebe0a5414b80270146002404986310f1d13de0138b128997164417283bb000204143df81d10e8604dc40887f104f60a5c1df80a30bfe256a173c2bb05821ee413d81d5853e09ec587829483a3105c2a7859105ca0eec00081050f7e0b9c15d82c1029209ec0e881d5053e1f542bc87290df604c44cd86a9130a1ce20e8c59105ca0eec17384170a9e000408287bf026e1fdc22e81d1011613da0e8cc79082e04dc22e8b31058a0b0c2a787010af21bf437b86610bba18ec3468abd16862df41228ac30bde178c4ba80dd016a02e461a8041073e2a4c1c284cb03a207da380c1370582052420b870110b61d8c4cd89850f09))))) (q (q (q (ReplayFast.packedGroup 6 0x9ec18b83eb076a2e5c451816d00550c5e301803f00ce094439087d9188a04dc1d18a550cba262452288fb062e11d436384470886249c611460380ce1fb22f8c59100021e822efc16f15aa1a422e8c137115d0b0e2148a6c83cf1e6c3aa816f09d5006e0eb80bd058205242c8801b0c06101c18e41c78496183a00dc603038e1dbc3cd801f02de006c3f683eb08da09442ef41c78c060b0c15d831d07d611b41da81e7038e1742236c3b50aca10cc478846c8ba317442b283eb076a1d8c13f8a0110ee0ad44998c2a8ba3094401f813702de20da0e3c3eb076a15940f781c7086611b61d4858d18e22f9c2368c10838f0ed41f58175049635cc3a3870f0ea21d5c01f8105183609fc265875d0c46071c092881f014628420f3c5650eca1e7438a85d104fe00fc3be887714020fa44fa846f0e96281c24088710cb618044c681e6863b164417285950639177e6b987548ba304dc3b2803f099516ce01f8af48b3f05d419344cb82d6132a2cac01f000115c66458d53014e28422a5c0670ee9075e0eb859105ca3122289c1911995142e0b78251106d141e063811089f30c4c63844f78cb22d92019c033005e0d12275c12b016623da26cc0cb11720022265c245106d124e1288a330d163112244c45b183a0d121d4c3d503860c2a1b8c27b0d610d6668489c0849f0fac1da8d24844f070c06641d783ae007c2c882e50001075e127859105ca089c29e806703ae2012113c227049d0d4614e829504fa2e72193c4db19550c7603387a0844f006c403859105ca075c1138804849f02f412780670f42201c3ba854f02d613343c58bd50eb63014438424f849e146c03387ed100e1dd4266873d08f1093e00d87ed100e1dd426683511835050e274863281ab028c1ac40bd81aa1cbc00f801b0e7e02f439581430e8616442034143863a02f40a1872a817b1cbc18e83710e8606ac00f801b0e7e27cc05e8a4d0e6209fc127842f0852152c1da88e2849f06ac4f980bd149a1cc42b2827f04a2007c00d873f0e761cd4386859107521ce424e824f0e52163448e8b8f04ea0c9a127c131049e0bcc46f86b90cb2028c40f83dd05120c4c64d43a9949a1cc42b282510746163425f8517070f1b6c3688649190902f60d589f3003e006c39f873b0e6a1c343a08461070e10cc394824f0d721b1436d89a508f60dd4098825109e2332c46f8a2d032602ac05e85c0870f06ac4f98251149a0b4439884bf0e3d0dc639781ab13e6153c5e684cd0a5226a4491435194ce248a18ec72f003e006c68d4275818e1b8a12dc16b09a226b4421847e847f0df42c641f389a205ac32c865b0cba22ec4c686c708fe06e419f851681ab035403385910e7e1cac0f984070e8507ce39583eb0287050c5b38740828714f40a140d580ce035439f87430c0607cc3a0825107d6224454487290e7204c41d1823f1a1a2d0211fc3ab0e5a134460541f384f209441f583b511221ca409884930e6224c46b681b190ee15940b6c1510ff50356033873f0a9e15cc2c882e5136e0fbc56f8738813300cc018848880cf05b40d880d500ce006c29e87a301320684618849f163a0e8c274813711f608e412581bf19fe33543be409981aa006c29e87a30a361c543ce87970362019c5038765026e205c6228bab0f36196432d865d0cbe0fb419b8827117618044c686c70d5202620d8c9db01aa006c00f853d0f4606c418e8b668363019c00d801f01aa14f43d18817036105b600f801a81b712ec0ab846e81ab036c06a80670b22006c28e853d0c0607cc07b816d11462d040ad823f15120ea424f8b6707ca21a211fc77711722efa0f9c13703e62a24486876f0e8e0e8c5548419110d07ce09b87770eba2fd44cd84190f1a30a43f74099813209a45a28af30cc618640f9847717de11ea0f9c31306a20d3401a839d166a0e1a0f3c0dd070e186c09241e3800a001c59c40db80ce094406a80db154a052206dcd6d014617c415d8a4081ab1644172801b003e14f406a87a301b6075c3b240db8036035429e801f0f46036c0d8ca890f35036e00d80d500ce06ac40b40d5803614642c882e501aa036c0eb87791512078a06dc0d504f2006c29e85190b221ecc3bb899b03e61fba06ac59104f2079c06d814905822a240d887f1099603543c241b180ce00fc1b840db83ce019c54480db0362228c5a0815b018a08fc3f886ab01aa020c3c2423f814625fa0d8c59100ce006c28c81e701b606c45448a4b0ea906c6172823f17da06c206dc1e700ce2a24128827905760a7c0c881a504b62d0405180c501b61aaa12dc067003614640f38a8904f20aec14f819104b616541288ced0ebd096e128823f016a036c3f841e780ce006c29e85190b221ecc11f827480cf006c2c8892b09b2006c00f872f0b22096c0f3806689b3243439541e785ca094426c872911462d040ad81e689b310640988c2684b7096c397406792562a2439c40219276008403341d5863e133c0ea41058492041209cc13909b10e16017838489af157c40143818abe0e02229c51d09d5104600f8ac680cf0d7c033440787d619421c2c07b07090fc61848b9887370e0c1cd4381937a20a2012c381004902be05783c984e60a2a06ac24b01a90ef605c804101b9089e2788ced04a2050a091c6610c920bac17682550486048a0a1c4f1099a153c4918cd91b0a) (q (ReplayFast.packedGroup 6 0x120c2c585891ade10b40f182ad09660e52049c087012603742a187a481bb021c09b841717ae0bb2049c087012609e4173878f02ba091409b82e90cb6180406e803f0fe22a240438245026e0ba432c88bb143e202a0aec09304f20b9c3c7877915d61974363899b143a1fc209fc2790ad60b7415988a3168205341f841019a920d0a049c0871682028c46b84f6810f019c0498087101e04043d380bb0576057440f88c5141a063c3dd8b3f07d205d43c84101810e019c15d8279062d021e09b813f010e0a9c0a4408780ce0aec04384830b6e027613f82b6810f04dc049813f0176021c566809c810f04dc0fe813f017609b4567406180c2040404341fd812604dc09f80bb054e1ee40fe831d0ebe17fc20c88c4854f02ec56641fd826e024c15d831d0bfe180440f88270cb6296c1798aeb0a5608e4128878f12a61de45fd89f5120e0c4c02186eb05660ad415381fd0202018218ec0bb01b10b36422805d00ed0b062db8d710b1212c453642b78b5e162c1ff82ad9ade162425881e282e731dc0f1413f827e0aec033848302e507460b581b282e716dc246413f81261e9413c809305760a7c5a08b0b114504ce09f840081fb106407e409d8abe15ac3dc409380ce024c0b9872710021e9c3f281d100ce05cc04987a70fca20043938133013a2e1c3bd409d937e10843dd827f0176007c3f288010e4e0aec3418997053e20340c884610d9a002c04e86bd0bfe121c1d282cc82e731f404981730ad615343ce87150f2604dc20b82bd057e222c2bc86fd0df619842ee86a908ba04dc03382f301160adc34d80d901ba112405c8bc3067e2ea442b417398fa05ca0e8c2bd057e0ab2030c06112721bac1bd875282e7024c20b81370e2a05cc2aa8ba90af21bf437d86610bba1aa455e8615194a26142f183bd12e905ce0b98148810f017402189390306021c4a541738126105c09b879d0576019c0b98441023a16d40e882f30cb220f4160812f0a0905ce20b813718f20c7435686a3016a198441e874b157a2bac2bf8239140e1df425f81728923242432c42ad941a208c37b812f0cb61bdc15643a5822a03620e8c093057609fc1258a070efa265c48089f50a0104ce4df8421017604cc12a894105e6027432c40938126052415f82bd074a15340e88ba900ce1dc43888137082e222c2bc86f70df61a343548bb7130a0adc3b7869b082e2a242248777099a2bdc23080a312d5074624881d1114112460d580b1026e092c26a81b6855b314c156889b17922e121d2c09302920af415f849100ce05242aa8137082e15e444586fb0d52105c40087270ae60b9440887f3074a174c34f844906322f0a248c09302920aec5d481490aaa0eec4ca8491053204dc20b888b049613542bc84410df216d43638a96892309e43418b3907e233a2246c5b107c6151a23ac41708db136c2bf4405880a03ca1f8c0c516710cae210832a812704dc0494375818a1b3218bc29f11460a5c013814b0d990886110850e8127024c18b82f30cb220f426a85770a9a09ec15d85e48657137c2bf43178496024e18b80930a462faa18bc317065609441798659117620f4451815b099a24da18ec8d70d46314218bcbf711721b246778748858320f409788270af215fc4e88b7d0aa20dd42e642ad884214d2097c553025d05ce0418172845b2bc42a787fc844f0fc423d41e7845a01da091c56d0245075e2b68d468363043c032805d11c905ce37586de82af036c060c0c102e60a4206dc5d70b8d02f61138a38805702d459d40018002266c015800103ae0fbc05e8a8903621ddc09b81e7076a000406d815702922bbc55341e787de151c45182791682096c06586ca836302f400081d700560ed41f780db0362055c0a4855b04a2311432b865910f6207c34882ac82af0ed413f887702ae10cc0d1871f075212cc04184e682af09fc2b281e708de000c0ab80cd147233120f3c27f06d212ec66241b183ae00ac1da80db00020fbc05e8547114609e45a080cb036205242ad81e684b70ed40a8853b0ac2158c2c18949000d079e1da8251188a195c43d8a850dae0eac0a8878d0a76096c2c184f881b70aec16081490aca09fc43b80db056500ae172802b0002152c4518b411512009c0678067100a2f54082878a83af164400082e5102105b604186d6803728d405989f88003075c2c88001080e006a09ec3a30bcd006e18e8001003602f42c882e50c0604f40a4855b00ce1c843ec813702da079c40242f199de22e43ed41e798da127c13c8b1d10d2124444f416d874613c454287090e0e1aa436388191772262c28a413d85ca2fdc033878b19ba13446884123896a0ae2015c06702d9000605e81d7003600ac2c882e503ce1d9400f800107d61dbc09b876b0e221dc41d181230e8e23e423680a315b9048e00f8137016613ac09185e70d7e05dc356870b088614943cc8813027a166a0f3c02b017a075c00d80670eea0fac44887470ede04dc1d189830bce196c32f84410cea1aa442f89850662102427c834082db1e8400f85f0805702f400d81d7005605240f3831702da1e6c0b785d083cf164418b83eb1122079c3aa86ff0fde0fac1da8279049e152444c848d0a76160c63883a906260eac12d878483cf04dc2d9402b80560c5c1f5846d03ce05b609b825105e2197c354849310320cc4619402b8aca) (ReplayFast.packedGroup 6 0x72c11d81f4833715b46624181849207420b0c83910f6332c4c38a85160a064419882bb088234aa0a2c0c70dc104f639984090d5a04b44c287c108121b14356845708820584601413383362c62095c0010b7a1e0205bc565168d024e26d882080ff136c49b404184f22ce2015c14b029e0a7a009c2dd059e203c00087ca8017004c092800b001a1dd42db855f1ae216242c584e108522992009c00b024a16dc44c800d0b6e157c6368d710b12162c2708041145d002e0058779002605242aa87110ed61dc4015812503de0fac26685d50dfa1bdc33086490bba184c3598b2300fe1d1c095898305e60af412a85ef071617a43b285491a06107c058846511421ddc05184611a0203fc06b8477001e0ddc02c407f8aaa175437e866116461924388876b0ee2181c3b2826f108e0a2405b80a702ca171c6a5861510e5004e16e856b00161de4388876b0ee200ac09283eb076a04dc42d8765099a00b43a380b3083e024c2bf8be500261bf2016c27f010627d41d484310d09002e0168145029209bc0158c65113221ac6468c03088216a4341807f0ffa1f8439287f1001204dc09e81330016206415e82bf039a1ab203fc89910d6323460185a90d0611041f583b502920494172855500fe04dc4458409083e070c36a407f913221ac6468c030b521a0c1f583b518ca0ea42048307014601fc68241458056049416e868304fe265c1da84bd13ea11ba099c255050d00b6015812518ca0fac1da889910d6323460184410b4616a434183950f4a30c436f83a3099a070c5cd84090e962c540168555029104664358441191a300a016c083023204cc01686ed0552060c0318c19021e0abc2fe82028267020c488836703c2060c031820318322c3208cc0831a6500ae092800d0eea201c08c80a303021e8466180b7014e00343ba812503021e843ad802b0292155400687750fb21c843fa8125026e051415d82bd057e1a0c3ed8183026601dc0c187d90e421fd403c82610bde083c2e2880502ca3402099c13704b2067c0de80350972175203fc06300fe04ca0e6c6490fa100ae13f82dd05b6020c6ac807700561f6a0c0c181114100ae031818304c2215401587df06fe1bba08cc00d100e04940068775023204dc06c85ff103e20f4156828a823300343d08bf702922f543ad812b001a1f6439087f513361fb420f89850d5a1a8c3308613107a2c8c2bd82f280ff01c41308bae8027084c05986490c260a4414588b50fce09c4009807f023232220a2c26f0aaa0bb432b86590c96207c41e82a3054a211c41588d90aee0514255809b07ea02dc3734125824a0c742db81cd0e8e1d8c1138778839b049418e82b718ca16dc0e682e90f1e0ef61bd8784872b09e43fd89c086f7133468142e984962bac32e86c7044e1344174431d91320ade006878b0eea0c742db82b6863b0494006875b0f16201c113c41f044d0c5e1488645105a333a183c8d91096211a173c3a313da31a215bc00d18c60c5c3f6422789aa0adc57541cd801a1d6c3af874909aa092c575865d0d8e31944e68754824b0034092855f0b6e02741138149039a1d8c3b2826f13ce0a24411865b15d507362af85b7013a052400681cd04d322643c541cd99a2128c2db8c6d0abe00340e684330b0e12fc1258aeb05ce196432e88bb0d8e145c1d1896d0fdd07363d08805033b05d40ce896c824b04943c784cd024a1e3c006878b10d61d8c24f878d08c232341f583b51132300c48c85a9018e1a0c3644125839a1de4134876513ce09a43b284db0e221dac3b8824b024909a626d800d0eea0dc40a48555049624d20e6c4d104d23194183831d15d61974363824b039a0ba218ec79b062f2bac6038a1c860f0c1c134412582a60492183cc6504f2032468483eb13810ba64e687f085cf1e6c1d1824b18122baa134c00d100e00341728cdd039a24d43d08555027e052210cc555123e20aa092c17509b632a464586fd0cc218ec17982eb03ea0864092413989aa092c57589350cb214942a9881f107a0a2c05b8138844f162c21982f10ee904e664785770afe149420d8138839b136c575824b0cb224d440f852510a104e6340828b014e036a07ec1751251021e0ba8d0080cf05dc64c4061885a29b2016c02d0ec9010e20a840b0782089a020c3fb1a2900b6041890713ea356415a86df00c229b2015c043030600b2006c02b00ce021c09b82ed0cb2207c006877b00820c1c3d340418056019c006877b150e1fcc09b808705da196445d82790ef62a244068a1f0f220eac14a81870d990036033802b026e021c176865b0c0206ac00687611a7e25dc3d3400d826e021c176865f0d5209a432d86010cb2209c306865700ce00ac3f28801016a106407e80ff10fa037c5908139130a26841fb800d0082215c2f085e90cc6016423184c9039a13bc25742c1873a143215bc83f0afd0ab629285d481bb223c176409389220bb2015c0930256021c0154093812616dc06e80670126120c043809d02922a7c506409d85ba0272153c175129907f620a84c481bb024c2db80dd0e96019c0498483010e04dc176865f0d5207f4204842d08ae110416085ac83fb019c583809281bb024c06e85b700ce021c09b809309060eec2a282ed0cbe1aa42c58d6f081210e44c283fb0eaa127468a40dd812616dc06e415d95d2015a06ec27900ce))) (q (q (ReplayFast.packedGroup 6 0xce2024c319082e25ec02483c2827316e42c540d58ad616bc2d880d5045e101415840d58506101415a402981aa0d1a007c74103461f24014800f0812067c3d187f90fba1c8c00082bd0272203432c85b7103e20f4405857f0ae2134c26185790aa61a020d1c1a3100a00a4007840907be085c40585bb101a27ac37d86a907d20fbc606820087d3003c20483390fde30cc65643df83462014014800f0812067c3d185bd1016242418385ff0f6e0b3c06c812d0eba10c44d183e90455068e014819f03461e8a1cbc3a704a6145a1b6c6fb0d6e24fa192c8491341085e0cf87a3016602ec1b640298052085c3ae812d033e1e8c059800f0812231435189850649085e10b880b001e10240cf87a3086610b421a880507be20c405d858909c21e340ba82910c8e21244b2832486db2014219875c864b263c3f74217833e1e8c63e802991322012007c0290e82003c405819f0f4631f41cb4201899a0802007c029072e067c3d18741017600343e484490f6e2834323884915ee19144168679042e0fb43f783a3033e1e8c05d87f90fba1c8c18c8971196a0d1c007816516d9085e3a08217100a003460b87c8842f00a445b4201833e1e8c3bb8201045105ce0b984e110d903462e780d1113507de128823e81a3019c57c4029833e00a440280a30f46007c3fc82170e82034400680f7064a202c1ab87b70b16163c0c4826f141a156c1ef84bf0c7e191c322836d09c6192c43d8605109218e43c681cd02362bdc0ba81f7070a26ec09a8b2508c60f020fbc1f903ee09340e98b24864b00a44028741033e31f43d1428189aa207210bc19f005220143d18741034700343e485bd115105b6140853a80530fac0cf87a300521edc13780a302da1f24145863f0c8e1914411864b10f6181433c882d0dee1c5c3a0819f0f4609bc00f880d0ab6073454781a30eee101c2ea880a83470784189819f0f4629e45108a330fde0c945e68c97101612fc2de83df0b0d05b60518001101a067c3d18741153a085a09ccabf057900a60cf87a302da1e34237880b0e821fe43ee872302721f240d180290dad068e167819f00061a0c066822b07d221ac0d184a488df1d040b6878d0146067c3d184490f9204dc51d82bc889315942de858a82db067c0b680cd005300a40f0416d818e05b2210c553081a15d20b4c24902d1105613d876c87ff0fbc38b43df8ac61584418412384f635b44988a1b02460f7a1fbc0cb05390fd620c8624879f024417f419f833e20141e783f70b760fd440643f7833e09e414a8297004e2d442a385450eba23044e443f5833e20142de880b0a9e13345d8419f84f20a5414b80270146056c3fc87dd0e461ac43ae83f50dae1d043c68141117200ac0a581510eee0ed444c853b0b4a203400087c90b7a1284405819f0f6d0fd60c3817f0dad0fc6031850687d315bc2b68830879f1f240068740857b0004005880c842f002c3a0407f907a22ec0b5807e82871344124873302ce07bc38c87bd079e2aec35c86490c7618ac65b818102d2050c29282710b8a18645b584d1057a07d45378217065a06620a1c4d1079e2aec35c862b030206440b38733049229dc3e086490d661b4c1f4828d0146074405d83950f8e1f3406981050a1e23cc0a187c8879f13440b38529079e0fa63f587ca879f11843e4845f04921ccc0b383cf0c8a176453b81810c4e1f021e7c5290e66059c14680a303a202ec45b87c6879322ec41e893e8657029c1e4412f991e0cac09786808783156c0e9877283ff107c23640e38ab60a9448b80e301ce28aa0d8c0f1021e06c403181fe872b157c47f438981521e021bfc007000a0c2c18783d486ef13740fc837708fd0df6006800b1132202218ec03f0bbd034e2c880d284531fac135852904510bb6279819509150ba60b381b285cf16dc15b40d387d60ada054c4e101a5010e5c688bb104e0efc53f80a900850b1e5af84350e9d0af6144829104de07441ab87a8856f16543e642af8c6a15d2156c3a317810aa6129824111350a4e2a884c70ae90a1e09b82e684c3020c396411b85920a9408d859c84b709bc428423f82620bca0a2c083028908ee219858e844f000410dc809001a1d120e8c0bb01661f1c219874e839b0b1c151821b0b35063601386e082a7163c0a9858a82f7102411341538ac60df20a7c027029e05ec0a941898b0235120a9c78102a6073401380cc82a7053c0e68795004e028c0ad86e102a61ea4137828f0c8a20b44b683890f91054e0c487cb09a2054c14841898ae601a20bdc17b0dc104f6219813d0e9d053e3b481cd0f2a009c0c4818d029a05440a780cd010607442a6823b0ac2158c1be843304c6019410380f50b96043211dc7a904de27720e8c7a904de14ec43383cf047e1f2c2aa8bcc839b009c051815b0526032458186e10e9e05040bf814d02a207441e983cf0476073421784291826098a0e6c781039a1ea211dc71b198a15942b589b683a3009c370817f02b60a4c0a68781019207443d4823b0f961c7c2b28cc504b30d741b484e6847708ec47487830f9907460ad80a3160603243a780270dc205040bf82930f0207443b483b511320fac1ea825b062622fc3e0423b89a21bdc359847f044f0c4c0f0c3eb18e107463c081cd8ed21ccc38c87c30f7a1f2c0cfc12d083e136c2aa857d0dfa184c31d8a75106a) (ReplayFast.packedGroup 6 0x2f43e185bd131e1cec3f48a330ce219d443d86d301520e441c9838d160a143452e8800817b0e4c1c6800104a2200428a8a8103f5023e05485210a32023c36186790d7a209c05e880103f716dc1c7838d131e1fa40e6cb810e7502f6291854d0152034c3ce80010ab61f0c3d885bd0b1635b444c840901460f143fa40a9817a20042af80210f3a09e40e680a90fea0ed423787fb1681073605e88010abe1f0c5978696817b02f43f48391071e0e3400087c30b7a122c3b8873b007e2eec24481c78472047c17f41c392160be205ec1c30f8600041f4880111ce1cec1f780bc83870fa44c941b1842608820cdc4cd06d905ce2ad81cc8237156c08d416d81b210120a7c5bb03f5051626882a6828716ec34e404f8ae6013a09ec42b147d04361c883930ce219d443d86a51a2e04f459840218e76050c3b880d3071e051401087fd021a0fa43f484cd14662a045bd410d803e1cec0a280210ffa03e408641458a8a050c3b880d30e760fa43f48c3d11321fd20a1c0d3080a050c3fe804f99a2264c027414381a6007c39d848b09d603e43fa413d826e20042dd87c2821b21ac3fa40f98ae6003420b87c316fe16ec350880110f608b2069c0d3003e03661c9838f071a133406c40d38ffa034c3fa80f90ee20434251873b001a264c3e1410d81a61fd400f87e901ff0e4c1c7838d08c20c6440a40f981fe264407c40ff871e0e3400f87e90e7600fc1a286710cf620e4324808f0a52296a07cc0a90f8503662308c4081a7034c3508839003e0362069c7fd00420e441c68455081203e4069826f06ae052207cc01f0c7e20e406cc461011d034e1c8838d08aa2cc4010840901a61d5c07c828a81a70e441c9838d003e0d5c3d886210476156c25f8be2804316f42db8020817b00343fa40a9801a1cea047c38f07261212010c0210002023c02780a90ae61e7c11340a9880a13cc3bd404f811e008400082270e8a013c000848d0fe604dc1be803f0a15013e0108001101e023c113874501521d841da83eb070205b40e38cdf060e02cc09b81c3081210bc21485851a8212ac136828b0c8e208c308865b01fe07dc55e804f0ef608e40c1820a81530084000880f011e089c3a28433015222da05bc86d18ee233a054c001101e04dc0518581018e1b340b68539076e05cc3c88ce118c1023e0108001044e02a43f983ef011e1d142df80b704a202f205bc7f307de0e0409b83bb0e4e0bcc32c865d103e22ec363832b016e12fc4368761016631cc05ecc0d0ef502de230851708ee24a41d0801902ca1702054c021044e0cec0cf824e811f0084000874506fa008400082270e8a05bc1288d730ec21884034c4f3101d008601085bf11320ada010c7cd004215940a4806904b6050c3228769105a25b4069849e80d300842b2814900d2158c05b40218f9a0adc010814904de156c0348433076a0fac47c83a901460a2c31f89fd02d901a63a78733025a02cc137828b0c8e181406c8732804315cc15b87cd017a008421980d301520ea43c0806902861da2010c021017a0adc3e68285021a0e24214808e804300843c0810d856e050c203876880430adc4368020817b0ed415b40b7856e1e0421987cd071221b42988b5f01a601941eb814f1296170c11180b700ee025408640a9886615cc0a2871f036202a2047c0d30179008615b871f085e10a455a86e5004217e4103802303360a0c3704021856e1f34069871f085210bc3728ab50e661d3c0598021011e192409e408f851a09b40cd40218dca15940ad816f12761da404786e900420f6429c8cc489ef0e9466644f3899a05bc11444ef8aaa09bc5e6428f93560a3a275c40510d508c617f884f046206fc0de84a30095105626a817504510a3e321828e83f724c416984150ad607ea117c54d0aaa052449882d3082a07ee17c85af029a07ec11744df85ae10961f189f683cb0944266887117ca196432d8425117620f44c684770e6e2dcc0f244dd80fe188a269c1ab001513260b58a58898f16f444c8994898b12bc289829e82db10b40b642e984920ba202dc4f300b5041e0b3877f007e19142ec8a72805b041c01644c3930a307451944bd807626ba25dc2fb044a17f2041c1df0106331208bc447022e115a25cc3ef07b112d63718307801a1f6c1838009061e0c2c00086cd097212d421980cd182912e600086cd060e12ec0044307801a1f6c18386df0ae60d6c18583650c0e10f40f04307801a1f6c1f580010d9a00343ed830f06220d6c185836506ce0f641bf80a308120c1c25c44bb8abe010225cc4bd146d12d62af835b06ca0d9c25a827903c512d62db88d10dc200343ed86ed13e20332024c417063213340248523055f149c157448189022aca007c617001d12be4cb800e841f083c007422b890208aa1e6c3cd001d12ae471800e88cb11940074097812e003a0d4c48103511296319800e893f2d9c0074047808e003a24eccbf001d126e58e800e86930d240074499921a003a24bc4811301124e548800e89232a24007448d98aa003a245cc6d001d120e52b800e88df2714007446b927a003a0d3c1a7001d06960d2800e866f0cdc007446989fa003a224c4fb001d10b6235800e834306840074405893e003a1f4c49d001d0f7e24085008673126c00742bd8932003a10bc497001d080624084fe834711a4007419f8902)) (q (ReplayFast.packedGroup 6 0x1d8c1f0857302560a5c14e853302b62254021878a882722e467786c887c315cc095898e80bf15cc0958adb00be1d8c2b9812b0a8e1cb461e83eb0f15017e2b9812b0e5a230402f437f86fe1e3a105c3951ae2082c4494381826226121bfc4f30ef90df6214892c82571e3c0958cde80bf1d244c984a30f0a226402f878a86e70004269879081c723a437886fd0dee18ec35980e286a70bec0a4433d906623a2197c8ef01250c9650e88bd12d90c7658487a685f709bc4af42a5882e32e213ac36706ca0d6c21e837e825f107c2bf40d5907a035409742618e621ca41308274827b1cfc39883710e5103f63b3874706e21dd2044c4570112115205bc80f067629bc09e877b01d61e9c152817b01fa1e4405b8761026212640cf885f0e8a11044b382f197b6206207ec0eb0f4e287426886d1117603f424f417b8a82013a05bc381016e0edc4eb413d94de04f411387a712c20e8c3a2803f05e219ec356834702f62612178c5dd0c56258c2478c1a857b00fc625413d809e29bc2a08381044e29bc3a2816f04a211cc6b9831d085611043b087bb0f2204f405b42a5844e29ba149c1a1094105c61498b550aea148423b8171063e0f5a148c98f0fe5066e20b80bb033509de20b80bb02de13340cdc19b064a1252133c66d0a89089653781f39052350c430858a82af02cc3a240eb9a7e265445c881b07ee1b3200bc019002e0a4206ac0af02ad025615e88d506a5014621380d50f8e03ac4038051012a09e414a8297004e062c0a581510a8e033c0f988d112160f941f0813b067212ac19782fe83e70144091c545131e2a8a04ac0d50f8e0be4213805105f60254133822517e1014606a87c701d6014409187b480a309dc06a87c703e6014213bc0d50f8e03ac178848880a3122c213878b09a2014411c82f9057602041d1822f8a8a128c3f64081920a21fc55340518ab6122c27884270f160bc43ad84d10e421f6404085110d9e1b6c368887b0c7622ec0fa81f906ee074c0e5805104ed020624584f1084e1e2c26880810db6143a040c55b0916109c3c584d10e421f6431d81f503f2074c0e58373010208bc43d827794f62c12117c4d10d5e24a20f9c0eb100e0bc4213815b052a14cc2c5846f0b1103ae213878b09a21c843ec80eb1012153c0f987b501261bc437e86f70df220e443d863b0d66038c3ba848b08c213c44c38b0508ee0f045e7833d06de14da071c87b0c96153c268816b04922f045e988c30fa62e845aa837708fe2f742948527010229f400a811b18460df407180e70826165c2fa41f381d62024498815b03e6336424541f3884e03543e3893104f60a5c0138979031505f625183e9020a1dd2075c0d50f8e2ed411784270f1603ac25183e9111a1dd2075c4270f1603543e3822f09a21fb41d1887904721cfc1bd82d90eb50356000880901aa1ed439f84d30eea03ac5d3880681d71cfc000880909a61dd4213878b01aa1ed439087d902d6092c2688137157a132c32b86590cba07cc01c80370c9622c445d86c703ea0ddc23f817d039e074c0e585c1064613a413b86650a3e0adc11182bb0aba03ac152413f80fe196206ac0011012109c06a813f0eb5035607b82dd01a9048e21388070aca29ac091858a81cf039c07483d6891320242138807105204e4449846f9ade082e27383690871081615f8c0e83cf082c102808d03cd114e35a843f86be0be416a8ae51215109e1d587db030e228a173c35d06d21392076c427056e1a6203dc00b0e7d00460b7826b0d2209bc31f86450c96176431c882d136a07d40fc8c9706ee00440e5838500f60afc17380ed054910ae0b3840784920e8c53b898d0da6294a083c0b3020d100e53b8a6914650fee13c853a83cb0c8c33382208273157c09c402180420792068c02101a104be010812e87eb00842c942a980420aa2071c02101c50f5e0108824871700841c5438580420e120ecc02103b10f5601085f287270084229425d804209721c8c0210c810e3e0108d4a871b0084545437d804214b21b6c0210bed0d16010889a8657008430f42e7804212a215bc0210cf90a9e01085cc849f0084331423b8042174a116c0210bdd088e01085ec8443008434041fb8042173a037c02100dd0736010883482db04b463789fa82ab16f4173405f817e0e8c20c805f07e9043613180ff800e001425a40cd81ee0332021c0210e262e443c2803f0746010c339834681f3023c05480c507561b82054c08f018a00341d586e2811f1cb40068780804300843fa808f0ffa0e4c05487e901f2055407f841702da2dfc3b886a10d4e21ec363822d100216ec51687c281ff055405487e900421fd404787fd071e0e3407f8771082e2dfc3528675039903e604787fd00421fd420b8b7f0d4620f421f854500421fd404787fd01f21cea054c99900421fd404787fd082e0fa405484cd0a3222145bd40ff80421fd407f848a80430fac0aa808f0ffa1cec010877102da1522010c15500421fa401f80210fd2023c3fe838f071a0d14086889882ab146404787fd07260e3446340d987d21522010c02101521242010c3ef00421e7404787fd181a1dc406c87c304a20554303875681b30ffc400853d0921034e1fd840307a902f61da8be88153023c06c87fc811f02a4069879d011e22e433f80a901a61e7404781851145023e3b8808f071e) (ReplayFast.packedGroup 6 0x1343a580610f4a157c2c58d7105850186266837f155e1432026c4d71222213c17e83f113ca23b402682cd00ba2814272405f8086012402f87a50e96157c63b80610b150246014801d0b76022c24587650492010c01f83eb0a7e1e84024805f0f4a1d2c2af8d4318ee29b2045c0291a5e00742dd804901221e9435b855f01162124021895104921d2c0f38764805300742dd802909be1d92048c049129e2b443d24029805200fc00e83a30b7602443d2855f10ca0fac3d08319068e19cc2c5882711762e8a048c4cd139900a601f83a31a6100763ca8091004200743ca84d30eca00a42b5855f0f262e9c3d2409187d602443d0402d8f360fb400e40298eca04dc50382bd050d008600e802d0e5e02543ca85bb0f4e1e5c38a84cd0a9e01243d08021071a103420d84090746127c3b2803f01a600a4093813518462f841da88b718e20aec1d48399034a0a7a014c03f0746206435686a50bba19d4014895a81a7102400e844108a2300c63883310626040204ac02d099a15cc17281370b7e134c3b28a07189d00b63d285b71156000405b4021803a2ee436783b513f9007600e879500021e9c0108bab11ce1e6c6068a070eca1cbc3d284cd157e196c32e898d0d8e143c28b84e9073a23f404a4021803a1e5400087a70a8e16dc3d2879b181a1d943cb846101a615ac16e872f001a04dc3d080210e9600b402180f5827e2e52069c01d0f2a00043d385470b6e1e943cd8c0d0eca1e4c5d3872e811b107c0464091801a1cba046c13117c9022e6a18d710b16125c5364087882e209c45d883d14e210840b8401d8a922eac2a38c170f4a16ec3d3854f08c213340b086af0de211dc2ba83130812105c63887a0803313342aa82e50356118404385d50de21be441c887b0d8e0064278853d0b3629f404c82c9051100662aa801d1a0211842ea86f101de1e9c00f826f02ca1b7439384cd0baa1bdc35982c508c211dc37888391a0200641c9880918ca1fcc6818744803b06ac0438461099a155417280f7003a007c137882101221bc437b86f902ca05dc41c887b15a61b7435986c7013211dc189839301162024632819f18060fac069844c803b06ac043808d0086097c048815b003a13342aa87a701ea1b3c3788bb90aea1e6c20b8c650f4103d63d3853d107221ec4c38ccb14fa2a3c1328191037a06fc0b0834b009502462aa8d0081172ee4237401d81de02c4001801d080a06840488cfe803b0b940f3811b03560074043804304be018c0c189e90dd5021e23084cd0aaa021c278859f065e0c9c6c2833d179e1c5410e82c902c6022c1b98196810f1554043401d85ca079c08d85550ae60a84100801d008607ac07a8087810e1e9a07ac32f1b0a0cf415d823903220bdc11b884e803b097c03181830dd6080c17384e5128e0e0c07a81bd003a043a08dc4cd0356195418886df061a0d9c00f826f0d9a23a437886f70df2192c43d86b30d8e05cc08d820b12da13c414441e78b7612dc16c40b181de33bc45c8311061a0d9c4d38009016216ec07581e70417101424941e78aaa133467783010caa1184278853d08fa208419786f10df22f3c19e821d059221ec1e0842b13dd02c62aa84cd19de06ac62189b109160aec47680eb15820cbc11c80b1046103be0f3820b0ebe09640d588b901dd09663ad8049185d082e0d585bd1172122c07780510416224c2c487610a66264c27885a1052a128c021815b0eaa13440e0420b897e16f4245820b072a162c3b08533132613c414a84a302b607043aa420b835622e4077838308722fd412c41e7811a1d7c2de848b03ce1d8441488991126162c6b7820b09c2125c3ac41e7811a1d7c617855b0b7a122c278874b003e0e8c44c8d350e521d6c02180bb00e6097c4e184bf05fe0aec4ac81e70b3610240ad8c6f0e050236046874a8727118418c831f07250a8e41186f71041023626688210df21b1c37e86490de221ec325855504de007c38782e503561054415804302b602343b0811b14fa0a242788498811b097c2dd83cf05f20aec47682a3011a22ca077c0ef07ee1b52237c53d08c2026454784f114fa261c2158289066619ac1fa4267837623443dd80eb0f4e269c3b0826f0e8a06ac3d380b30516191c42485bd04ce22644a8880888ab02cc61d442b88861c121e1c40b078504f609e872e884f0934492426580f204ec1328a2115c20bda209ca2314ed0f860ba847e877b2bdc1eb41a38a5e068c2c48d6f09cd0dfe20f862486e7186c0fd42898a1e04ac286426989760be20d6c8bb002d04ae0458390802f0a2464e8a0904e209cc00b8b48811f0fbc06c404382561e0439683730ec62d64047878b026e010c3c784cd06fe2f94303841f0e9104ae021878f04d21e2c0d686070efa04ac63284f30ec504ae021878f04d21e2c0d686070efa04ac2dd87910a9e1e141d184cd09e62f7c1148bcf0ec608e40ad84f1041d06b6134878b025616ec3c880430f1e1cb43a4841f077a010c3c783ef18ca03643b184f119da33640d68cc884d3010c3c7812b0b761e442a784170af21bc4134878507da05842484269808601243c7412b95b6010c3c7804904d1010e02185730256023c134405f883202d43d640438086017c263877c8087017c3be872d08261d8c1f08427019203143c586c904fa0a540ad8042884f1cb402f877d0826)))) (q (q (q (ReplayFast.packedGroup 6 0x5ac12484dd14ed03e602184f30e8d03be0b78137001a094455f88370cb200fc40f81ac808703e4077874d008606ec3af404382161d54077874d099a01243ad8499059e09fc0218761098a1aec5dc410b867630ba07cc74f00021d84269872881d331742218d5f07a902c605b8898815b1d0c006880681171ce400687ec80870fac38b4041876202b41e240298052010c020805100221d0c0248232805301044c7802880bf24a416886af047221ec59382f88053010c5a0817100522ef44ca4029808215140b8804300a22d0402f82950a6600a420484170b1607ba014c0e900be24c40a482950a6601042a280f9008601440b88b41014600a42c4858b0f5a176c01f80b1073500a601481ee80bf010c02080510632151407c81711682028c0ad805f12ca0efc34786a30e0620b423d847f08be146c1848463011613340f7408b821605243d68cad14fa133c017803b14f5017e021804101d215140b880511682102420b81ef0116017a07ccb410086010402880e905ca05c42a2814308fa03e20a1c409082e06240f740f981d201044c780f902861fca07cc0410086014407c82990bb61d1a07ccb410146010c0208051007e1eb2074cb7901d2010c0208051001a0372074c043008201445a080f901d2061a119c98f0e71061e021804100a2003439440e9808601040288131082e00340248bd90e72318c3954041808601041138b79008605c407488a3030e1f6a074c5bd02e201045a088a3030e002407484cd00921fcc2a78bb081d3056c051841719721242020cb410146010c2dd85b708fa2de418e873f0e8603e4555872901d20524498856b030e0102074c1310e56094420b87350e1a08cc37e86f90df6198430986c70d520bbc3f38381057e03a439c831109210c76021800d026e201c3ba8ceb0eb6107c5ec4311899a2272187c7c10b7a1fc2186c251157e24d455b865881730c8405c897085db159c259886f0a7230520bfc98517b6256a021c2ed17e6228c0bf830d00860c3a176c8a302fe061c17686e0861f0fac1d4430d830e05fc18742fd95461522176cb41019605c425a42c98ad2219a0f7c74317da0c52067c5610591017e12f80ce8087017c02141a383de068a173c1ef06390896112804285b331d402141f383e6010a041c08300850b3649c80428593350c02141338266010a0a9c15300850b0e60c8042824b07bc09241d783ae010a15ecc7700850abe5008042850f335c02142759386010a132c1ef16b1097e4b4804284b31ad402142479462010a11bc9cb008508c64fa804280bb0174021422d89c2010a115c1ef09cd018e031804283bf077c021420b84be010a0c5c1ef0315081e103804280cb0194021420389c6010a0c1c183008505fe0bf8042830f061c02142018072091a0f3c2cf045507760ee804282e7080c02140dd80221d0a054c5571705027602887a0802303743958173040200442a283e903ce1ce40548565147a082c39f8d65013a010c25f8452841705cc44c40a982e60804008854507d21ce406e81e70e562194685809d874605cc4a68d650d6e010c354867706aa1ca408f8d1e80231ccc0b9820101ba1cac008872f04f215141f48739013a1ca4303873f052e3594054409d82e60804008872f0a8a0fa439c854704f20374395800110521d1404e873f079a0e5204ec25115a23082008c0dd0e56082c39f801103ee330c20c8a4680231cac1288173000220a43a287350e5202743988215097e0e5430e84e10022010a10ac8290b11082e0b9800110521d1410080dd0e56123439c820b0746094409881f70cba197c36386a9145a273427484bf0b5a161c22089ce841700043a289f10e5105ce2db85bd02e508062a3854501ba07b61f68aa281bb08043a2855f0b6e334424584a30e722344399820b05c203742d6848107be161c1af836911321cfc21c821503da1cba06ec20104160aec22087450b6e122c468873319a2128c39c855f1132112c39f82150e5e07b467387290262037210ac325149e010c3948c77105e1622105c2010e8a16dc2128c1e8403000439985bd182e15140dd848b094613c439c83a307d61cfc03984bf09a221940218a3d04be10fa0f5c24918b5079e0ad89f311461cba0dec4d11449065e1c7824303f505ce3a280010e6505c61d5804282c7145c10a850c827f13c41d183a1107221ec215811b0b3214842ab8485049e300208dc4f107460e9c1d0844706da119c53d853705d9043e6b68148820313545e540d382d6101a04ac4610d2a2c12048c99b00921ce2044cc8d10d50186005872a80bf0eac02f8061030e0d6c1b28607087901861dd829d06a2018202fc3ab0876213402f406181960f4c13a405f86b60d9421b402d9abe0224116402186aa010a00ec72f003a1e9c01683a300021e5402f874b00c202443b280210f4a22ac24589b10576020425f85891a5a2d72010c0210f420124016409180421e840168049003a1e9c00088ab005a00743d3805f0e9600843d080010f2a3594045c677008501860a4801d0f4e00043ca80210f4200b416784a104d20124455405f80421e842ed802c80430fac0108898809b105c2ba40298632153c26682af12f5007639780290e2e0072014c02907da1e6a014c029047200741d1833b0b76022c2458765007e0924021809109d211a4224805f0f42) (ReplayFast.packedGroup 6 0xa41f68c0d0ed206c453787cb09aa225c37b86b3145106c64c7807481ef00a407b8109820a1da207bc99b00eb01d43e0802909a20c644a786b71092042407b83cb009210243e5812b1a8904263e0802909a2253c35986d304ca273207bc0a30ed22c0c14e40758f8213c401484d100e903ce07b80f280870424021405d80ba010a031c0630085031e0638042818b0314021413b8276010a0d6c433008501960328042834f10c40214189886a010a078c0f10085040e0818042830f164417141838b2211320bcc5910a05005e2d6801682e716c400b41718b5e005a0b3c2df002d055e170801682a30b4c00b414f85ae005a0a6c5a9002d051e2d58016828716e400b41418b6e005a09fc5bb002d04e62b580168257157c00b402d822e00b2092c53d027d046e29e811a812b14f404a4123875e0f0a041c283010503fe00581d081df09e4257406180c2334a06cc0610f8d0216008800b826e000400b80ef010a002c122816711be028c006806101b210cc45b40d98002005c00580ef010a010c05980d881df03bc000801709e6002a077c001002e002c39280ee810b0034030855f0002005c04284290729021607f80850292010c0088001002e002c1288ae681ff027407f80010223044400b409d885e0b62042c86d057a021203dc26917e10186000801700f616dc04e80610002005c390873f01de049203dc07b100d04562688a1d0de61b4203dc001002e01ec03084d102d60c3439f406180c21cfa088c2dd0461018600080170e42134c014801d01de0182080c2dd002d0116122807f0089036e088804281ab0a8c42340ad815a1f2a060c29f034e01da03ec74308ea1bf432480c10e6a1c3405780db0496035432c82eb05e6045436884d500fa06c40fd407d88ea1bf439a870d0c76092c06a865905e6135403e817503f1035640f80d481fb0b340c181728193060c161405f8192010a011c0fd0eea0404011801700be23443bc405f8046005c0a78149005203f43ba85bb09a2208437c86fb0d8e1aa420b898f0ede26140e389cc804703f43ba81230292156c011827d052a056c02f812b0ef1017e2de80fd0eea008c13e829701460a540a5815102b6048c0a4855b00521344388876b00be264c2328a5906321abc35b86b310f619e442486d303fa0f1c57b81c10746147427a84ed08d62a3c126834480471cac09c87791146056c2de81230292156c07e8775005213440c5805f004e008c14b89930a6611942c585db14b2102402186b708021aa408f89848273228c09181490ab603f43ba815b025733640bc84910edd048e6b68931004e1b2c4bc893081fb00a426883bb0e56048c150827b1ada0dc407e82951132032c0ad86cb02a2053409580010ed216f43bc8cd91a06023c3b7412b802e0b242b58cc48247052444c80290246092c3b4824d047a1cac2dd85bd002e1de447486fd0c262d04388876b0146032406580430d9604b420f81410399048e091812b00c21da2095c12300521c5c09587790272224c6b883d307a20bb4115412b82460ffc2aa812a824700a4268801702461de44748d850df2023c36389cd0edd04ae489876e8247005c0008bf30ed104063b4800d0e5502de109850e80b7016c09540b189e201ca044c20b05fd021e0448c02810b08b407f4019826a021406f4017802e1f3410d80b11892005e00b81010fe602c440780491011005e00b877b09d604043f980b1101e005c3bd8745010e13346818019016d0406058880f002e1dec3a280870f4e319447540b78f76268c02140b18162264400b874501621dec3e6800d18ca2022058c0170ef602c411382670f9902c63f98573016101a613785550201005e04387a7002e1d1439380ee802f005c0218069101e021c27987a680d329bc31080b6802f021c3d3801700d1048621180bf051d03660988a3a802f021c3d3816f002e202405f80b702aa094409888de816f202404387a70e8a30f41484017802e191441185d9105a1b1c32d80b703ee089205bc0870f4e05bc12484d105d20b9c1f081bd03d626d423c819109d20cfc22f84a50fe5005e04387a701b20eec04387a702de15cc393822503e602dc00b884303ed03660ab877e80ab09240b38054810f1d1404387cd044e0364075c6070085036604387cd01d61dec01487e50e4e0296124823f0cba1b1c32d898d0cb222ec458860d001a05ac2688a1d16e60ddc23f818103d607d453a8323043e051c25686650b8207943168223014a103c09081da810f00a4075877b010e03dc06c85450246131c407412383fe0dec37b87f30d662d341f440d9805216f440781ff0dee1acc0914087805203ac3bd82490fca1c9c021816b09a22d0405180c906ea202413e829502a2052c0a185bd1aca203c3f98087054a03643688a970691050e051854502e2203c02482a5028505c605182e50312263c2048bff0fe5050e1f487f2824700a426a80eb0ef6340c3f98b4d0921042e348814881f3032c1838d0c8087010c07c812301f2042c3ad854507d21d540218747028600746b28028828703e42a283e90eaa042c3ad80430e8e30f4394410b913203e607c875f0b7a16dc3b080010e9d03e6021874701f20074014810b020a1d840b58ccf0d661bdc35c86610e522e54049874f029e1d32085c729021612443aa410b80861d1c07c801d0052)) (q (ReplayFast.packedGroup 6 0xa400e8003099a00dc01c83bb0e6a1c3403f814904c204e4088827f008a078c0d388b6807300a400e84cd01b2105c44b86fd0dee1be432486130d1a1acc36382c5124e00e409880bf0242075445a817700b217ac057870d00cd00e606c8029003a00e40a484cd112e1be436389270dee1acc16286fd0c92198411480af0e1a081403381968073043c09c80d90092022c251811104fe011404e810d050e0d6a01bc0370ed200e402b40a5840602aa04dc5890736162a01bc057000604dc01b8251013605ac26880c3047e132c32c802f1176072405240c38006003406c812b035a05042c5409b8006027c02bc011006d0116080809a806f011401b87690073002c0118764806f011406187cb0e4a1f8401b80a5018601143e5800b00521e9201bc0c3008a1f2c078816b048a04dc00684d101ca2afc41b8659007200dc45888bb03f211fc1bb88dd00ad03c63e580ad00161e9402f80e1162e0a6a061c045000603d404fc00b00520072022c0450e55026e07882b480ff08a40bb8165003e09bc2aa88210de21bf432586610c92044c30a828b0186027c04d81d8808b1d0c399804502360a141dd802902d6136c08a8739011e223451485550d6604f437b81fe808b1cac39980d900fe007402280ac80ff13cc056404584a200a40b584d1082e01fc022846d17b2023414086230dfa04a41d08181037218ec10e838503f1013e202804e825b16246b784b10455027604e8076815708b453240a181560282062c0c50969046e279801c821f04e400b410984160bda00bc283002d03fe0a8817081f7053c03d4021804204ec12c81c281ef04ec03b40e58746104a04ec13902ce0272070c2790016007204ec1dd0565017602e806311ea0272069c26f05261ee2066c8b901f233a425a409d855e0022038c82300e1024e37e86f70c9201c63598a088097053c0b840158312163a001c0150f96000c04e8795012613cc24f8768805713c45e740038126000c6068769002a1f2c04e84f30f29000e00a87cb013a1e54001802a802f077c04180f10571000e049801701b200543e584cd08c2341c0cf87c1013a1e5400a87cb01460c5c0ba804b0126005c06c8547013a000c370404b802e036400a87cb018e0dec399400380061a0c1668133019a012c601807100ba053411b8186813b024c00a87cb002e0364399809d0ed2303413c87c106b20dec02f409d805200543e5801701b202745a686b30dee01d204ec02904ca00543e5873309221f0401f84dd1241024e00b83eb01b101d604981ff00be043a00ac01701b20fac04e8075002a1e5204ec0750f2a027402740b3807e05bc059812d12ba25f40bf85ff0c02107445d86a515f235a440c409d80ea1e5400b80d9080a0fa43b487c10e66034c04e8389040610a41db8be902f6298a04ec3e90f8210143b4801701b21ccc01f80750f2a05bc1d1809d0e3e1ea406bc26f01730fac45b8c7101460c4c4ce409d881206b407f8a2680eb027400b80d901720cec06b83eb00ea0bf206bc73301720e8c01484d1002e03641da83eb093e1da4132803f184a0c4c13c81e109562ad205cc7c10922027400b80d907de00a46068108813b29bc00b889901b100562a380150ed229bc03ac01701b23034043818306ba10a405e4015802e03640b784610e32035c03a860d103e22ec085847912da11ec1cf8565097e133c189817b013a02e41be826308121ccc0598cb7025a0a340bf826d04e2075c2e080e1002a03ea06bc46101ae269435986d30d721924357887b1072005c06c81ad02de007c3de871901720394531838902f629bc51c84f1120a028c08d828d0a4a1662072c46101ae269435c8649002e03640d6825b020a1ea45378356817305bc23080170172036206bc01701b206b40b784bf017316342c7853102f6233203ac62302de1ef438c807509d213c4537812b02e204040ab87330f52042c03b80b304de0bec323807902b2184425f84cf0a12161c0d98b73025a10240c985c880eb1b4431186bd02de007c230801701b21ef438c8485090e0cc40c9819500ea13042678733016602e428a89b516e629dc1ce803500721f041f7834f062611ec35c882d0c9232dc14685c707ae149429581fb01ca111420783f881731af43998461003e121c0d780b30bfe04b406b4075802e036439980b30da207ac381816f003e1c644d286b90c92042c415828d0a4a283c5378101063608c455a402b89e61da200bc0170e65003e0aa800e802f005c3b4802b0f2a05bc05d8075099a1f2c1dd8155073e1ea4137828d0c8e212407b84bf187a1ef438c8af7187202e41fa8471028e10442788214828f0eec015879502aa083203ac02b0f2a005c3b48c3d0f8205bc1dd80750f96055407b89a5090503de05d86b90d6e1924424828d04de1ea41ab8409133d01d601580170f2a09dc3b440178e6600ac3ca80750f820eec00b80f702aa122c27883a300e6348425f8589058e163a07bc0bb0f96153c0f4401780ea1f040158795077601243e581550a8e122c1f183bb00561e540aa812b02e6005c0ab84810b1101d6251802b0f2a0eec03a87cb02aa25ba03ac02b0f2a31f4399402b80ea1ccc0148b410146228c0c688b9085a00ac0a5876909221f0401f84c906321adc33c88490686331c19883ad06720fec11a81471b26061a03ac0f700ea) (ReplayFast.packedGroup 6 0xdc0058001000600bc01c8105035600b438e87cf01c6052449884a11ada009c0d2818a806f00dc01cc02f049205ac00580010006134401c8047008a0e8c0de86cf0db61b44369887b0c5622ec33a87d300961d0c01f8a33036a06445f884a10576242c0a4807901022a3c53e8a208097002c0008bf3000501160058001008a011e01c800b0002000c017824902d606ac01684d100960b446b287f1061e305c4518b41034601ec0138055031606941f28338807300bc00e8039074606f4369816b09a201c201cc00b000200e4022c02d0ffd00e6017801d02d6134401c83a3070e06f201cc02f0492002c00e832d02d600b43e787ed0e7202ec02b402f807200bc011804500ea1bc441c887b0016153c13c84c505762a142754045807200bc011800b0002000c02283a300920144023840501de068417a8aff037d011e005854f09a200aa022c00b0072153c01780230002000c01684d10fda0134378883910f609e426282bb05aa2a1424f84050342126c1f2849d042d00e60178023008a13ac0058001000600b40178023008a011c2688bb90d9e22641da83eb0b7a27f401c8b92808f22e435580cb19d101160178023005a012c02288b9114606143554045801600bc011800100060e8c022848b0b7a1d0c2ed88b900b1011626880b1001500be0178037882a0072017c02f003a00b400580370ef21fc41d18d3509d500de005800100062fcc017c01d005a00dc01787f0806f0074016800b0002000c2de8037008a0e8c69a848b0eea05144658972808b16f43b787ed091602fc0dd8352806f002c00080030b7a00742688045074634d42458775028a1acc3698517047200da017c00b074634d40ba84d10fc2201c18c814503821adc35984f509da19e442486a90da60d040918427005d01160058001005a0c3c3b78053091500be19a8a210cd2111c596824e805b00b40238061011d00b602284d10016011c2a785d50de21bf437b86f90df621ec31d862b0d661b1c354806100be05ac1248a750fa62f1c5aa8ba103d607d40e4837708be13a427a84a5032206d401780e303b618bc20f8a7b0059017e02f804680c3002c2a785d50df21b1c37b86b30de221ec41c84d109e2118429e8d011b0a2c1404c8bcf02be32c423b824d03e20dbc2fd8a7a808f002c03e804680970184028404780160004001804b07d2264c023404b809601a400e404b801614f423084f1067625b40258d3480ab002c09682350ac205e2022c00b008a153c03f805502ea3404047407f801601f4022805f80be01a64cd802280bf002c2a7801d02ea340402f877518fa1caa02fc001000601a4149814880ab03ac00e404580aa03ac02a800b003a007c19d808f1a6a13c4230832d008a25b202ac00b00aa017c011807d820a124202fc4a31172016400580011326000a02cc31518b10156005805500c205f42a240558016037400e8175003e134405d8059020a30e4181831f00aa0a34292852908f21abc35c86b70d6621ec2ee88490da613dc53c8ad915ee308c0f54059803a002c19d80010006014c0074057831e01560ba84d10c8e191442485d9105a1b1c57b82e916aa07ac195821f1651003e1f6800f008f011c3bc4053803a05d400f800b09a234d427884611252012e1968045874e0e84357823d107221ec4c3809902be10ac19980418cd219bc127823b0aae111c582403989b235b201bc2f905fe04ec485400d82060ac2005c00d0016053c12c813f05f10036005813f01f60034005801d008a00dc09f8039049213440ba809300e207fc31b87250fc21d0c02a81f9020e115402987f10c8e19142468849105a201c5aa8ba1008100e600e8037008a05d400f800d09a20924038826b0c6e01540fc81f500a600e40a4810b04de073c0e981cb0c7e191456985d9105a060423c80310a4e039c0cc86190142171201cc00b0256050c09680fe806f002c09f8039006e052201cc00d003a011401c84ef049213440ba874304b601c432286370bb220b45aa81f903ea0ddc0c081690402072c0ae4045807200740ba80450ef213441144045801a002c09f848a801b0034005813f01f5010620c80b500820ef2006c00b003a00344b686b90c5606740c085a70291003600e8175001a134401c82290ef100e6005813f025604b4025400d8016003400e813f09a225b435986f7006e052441082fb0e8602ec44c8806806f04e40a888e101fd0036133800b8006002c0068039026200dc022805909a2092c02b80d900be04bc20f86fd0cc20bbc15d80ef0d06118407c896a80bf092c268805701b204c43f88a1d07461b64354811908b50166022800d026200e401b84d10496016463280d880b30eec0db80ac808b003401c84d10496011402b80d90282226202bc3bb1842022a022c0370282318a005c039006e00740058175002201f43a1805901b1003601b8003008a015c00680cd01b1015e67988b9018901160018045000600dc02b808500be01fa042c0d9015a01244cd808a80ff33cc070829680af000c01c8037003a002c0ba80570e86016608a8c650e71015e01c801d0006002c03e80d88073000c01c8029008b021400e40398006027c3a18037000600e4014801d099a011420f8131011a15fc12182550dfa1bdc37d86610c921acc3548b4f058a1c341c58c65023a1ce41d18458808b))) (q (q (ReplayFast.packedGroup 6 0xfac1da80b90412008c2538331098628cc08f81270ce219ec33982f70c9621ec32488bb057632dc5aa8c5d00dd00be00b83a30076009c00188070052007400f802b00121de401f816f00161c9425f84cf098200340a4855b04de0fac1da80b900460cc420185091ad2229a006c013001a08c410440098016000c403800918ca13ac0a487f109e2156c1d18d1d010d00ae013801700520074392800b005600bc3bc816f006624a435786b30da604944824033804e000c00b880700520074015802f0ef205bc204803b011e1fc401f83a301ca08e401280d702910096009827f004900be00f800b0006201c0048c6502921fc42ad83a309d613c408c8be2805710240138003002e201c014801d0076002c25f8379098203b42ac844307e600ac3bc800d029209bc04a826f02de000c403808f0fe200fc1d180b88057002c001880700120524137809509d5005e0138029003a13cc00b402585ee04ec06040178016153c1728027002a00a400e801f099a005c2ba86f10df21bec41c887b0d8e1aa4012846109e22a1448280990a1e045c02d4025899a002c2a785750df61aa437c86c70dee1acc33a86f110f600ec01382e5011e045c012802f07420e8c015876f15f2082c0ad820e805f009c22e81630a2e04d41c880330e3900960058443004a32b43b7402b8076023c00582b70c7a00bc1c6860a802f005c00584f10a9e00d45a94017899a009c00a8029003a007c005854f011e00ac27680351a2e2f8c38183a3107a1dbc4108017029100d6005854f089e231a015c03b002a023c20d840d056e00ac31e802e8057002c58d802a805f1334005854f05ca009c035806d0e3a095c1d188788057103420d8221004e00a400e802f014e019c015402f883610341538653002a023c00580270052133400e801f0a9e00bc4e38d5f01aa0b940a482cb0526049c1d282f10edd00be110866b002a002c223844f08a20cd401a8345005e182a01ac163167a1b6a015c02700521334114801c801b00d400680db04b200ac0ef8206804b009c005844318ba115c15d811f0211005e16780528013009c1058035046e00ac00b813b00ee03240044017804e082c11b801705ee010c10482ab01fa0d9a006c13b04b223d403b81dd001a081a00bc027002e036c1f78063004a1bb401b83da8077004401d87430016153c001873f099a00f43958c650e722ee436783eb02c100f60058027005200742a7816f1a0100ee008803b0e8600f4275872a807b13340138029003a05bc01e80a306d6098201ec02700520074005854f004100ee001873e80430fac1da88b707b210241898328801f094c1cb803d0db618ac4da4003877601040078027005200740b78003083202fc0b680110091000e1dd8041001e002c0138029003a05bc00f8001000600842de87250fc2013405d8c39063e00ec137828d0c7e191c322887b0c0a21244168046807701341dd8041001e009c014801d18720c8418f80bb0016000400180210b7a1f84392816f029212840c8804f00a2118c2ab84c115f200ec35c852b11a501461108799051a278432382a90c0a2b5a027c3bb0082003c0138029003a013405d800b0002000c01085bd0e4a05bc00f855908162bdc63786930bfe1c0c59584f701d1013600580010006009c01085bd009301043a1404794fa2a3c53c8af715f20d12020c027008200a400e82770082009c014801d02de105c005854f009213341948739009a0f2418986f70da21acc641847907d2117c1f68097066e13a4160834c80830eec00a403b801611e435986d30d5e007c43d86dd04e209cc1eb84ed141d00d60328034806f14c41db8082802f1f5c00b803680730004001403781b60f74031830a806b32ec02e402b818e0022011c3fd0033060c1f340158016003c2a7801500461dac38887750e56133400e804d0176007c37886fd0df2066c5d2836310f61774363817702ca0c7c1d783b109ee00641eb87e30152084c5794015801e002c0008003004e082c014801d099a00540158293041e05240ad821880570e8c266800b0a9e00aa00ac015076500be01d813514c212f200ac01f099a002c2a78091009a02ec37886fd0dee1be45d2836310f6177435986c706060c7c1d783b115b213dc00c8c2301a202dc2cd400f801600040018027001e1de43ba872b0b7a00542ed898f0edd0056067809b0ac6029400a8a64801f002c0008003004e082c014801d005e101402787250fc2201c3a180d3001e1fc418c83a3006e0d1c01a81a1038900de05d867b006e19ca007c00b004e00a400e80010006003c017c00b0002011c4038743005e176c028402f804e00a400e87430176002c3f0872509e2000c0288319074601cc26784c10082015400f800b04de00e45478a7d005d010601d8135008101560a4801300a70b6c07b810880a3266c3f840478016000400180270b7a09d404482bb023e011c123840900a2261435086a710f61b1c5428bb90a9a2192028c5bd045d011e00580010006009c2de8275057600a400e80471986106400e81bb02922a9c4628702808f009c022c5bd0041010606f8a51068d00e605d870b0e0600de32488271176097465a402f88560d12016c461001613c449482d10d5e1acc41c887b0da6261c0af8099194610ac482833307420e9c02040278072002c2a7802f055a) (ReplayFast.packedGroup 4 0x1d0a009c0110002009c014801d002e002c0d580130292042c2ad81610c7d004e00580390012004c25081e7035215bc07982b0802f05bc004801b001500460008027001600e4014801d0012023c00b85bd001a004462b80cf000e00141dc86550165005e005808f004e00a400e800102de00240078743099a153c20f828f01460082007c027001600a400e800102de002400d872501661fc2000c027001600a400e801f0002002400784f10096005c2a7841f146a361419e84cd0de21be437d8031042221ec36386a9022e0a2200bc00b0ef231940cf83eb076a008c00c835d0179003e0058039004e13ac047872b0ede003c3bc85bd001a315c0678a64801f0dec004400d801600e40138203085e2562004c00b0072000c013800b00120c143ec800d0fc21334007898710760b12007c0030fb20c241818305011e0d843e7400d835a16f40a9825f060100260138045004e002c00b8029003a007c01580090ef205bc007800d12521acc3698bb9005900360078461004e000c00b88070052007400f802b00121de40b7800b097e00bc00687f102920fbc2ad826f076a058431f86af051a11ec05183130971003e0138003002e201c014801d0076007c01580090ef205bc0058725011e1fc401f83a3005e003c0728239048200940a4855b04de)) (q (ReplayFast.packedGroup 2 0xc3ec8735004e00a400e87e1002e0002004c00b0072000c0078015035600240088807132607b460b40098006003c0058039004e00a400e80150e420024008880713260fa439f80b30fd900460138003001e00a400e8015002e1cfa007c04b0022009c014801d000205bc00c800f07de004a00cc00b19b2) (ReplayFast.packedGroup 0 0x2c0138003007200243ec80010b7a003462b80cf000e001418040018012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296215 : (runProg 6 (evenMask 217) (s2296215,get4 s2296215 0) p2296215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h48 h50 h52 h56 h58 h60 h64 h75 h91 h92 h94 h107 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2296215 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4130,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1115,(R u101 Z2311 101),Z3434⟩,⟨(R u7 Z338 7),(R u121 (R u91 Z1276 91) 121),Z2594,Z3665⟩,⟨Z679,Z1659,(R Z2855 u120 120),Z3881⟩,⟨Z901,(R u101 Z1938 101),Z3186,Z4002⟩⟩,⟨⟨(R u65 Z66 65),(R u7 Z1149 7),Z2346,Z3508⟩,⟨(R Z410 u11 11),Z1447,Z2683,Z3758⟩,⟨Z759,(R u50 Z1732 50),(R u57 Z2923 57),Z3921⟩,⟨(R u91 Z952 91),(R u56 (R u48 Z2025 48) 56),(R Z3236 u64 64),Z4025⟩⟩,⟨⟨Z164,(R u56 Z1189 56),Z2382,Z3564⟩,⟨Z460,Z1557,(R u56 (R u50 Z2754 50) 56),Z3789⟩,⟨Z811,(R (R Z1839 u44 44) u52 52),(R u124 Z3095 124),(R Z3955 u76 76)⟩,⟨Z1019,Z2135,Z3317,Z4067⟩⟩,⟨⟨Z289,Z1220,(R u57 (R u50 Z2490 50) 57),Z3619⟩,⟨Z599,(R u91 Z1597 91),Z2788,Z3837⟩,⟨Z869,(R u101 Z1895 101),(R u121 Z3136 121),Z3979⟩,⟨Z1058,(R u107 (R u75 Z2200 75) 107),Z3352,Z4099⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4139,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R Z1127 u94 94),Z2329,Z3443⟩,⟨(R u7 Z343 7),(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2618 u52 52),Z3707⟩,⟨(R Z699 u94 94),(R u37 (R u1 Z1678 1) 37),(R u56 Z2863 56),Z3885⟩,⟨(R Z912 u114 114),Z1957,(R (R Z3206 u94 94) u122 122),Z4007⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1165 71),Z2361,Z3514⟩,⟨Z444,Z1473,(R u37 Z2703 37),Z3762⟩,⟨(R u48 Z768 48),Z1756,(R u57 Z2927 57),(R Z3939 u76 76)⟩,⟨(R Z966 u67 67),(R (R Z2058 u112 112) u120 120),Z3247,Z4050⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R u56 Z1195 56),(R Z2408 u43 43),Z3570⟩,⟨Z485,Z1569,(R u50 Z2760 50),Z3803⟩,⟨(R u1 Z825 1),Z1852,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z3961⟩,⟨Z1023,(R Z2142 u58 58),Z3322,Z4074⟩⟩,⟨⟨(R Z296 u69 69),(R Z1232 u120 120),(R u121 Z2525 121),Z3644⟩,⟨Z609,(R (R Z1627 u28 28) u30 30),Z2806,Z3855⟩,⟨Z876,(R u101 Z1901 101),(R u121 Z3143 121),Z3984⟩,⟨(R Z1072 u69 69),(R u107 Z2251 107),Z3373,Z4103⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1135 7),Z2335,Z3456⟩,⟨(R u71 Z365 71),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2632,Z3713⟩,⟨(R Z704 u94 94),(R u101 (R u65 Z1704 65) 101),(R u56 (R Z2882 u52 52) 56),Z3899⟩,⟨Z917,(R u37 (R u7 Z1973 7) 37),Z3211,Z4016⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1172 71),Z2373,Z3521⟩,⟨Z451,(R Z1494 u94 94),(R u101 Z2729 101),Z3776⟩,⟨(R u48 Z774 48),Z1765,(R u121 Z2940 121),(R Z3944 u76 76)⟩,⟨Z982,(R u57 Z2074 57),(R Z3260 u123 123),Z4054⟩⟩,⟨⟨Z261,(R u56 Z1200 56),(R u48 Z2439 48),Z3596⟩,⟨(R (R Z489 u73 73) u76 76),Z1581,(R u56 (R u50 Z2766 50) 56),Z3827⟩,⟨(R u65 Z847 65),Z1868,(R u57 Z3110 57),Z3966⟩,⟨Z1030,Z2154,Z3327,Z4080⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1244 57),(R u50 Z2547 50),Z3652⟩,⟨Z635,(R (R Z1631 u28 28) u64 64),(R u56 Z2811 56),Z3873⟩,⟨(R u50 Z880 50),(R u37 Z1907 37),Z3155,Z3988⟩,⟨Z1077,(R u37 Z2278 37),Z3385,Z4112⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u7 Z1143 7),(R u48 Z2342 48),Z3500⟩,⟨Z386,(R (R Z1338 u92 92) u122 122),(R Z2645 u123 123),Z3742⟩,⟨(R u7 Z719 7),(R u50 Z1726 50),(R u57 Z2919 57),Z3909⟩,⟨(R Z943 u27 27),(R u101 (R u71 Z1999 71) 101),(R Z3232 u64 64),Z4021⟩⟩,⟨⟨Z158,Z1182,(R Z2377 u112 112),Z3531⟩,⟨Z455,(R Z1498 u94 94),(R u101 Z2742 101),Z3783⟩,⟨(R u48 Z778 48),(R Z1814 u67 67),(R u121 Z2944 121),(R Z3948 u76 76)⟩,⟨(R (R Z996 u28 28) u52 52),(R u121 (R u107 Z2102 107) 121),Z3294,Z4063⟩⟩,⟨⟨(R Z270 u5 5),Z1209,(R (R u48 Z2459 48) u64 64),Z3615⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),Z1588,(R u50 Z2770 50),Z3831⟩,⟨Z859,(R u101 Z1889 101),(R u57 Z3117 57),Z3970⟩,⟨(R Z1046 u5 5),(R Z2167 u122 122),Z3335,Z4085⟩⟩,⟨⟨Z334,(R u121 (R u91 Z1265 91) 121),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3658⟩,⟨Z665,(R (R Z1654 u92 92) u94 94),Z2824,Z3877⟩,⟨Z885,(R u37 Z1913 37),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3997⟩,⟨(R Z1102 u30 30),Z2299,Z3401,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4131,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1123 u94 94),(R u101 Z2313 101),Z3436⟩,⟨(R u7 Z339 7),(R u121 Z1279 121),Z2613,Z3666⟩,⟨Z680,(R u37 (R u1 Z1666 1) 37),(R Z2856 u120 120),Z3882⟩,⟨Z902,(R u101 Z1939 101),Z3187,Z4004⟩⟩,⟨⟨(R u65 Z67 65),(R u71 Z1158 71),Z2348,Z3509⟩,⟨Z440,(R Z1469 u30 30),(R u124 Z2693 124),Z3759⟩,⟨Z761,Z1734,(R u57 Z2924 57),Z3929⟩,⟨Z956,(R u56 (R u48 Z2028 48) 56),Z3240,Z4029⟩⟩,⟨⟨Z179,(R u56 Z1191 56),(R u48 Z2385 48),Z3566⟩,⟨Z462,Z1562,(R u56 Z2755 56),Z3791⟩,⟨(R u1 Z814 1),(R (R Z1842 u44 44) u52 52),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R Z3958 u76 76)⟩,⟨(R Z1020 u92 92),(R (R Z2138 u44 44) u58 58),Z3318,Z4068⟩⟩,⟨⟨Z290,Z1222,(R u57 (R u50 Z2493 50) 57),Z3620⟩,⟨Z602,(R Z1603 u79 79),Z2799,Z3839⟩,⟨(R u50 Z871 50),(R u101 Z1896 101),(R u121 Z3137 121),Z3980⟩,⟨Z1060,(R u107 (R u75 Z2203 75) 107),Z3353,Z4100⟩⟩⟩,⟨⟨⟨⟨Z35,Z4160,Z35,Z35⟩,(R Z1128 u94 94),(R u48 Z2330 48),Z3446⟩,⟨(R u7 Z344 7),(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2619 u52 52),Z3708⟩,⟨(R Z701 u94 94),(R u101 (R u65 Z1692 65) 101),(R u56 Z2869 56),Z3886⟩,⟨(R Z913 u114 114),Z1958,(R (R Z3207 u94 94) u122 122),Z4008⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1167 71),Z2362,Z3515⟩,⟨Z446,Z1487,(R u37 Z2710 37),Z3763⟩,⟨Z770,(R Z1761 u114 114),(R u57 Z2928 57),(R Z3940 u76 76)⟩,⟨Z970,(R (R Z2061 u112 112) u120 120),Z3252,Z4051⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u56 Z1197 56),(R u107 Z2420 107),Z3589⟩,⟨Z486,(R Z1574 u27 27),Z2762,Z3806⟩,⟨(R u65 Z840 65),Z1864,(R u124 (R (R Z3103 u92 92) u123 123) 124),Z3962⟩,⟨Z1025,(R (R Z2143 u44 44) u58 58),Z3323,Z4077⟩⟩,⟨⟨(R u7 Z303 7),(R Z1233 u120 120),(R u121 Z2529 121),Z3645⟩,⟨Z612,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u56 Z2807 56),Z3861⟩,⟨(R u50 Z877 50),(R u101 (R Z1904 u69 69) 101),(R u121 Z3144 121),Z3985⟩,⟨(R Z1074 u69 69),(R u124 (R u107 Z2252 107) 124),Z3375,Z4104⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u7 Z1137 7),Z2339,Z3458⟩,⟨(R u71 Z366 71),Z1322,(R Z2641 u123 123),Z3715⟩,⟨(R u7 Z707 7),Z1712,(R (R u56 Z2883 56) u64 64),Z3901⟩,⟨Z921,(R u37 (R u7 Z1974 7) 37),Z3227,Z4018⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1174 71),Z2374,Z3524⟩,⟨Z452,(R Z1495 u94 94),(R u101 Z2732 101),Z3778⟩,⟨Z775,(R Z1787 u43 43),(R u121 Z2941 121),(R Z3945 u76 76)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z2086 u43 43),(R Z3262 u123 123),Z4055⟩⟩,⟨⟨Z264,(R u56 Z1201 56),(R u48 Z2444 48),Z3610⟩,⟨(R (R Z490 u73 73) u76 76),Z1583,(R u56 Z2767 56),Z3828⟩,⟨(R u65 Z849 65),Z1869,(R u57 Z3111 57),Z3967⟩,⟨Z1032,Z2156,Z3328,Z4082⟩⟩,⟨⟨(R u71 Z322 71),(R u57 Z1245 57),(R u50 Z2548 50),Z3653⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u56 Z2813 56),Z3874⟩,⟨Z881,(R u37 Z1909 37),Z3158,Z3989⟩,⟨(R Z1097 u30 30),(R u37 Z2281 37),Z3386,Z4113⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u7 Z1145 7),(R u48 Z2343 48),Z3501⟩,⟨(R u1 Z392 1),(R (R Z1339 u94 94) u122 122),(R Z2646 u123 123),Z3754⟩,⟨(R u7 Z720 7),Z1727,(R u57 Z2920 57),Z3912⟩,⟨(R u91 Z945 91),(R u101 (R u71 Z2000 71) 101),(R Z3233 u64 64),Z4022⟩⟩,⟨⟨Z159,Z1183,(R Z2378 u112 112),Z3534⟩,⟨Z456,Z1553,(R u101 Z2745 101),Z3784⟩,⟨Z798,Z1818,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3949 u76 76)⟩,⟨Z1003,Z2117,(R u124 Z3297 124),Z4064⟩⟩,⟨⟨Z285,Z1210,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3616⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R u91 Z1590 91),(R u50 Z2771 50),Z3832⟩,⟨Z864,(R u101 Z1890 101),(R u57 Z3118 57),Z3971⟩,⟨(R Z1049 u5 5),(R Z2168 u122 122),Z3337,Z4086⟩⟩,⟨⟨(R u7 Z335 7),(R u121 Z1268 121),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3660⟩,⟨Z674,(R (R Z1655 u92 92) u94 94),Z2843,Z3878⟩,⟨Z891,(R u101 Z1934 101),(R (R Z3182 u30 30) u64 64),Z3998⟩,⟨Z1103,(R u101 Z2304 101),Z3408,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4135,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1124 u94 94),(R u101 Z2317 101),Z3437⟩,⟨(R u7 Z340 7),Z1288,(R Z2615 u52 52),Z3670⟩,⟨Z682,(R u37 (R u1 Z1672 1) 37),(R Z2857 u120 120),Z3883⟩,⟨Z904,(R u101 Z1940 101),Z3198,Z4005⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1161 71),Z2349,Z3510⟩,⟨Z441,(R Z1470 u30 30),(R (R Z2696 u114 114) u120 120),Z3760⟩,⟨Z764,Z1749,(R u57 Z2925 57),Z3935⟩,⟨(R u91 Z958 91),(R u48 Z2029 48),Z3241,Z4032⟩⟩,⟨⟨Z183,Z1193,(R u48 Z2386 48),Z3568⟩,⟨Z483,Z1563,(R u56 Z2757 56),Z3792⟩,⟨(R u1 Z817 1),(R (R Z1843 u44 44) u52 52),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),(R Z3959 u76 76)⟩,⟨(R Z1021 u92 92),(R (R Z2140 u44 44) u58 58),Z3319,Z4069⟩⟩,⟨⟨Z293,Z1225,(R u57 (R u50 Z2497 50) 57),Z3632⟩,⟨Z603,Z1606,(R (R Z2800 u114 114) u120 120),Z3853⟩,⟨(R u50 Z873 50),(R u101 Z1898 101),(R u121 Z3138 121),Z3981⟩,⟨Z1064,(R u107 (R u75 Z2205 75) 107),Z3359,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4161,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1129,(R u48 Z2332 48),Z3452⟩,⟨(R u71 Z362 71),(R (R Z1312 u28 28) u58 58),Z2623,Z3710⟩,⟨(R Z702 u94 94),(R u101 (R u65 Z1698 65) 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z3895 u76 76)⟩,⟨(R Z914 u114 114),(R u37 (R u7 Z1962 7) 37),(R (R Z3209 u94 94) u122 122),Z4012⟩⟩,⟨⟨Z87,(R u71 Z1169 71),Z2365,Z3517⟩,⟨Z447,Z1489,(R u37 Z2716 37),Z3764⟩,⟨(R u48 Z771 48),(R Z1762 u114 114),(R (R u57 Z2929 57) u58 58),(R Z3941 u76 76)⟩,⟨Z971,Z2064,(R Z3258 u123 123),Z4052⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),(R u56 Z1198 56),(R (R Z2432 u79 79) u112 112),Z3591⟩,⟨(R (R Z487 u73 73) u76 76),(R Z1579 u27 27),(R u56 (R u50 Z2764 50) 56),Z3823⟩,⟨(R u65 Z843 65),Z1865,Z3105,Z3964⟩,⟨Z1027,Z2144,Z3324,Z4078⟩⟩,⟨⟨(R u7 Z312 7),Z1235,(R u121 Z2532 121),Z3647⟩,⟨Z615,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u56 Z2808 56),Z3866⟩,⟨Z878,Z1905,(R u121 Z3149 121),Z3986⟩,⟨(R Z1075 u69 69),(R u124 (R u107 Z2257 107) 124),Z3382,Z4105⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u7 Z1139 7),(R u48 Z2340 48),Z3495⟩,⟨(R u71 Z368 71),(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z2642 u123 123),Z3733⟩,⟨(R u7 Z713 7),Z1723,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3903⟩,⟨Z924,(R u101 (R u71 Z1988 71) 101),Z3229,Z4019⟩⟩,⟨⟨Z141,(R u71 Z1175 71),Z2375,Z3528⟩,⟨Z453,(R Z1496 u94 94),(R u101 Z2736 101),Z3780⟩,⟨(R u48 Z776 48),(R Z1791 u43 43),(R u121 Z2942 121),(R Z3946 u76 76)⟩,⟨(R Z993 u52 52),(R u121 (R u107 Z2093 107) 121),(R Z3263 u123 123),Z4056⟩⟩,⟨⟨Z267,(R u56 Z1202 56),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3613⟩,⟨Z557,(R u91 Z1584 91),(R u56 Z2768 56),Z3829⟩,⟨(R u65 Z853 65),Z1870,(R u57 Z3112 57),Z3968⟩,⟨Z1041,(R Z2164 u122 122),Z3331,Z4083⟩⟩,⟨⟨(R u71 Z332 71),(R u57 Z1253 57),(R u50 Z2560 50),Z3654⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1641,(R u56 Z2815 56),Z3875⟩,⟨(R u50 Z882 50),(R u37 Z1911 37),(R (R Z3179 u58 58) u64 64),Z3990⟩,⟨(R Z1098 u30 30),(R u37 Z2285 37),Z3388,Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u7 Z1146 7),(R u48 Z2344 48),Z3505⟩,⟨(R u1 Z395 1),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u124 Z2681 124),Z3756⟩,⟨(R u7 Z725 7),(R u50 Z1728 50),(R u57 Z2921 57),Z3915⟩,⟨Z947,Z2011,(R Z3234 u64 64),Z4023⟩⟩,⟨⟨Z160,(R u56 Z1186 56),(R Z2379 u112 112),Z3545⟩,⟨Z457,Z1555,Z2748,Z3786⟩,⟨(R (R (R Z807 u76 76) u79 79) u112 112),Z1819,(R u57 Z3010 57),(R Z3950 u76 76)⟩,⟨(R Z1017 u92 92),Z2124,(R u124 Z3303 124),Z4065⟩⟩,⟨⟨Z287,Z1213,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3617⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R u91 Z1592 91),(R u50 Z2772 50),Z3833⟩,⟨Z866,(R u101 Z1891 101),(R u57 Z3124 57),Z3975⟩,⟨Z1051,(R Z2169 u122 122),Z3339,Z4093⟩⟩,⟨⟨(R u7 Z336 7),(R u121 Z1270 121),(R (R u50 Z2566 50) u58 58),Z3661⟩,⟨(R Z675 u30 30),(R Z1656 u94 94),Z2850,Z3879⟩,⟨Z892,(R u101 Z1936 101),(R (R Z3183 u30 30) u58 58),Z3999⟩,⟨Z1109,(R u101 Z2307 101),Z3412,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4138,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1126 u94 94),Z2325,Z3439⟩,⟨(R u7 Z341 7),Z1296,(R Z2616 u52 52),Z3703⟩,⟨Z685,(R u37 (R u1 Z1677 1) 37),(R u56 Z2862 56),Z3884⟩,⟨Z907,(R u101 Z1941 101),(R Z3205 u122 122),Z4006⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1163 71),Z2354,Z3512⟩,⟨Z443,(R Z1472 u30 30),Z2700,Z3761⟩,⟨(R u48 Z765 48),Z1753,(R u57 Z2926 57),Z3937⟩,⟨(R u91 Z961 91),(R u56 (R u48 Z2031 48) 56),Z3246,Z4033⟩⟩,⟨⟨Z186,Z1194,(R u48 Z2392 48),Z3569⟩,⟨Z484,Z1568,(R u50 Z2758 50),Z3801⟩,⟨(R u1 Z823 1),(R (R Z1844 u44 44) u52 52),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z3960⟩,⟨(R Z1022 u92 92),(R (R Z2141 u44 44) u58 58),Z3321,Z4070⟩⟩,⟨⟨(R Z295 u69 69),(R Z1231 u120 120),(R u57 Z2499 57),Z3635⟩,⟨Z605,Z1614,(R (R Z2802 u114 114) u120 120),Z3854⟩,⟨Z875,(R u101 Z1899 101),(R u121 Z3142 121),Z3983⟩,⟨Z1067,(R (R u107 Z2217 107) u123 123),Z3372,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4167,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1132 7),(R u48 Z2333 48),Z3454⟩,⟨(R u71 Z363 71),(R (R Z1313 u30 30) u58 58),Z2627,Z3712⟩,⟨(R Z703 u94 94),(R u101 (R u65 Z1703 65) 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3897⟩,⟨(R Z916 u114 114),(R u37 (R u7 Z1971 7) 37),(R (R Z3210 u94 94) u122 122),Z4015⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1171 71),Z2372,Z3519⟩,⟨Z450,Z1490,Z2722,Z3775⟩,⟨Z772,(R Z1763 u114 114),(R u121 Z2939 121),(R Z3942 u76 76)⟩,⟨Z976,(R u57 Z2070 57),(R Z3259 u123 123),Z4053⟩⟩,⟨⟨Z247,Z1199,(R u48 Z2437 48),Z3595⟩,⟨(R (R Z488 u73 73) u76 76),(R u91 Z1580 91),(R u56 (R u50 Z2765 50) 56),Z3826⟩,⟨(R u65 Z845 65),Z1866,(R u57 Z3106 57),Z3965⟩,⟨Z1028,Z2150,Z3325,Z4079⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1242 57),(R Z2537 u114 114),Z3651⟩,⟨(R Z621 u5 5),(R (R Z1630 u30 30) u64 64),(R u56 Z2810 56),Z3868⟩,⟨(R u50 Z879 50),(R u37 Z1906 37),(R u121 Z3150 121),Z3987⟩,⟨Z1076,(R u124 Z2263 124),Z3384,Z4109⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u7 Z1141 7),(R u48 Z2341 48),Z3498⟩,⟨(R u71 Z370 71),(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z2644 u123 123),Z3738⟩,⟨(R u7 Z714 7),(R u50 Z1724 50),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3907⟩,⟨(R Z938 u27 27),(R u101 (R u71 Z1997 71) 101),Z3231,Z4020⟩⟩,⟨⟨Z155,Z1177,(R Z2376 u112 112),Z3530⟩,⟨Z454,(R Z1497 u94 94),(R u101 Z2740 101),Z3782⟩,⟨(R u48 Z777 48),(R u107 Z1799 107),(R u121 Z2943 121),(R Z3947 u76 76)⟩,⟨(R (R Z995 u28 28) u52 52),(R u121 Z2096 121),(R u124 Z3291 124),Z4060⟩⟩,⟨⟨(R Z269 u5 5),Z1203,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3614⟩,⟨(R (R Z567 u11 11) u28 28),(R u91 Z1586 91),(R u56 Z2769 56),Z3830⟩,⟨(R u65 Z856 65),(R u37 (R Z1888 u5 5) 37),(R u57 Z3116 57),Z3969⟩,⟨(R Z1044 u5 5),(R Z2166 u122 122),Z3333,Z4084⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R u57 Z1254 57),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3656⟩,⟨Z652,(R (R Z1653 u92 92) u94 94),Z2817,Z3876⟩,⟨(R u50 Z884 50),(R u37 Z1912 37),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3994⟩,⟨(R Z1101 u30 30),(R u37 Z2291 37),Z3390,Z4115⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u7 Z1148 7),(R u48 Z2345 48),Z3506⟩,⟨(R u1 Z396 1),(R (R (R u91 Z1389 91) u92 92) u123 123),(R u124 Z2682 124),Z3757⟩,⟨Z758,(R u50 Z1729 50),(R u57 Z2922 57),Z3918⟩,⟨(R u91 Z948 91),(R u48 Z2022 48),(R Z3235 u64 64),Z4024⟩⟩,⟨⟨Z161,Z1187,(R Z2381 u112 112),Z3563⟩,⟨Z459,Z1556,Z2753,Z3787⟩,⟨(R (R (R Z809 u76 76) u79 79) u112 112),Z1831,(R (R (R Z3024 u27 27) u43 43) u60 60),(R Z3951 u76 76)⟩,⟨(R Z1018 u92 92),Z2126,(R (R Z3314 u112 112) u120 120),Z4066⟩⟩,⟨⟨Z288,Z1219,Z2488,Z3618⟩,⟨(R (R Z572 u28 28) u44 44),Z1594,Z2773,Z3835⟩,⟨(R u50 Z868 50),(R u101 Z1892 101),(R u121 Z3132 121),Z3978⟩,⟨Z1054,(R u107 Z2197 107),Z3351,Z4094⟩⟩,⟨⟨(R u7 Z337 7),(R u121 (R u91 Z1274 91) 121),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3663⟩,⟨(R Z678 u30 30),(R (R Z1658 u92 92) u94 94),(R Z2853 u120 120),Z3880⟩,⟨Z895,(R u101 Z1937 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4001⟩,⟨Z1112,(R u101 Z2310 101),Z3433,Z4129⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296215 ok2296215)
