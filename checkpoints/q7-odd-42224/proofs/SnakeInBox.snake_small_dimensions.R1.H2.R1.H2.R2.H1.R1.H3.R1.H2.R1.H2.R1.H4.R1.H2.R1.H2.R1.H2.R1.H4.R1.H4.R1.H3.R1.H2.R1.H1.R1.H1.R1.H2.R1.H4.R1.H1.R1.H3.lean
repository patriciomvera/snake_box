import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2479176 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 100066027552796) (lf 286739) (lf 286739)) (lf 100616656707747) (lf 15906611405) (lf 139104396091621)) (node (node (lf 385031) (lf 1597498) (lf 385031) (lf 385031)) (lf 12819226791) (lf 1108003719927611542) (lf 2023635)) (node (node (lf 47832447000599) (lf 17046683727) (lf 47832447000599) (lf 47832447000599)) (lf 106115288604825) (lf 69825498701855) (lf 140204310257855)) (node (lf 53328528777241) (lf 1859779) (lf 9076843046387410583718) (lf 3244383))) (node (node (node (lf 4630683653) (lf 94569274638376) (lf 4630683653) (lf 4630683653)) (lf 468400752277372936) (lf 62128917192721) (lf 69826572574823)) (node (node (lf 3288473609) (lf 13893107776) (lf 3288473609) (lf 3288473609)) (lf 97318524526761) (lf 5704851481) (lf 974935)) (node (node (lf 7896026205551422750854) (lf 126458870415456) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8389140509) (lf 1843297) (lf 3326211)) (node (lf 123708011454617) (lf 125908377182341) (lf 62129454227497) (lf 12214255623))) (node (node (node (lf 1237127) (lf 100067101294636) (lf 1237127) (lf 1237127)) (lf 8560118009301034107016) (lf 6107603027) (lf 1974385)) (node (node (lf 1812127763) (lf 15033172035) (lf 1812127763) (lf 1812127763)) (lf 8855234388183685070992) (lf 14967070875) (lf 8389615723)) (node (lf 10404368998033204142098) (lf 69823216705567) (lf 15369789603) (lf 3195163)) (node (lf 2751766563) (lf 128107132035269) (lf 128108474212521) (lf 15033171975))) (node (node (node (lf 110512261177481) (lf 105565330604086) (lf 110512261177481) (lf 110512261177481)) (lf 8707655931444491223180) (lf 121510330785941) (lf 1085497268139327664)) (node (node (lf 83418980732527781374738436) (lf 126457259802696) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 531458844581576742) (lf 123709890928797) (lf 139104664527069)) (node (lf 6375612447) (lf 106115691389105) (lf 9003074083391570215076) (lf 3178821)) (node (lf 125905692565637) (lf 1794255) (lf 68726792478821) (lf 105563317338136)))) (node (node (node (node (lf 1335429) (lf 13087506460) (lf 1335429) (lf 1335429)) (lf 127005875314855) (lf 1695823) (lf 139104396091565)) (node (node (lf 9961593105864873607174) (lf 14227767354) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 5839167561) (lf 2056371)) (node (node (lf 84023517438318590189256710) (lf 125358553464916) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4501284809600976371738) (lf 123710025195735) (lf 1148555360443547838)) (node (lf 123705863954589) (lf 55530236715013) (lf 62129454243941) (lf 3285391))) (node (node (node (lf 10000375941) (lf 13087604776) (lf 10000375941) (lf 10000375941)) (lf 101716705222823) (lf 132506252353741) (lf 140203907735787)) (node (node (lf 10805715085) (lf 125357211287616) (lf 10805715085) (lf 10805715085)) (lf 132503030849705) (lf 794649) (lf 8523800631)) (node (node (lf 144128933447761928) (lf 126459138850916) (lf 144128933447761928) (lf 144128933447761928)) (lf 1564735) (lf 123709958095056) (lf 3227913)) (node (lf 2886000675) (lf 1630279) (lf 7584161865) (lf 12885426183))) (node (node (node (lf 22541129293829) (lf 109962706092076) (lf 22541129293829) (lf 22541129293829)) (lf 95669055742114) (lf 14698586323) (lf 508967238012370992)) (node (node (lf 10403111059) (lf 15436636262) (lf 10403111059) (lf 10403111059)) (lf 417827) (lf 68725987057749) (lf 8523833435)) (node (lf 86871888846994) (lf 106115691372719) (lf 1876069) (lf 3244321)) (node (lf 55528357437477) (lf 8560226109437932765320) (lf 1080992019110232232) (lf 15436144742))) (node (node (node (lf 7379454313395251101828) (lf 12214460470) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228259887) (lf 1098999269653364884) (lf 1007715)) (node (node (lf 86321931657349) (lf 14227767375) (lf 86321931657349) (lf 86321931657349)) (lf 105015642841239) (lf 139103053717709) (lf 139105000063196)) (node (lf 6375858207) (lf 106115624272032) (lf 4353927054535982596134) (lf 3227975)) (node (lf 1026915284114751620) (lf 1925339) (lf 62129722662957) (lf 10201194520)))) (node (node (node (node (lf 1335443) (lf 116558702215196) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 909391) (lf 130307497500845)) (node (node (lf 1302663) (lf 15435874362) (lf 1302663) (lf 1302663)) (lf 35737416605737) (lf 794711) (lf 9224480056518695862450)) (node (node (lf 118208171548823) (lf 139652204838996) (lf 118208171548823) (lf 118208171548823)) (lf 1024059) (lf 123710025162911) (lf 3162371)) (node (lf 88521223381137) (lf 97926681079912863791333380) (lf 7584161895) (lf 3187075))) (node (node (node (lf 13221666949) (lf 116559507521576) (lf 13221666949) (lf 13221666949)) (lf 128105521160357) (lf 123709085524113) (lf 140203773485287)) (node (node (lf 11879456905) (lf 139650862661696) (lf 11879456905) (lf 11879456905)) (lf 132503030833321) (lf 6376087579) (lf 17114783975)) (node (node (lf 101715631349911) (lf 131956831289446) (lf 101715631349911) (lf 101715631349911)) (lf 35738356211743) (lf 123709823778976) (lf 3244303)) (node (lf 12013838499) (lf 7896134315035445444742) (lf 132506789404901) (lf 1597575))) (node (node (node (lf 40134926082057) (lf 117659287601196) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 14698569875) (lf 132507192107185)) (node (node (lf 1220629) (lf 17046683715) (lf 1220629) (lf 1220629)) (lf 3959840803) (lf 123709890978005) (lf 17114833147)) (node (lf 121506572181645) (lf 140200686117023) (lf 468429893160960036) (lf 3309863)) (node (lf 6778363941) (lf 647245) (lf 16846266603) (lf 16912539772))) (node (node (node (lf 95118293049477) (lf 123157516910646) (lf 95118293049477) (lf 95118293049477)) (lf 7449600047) (lf 1761367) (lf 549504032302579762)) (node (node (lf 702645114753925252) (lf 15034081376) (lf 702645114753925252) (lf 702645114753925252)) (lf 9076653869361651925158) (lf 9298167940976811344076) (lf 69826438225983)) (node (lf 14966595743) (lf 1597507) (lf 131407277777063) (lf 3195211)) (node (lf 30239321546787) (lf 6241755205) (lf 68726792429613) (lf 123155503644696)))) (node (node (node (node (lf 1409359877) (lf 126454307012636) (lf 1409359877) (lf 1409359877)) (lf 1384489) (lf 1958095) (lf 9298240007368015970476)) (node (node (lf 1695919) (lf 12885450816) (lf 1695919) (lf 1695919)) (lf 62125695639569) (lf 6510256201) (lf 138554908639444)) (node (node (lf 118209782210711) (lf 131955757547606) (lf 118209782210711) (lf 118209782210711)) (lf 532509) (lf 140202699579551) (lf 3252619)) (node (lf 123705863938193) (lf 125908377215173) (lf 7047274537) (lf 10469212167))) (node (node (node (lf 188423) (lf 126455112319016) (lf 188423) (lf 188423)) (lf 8560118009301034123428) (lf 8855378520966094717072) (lf 9372026984762366017742)) (node (node (lf 14027202705) (lf 1695939) (lf 14027202705) (lf 14027202705)) (lf 106114751733905) (lf 16846135515) (lf 16577781943)) (node (node (lf 828746454143238280) (lf 139654083887216) (lf 828746454143238280) (lf 828746454143238280)) (lf 34638576148527) (lf 6778806307) (lf 3178773)) (node (lf 15235080355) (lf 40136939708425) (lf 132506789404841) (lf 1695879))) (node (node (node (lf 110511187370117) (lf 131952938975276) (lf 110511187370117) (lf 110511187370117)) (lf 130304007577765) (lf 6241820693) (lf 1085498367919587536)) (node (node (lf 1677893637) (lf 116561655005256) (lf 1677893637) (lf 1677893637)) (lf 303125) (lf 121510733455517) (lf 17114816731)) (node (lf 990878240020267148) (lf 1144019320927797406) (lf 9003074085041039229124) (lf 3178801)) (node (lf 125905692565667) (lf 1695949) (lf 15772442795) (lf 92369177608216))) (node (node (node (lf 918828892453707908) (lf 138550679928886) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040468655) (lf 122609976533143) (lf 2007251)) (node (node (lf 954848893111279748) (lf 16107044943) (lf 954848893111279748) (lf 954848893111279748)) (lf 9076653868811560468630) (lf 9298167940976408625308) (lf 572024230268092478)) (node (lf 12819095703) (lf 811075) (lf 135805189808295) (lf 3244369)) (node (lf 56628540153895) (lf 15906513101) (lf 132507057873069) (lf 138548666662936))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469457948) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774371) (lf 14832738445) (lf 132507057823949)) (node (node (lf 385055) (lf 13422362682) (lf 385055) (lf 385055)) (lf 16040452263) (lf 1108007568553853078) (lf 2023603)) (node (node (lf 47832446984211) (lf 17047347326) (lf 47832446984211) (lf 47832446984211)) (lf 105565532897448) (lf 69825364451415) (lf 140203773386943)) (node (lf 87046200935750735069642768) (lf 1613893) (lf 9076870068535266164902) (lf 3318163))) (node (node (node (lf 10000343173) (lf 100066832859176) (lf 10000343173) (lf 10000343173)) (lf 468400752277356552) (lf 101553310987325458780586000) (lf 69826572574767)) (node (node (lf 5435957257) (lf 116561118134336) (lf 5435957257) (lf 5435957257)) (lf 106114751783085) (lf 696345) (lf 974903)) (node (node (lf 1253401) (lf 131956428636256) (lf 1253401) (lf 1253401)) (lf 368669) (lf 123710025212113) (lf 3350935)) (node (lf 123708011454609) (lf 7822338331541218279556) (lf 7047258185) (lf 12214919222))) (node (node (node (lf 1368199) (lf 11543199788) (lf 1368199) (lf 1368199)) (lf 10994736874783114616866) (lf 5704933395) (lf 62129856946225)) (node (node (lf 5570224147) (lf 15033983072) (lf 5570224147) (lf 5570224147)) (lf 8855301943827497287824) (lf 9224371956933029675162) (lf 8389615707)) (node (lf 87421711769747) (lf 69823216672815) (lf 15772475619) (lf 3244315)) (node (lf 55528088969251) (lf 114912455598217) (lf 132506789159081) (lf 15033491552))) (node (node (node (lf 110512261243017) (lf 12214362166) (lf 110512261243017) (lf 110512261243017)) (lf 1062946280693907596) (lf 121510330671253) (lf 1007735)) (node (node (lf 86321931657363) (lf 131954818023496) (lf 86321931657363) (lf 86321931657363)) (lf 531458844581576726) (lf 139103322218701) (lf 1139548161054703836)) (node (lf 2080595991) (lf 106115691389089) (lf 9003074085041038983332) (lf 3227973)) (node (lf 774711505958748292) (lf 1925327) (lf 59930565189677) (lf 10201096216)))) (node (node (node (node (lf 1597573) (lf 109961632350236) (lf 1597573) (lf 1597573)) (lf 100617059360931) (lf 663631) (lf 132507057627309)) (node (node (lf 1187975) (lf 14362001466) (lf 1187975) (lf 1187975)) (lf 62125695688749) (lf 712789) (lf 1859795)) (node (node (lf 100615582834835) (lf 126458065109076) (lf 100615582834835) (lf 100615582834835)) (lf 532539) (lf 140202833862875) (lf 1148555359906676926)) (node (lf 106113677910169) (lf 55531042086981) (lf 7047274597) (lf 3309935))) (node (node (node (lf 11074117765) (lf 109962437656616) (lf 11074117765) (lf 11074117765)) (lf 97318121808009) (lf 123709085556881) (lf 140203907735783)) (node (node (lf 11879456909) (lf 126456722931776) (lf 11879456909) (lf 11879456909)) (lf 132504104607919) (lf 598041) (lf 7986798679)) (node (node (lf 88520954929301) (lf 131956697071716) (lf 88520954929301) (lf 88520954929301)) (lf 35738356244535) (lf 123709958095008) (lf 3326217)) (node (lf 3615787041520735256611) (lf 56630687899719) (lf 7584161833) (lf 12886007872))) (node (node (node (lf 22541666164741) (lf 11543371820) (lf 22541666164741) (lf 22541666164741)) (lf 1053937981860438178) (lf 14295916691) (lf 508966138500743216)) (node (node (lf 12013723795) (lf 16107724912) (lf 12013723795) (lf 12013723795)) (lf 417811) (lf 68725987057741) (lf 8523833403)) (node (lf 119857371906203) (lf 106115691372703) (lf 59930162520101) (lf 3326241)) (node (lf 2751766533) (lf 1044945627757707400) (lf 1080992018976014504) (lf 16107044871))) (node (node (node (lf 95117487743109) (lf 13893025846) (lf 95117487743109) (lf 95117487743109)) (lf 7449485359) (lf 1098995421161226388) (lf 1007667)) (node (node (lf 117108525703317) (lf 14228774996) (lf 117108525703317) (lf 117108525703317)) (lf 100617327796375) (lf 121510330736797) (lf 1139548161054703836)) (node (lf 10805829787) (lf 106115624206496) (lf 4353900032388126785574) (lf 3293511)) (node (lf 1026915284316102788) (lf 1053962173398220994) (lf 68727060930637) (lf 13892780056)))) (node (node (node (node (lf 1597587) (lf 117658213859356) (lf 1597587) (lf 1597587)) (lf 6715398561535624495238) (lf 1712335) (lf 139104127393965)) (node (node (lf 1433735) (lf 16107044922) (lf 1433735) (lf 1433735)) (lf 62125695672361) (lf 712777) (lf 16980549861)) (node (node (lf 118209782161559) (lf 123159664394326) (lf 118209782161559) (lf 118209782161559)) (lf 3959791645) (lf 140202833862815) (lf 3187075)) (node (lf 106113677893785) (lf 117111747322053) (lf 62129454243913) (lf 3219847))) (node (node (node (lf 13221798021) (lf 117659019165736) (lf 13221798021) (lf 13221798021)) (lf 128104447385737) (lf 132505178546321) (lf 131407411994799)) (node (node (lf 14026940553) (lf 13423370312) (lf 14026940553) (lf 14026940553)) (lf 106114751766673) (lf 4501428942933745877018) (lf 17114783959)) (node (node (lf 6789122479188201341064) (lf 138553901154406) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 69823350956087) (lf 1859683) (lf 3260687)) (node (lf 15235063971) (lf 8486430125394151096454) (lf 128108608659657) (lf 13422878792))) (node (node (node (lf 79791760533807327459983364) (lf 123156845821996) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288703013) (lf 1744981) (lf 132507192074417)) (node (node (lf 1677893651) (lf 17047249022) (lf 1677893651) (lf 1677893651)) (lf 12282388643) (lf 139103322218715) (lf 16980599019)) (node (lf 720662262378037388) (lf 140200551833775) (lf 486445941139210276) (lf 3326247)) (node (lf 6778298373) (lf 745551) (lf 15906726059) (lf 17046683655))) (node (node (node (lf 112711552966797) (lf 125356540198966) (lf 112711552966797) (lf 112711552966797)) (lf 11879702699) (lf 6376054855) (lf 2023669)) (node (node (lf 954848893111279762) (lf 15301640271) (lf 954848893111279762) (lf 954848893111279762)) (lf 9076653869361651925142) (lf 8265136760400524181660) (lf 572024230805094494)) (node (lf 10671579287) (lf 565315) (lf 128108608413863) (lf 3244363)) (node (lf 56627600613411) (lf 7315628109) (lf 59930162339885) (lf 125354526933016)))) (node (node (node (node (lf 2483101701) (lf 131951865233436) (lf 2483101701) (lf 2483101701)) (lf 26940786647049) (lf 1712209) (lf 9298226494919463764140)) (node (node (lf 927837191354318982) (lf 13087801408) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446929) (lf 794709) (lf 2023543)) (node (node (lf 6715326495144419672198) (lf 138552827412566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1024065) (lf 8265145767599913156766) (lf 3260675)) (node (lf 123708011454621) (lf 117111478853765) (lf 57731273269289) (lf 10470088732))) (node (node (node (lf 319495) (lf 131952670539816) (lf 319495) (lf 319495)) (lf 8560081976655523119240) (lf 8855446076609906966672) (lf 8855513644349823500462)) (node (node (lf 7674638256168252833928) (lf 14228676692) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607913) (lf 14832853147) (lf 16577650871)) (node (node (lf 828750302635278472) (lf 139654889193596) (lf 828750302635278472) (lf 828750302635278472)) (lf 34638576148511) (lf 6913024035) (lf 3211543)) (node (lf 8338730055520019054755) (lf 44535120453641) (lf 128108608430249) (lf 14228185172))) (node (node (node (lf 110512261111941) (lf 138550008840236) (lf 110512261111941) (lf 110512261111941)) (lf 130304007577741) (lf 5704818709) (lf 1085498367919587504)) (node (node (lf 5704458261) (lf 117661166649416) (lf 5704458261) (lf 5704458261)) (lf 3355738132) (lf 139103053766813) (lf 2072701)) (node (lf 990879889489035404) (lf 1581121) (lf 9003074085041039229092) (lf 3326257)) (node (lf 95119098552453) (lf 1679555) (lf 9224444023324234498218) (lf 94568200896536))) (node (node (node (lf 139271) (lf 139650191573046) (lf 139271) (lf 139271)) (lf 11745452199) (lf 1108007568553951430) (lf 2007219)) (node (node (lf 1237015) (lf 16107823216) (lf 1237015) (lf 1237015)) (lf 106115288719529) (lf 1826911) (lf 572022031244836926)) (node (lf 14966579351) (lf 1614019) (lf 9076870068535266394310) (lf 3342673)) (node (lf 88858040197222780681601030) (lf 14832738501) (lf 139104127639781) (lf 139648178307096))))) (node (node (node (node (node (lf 1106053) (lf 105563585773596) (lf 1106053) (lf 1106053)) (lf 100617059377319) (lf 15906480269) (lf 132507057823917)) (node (node (lf 647199) (lf 647226) (lf 647199) (lf 647199)) (lf 16040583343) (lf 9076798001593970114710) (lf 2056419)) (node (node (lf 47832447049751) (lf 117661971955796) (lf 47832447049751) (lf 47832447049751)) (lf 101717040758936) (lf 69825364418591) (lf 1148555360443678942)) (node (lf 88521357631641) (lf 55530505183301) (lf 9076870067985174806694) (lf 3342687))) (node (node (node (lf 11074084997) (lf 11274764328) (lf 11074084997) (lf 11074084997)) (lf 92919941079177) (lf 123709085556937) (lf 110621361574202983892762670)) (node (node (lf 5436088337) (lf 117660629778496) (lf 5436088337) (lf 5436088337)) (lf 132503030849709) (lf 794697) (lf 8523800679)) (node (node (lf 13745439023113) (lf 138553498501216) (lf 13745439023113) (lf 13745439023113)) (lf 1024045) (lf 123710025212065) (lf 3178761)) (node (lf 8264866511433774596240) (lf 8412634141899923931268) (lf 7047258153) (lf 475143))) (node (node (node (lf 1630343) (lf 105564659515436) (lf 1630343) (lf 1630343)) (lf 96218878664867) (lf 102157552558725185994768402) (lf 508967238281003088)) (node (node (lf 10134659219) (lf 15301640259) (lf 10134659219) (lf 10134659219)) (lf 450611) (lf 1810525) (lf 8389615675)) (node (lf 120407194837147) (lf 69823216672799) (lf 15504007331) (lf 3178785)) (node (lf 6778298403) (lf 1044949476249747652) (lf 1080992019110461640) (lf 15301640199))) (node (node (node (lf 6198790635083801870468) (lf 13087719478) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1062946280693858444) (lf 1098999269653364932) (lf 974947)) (node (node (lf 117108257235091) (lf 138551887888456) (lf 117108257235091) (lf 117108257235091)) (lf 531454995955236886) (lf 123709890863261) (lf 139105000128748)) (node (lf 4228112407) (lf 869299194036617376) (lf 1892455) (lf 3293509)) (node (lf 1026915284316102818) (lf 1794243) (lf 68727060930661) (lf 13087473688)))) (node (node (node (node (lf 1204359) (lf 10469629980) (lf 1204359) (lf 1204359)) (lf 127005338427555) (lf 647239) (lf 139104127590605)) (node (node (lf 1302673) (lf 15033172026) (lf 1302673) (lf 1302673)) (lf 62125695688745) (lf 5839167513) (lf 1859763)) (node (node (lf 118207768879251) (lf 131955623329876) (lf 118207768879251) (lf 118207768879251)) (lf 483373) (lf 123710025195679) (lf 1148553160883421374)) (node (lf 123705863954585) (lf 55531042021381) (lf 57731273498697) (lf 3342703))) (node (node (node (lf 13221601413) (lf 11274936360) (lf 13221601413) (lf 13221601413)) (lf 128104984289445) (lf 132505178579089) (lf 132507192058031)) (node (node (lf 14026940557) (lf 131954281152576) (lf 14026940557) (lf 14026940557)) (lf 106114751766697) (lf 1794139) (lf 7986798647)) (node (node (lf 101715094462613) (lf 138553766936676) (lf 101715094462613) (lf 101715094462613)) (lf 69823350956091) (lf 1013431976714698912) (lf 3162383)) (node (lf 11208532131) (lf 98530627489893313900199942) (lf 62129453998121) (lf 1597447))) (node (node (node (lf 22541666230281) (lf 13892943916) (lf 22541666230281) (lf 22541666230281)) (lf 128654404575394) (lf 14698602707) (lf 132507192107241)) (node (node (lf 12013756563) (lf 16912449603) (lf 12013756563) (lf 12013756563)) (lf 3959873587) (lf 68725987057693) (lf 8255266875)) (node (lf 119857371898002) (lf 140200686117047) (lf 486445941139456068) (lf 3211559)) (node (lf 6778331173) (lf 1044949476249747592) (lf 16040960235) (lf 16107233392))) (node (node (node (lf 95118293082253) (lf 116560447045686) (lf 95118293082253) (lf 95118293082253)) (lf 4228243495) (lf 9003002017000365523092) (lf 811091)) (node (node (lf 117108257235077) (lf 14362001487) (lf 117108257235077) (lf 117108257235077)) (lf 105015642742935) (lf 139103053717661) (lf 139104597410012)) (node (lf 10805829783) (lf 869299194036617376) (lf 4353927054535982366758) (lf 3342663)) (node (lf 1368103) (lf 5436448837) (lf 68727060930605) (lf 116558433779736)))) (node (node (node (node (lf 1597603) (lf 123155772080156) (lf 1597603) (lf 1597603)) (lf 8486285992611741450374) (lf 1695943) (lf 9298240007368016167116)) (node (node (lf 1433759) (lf 16912449594) (lf 1433759) (lf 1433759)) (lf 62125695672337) (lf 5839069209) (lf 16980549845)) (node (node (lf 100615985488019) (lf 125358687682646) (lf 100615985488019) (lf 100615985488019)) (lf 8389091357) (lf 140202699612375) (lf 3195139)) (node (lf 123705863938201) (lf 125907840344261) (lf 62129454243881) (lf 10200743943))) (node (node (node (lf 1105927) (lf 123156577386536) (lf 1105927) (lf 1105927)) (lf 128105521160329) (lf 132506252353681) (lf 140203773485231)) (node (node (lf 11879587985) (lf 1695811) (lf 11879587985) (lf 11879587985)) (lf 132504104607917) (lf 14967087323) (lf 17114783927)) (node (node (lf 720660063086346376) (lf 139653412798566) (lf 720660063086346376) (lf 720660063086346376)) (lf 69823350956079) (lf 6913040483) (lf 3293455)) (node (lf 11476983971) (lf 8486466157489704943750) (lf 128108608659625) (lf 1695751))) (node (node (node (lf 92918464454789) (lf 125355869110316) (lf 92918464454789) (lf 92918464454789)) (lf 7315267629) (lf 5704933397) (lf 132507191877809)) (node (node (lf 5704425491) (lf 13422420040) (lf 5704425491) (lf 5704425491)) (lf 12282388627) (lf 123709890977949) (lf 16980599003)) (node (lf 990879889489084564) (lf 140200551833759) (lf 128108474179749) (lf 3195179)) (node (lf 95119098552483) (lf 876623) (lf 16846282987) (lf 17046757502))) (node (node (node (lf 918820095555379332) (lf 126456051843126) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879702695) (lf 6376054807) (lf 2056437)) (node (node (lf 954846693886673028) (lf 15302516836) (lf 954846693886673028) (lf 954846693886673028)) (lf 9076626847213796245654) (lf 9298167940976811344028) (lf 572024230805094462)) (node (lf 12819095707) (lf 581699) (lf 127008828350631) (lf 3260747)) (node (lf 30239724216359) (lf 14027432133) (lf 132507057873125) (lf 126454038577176)))) (node (node (node (node (lf 4630585349) (lf 138548935098396) (lf 4630585349) (lf 4630585349)) (lf 468400752277372964) (lf 62128917192781) (lf 1957999)) (node (node (lf 1187857) (lf 109964048269376) (lf 1187857) (lf 1187857)) (lf 91880723694654925561987088) (lf 6510256153) (lf 1040503)) (node (node (lf 7895918115861830975622) (lf 139652339056726) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4362444829) (lf 9371954918371161129118) (lf 3285391)) (node (lf 106113677861009) (lf 125907571875973) (lf 7584161893) (lf 11275395112))) (node (node (node (lf 581639) (lf 138549740404776) (lf 581639) (lf 581639)) (lf 8560118005452542083208) (lf 8855446076609906933904) (lf 9372026984762365821102)) (node (node (lf 1204243) (lf 14362001475) (lf 1204243) (lf 1204243)) (lf 132503030800529) (lf 14967070931) (lf 2056315)) (node (lf 828750302635262088) (lf 69823216705591) (lf 15504023779) (lf 3277079)) (node (lf 1351717) (lf 44535120437257) (lf 132506789388489) (lf 14362001415))) (node (node (node (lf 92919001391241) (lf 139649520484396) (lf 92919001391241) (lf 92919001391241)) (lf 792728653582860428) (lf 51132995510293) (lf 1085498367919390896)) (node (node (lf 5704491029) (lf 123158724870216) (lf 5704491029) (lf 5704491029)) (lf 1499191) (lf 123709890928845) (lf 68727664902236)) (node (lf 2214846487) (lf 4362592305) (lf 8707908163813707907236) (lf 3277119)) (node (lf 125905692598437) (lf 1794253) (lf 1941613) (lf 100065759117336))) (node (node (node (lf 385041) (lf 12885426234) (lf 385041) (lf 385041)) (lf 12819226795) (lf 999917328870719638) (lf 2056439)) (node (node (lf 30238247673875) (lf 16912449615) (lf 30238247673875) (lf 30238247673875)) (lf 106115288719513) (lf 69825498701915) (lf 140204578824415)) (node (lf 14966841503) (lf 1630403) (lf 9076870068535266394278) (lf 3227987)) (node (lf 88859811084653856798556166) (lf 15906480325) (lf 130307900350637) (lf 92369446043676))))) (node (node (node (node (node (lf 1204357) (lf 10469531676) (lf 1204357) (lf 1204357)) (lf 127005338443943) (lf 8707854109071898083468) (lf 139104396091597)) (node (node (lf 647215) (lf 1695802) (lf 647215) (lf 647215)) (lf 8781505959783715651750) (lf 6510272597) (lf 2056403)) (node (node (lf 84022336846697872777953286) (lf 123159530176596) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8254873643) (lf 105784551419033653416149022) (lf 1148555360443678910)) (node (lf 106113677910173) (lf 55531042054213) (lf 1908841) (lf 3211631))) (node (node (node (lf 13221568645) (lf 105564391079976) (lf 13221568645) (lf 13221568645)) (lf 128104447402149) (lf 132505178579145) (lf 132507192090855)) (node (node (lf 5436219409) (lf 123158187999296) (lf 5436219409) (lf 5436219409)) (lf 106114751783081) (lf 6510157849) (lf 8523800663)) (node (node (lf 1677910037) (lf 139653010145376) (lf 1677910037) (lf 1677910037)) (lf 1024029) (lf 123710025113761) (lf 3211529)) (node (lf 1335331) (lf 8412670172895966150788) (lf 57731139051561) (lf 1105978))) (node (node (node (lf 1122313) (lf 13087637548) (lf 1122313) (lf 1122313)) (lf 129204227498147) (lf 14430150867) (lf 508967238281003056)) (node (node (lf 10403094675) (lf 15302418532) (lf 10403094675) (lf 10403094675)) (lf 483379) (lf 68725987057755) (lf 8523833451)) (node (lf 120407060603027) (lf 96111964126363120197550110) (lf 15772442787) (lf 3211553)) (node (lf 3020234789) (lf 936859236700815496) (lf 1049465172316979368) (lf 15301927012))) (node (node (node (lf 7379382255801213173892) (lf 109963377180726) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288719399) (lf 990909030104334484) (lf 974899)) (node (node (lf 117108525670547) (lf 139651399532616) (lf 117108525670547) (lf 117108525670547)) (lf 531458844581478422) (lf 139103322218653) (lf 139105000128732)) (node (lf 6375596055) (lf 106115624272048) (lf 4353927054535982596166) (lf 3211591)) (node (lf 1026913085091496068) (lf 1925315) (lf 62129722662989) (lf 109961363914776)))) (node (node (node (node (lf 1335431) (lf 13892812828) (lf 1335431) (lf 1335431)) (lf 127005875298467) (lf 778319) (lf 139104127590573)) (node (node (lf 1433745) (lf 15301640250) (lf 1433745) (lf 1433745)) (lf 62126769446959) (lf 6510272585) (lf 1728691)) (node (node (lf 100615985504407) (lf 138552693194836) (lf 100615985504407) (lf 100615985504407)) (lf 483357) (lf 140202833862871) (lf 9408965512754617893054)) (node (lf 123708011454623) (lf 97926090784102505085681668) (lf 57731273498665) (lf 3252619))) (node (node (node (lf 11074183301) (lf 13892911144) (lf 11074183301) (lf 11074183301)) (lf 101716168319113) (lf 132506252353737) (lf 140203907735727)) (node (node (lf 10805715081) (lf 138551351017536) (lf 10805715081) (lf 10805715081)) (lf 97318390276241) (lf 6376104027) (lf 7986667575)) (node (node (lf 88520954929289) (lf 139653278580836) (lf 88520954929289) (lf 88520954929289)) (lf 35738356211759) (lf 123709957996704) (lf 3211535)) (node (lf 11476967587) (lf 127008023060679) (lf 7047028777) (lf 1105987))) (node (node (node (lf 40134926016521) (lf 116559775957036) (lf 40134926016521) (lf 40134926016521)) (lf 128654538793122) (lf 14430134419) (lf 132507192107217)) (node (node (lf 7748434236364146507923) (lf 16913031292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691405331) (lf 105180088500219139439820828) (lf 8255135803)) (node (lf 1286173) (lf 140200686117039) (lf 486445941139456036) (lf 3227943)) (node (lf 55528088969221) (lf 1044949476249731208) (lf 15906726115) (lf 16912449543))) (node (node (node (lf 112710479126669) (lf 117659958689846) (lf 112710479126669) (lf 112710479126669)) (lf 7449468967) (lf 1098999269653250196) (lf 811059)) (node (node (lf 117108525670533) (lf 14362992726) (lf 117108525670533) (lf 117108525670533)) (lf 7010591510958326464662) (lf 139103053652125) (lf 2089087)) (node (lf 12819112095) (lf 106115221553312) (lf 4353927053985891008550) (lf 3162443)) (node (lf 25841275035683) (lf 7315529805) (lf 68726792429645) (lf 117657945423896)))) (node (node (node (node (lf 873787397950718084) (lf 125354795368476) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322024707295297670) (lf 1827023) (lf 8855504637150434525356)) (node (node (lf 1695903) (lf 17046683706) (lf 1695903) (lf 1695903)) (lf 62126769446953) (lf 712729) (lf 16443547861)) (node (node (lf 118209782145171) (lf 126458199326806) (lf 118209782145171) (lf 118209782145171)) (lf 532525) (lf 140202699612319) (lf 3227907)) (node (lf 106113677893777) (lf 112713432342661) (lf 7047274569) (lf 10201653272))) (node (node (node (lf 73735) (lf 125355600674856) (lf 73735) (lf 73735)) (lf 6789194545579406164104) (lf 8265082710607389065360) (lf 140203773452463)) (node (node (lf 14027071633) (lf 1597519) (lf 14027071633) (lf 14027071633)) (lf 132503030833297) (lf 14832853203) (lf 16577781975)) (node (node (lf 828750302635278484) (lf 138554572243056) (lf 828750302635278484) (lf 828750302635278484)) (lf 69823350956063) (lf 7181475939) (lf 3326223)) (node (lf 12013854883) (lf 1646665) (lf 132506789404873) (lf 1105999))) (node (node (node (lf 92919001325701) (lf 126455380754476) (lf 92919001325701) (lf 92919001325701)) (lf 7315234853) (lf 46734814781461) (lf 132507057856689)) (node (node (lf 1946361877) (lf 13893173320) (lf 1946361877) (lf 1946361877)) (lf 100067571941522) (lf 139103053766869) (lf 17114816747)) (node (lf 990879889489084556) (lf 864796144030826654) (lf 130307497435301) (lf 3309867)) (node (lf 125905424130211) (lf 12175328519692063703106) (lf 16040943787) (lf 85772107743256))) (node (node (node (lf 918828891648401540) (lf 131953610063926) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819243183) (lf 52232641372183) (lf 2007267)) (node (node (lf 954848892909928580) (lf 15436734566) (lf 954848892909928580) (lf 954848892909928580)) (lf 9076653869361651826838) (lf 9298154428528259072156) (lf 572024230804963390)) (node (lf 14966579355) (lf 680003) (lf 131407143297191) (lf 3342667)) (node (lf 56628003282983) (lf 14832771277) (lf 139104396091627) (lf 131951596797976)))) (node (node (node (node (lf 2483200005) (lf 139648446742556) (lf 2483200005) (lf 2483200005)) (lf 468396903785332744) (lf 62128917192777) (lf 69826572574827)) (node (node (lf 2214731785) (lf 12885549120) (lf 2214731785) (lf 2214731785)) (lf 91882494649641645491191824) (lf 696393) (lf 974951)) (node (node (lf 7896026205551489900678) (lf 125359358771296) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 8389140525) (lf 9371950412022486253726) (lf 3293443)) (node (lf 123705863905425) (lf 125908377247941) (lf 62129454227529) (lf 11543830572))) (node (node (node (lf 1122439) (lf 139649252048936) (lf 1122439) (lf 1122439)) (lf 8560118009301034123400) (lf 5839167571) (lf 9372022478413690945710)) (node (node (lf 1543675923) (lf 14362894422) (lf 1543675923) (lf 1543675923)) (lf 132504104607889) (lf 16846151899) (lf 8523849851)) (node (lf 1269787) (lf 69823216705583) (lf 15772459235) (lf 3326231)) (node (lf 24741763391523) (lf 110514274869385) (lf 132506789388457) (lf 14362402902))) (node (node (node (lf 110511187435657) (lf 12214288438) (lf 110511187435657) (lf 110511187435657)) (lf 1062946280693907620) (lf 121510330785989) (lf 1085498367650955440)) (node (node (lf 5704425477) (lf 125357748158536) (lf 5704425477) (lf 5704425477)) (lf 279253416822489110) (lf 139103322218709) (lf 139105067180253)) (node (lf 4228128799) (lf 35738289045536) (lf 9003056068993060733092) (lf 3350935)) (node (lf 125905424130181) (lf 1925325) (lf 62129722712165) (lf 10201022488))) (node (node (node (lf 647185) (lf 548922) (lf 647185) (lf 647185)) (lf 16040452267) (lf 1108007568553951382) (lf 2023651)) (node (node (lf 30238650343447) (lf 16913129596) (lf 30238650343447) (lf 30238650343447)) (lf 101717107875993) (lf 69825498701911) (lf 140204578693311)) (node (lf 8191210140627843104918) (lf 1728707) (lf 8781695141208057757862) (lf 3277149)) (node (lf 88859811120685952352403462) (lf 13758931085) (lf 139104127639725) (lf 94568469331996))))))
set_option maxRecDepth 524288 in
private def p2479176 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bce020804509092bc615d836c95df1e9c04d4aed862221f2575c0fb09f611fa125c5d704952ba6030823e949b19cc33b8a4c95cf1afc37b4ae580da06440ad47118f221c4400147638f1e1d8a571c1cd0a9d2b86031823e8e531e3c3944adf8d6218ac2bd4add8cfa19cc30386e293a30bec4e84adb8902120c226851c95b30ab41b34ad7880601d256ac31b11611dde3bb83d695a707342d0822295a307b417c4acf8bba1baa566c2c505c92b2e3408464959313b4234446f8d161612233c4670cf211ba563c67d05e12b160318193027a27d407480e3002d2b0e03183ca957b011c55e4ac1875e29742bd854307d5257e07f80fd12bd2afe0e6895c954b0e1c5524abd83da088255dc1cd125d1abe08086af05c52ae61d5856a8eb30acc151809a853b0a743ac80888e5f1cbc0444ab78a6a159a55ac0c702992ace0e68ab181ae0b6a557c6870cea14c41fa846482ef05dc0a64a8d8c262a32556c20905e12aae2d8855a9553045c17a4aa78d4621ea3b9c77307ad2a9629a854c9547044c240459f870e167c2a94aa183da087254fc04704452a260648a88953b044c1794a9b80e6064c0ad4a998d3e24d254bc30b112d2a562da855a95270c3c44b4a91861e207a502c0db05b51bb6368889711a6240c50286d30cea1bb2547c1930dd210140ad4947857619823bfc12f046d1bb648188d3061e0c3440f885d128e184c376420184020bc23bac39f0ac11c763bf83d70e3a1dd2546c07304c92a2e0fa833905c12a260b9814c950f0e742af4a858cd2153a541ca6d03be08f42ad855f07fa009c1d1497d831a25f24c7c11305ea04dc09d8023131d2a0608982f494ff14f435b83af0b6616024b4c6ad12d129f62da823894f700e401d82e494e3163c0fc821c8b3707e42cd821e8df71bec37283fb140907ae26b8a7083cb079400481ea94f3067415c8a7786020db23aec7330f121d7253ac1df04791ce60b880b50135038600180e10e221e4439c4a73873e1192538c44908d929be29e83990b66157a536c69703be0e842af4a6b8a2229a6088847e94cf18ac358865f148a0d44289870c94cb1a4c368853d0c6217ec2be85db0ab6080c10381dd0491298e3148a618bee196252fc6270a8615ea52ec50914b7113423d4a59821e026a52bc1a10a61295616282e294a7112423242a98552026a528c6bf0db9293e2fa853f0ab129361048580949703b42354a4980b20e6c1e54a478d0a1c1a522c2bf0556026a521c43301351dbe05a827901351c4e389876f07ad290608983af090128fe29a854e947b1e4c38a4a03876a16ec1d846fb8dd21b9c2fb860714051be6050809f06bd198e37d86630df128ee0c98195114d28661568a1894731aa419e82e2946f06841b746e98dd219d43764a358a22026a519c82714630c2c4124a2f861e2092516c3990ab128ae310864494530c3c3ef4a27875e12123b8c77107ad289618587de94470c3c4414a2190be0c344204a1f861a21f250ec50f0d661c2250dc33d1161263e169898e9433075411b4a1781d6285627686951427111c2344a11832a04d2391c7230eed283e27f86f6941b0c641858802941719cc3734a098d1611a2503c4250a6128163698a038daa0faa500c695133127fe273819513fb10bc29849fb862e27e6185884293ef0d3c1a8809a93eb08fc0d6824093e7081404d49f1862e0c6c42d49ef888e1acc24049ed8a7a15624f5c60f0ab527a61fe83fb0dc5279e104823c93cb1b4437149e3875e1adc24049e18aee1c3a4efc6970732157a4eec20105a60bd24edc34d0d6a1c1a4ecc01713af0dec1be83ca93ab1a8c4e9c2c505c1274610289cb93960d244e7c68305ed273613b816f0135272e1a482ee93930a9c102823e938f0a9c04d49c58bd2192a4e1c6090dc927062248468937f0f341e583f5074d269e34b868b0a82269c23549bd885e19824ddc6b308fd26e61d785808e831cec3c98740936f17a42ce8552936b16742a849b393660ab415888ac9367211415d88588eab090c3aa874c93631a4c30786e4935f07742e0823a935b039409c47558f261d5245dc8bb002d26ae21783cc935314d42c58550934f039400b49a591021e9c00b49a39152068448f49a1834204ea4cfc2bb0cbd267619e86f6933702241eb872f0f261dc24ccc4ed0dcd265e26f8468932b111c24049938a7a16d42be499182e6032408d498f85aa005a4c6c44708fd262e27686ea93131774372498783f215a24c2c4e509aa0faa4c1c49711b52606223847a92ff0394225846892fb067c04d497b8b3223824bcc2890ca6194410e81bd0ab525de15d818b06d925d635685690cde0b924b9c06d04c91cde04487230e6d25c603680ba92df06d410b496d856a0daa4b5c18f0346026a4b4c1f905c12526356894892cf18142ad496584ca098c0d7824e92c714d44b0c1c90a9d257e00180890e2a1e4c397471980061c5e38c871692bb0b1416d495b80060f5c38b878f0ee5256626f86e292af0fa427b4955886a0af432f472180061c8c390495391ca254618888828eb31cb43c88758929f1b5c36c83ea929b06640c4809a929716e4104823e87cf0f9c00b494983f215a433782e0928f136c27783ea928b124425487ee9287241424889069283124425288db120a24fe1cc8464927b24f44948591125524f62ce858b1261) (q (ReplayFast.packedGroup 6 0x2bb427a8b47139a2bb40a88b7906d62bb25c1c10111151c5638a800296f3114c5bc89f706a20d3c036815702b6031c0a680f507d200240ed8b4896f30ca43518b2d16f22b9a5a4c24f04b9015602a8236939b2c045768b4913992e0631086f4939b2bb44e6836a96ff0de43384b7d8b4a16ac4954b7b848e097a592c4c90db927365768151168e0c444e689f7154e2c945bcc4fb0a552dde24f888296eb0e1c2a949cd811a01b4572815701c60534260849b0a5613e205ac0b513992dce2a081ba96e31a142be4b6f8cde153a4f0c9e105f12db62a78b6b8cde0b6a5b4c50f085e14a2152c2b7054a026a4b8c05f12e11d0e12381ba8e2f050400187170e850546192815115812d9e27d847a82a3054459d4b658d7604641794b638d121c225b0c4b9096a1c225afc4010806098a5aec04100861f5435a82f8961b2c34384820516a31a2417844f18c5e19720a8c15109e22bb41888b5096b7044c23e4b5196a20bf45ac4b5183362d4415182b306d20d2c1888aef910e2bba5a8c31116a22d6625187de96a3066c5a4c2fd06dd2cfe0de825e89e305445768b3f16920acc15186db08a613c404d8b03030e2cac17e8368969b1f640e687f2967f2d240a88aed0db6114c278849b16722cac508811314760bf41b2813b00be2c0a59ac3f708021972596c311112d2c8e0e6892a958b18142b141b9837206de0db869082a3054424f89508e972d441714723864a2b021ebc3d70e461d2a3a2c7450111284624f849b11b91d1639687910e89255e30281dd0ac505461928aed168e054427b494f89461f6a440c08f011a0d6227bc4a315f1120e357888a82a3054456044558c621c1a0a8c6db08a62c8c0a886a3166e2a9c43287a310d6253a0a8c4550db6114c5918151055a2d4c15982a31696122c440848b16ae0c4441287a71116225c2d5809b0222144423e83a9075e120c448415182a213da440c3110f4e22044a7888a89ef1b6c2298b4c890707e4310856c88fb11f4340848282a3054436d845309ee255c59a41518246053c27284d5158a1ec43dc87a314220fac068815112ba06f413285d304b92b1636d8453165a2d2c2458455098a2d5c16283290622221c440888b13ee225c35f86dd0bca223c5628b3f14fe07b41704ac5860217045624b578622224a5aac6b7075e120a27bc3d907c213da5a9c417082614ba5a8c0fb026d2cb6591843100be2cb425a852e969f1a8c5a54b4d96460daa3aec75d01111cce3c4873296970c4442f4b4986221e9a5a3c311168b126c4464b43860a0d9227ac30506dd115622a84f516552d063158a4715bd2a9e34e8aa69657126c25187f089eb13d45604633839a215227ac45509ea017c03186330db6114c591896c89eb13d4560c311108513d6229845516561b6c22984f516460ad44b8836b0c67048c36d8453065218cc59f85b715812cfe188885f104a224459ec2c512d118ce22986329673126c24589128c671b6c27883110c6513c61ec83e109e12cde35086a310dd18ce31987a713ed18ce36d8633164a223444b84ff111525c6219897096571b6c5918a6785762ca222ac45314ce11545958b37060a2ce40cd8b3b864e0c444014b39856a0dba59bc2b5085e1b6c0918b230c6614bc27d831106d62c961948ae7112d2c6658c8b24965b02ec201806d09ed2cae36d8453085e0ad459685c30cc217e459a43a786f60e9a22aca67085e114c36d885d108e1e7c42688410d7e1a74162848b094621443ed8b230a5e12d42888a45164a170c2db85bd1042215c42a81cd0a6a257422a8670962b0ca41b54a678db62cac5338857162a0c9c3ff4b2b88a61b6c596842f056a2cac59ac311064e2616440898510052846020803f0f3628443cb4b338b6e18ac32f4b31864e200258ac42f109a1e7c42384d5130a18a459882bf16292cc64268847164a19742c385c30b7a17744108855165f073451f4b2d87b20f84596814f09ed2cb62178417101e066c2974b2b8c5217e432e4b2986020dba593c9f701360a8c1b5466d875e11ea22bc66d08ae154251ac10d08fd15760ee853d0ab927ce089847e931f0bcc178810f13e518ce34d869d0d421a8c54c890311a61f543fd891d10f616dc5918ac1075e044c31982fd131e120c02f821114692c9632f8661080217341f54b238326068427a4b0582f2026a560c6b7075e2c8427884b7096a11ea54cc69d153118ce35b83af14ba2c841e68ac107d6148c2188633160a120a590c3fb07ee0f124e3c36906de05e44e34b0386960d2404d494f8d66143c29783f70862253c5814b1d8832105c435882f11ee1c2c58bc32912d1299e358862b0b6e2c5c58e8a670a7a105456f4b1f83a2071c41b4b1d8c561ac458b8a6707b2104c1f1861b0cb12c5e02180450b05299e3158a67086a148c58b4b1b8d0e1c124bdc97b0b5e165c41c4b1986f60df41e2497b92f620aa58bc9f70e152c565228b1393ee144c3854b11861a1f7a587c2b9138d2c3635a870b0e12106434485d505e2082431d4b0b86a60d5404d4b09886214ba583c11302752c16088809a960727dc3844b018622221a386c05d01751c2e386867d0e15255e1ef895695ff19cc3824afd8622209257dc4190826197a57cc3110fbd158e2b186770ab92bde20f864a95eb0c3444644f98622223227ac4f907ba13d253ac05b14e9) (ReplayFast.packedGroup 6 0x2c0a423c8471089302603689f706d5301e0e682da980b0d141a1872e980707345b641c38386153a5dac7eb0da61b545da401b843a006c1104c0180a2087a5ffcb7f059a218a5fec40b08221922389c37f07021a421c8c7770e261c843b082d111860e425fdc7150e992fa642e892f0963183c34986ea818312c406047178d96059c5f4415f82be058437b40c181821c5a5fcc411081e1bca5bfc37716fd2fde1688bf68a031b2c2808be897ef070c29c84570ce10cfe365833f0c461bd25facbed0aa60e2c3984789905e1e225f9c61d0af91e26005801500261e2207ac25b0eb2056c0ab80c7028a002c07a4bf18c421a943794bef818e03d25f6c5df0a6e153a5f5c61f0bbe191a5f4c3410ded0e561ca85b30ab12f9e36985fb0dd522ce00588b297cb0dbc1b4834b0eb12f064508bc0975b002c5d64633838e18ca5f1c335066e1c7a5f0c5350b1e153a5efc5cd0c752f7643580150016004c3db4a0f8d96283a5edc915039221425ecc6cb17012f5e13c863a97ab0e1c2a84bd38c3a191a5e8c705050a1c22507c6a7141d2e063528b80979f02b41304bcd8d5a07e42c785350ad52ebe0058bae979705d40be84c2979318243744bb980a216b4111446f88de12125d5c8eb17722eaa5e3c84d10b2181c3a0c00b0e812f16026829904452f0e009879097830054009800b0f5d211e37386d50dd2184c2ff88a1177200544234bbf8d5207d41704bb1910e2ec25dec5e90b3d2ec65dc8bb0976f2ee45db4bbb88fa11fc022844d089e00541bf475789f60ea423e424380061d5c1214bb98dce1ba436986d50c26002a3a0c013002a1e0a0a0c0c102821d040844bb78dce1ba436986d50c262ed600a8bb380261ee25d8c6e70dd21b4c36a8613175f005400989a4975b0054009879297571b9c37486d30daa184c459c0151165257e0fa895e975312c438b495f83e2257a5d3c5dd0a9d2e962af855b07fa0e8a5d1c6a905c12e8635886310af52e7e48f85a510692e760b980c902412e6e33a868708d12e6631885430bb5282633b8a0894ef0ab453b4b9791e212a43f54b8d971a23c25cac8d7094a23c25c9c7b9092e1e7a5c8c4a9124d2e3e40484a90f712e3624888ee93072e344c187e6971b124c25587ee9633280c3f884ab11b9280e25484a50fcd275e23e847f0d6e0eca4b7c6970a7e1a4249fc05f086602ea469c697127d233e4658b5f04c60ffc23648cb88020ff423648c98d3a2a64107878e918f14dc33848c38a7219c245fc6970ac122ee33a868708d522e633d868f08d922de3fe81cd102d15fe2bf867f0b0522ce00987ac91370dec236486584c609742fc8605002a002c0f3484780261eba414c5b513ad005e3e6801690131f0c44d47e58fa221923dcc7970fc91ede3d188468f5f1eac41447ad8f7622ea3cfc7bf10111e6e3e487ac8f271e6c3c947918f8e1e423c7c7d50f1d1e263ce87888f071e7c3c1477d8f661df23b5c41514050fae3dc83ea8ebf1edc3b54035806a1d7a1bec04506f90dc63d783708f63010c4b743b5882a0ed21d8c41507610ece20a83b28ee31ee43b843ad881a0dd41d643eb8f620faa00ac01507d5002e00583ea8027004c1f540179196005a44dc8c3002d219646780168fcb1f9400b484790ca005a414c89b002d202645f80168f5b232400b47939012005a3c8c8c7002d1e3e46980168f1320a400b4783908e005a3bec8b3002d1dc645c80168ed722dc00b475f8f5a005a1f2c3e5002d0df61be801686e30dc400b437f86fe005a1edc3db002d0dee1bd801687030e0400b475b8ebe1d6a3a9c75f0ea51cfe3af873e8e571d7c39540898f060222001c78300051d963c187648ed31e0c3b5471b8f121c6a222c78f08891d3e3c7874e8e6b1e3c3b447318f261dc238ac7930e291cb63c8872c888b1df422240898e6a0222396c72d01111c7e398808880071c7c001471b8e36000a4e3c041138d263e17f898e95072bec58c495f8072257a532c00b1505275e3588a648df70dec37d49a78702269a4dfc9d7137d258e2c789629283126c4a04aaf89ba2aba547c4ef151d25de18089768abb16d42ae49fd834227f24c2c88713092ce62c58a3e94070df45014a39859a28e24e4c2fb139107fe01d81fe83f700ec0fd41078072041a0fec03b03f911161bb844487230dcc1c8462588221892283c40f0a0d0e3e1b9838e80a700dc02943ad807a0eb2211c40b0845042601c81088edf10643b74a6f8d2e29ba39cc4170e7107ae34a81ea87470dec1d14069807e01a2032c03f00c9019e01f80668873104c21c443d882610f221bc413086d10ee209843a823b010408e41218082048208dc0410235047e020811e92df09ec4b742158086085231dc4190c75084e0218212842f010c10b49439672250a28ec4170a390e961bd83a48c73106431c463d883218f228fc4170a3d146e20b851a876b0df41da43b186fa0ec231fc4190c7d0ece1be83b2849709fc1254991808226424e6c9cd16752e2e218809a97130d341b64b878c422e1629a85689693143c2954b478d6e0ebc2bd4ac3875e2b0a399c733011128f6084873b800628f439d49cd96022d1c576845302a227345a4836a8ebb1a7459643478eba0d1a5a4c34906962c0c036815702b6031c07a814d001200bc1f48b48968f2c045a34b7982020b925a3cb4b139a))) (q (q (ReplayFast.packedGroup 6 0x31c2614b458026002c07842d78026002c1f582d70e252a7e0e682cb01a60b6a3d3c327112a2a7c3d38b4499b71a1c23642f786020ae41538b030136043c17b4cb7821626b2633c1130d76265251bc6b119b51e9e67087a7196e1f7a3d3c31910fa1e9c51b8323108528de18082ad146d1e9e3d387df064e32dc44a47a7904a33843d38883093e2a7a5d3cba712b1230e35c88c2987b18a44ed4b6b88ca11a41c180d116d615423d3c7a7111a0c9c44a849b153f22241918c6710851d863888761071d1e9e18c887d039a169444387a719ba0c9c44a84df11120374245895d1116217c61e811305fa0a2454f89a099bb0c6443e81a10a62281c2188cdd19c30c9c44a4cdd863221f40d0852b039a337266fc5e91085337644387a706461ba442185ff18ce2ebc444850d01ba1d64577895d06d60d2442f4cdb8c6e0d3c38349e785fe279a66cc3af186d04a6023812899af0bfc087813a92b31a544ac4cd585ea1a3c4dd4cd3838a1c62668c5b1199f14f43498558998b065c6624ccd8c4e150c5a34ccb8c4e150c2be4cc98c4e196a663c60913f532d644384db1969315634a8c54998b061c04d4cc3863621f2660c15502a6100c03b4c61805a1a5c1ff83a296671a4c6304a43966632bc5214cbf8d261b9a65ec0a10146192a65dc193165132e6245888a996f0c8c4218c6709462222633c69518cd32d62778bae96c70d3435a836906ce2d8c3b74cb3895222325b0c49b111103e625a8b6101f21c12658c50f0e0928b634b8a2c995f18ac358870502fa1c1a656c14509852c4e32e870b086a144c04d4653857e29143298b1299570ac432d4ca9858a1aba653c2e50ad603ec1d48480994b143c23d847d0d0e113c08d81790e11328e0fc89d386661aa44e94ca18d0211aa597c5e5165d2d8e0b6817116c5323e0cb81871606323a64fc3871105312e1c38c4a993b07342a94c9b8b42073410e4c99804600bc11e4c9783b601c4132825d0ba6093a649cc931085041e05f8106956f16243528621156d2e1e2c48b86992b19a436e4b6396c60bca649c1d903c22692648c2d30d72083c17c4a478d6218ac5238584991f1d641b34c8d890211ec0bd80c50235322e1fd83a699132e043348566990f071c1114adb88fa120456d868f02fa2d92642c3ab0ad931ce6398558990707344474c81866a0a3c1af4c7f888e1192626c551008e313263ec0fb08f931ee2a1869098f303b42358027027131de26b846898eb0e6c5254be1839a2f82639c033074516b620f85ad0c9131c62f4864698cb1b5426b86e698c72ec44214c55910e318c2fb860718aa31945d740f9869e18ea079c0f3000e03e2637c19718db0ae41b74c6b8da61b92634c2931771312e06d8c4a98cf318c5d885ff18a9319636a86e698c71b9437486d318ab221c26b8c5498c3180437286fb0d0a156262fc1d903c20f9a62ec8870bf618345d74c5b8a7a160262cc0fb09f6275a62bc6ed182d31562748bae98a7217c362887898a31cf40844c4f85020a0c38342bd83a60b6a154c2bd055131361c183c6989707345b581cd0aa131260b6811a988f10bc1e74a6b8d1e1a0c5354c4588d2310e01883a4987b0bf40898c3d13412e2e29585310a262e2a620c4d10a1614aa52cc66b0de9230e17e8b0305e20bcc1088a588bc7178c4614c3f85a60b541bd4c3d85fa068402f8b0306d930ee0e4829314e130e634b8399186a157a61bc50f130130d633b868b08d530ce31a87068d4f1a9c27f86f2986317c44b04c2f8506084a08bc117089e278a616c33d141d2d66166833d12d10ce619d83390e3d1c863908b59111125ce1598972918714dc4b042d185a2230a135c26f04d60872545c2cd151530ae31486d70e0930a610e81ed05e1309e3cc880713351cd615a89cc8a0b1dcc39a899b0a0a0eb23adc6b90a8a083c2be4721862203d214fc2cd12d1020619e86f480f71ddc3ad8721006e00ec03d8081053e0882612c4ab11b11c7630f86f4899f1c742674125824a087a0b1c16502c60c22611ca7b0f41308620584110c89070e29c81c2983714f42d9855a8f8b23cc46287c5133503d607a8c1a983f0d3450e4c1d889a1a4260dc83109461f62513c6b7144d3066166833d05c21abc0f68a7f123503d607a8c0b8ff23026251890e837f06fc0f8821c92bf0b844af82e297eb0c3442d4bb7861622525dac50f0a592ece2a085608097012c0e7822291672fb45fa87e38bce1cc21c8c8ff002a002c00987e481eb0e4407a88888f770c3442740f58dd21eec475830b11460b1c186884f0c1e184c2ff8909039a0b6c18780d1102203d40ad836b18160dba3cbc8eb11650e4625183910b4a16bc2cc85ab18321fcc3f387f50fee1a1433a87950c0e0e521c8c7df0f2e1ba4365869d0fd60e445db8c088f2b1b5436987eb00162ed21c8c5dd0fd61fa43ca87e30d261fcc1638b4d061a0b6c2a785530fb6035406f84570a6e0e2c1c386130bfe0e44256801500162eca60cc5a50b561fcc60b87f698130c343ed47978dda1fec37386930fe6073416386e90fd61e5c18682db06161f6c06880dd0fc2184c2ff87d702b603d46044c178d2618043714c158da61b545e04bc3981e2f0a609cbc10c0e22b2608c6090c263032607c6010c1a303647d80150016004c00b4bc3925623d4303801500162f0a605c30500da) (ReplayFast.packedGroup 6 0x23d42c385dd082a10641488b3911ee08744b081ed0a660e242c2407b91f635ec57d85dd07c20f8c03d8bc711ea07242c384cd0812235c2db8d84881323d45ba840911d513360e48b3911ee16dc5ca4389871216dc35b88d7092623ba204c4df0f690e260e48d84870b1acc652407b91f6177457d8d7b11ea23fc1f183d90c36133443586a3082a105c20c877100f6240c38586b1110e0ca467a82cd05c21a140f6858480f7177435f86dd098a1ed447884c71af623ec2db88d70bba2bec2c381c30cae133443586a304a20d6c45a8409039a153c2a9853707120e1403d895d153e02fc3f58a551af22c523dac413082e14a23b8c77111e91336266877197c223da266c587082a10642db86b9099a16142998ae2899b083c6c884cd1b22104c20b86dd098a14a2266c8d70f6a10241f083e307b223c459288eb039a070c2a785530dba14dc26284cd098e31bc4e780bd0ee201c4077815b1af22a7c3f54d7b95f623ec6cb8d7b11ea177420984190cbe0a2415a884d039236646ce88f69b3323d442681c90b4a36626cecb3911e9366e608831b1a8935ee47d83e115f6365c6cd8c111af635126cdc8a111ea16942ee884d03920a4459c88f71b332a8468d4d9791f60f846c5c605181e362a6cacb5b17192d4e0d08b529b27073410f4d9187c20f8c1ec86c5175d363e47788eb1b1b1aec4c04afb91f60f8457d8c111a8a0f641f18311175d360e05f82e495f720bc42688fb082610646c688a105762bec32f88f50b72360a6c6c3171099360e6c188f69b17213419288fe9b131ad467a4d8789be23aa6c2cb3911ed360e2ee8d8183a22ce257dc5bf05762bea6bfc2cf01fa0b926bec6b119e935ee18d88a088df1adc2374d7987c20f8c1ec81a1032623c426689ce97470b345d14d778336139c2964b7d96fa20ea173c1cd12510b7e173866705bd0b0e12e81bb04ea0b0a6bac15111452d9e41885a512112bae55b8bf107522d9a39dcaeb0ded041e06f80d50e76041a591cb23107535ce18d88aa95ab2b5449d477583b218443ba4d6f8bfa35ba6b8c6130bfe0052432c2630c1621926b7c611002935b62c785a1126135ae2f285529ad30e4c27584649acf1b9420086e697470cf45d14d6589ae13a45ee4bb98c1e1b5437545898b5601445dc821f0b12154c0e1828d0712358e38a874d03fd35862738d5f8dda1b9a510c251144135763448cf89ab7197c1fc865a9aab217c6aa8a2117920c4443c4d598bee1ba26abc36f06d20afc4fb4d55969621e4273887109da126c4364d538bea156a6a8cb4b10f1353e0ba814c9a9b17dc5ee4b05807e0dbc1b4827701622c1251ac44f146930c62c78c309a97072c0e087189a93180c2fa839085e70bf417947458e8a060a6a3c2c50d5a07e41724bf383da2fca6a2c60b0bf20e426a1ca2d073230d2695c59d0c9114161ba850481f31b6407c4a418d7629024cbc447132d346e20a84190afd1416207850498331aa460c4c97858a2812637c3731a3503e61f480f897172d4c5c549b985f626e2597c2fb18dd16562ca8b2e8ec30dcc3b04c278012325a53ac80d184d299653a8a64975b16d45d64b7b85f634aa5a0c6b116812a962fe8b7a80ab0abc02a42eb8d060baa2c6c58d1549341e2e08d06932f1a544cb4d0f8d6a343a658c6b319612a8e35d8aa2955714f455543958a7a0e525e3cc11178d23264648aa695531aec5544ccd8b6e3332668c60119a12f9e3498be6982317fc6084c0f8bf6303a5ccc6d717312e862a18ba08e8321343a04baf910e2eba2b9c0430ae51dae022876a876b01141da43b3808a0eca5bdc1d916f534d6481800b1a692fa618d831717d224ea6a0c4b50a3d34fe29a858d17a92e96339867f174934f61cc846a9a7717fc3724d39824204ea69bc4d109ba005269ac903002a004c3c74d3387ea10e2696c5ff0dd1347e33f86730ab533ee10486b918b533c615c8cf080ab076c02a49b98b761ae410483af1372160415c82a71a5926e610485bb19f626e253ac5c114e933ee346867f041216ec67d4c6f9a3e31bc5814c5b8b6a316a698c5fb0dc934be1948a0e85d71a3c17584849a5b1a346944d2b939208141538d2b004a08e21d8c045076134ae0478067139134a65818b650135349e67080670479349627786e89a471a3c23d4d218bd2162268fc36706d20a9c6624d1d8a8a080c2be4ab98b1a14d455c4d1b870a0e244ad4d198ff20c6c3f04d178bd207442c44d1585aa0472689c46b08d20fec1d24d118082010c17a4d0f840a0d4c1784d0d8472009411f4d0b83b60902100c2d30401342622580c508d9341e02d839d079134161888bf499df03246774cfb99f60bc411f80611605340e0ef82409a031afc5c04cff875e0f2a67ec33d17b133ee01f8043047d33e61a7862f0e0d33de2f285898a6a16242a74b878d4a2e1a67ac419082e1c12679c063048133c603082408df71a4c30086fb0dca1a142b04cef82e60472676c0eb08cd33ae28586d90e1133a62a186270b09339e09b8023027515ce2b983b299cb009c1d34ce385a60df2625c5a71895079e003801103cd338611c80b10479337606e80d70fd92aa616a8aa8975b14f40ef81d706fa16024e7c80f17590bbe4e782ee8b071adc2dd83af0b05307636c86b318392c6e20a841708321acc58d848485af005416b445188a2)) (q (ReplayFast.packedGroup 6 0x54005879a9b332e446cc8d9f1b4720746d0c30f1129367e35186a10d3e0e1434d84a91b3e1a5c490891310e214f4223834d13b61a44384863105aa0b4c28a800b1011367e34b84e91b3b18344f24d9b8c62276a6ccc6971332365e25489249b2b2cb449d48ef8cca23ba6c7c5410d2133661cf86110ac510563158cb0870b1a8434f8d85082a1a6c25184ab070a22ac45288a319b222721c2cd85082a0c6c25584a3070a23645c588e4870b128c350869f02461a6c18c8d8f1b220e145c5890a9b231b444828a011025363e487893319b2246a6c5c30f1ac220126c4c30b11252e2e34a86d109be1b9a5a9c69516a50e163688a1d0a1e14841d78b5513020e140208353102233145c54d878c5616dc32c4d85895235e64538d77861622326b9c39b08cd35c669b8d6f95da22ba6abc0150ef934de18d8bb6982722b42fb8c1297d316bc2d588e2957712a441a49978c0e109c32c44158d3a22c441f8b910a4210544888be915a9105634e8b9115aa1a74350891d088e2a6455387d50d361a5426f899718fe213406886ed187e1a4420a853d15752fa634e86ed01b60c6420b8c8f17d12e4634e8b909a53010402284809a4f20f469388e496c72d8c4ed4b8b91ee2e2a693c92d1896243a68dc04100860bba67fc6ed133133d62508906998b241c2738810991f249c273881e971b03441c18b8c98df14f40ee855e988706b41094be58c5615f25ddc6d113612e5e2748bc0971b13142334b538da22662319cb1f0c6620824b3c1dd0a7a259a5a2c4e1160b111c469407b80f62c124dcc07b13712c3e03d8b0e966701ec6b84b2f80f635ba432c07b10c92c9e03d8d56962701ec69b42f780f60bda37dc07b0df52c2e03d8b4485af01ec16b4b0380f634a2580c07b165d2b8e03d8c8e948701ec5214adb80f62b6a329c07b0ca52b3e03d8b1294fb01ec6624a4d80f62cca461c07b11850aa603d82a8948b01ec5f2400b80f6002a009c07b00251d6603d875893ef01ec5dd401580f600524f8c07b160502d603d80b4938f01ec585498f80f62c9a4c4c07b13ed25f603d89c692d701ec4c742a580f60a924a6c07b1489240e03d897c91ff01ec4b5409b80f6026a47bc07b129923d629e8605145923c66b9893280b7016c1cb8cfe8977054c0ad84bb029923be0e685e50a9d235e4f888af064a2112450cbad14f9221e0ed823b004e008c233486b8b760ebc526480f8b6a203a426c465006211a2417c46508d227a4621480f8a7a2eb45328d268fd72b3c2a644bf897e1a423dac66708d211be06882da8833071c1498222882f199c60344158cce0b6a209c1cd0cce2812204c5a10a9d0f8e1f484d705d50f862348031187d0f661cc846687132454307885085d7243c40e84eb09b20e4204cc4ed09ae13a44e7407b881201ec44340978146192203dc07b0616228203dcb0111fe0bac194807b12061b441a68cf5110e21ac35982cd11de1abc3f58b53171901ee175832907b201ec04c80970dde0e24477888706b22f6447b846f04120f8c2dd811311ae12ac3f543898712221c58088ff082e104c4c4438985d60ca44788a0f110d0bae17583890fd619f43398b0111fe1b9c5cb84a31b0d0e2620a890307c20e241ec83011af5105620b84190e150f86435807b110e0f843da86cb14722f640f686f701f623dc1f188f485d7221c41782eb10d601ec20a841708320b341f0880f0fd61abc17188ef01f612141f1868711ee1c3c5ec8902901f0f64187830d101e213445ac19314ed20be175886b03da221c3dac2cd07c20b82175cb0111fe0f6403d8415082e31bc17d8903105e23dc17586870d7a2fc423d8ae285d701ec58088ff18de240c1ec82fb105e23dc3108591116a07b42b4866917e20bac3da4ae3960223fc209841711de13fc44388f1131335dc187880e85d72c0447f8c6f12060bac47ac8ef09fe2d4c47842eb882a105c08982eb05e522d603d8b0111fe31bc48183d905f620bc47b86210b220bc433d807b160223fc45a82891312191a45ac3d905f60d9a417c3d9082a106410482f10d1a1612388c2ad13990f661ec882e88df0f6441782091a350f6658083d887c7105420b841908dd0f8620b841906520cf4385890287b30f841f183d9116a2eba0dfc1bf0c96088c388841f08421c9402948b59af221ac16286a315c6228447f83e107c6104c20b83d911ea240c19e86cb116a1bdc47784ff11e235dc6be48f59af221ac16288ff043223d26bec30f139d1ed63da87ea9af706841b44d7995c6228447f83e107c6104c20b83d91af2273c6bb83889af30c3c4434ca585fa064c1b24c6f882e106436886b50e1d23d636888f4972b01c4074815a964b070c0ff41ab8a7206aa58ec1b504252c6e08582f4953b1aec54e4afb89ce1ba203dc3d907c20f8c4b0807a95c70f841f183d912c30c2c5d748fb80a61ca438f438987122e5a47acd7d163923ae0e3821c916b105420b841912d20b8417188f703da03ec237407b80f622823dac415082e125c2518d8e80f723ec209807b0832197415a884d07c20f8c1ec8771861a2eba266c6730dc90e2620a84171b2901ee47d83e11b1635ec57d88fb11ea01ec45084cd109a07241c444cd80f6228447d83e11b35102620a841708321a6c34e869f0d461a8448188f710d623bc3858d8916361a1417685848713) (ReplayFast.packedGroup 6 0x127600680050f35016e6c286a30d42016c5678385093a244c4388209069a0bec1778041137233d446e449d9b0a1a8c02d8acf070a1a6c6dd849d10d936ee104834d05f60bbc17880410d122d8a6cbcd97123536ce4558da3861622426cec6d11ae1366e0068005001e1ebc6b4c30b134935964308d278616217a686c4db09de2f72671c87d061e201258cc6a1176a22924ccc8a30eaf0c2c444411781f61d5a02dcacf022e016c34f8db5070a1a8c34f887505f60d34368869513322b6440c832310ad21ae2fd8560905f1a7c350891680b72b3c1c281230d3621ac35184a910e2016c58c41e990021a5419186e70dca21042ff8d64815f0bec104834d05de010408c8b0f05e21a2433d820100b6111c4cc8ad9174e1c241b681a50a2a02bc417823709d2002c0f44c4b8d1a08242c08d0d082521ae08b8acf070a048c34d8b3704120d3417d82f105de1a2416a811d02f61c2237ec3111235045e6258aed0636312a02dc209088e21ac08b83af0b76160c694847b0b022e8428a86fd0d1a1514389805b0015312e6258385159e22bc453869b0d3e22ac35088a519c6129444e4ce38d2a1b4422383af0b7611ec5d085151ace2f02659c4e91721312e1858cb2983f08242098c5a85d7114c04c82ea976b1a845894b41870607aa589c30b11152c2e6d6855e959f1a743ea8aa7070a276c44b830f1602207a55dc4db0dcd291e2238d6893b71a743daca9711611626227869088270b5467143858d3a0e14209883f0d421a8c4198823069a162450e86d10ebb2bf441e458988262aea27cc30f0f4d104e1c2835b0d3613e43da89db0eba104c34f86a302a216241a68b3710ea21b428784d1140f194c36b86310e0916261ad81510d3633ac2c4850f143a1b5c6db865389ba2c4c005801306fa26022c4c6a10b122412209c38509f21d74209834d069e1a8c59b87a30a1e23fc2954413870a13e43ae89db0f6a194c20980db1b6d104e091869d070a13e43da89db0eba1a7c35186530826143c3858a1d0d12105c49488730c6e2d7462544138d42245420989048ca71a6c67581230b12143c50e84470e161b5c5a48d291736066c5da8b0a8b131a8c350869f0d3633ac34e8b370f7a22f448b8915174e07346e1841701a2035c06988130336281c1d888db0b1236cc48c86890cea1a1c3158b41148e2d74465865304222b3a5dac6870a1e2abc5da863711fd2e9e36b8d9a8b1317942c449db8f6a13e41c2835b0eba1a8c4ed86d70db22e9c37f834d06a20d3c3d18bdd013623fc557842b10da05442964ba78eba276c36c86d70d0e19d43da84f9070a0d6c0918ba702a2307c444879709ca0c3c4084c1f89ba13846d68c1d961611aa5d3c38509f21d745d3850f0e16276c36c86d70cea1a24351869f0f6a1a740918c1d1b3218dc6938b5d183a143c3858637189530766d68c7e974f36ec3da49db8d460e1427c875d0f6a0d6c091869b183a05444ed8a1d069a2e9a4edc6a113b613744824c1d8d460e1427c875d0f6a048c60e8453183e0d341a78d278f46312e47f8720983f1ed41c284f90eba307419384530d42048c50e881303361c8260ec6a302461a6c60e834d166e2e9e4368447174d307650e8dba976b11ec294842507652e9e28789bb1a521a5c50e834d06a20d3c08d88ff01962d24620896f09ba0b5a037c06f02b5281e26e8a068ebb1d743dac4f9070a1a6c5da87b50d3e1a843518ba710f224cc48d87d1069a143c50e8ceb0e161a1c36b8637072223fc557866d1a4d2e9e35186d1174e143c5c58a1d069a0d441a7887310da1e8c62588ff01362c244334ba78d42199c48a81cd0b4a2e9c5028904974f1b443328ba68f6b0e1427c8bb50d3a199c49d892f0d42073448e87b5140a24423dac4df0d2a111c3da4bb58d361a7c35086a31b46307434486750da21b5c36c88791266246c3e8889507220d34287870b0c6e23fc60f8bb509ca36fa60fc42b07f20fd404d89ed023215c417c4c1d8d461a8460f86a30d3e1a6c3498dc11b3a276c2878a1d0e0a0d341a888750a7a18c45ee84d3089a307426180cd0291276e350869f0d362cdc48b834d13b633ac3188dc29b3b1a4c2718d9c983f21e460f891a9b87002c00980150f3d370627386e69b471a7449d86931ac2207c3768323136221721f0c4df088e1a441f08c7e9723004c0058015101123be0e38c6889f3128c5c888ef0da236e427c8b3b172223bc36884f91b4536fe187881c956736bc40a44f989f22aca6dec5af0b4a237a6ddc6a11b2d2ace559814f172223bc36b86d10d0e19d4175892d039a1ed26dacd9912652ace5c888ef0dae1b6436886870cea1a1427c8ab297eb002c0f14ab39b5a053c44a839105d611b407780e70fca1dd45fa48ef97222acc4778811064e035c487841712120c8c4d8884e91df0e1434f890b0d4621b46d3890d0b5619946da8909039a23bc2a7890f0bba1ba469289db09b618c43cb4db5870a1a7c48586a310da1a84482869b1b6a36e64878db7862222226dac34d0d26276c3848d670c6214543cb4d559aaa21da6d9c6a1166e369c48c4db18622223a6d7c30f11192ace55984f9895213e26d6c3a1073e36ae1f58da9802600541bd4d99862222426cbc31111152ace6cc8ab31b2d369e31589da9567199c34a899909522054559891e9b4b0c3c42f4d9f8026)))) (q (q (q (ReplayFast.packedGroup 6 0x10545b889550e161a1c1408a6901350d4e05783e10d360d4c104859f0a1e199c08982ff19a9199e34d83e1015e0d4c2cf850f16a2199a2cfc35307c21a8402d869b0fde0bfc58c834d1b8a29e468d810f19c10d4e057806f07c21a8402d869b0fb220cc089850f08fa26ec34786870e1e2784481834d1ae102be351859f11fe02bc1f0805b137208241a9834d05f60bbc089841686a726e410488ff0d3627dc08982ff06a637124fbc0af00b634624dcc0af00de1d7247fc0af0d42365a46eca7910e736ec38440af815e1a8c2cfc69b07c22cdc037882300b61f742c48867094a21c22c4c3af00c616ec5618ba1079a0fd45ee851514b502be1f080af070a02bc34d8b19022616242cf82ff04120d4e55482f50cf61a3c169887306a6295c451435384120bfc1f0835306aa0c5c185884315de01544d248738226319c63c837c8b4f19ec34682090b4e307a2cfc06f146516260578b19022601bc6e28a32815f0f84368806f0d42016c34d87ef0fb216243f0834d1b4e0bec3fb8d1b15b22c0c4dc87db0fe602bc3f385e903a2167c3f6442b89d229aa037c87300de26141f0842b06b61a8c02d869b166e1f7443c850f03422d240a8886d1882281a439c98507c20d3402d869d0d4210ac037869b19d621cc17e8d7a90e72e9c1a6835b04321fbc3fc8a6b0a1e287438586890c6e2d7447f8aaf0fda19960a88720885701bc351842b169e21e2215c42b0d42261403783e1069a0bf468d8d970d36044c179868f148210643328a111b7119960898c6719ce104a215c06f00b6105e57c87f883d300c42af406f93ee0f844c286d1146e086435186650d3601bc1c288dd10e616940e681e910da105c06e88010856153c43385dd075e1ba46868b99163a330a0f4ca1703d1237634989b10dca1b9c2fd88411a1a0c8c4004385869a0bf468d88dc80df27dc1f089850da228dc351869d00b61a6c3ee834d174e1c241c2851914d6359c33d86950d262d743f9809b082e034466e87d714fa13bc0374a6b8016005468849f787c2261436886a100b62cdc3f7834d05fa346c5b1498587c21a8c350869d0cce29ac4c288a510c2143c08989bb0cf227da481c50f196218c448149f790fa362c6b84985930a35c2387c63706a61c3a481c50f137611f4226804512062d24271800b13ed26163338a6b07c21b44351869b06320c2c553850f0e0a18c431b89850f46200468689030a552616287830b0632044c4dd89fb130a19e45d84aa78d42222a535cd7114d6229c3338aa70936228a553c6a1114a285c47b4a6b949635c45da8667141a285c4cc4a578936229a525c49b1aed276e58988a493971a5c52548c9944a1f82333c05b0fc2162602d8a2487c32a9c34e805b0ff61f54350891d02260f844ed841985fa358410889ca87c32a9c34e805b0ff6276c17e86a1123a044c3ea813b07c220fc6e2805d13e10f8634e805b0ff62a9c4ed82fd0d422474089813701a2199c1f08c07125d0f86553869d00b61fec350891d13b6044c17e8ce7026e162453582191192244409d835b0faa1a6c6c280690166106449c83e114ae054449d44198d3a016c3fd8aa705fa1a8448e81130276011c3ea8419148a2172535c2fd069629ac5b244198b561062464c69d0d42247455381130d36319c072841311920bd22c4c69d00b61fec350891d154e044c34d82fd112e2b6c20982f51192038c54843e18a7a1f541f08cd10d261bb42c489e900120e8a05ac2ff041202d46e345898a7a1f543008cd10d261bb455580330f1e30fc2c44dc798b6104c17a4dc585fe08241774a4b8742292a17bc20905ed370603684ba870b1b641c244558dae11526ddc519013536ce15f86609b3b082417b823e9b0b14f42d98a7f168e017c141809a9acb0e840f088be9ac306740c5809a995716e46554d15840e026a4f5c69303ba27aa688c0130f7133d609b813d0222017404d4ce38016004c00a879099c3082417f8a6501361a345c5c6370ed52dee4818b0892e30adc0c8897096631964567c0b90cb50f5e1eb818294cb34444e3896a92df25bc6d6448f891e121c24c88da891f241424788d89227017c04d40b580ae0bfc10482ef05ea312c64c80b50265169e2da8a648857199421543e18d26137c1f08c7f093b1b4c36a8dac88570e1c2d38550870b1454384405b8d360e1402d89130d3e1a8c567842b105e21d4287834d05f61c241008689093a3452215c91300b62b3c35183850d3a048c34d8b7b0a1e2d446a8850f16a22cc43d186d11962287451b86310c56262442f842b061e2002598cb8b19c62cc443c4b7b8d3633d459b4b0385f6082455489b90b6a203c5d68b7b19c219ec5814d159a1e2c0c47f82b9171133d6104834d05f62d4417782f10a263452671c19b09c22d225a8c209069a0bec5a8870899631b443824b718c562dc2612c4a318492dc62dc8b708ed716143b5857c8ca713443294b7196e232c2661c6310a861612489c913184f1a7c6d9491392261a8c6b24913922635c25dbc31119852bce5db88ae9227016c1c2869d02461a6c3da8d9d1632143c5c58a1d0e0a18c431588f71ac219e457983530856271a47bca0d19c510ae2738d6111ee1ba4349852d085602e4056861702b6055c6138bee80b70e1434d8acf0d3e1a8c6c2805b10ea0d3417d8201093a36d446ec6d116c5) (ReplayFast.packedGroup 6 0xd7c0ae8745013e192c11185dd037a0c2c0e78891111e1a4c60d8b76814b0294693415d82ba057c33582e283eb188c0fa838c82c318843a48b80814b2894161821905ba190469b8a4b009e0d6c47b89fb0616139c16c80a505360a3c0fd8160866716d419941fb970207ec35e8aa685b3161c2c8859d11220ccc44740a58c82013c1af830b14960d6c47b8a2505860c6429080a502c3224465c82090d720bfc0898aa913ba295a052ccb10c422e0432486471a1a198c36386c907de02940b083d685870c645128a4b0c82013c69b835b11ee27ec1858a31032a139c3d285ab039e223c5f3872f09622ebc34482c300e6056c0ab80e31a9d07ee3108535170229645c386630d8e1b240fd82d90a9e34fc2f3850483f719ac16d81c508e6127c0fd86a107592c763568c2694cb1ae45324b098b462dd205ac6b90169163e356858e94ab1ad452a4ac38b762b0a43ac1d910e91cbe349872e8e4f1a5c3934acd87ee0fe43744ab98d4a307a39dc05b0e75299617d8d9c8a0b00f4282434386862efa3a2c40b0e89110e352844294b31a9464444158d66105205ac5b501691c8610c87208b1f163c52c45898d26162252ac2ff14c90bde35c82f680df1ad403746838d06312a520c6b316e127ae02d8acc822b0b5408a4967833e2c2247ac06116f51aae3558ab891671b4437345a78d06169a435c5b112cd1dd62da8c6e8e9f16c447a472f89b62ee2393c5410ee91be602d8a548b3f1484614445589be2f521f1c69310d50e1e358845486bb114c1f143378c12351219ac6011a910b2e1ff8bb483df09ec58e41cf839a073c1b983790aa1073e14b835f1962292c29081cd19362b4c37c81cf05b632cc06a81ef02be19a4364855111660e1c39341cf8cd619bc165815f039e07ba199c53d13d50cb62d587d8809f0cb4199885f063234dc027832d0fbe200c525819509ce27ec19a82ff06522a7465c404f86320cb469b8a4b0fbe200c2738195062e210c027833585a60b545ca89a4809f0cb441285ab052e0ca416184b1111e2b4c19a804f0146220c324864b0c42177444886eb0cf2290465c4335865a0a5c64d81ed039a1e9443f8885066e0cd4199832917c61cbc3a788b3164a12b42ee86eb0ce60d7417c812d0b3d0b0e1ad86850cfa1b4c36a8baf00e6055c0ad8a8901c603a417c814d1ad202340d681b505852c965f08b249b1716ac1104d858c8e19241f784228233010408c809a8e93198c644866b0d920b8c23b850683df027c0c181ef0e321d2204fc037013d2a0635d8a808b1b17742c64c1f9912307c1714d7b80a61dec2114d578c1a1d026a1c0130016355a69ec6d30daa273a698c61317b9348e0d481fc9a430dcc1bc854c9a3f1e142834d1b93d20e9a08ac1150286033a68cc05d0279344e2ee8b389a2319fc2ed49ab8b8626aa686c37506f2159a5f9c1c91a412ab635c8aac96bf2e8c5f986f4874700b41d14b358c0a1982028c0510b5e088a201cb5f08062cd413f89648ad3181c374426d84da15a267fc61317811dee395877a8ccf305c3338cd099d714fc2ad4ce189de184c3754cdd8c1e1ba21f9c6c909fa1bda1f8c3f107e530a62548b2b0fd90d76194835d1851335607689a6991318846444cc383aa080c11d486b8a7e21aa63bc695089231da622cc4518fd32ce06f82bc99631044207866298fb31e463dc317143d31e64fc8844989f077c6274c5983ba347a627c1d70f6d30c61998c308e771cec52a4c4198b21bda5bfc8cd0d7e2dfa5cdc4d71b590e761ce8562888718845cd443f887e110c0844c31970219ac4b44c2f8bee1e5a387c1f10e1d309e0fc85990ada25d460fc3a918f929660fc8b84871b296417041cf839e0e3200dc01b00a5301e3418d2297ab135c65942df807200ec16f4bb5805a0e921f9c3f30aa52eb62c0857b035a30ba3a2c0a50e890e361c68550974f344c019846a8e4f1c9c02948758d2621d25cdc5690cd22fc24d6c9ad01da0df2564c6951591279e10486b90b6a2eb44f34b9980c60e642e083ca959303ac5644b7b8b862dea5cbcd17109d2dee21983cc96cb2af409d4b6389ae2e5a589cb131af12d7629a8c3096a30e642de83c4969f177464e4b378936266258cc5bd1a852c4e24d8b13133203ac47b4b139ae2126c4cc88f70d2a13b4581cb9b0dcd2b6e34b8d3c955f02644084aa78962223a54cc68f0827104c5514a5b9272345c42e4a5785fe35a44fd8185800a015c0c282a103b6081411b4a078d961bd20c2c05701d227dc09981850135226e1bf889a93ef01740c8813293c30c6c3e849b98a6a2f524c2c4db1721244e3498d30813f027c3a2490389de34d247fc67d0dcd237601f891290eb183c5d944bb897605d40a9482f8f4e223a3b4c69519fd1c3e05f80e08d431da43a8466787f616222cfca8902a90f8607583e08b13334430083a300662aaa1f0c0e301d21eb2057c6d318f501be287811308fe1a1c23e8045196228741428b7b138d016e037882f0d3e1a8c43a805b0fea044c54c869b015e0d3417e82f31a361a241f089d111b90f8634f806f0d4621d402d87f5105e044c057869b15320d3417982fd05a61a241778c4f04290d4e1888932815f309c037c6a300b61a6c1f0806f015e0d4c59b87dd10461e8c2878589082a261418081a1169214bc1fb8c6d08711056287862b0b72)) (q (ReplayFast.packedGroup 6 0x22ae42b83110fa11f26022804300822fc437b86f30f920ca430e86b90b0a1a3417c48578122022c0498aee9073005412747f5862226921a9c0c702ed0b9e6da835312421fd46d188ab0342016c3e4885710722854298852b193e1ba420d84fb0d2a1a4c2ee82e7121624a42d2893311c227f421889310a9e192c334828906d60ca44c486f7126928561a9892109ce3352499cd991266327c37486930bba0b9c584892890af1fd46d188ab06020d4c49081a106de0ab468a409f813e18923fac7f519fe0d4c4908db50d2a137c64f42e7838e0b9c3078856927b018c0898b0713a2358248bc6b50da20d3438448f185fa0d941448759021e04cc55e82ee9033118c09e43539b6a334c1a9881909da340a1a9cb89199224c41a98929127a334c40c84a90922129424d87f5122e23844858a1519da24cc1c185e5193a20e466e88f09a4f07445b64cdd83260c0466dc0630279266e38f8d27133527ce35d89f291232f9c34b872f096236b466d435391220c3442b8cdd06a534a6031830104812e265c48d029a4f2bec5f64d1590ae0c344484c9f8dce1ba464f88910c260c3442b4b89912212a43fa80eb171133264488b8911220d4c6648d038936242a664c4ed19922802558c2c5156133fe251890a90e71acc4c4887297130c3c40c4a5585f60aec5c486b514f235846ae8a5499d7015c6814cd59032334e1878890999f1804374498b8d2a262a361c5bd1459131e36184c70db92676365899c999315a464f4cb1885e2d42656c5dd14a1327e36a86d31b3d325604680b11a713226359870699030dbc1b4834b161d11ce0388472983b17d4301800a97672cbc5d9425789a23072028c25504ae0142589c5b719912a5619486f8847b018c2dd823c935b14f454a413980c60bfc35d811318ce27744d6813894bb2974589439d8b820e720bbc4c102ed31ce01683ff074d31be02d82c70d9619c2625c5b90d062ab2399c28d05321cca624c44f021a1202084c2e505c205940844acb8ce62b2a620c12b018a312261bc68f0f0930ce1cd83931b51278636b8c328f5727843d54c31853617045cc8a6d03ae0df2614cb3b1b7d309e0f689d483cb07940d6876a983f1ffc1878842949b29344224c0f904e22ac4b188a897ff137c34a8d5e97d70fac00a800b00260dec1bf846497cb1a1c36a86d308da232c00583a497c70a641104bd5867a0d7a040c6cb01012f1e383827d0bb52efe3628670949b17fc67f46c18b7a29322f0c6c10bc21b723bcc7630ef12ee6219865e976b10ac3734b418bba17fc64e8b4114d510ae26b842a972b16746b54b8b8d622f925c3c6110bfa004a5bdc64314e12cce37486e70daa2cca5b4c3dd07d2185a5a4c4df08c91d4e1498752966b16fc59a4a418b722b7a4ddc6b10b02161431585ca8f37081c5c5429f86560a7a19dc79b0b161e420b3c33b02ce1be2329c50f088e26ec3598d29186e30ac3298b4916d214a40b683b3086a34545204b778c0619825bac10112352dc62fe8cea88ff36b423f4b5f8d1a14fc3c2461988021862592c0fb0df12bee0e98cd29573145c6564aa798222f1c2fb885894af32542a7466d8cf219cc3364a4b858a0b1c42f49e9981e2f0c2fb892a93a705bc1ab49b58b7a298a462c061079116362c68914917b27a43068cce8fc733843c2478d8bae09fc31d478587d6004c03e47538b421d260e4821c8e8f2074272892487af1b4444a42b7885a0adc1eb474591da22f43de899a8e271ad410046a197f21afc47e43a387fe0e8a0c1cc730ab500061ad89990e2634dc350800106b60c5c18c849f030627fc47b41839016060c424400180023622389cd3700021a843fb83190fae139c5e483170fb51b2600680050f711a861ad8b1314961fb2012c84d08ca0e4c6d5402387320f2c1e280b300ca00940118c3882bf1a1c36986d502bd188e36984548b270b343574505859611b223fc6030ab111de3548b5e85b30b64234447381de056a1ebc60b0cc10dce07380ef10110d7e3658c4114710b7e165846685b3119442680e706f50b0e29f8d5285370e642e089df19aa30e2147c0ed1ae507ee31085930acd073e019837a8307182457d4161889236b423380ed06fe1c9c00a415f9b5a11920aec6071a99041659986ea814b00f401d856a813f1d4c3c6408990fe1b2c5ff408386e60de44da88c48003128c000407d8016005438940018d3a0002027c8dd078d000669b808902c2000418582d9108500063208d37009e292c2908319141a058405284e7196227ec0fd84b1000201f4041828f067e3204311818310fe223c37a86470e8e2fac0e740019496190402780a51a6e148404f82c50df20b0c506816113f6139c0fd84b113a607b465882df06162244447815d053600040b381050dee198c44586690c3a190c2c18c9f0a9905765258641009e029469b852106320b1437c82c3061622440b081fb13a607b416f8a0d09ce0d7c0af815d0e8a177432486eb0c3a19dc339876b0b062dda161c62117b22964331847709f62ae444541fb93a607b437c80fb0d7a2e0437b86f509f6187418588910d0a1a1c33e847f0ed5058604f8a30811309444fd400181121cdc39987510f0a1cf40b081fd000207d62458108839f1b243f1415f82ba1d14325409f8632292c2908641009e34dc14b80a5186216ac0fa82df1962) (ReplayFast.packedGroup 6 0xc344298925039a247c30781bd061e20544b989f103da2cac17e8ca505de043c3ac4081861a214c02d833f0d9624943e088c116b22e8c040833d133a07c430f8167161e257455f81bd123e1a4c30786c914212c3e16380df01ba03541218ba9061123ae14988ea9603043c1774af580b60202577caf510a526e617f893491f7043c04d47d1811a37023e5c30d061e214c40a860f1362349439786d317211cd62a48b23192e1524591895d10761f442a48b231372037c41d87d10a922c8c47c87cb014307e4162805b05ca2cf40b28a711b2609a405088fa8e1b0ae438642f98b660be2002c0050e692b8e0028c80927b001449e48f1800a23c2439c00510e529560028a5495bf00146194ac3800a2f520e7c005039d2af60028c308e230014388407d800a01f216cc00505b10d7e002835e8537001414d4161800a058244dc00511350bde00282f6955b00146b04aab800a33d220cc0050831105600284149053001441440b5800a02d254cc005161d29fe0028b2694fb00145804a6f800a2b8a3dfc0050f7d29960028a7c94bf001461f4a45800a317a3adc0050eb50aa600282a8948700145224759800a1d621bdc00506f50e06002838087cb00141f249d9800a27621f3c00507cd0dfe002837e87b700141ed49d7800a275a4e6c005139927c600289f0938f00144e3498f800a263a4c4c005131125ae002896a854b0014152476f800a1dba4a6c00512991ce60028738934f00144d3409b800a026a520c2750425287654c811305fa339a4b3c0050a1e28744b38988946f080c2bd4a279aaa2002462c5c30866231250ac5b90b6608242a149fd800a1ee41bd837f09462e3c3d68695169127b6317834f0e1515962b28bd68f1b15943c642e796260b9a4f3ca4105cd1e6e3cd82e683cb079417349ad935a0b9a4f1c565181d26ee4dd82e6847b08f417349c398960b9a4d5cb8b05cd264e2b28bde8cdb19b417348bd917a0b9a23bc47705cd25ee52f82e6929734741734935955a0b9a499ccfb05cd0cce19982e69263330c17346678cce0b9a494c9e705cd24865d682e68b13162417340af815e0b9a17bc2f705cd242e4c982e68b4f169c17346838d060b9a47fccab05cd21ae43582e691873714173441988320b9a1c3c38705cd22ae4f682e69143361c1734415882a0b9a3bac77505cd215e56182e69053299417340b5816a0b9a3b5c76b05cd203e5aa82e68fd72284173474f8e9e0b9a3eac80f05cd1f462b28d6c8f9b289c17345838b060b9a3e4cc5b05cd1f1e67482e68f8728dc17340f98aca03e23dfca4305cd1ece5a382e68f63324417347ab999a0b9a3d1cccb05cd1e7655582e68f2733441734783995e0b9a3adc8c305cd0e561ca82e68d93306c17346b98eb60b9a35bcc1905cd1ac65d082e68d3715944bd455d8aba0b9a31fcadf05cd18ee53782e68c7329fc173463790520b9a318c9e305cd083610682e6842308441734207840e0b9a2bbc57705cd080e10182e6841f083c17343af875e0b9a316c62d05cd15c62b882e68c5718dc17346278c620b9a2e4c62705cd15162a282e68413082417345798af20b9a2e3c6b105cd171635b82e68b7316e417345b58b6a0b9a2ddc5bb05cd16de2b285c68b671ae417345b18b660b9a2c2c5b705cd16062b287b0842b159410a457f8aca18ea10bc565042d15f62c282e68af715fc17345758afa0b9a2a1c58105cd14f62bd82e688fb159431c43eb8c560b9a1f0c57505cd0f2e2a182e6876b14f417343b38aca0ed219dc5650c7d0af62b285c4824f15941d9409392960b9a048c5b105cd022e2b285c8808b0ca41b3404381b607444ae40418bea196201fc2bb0b7e1982007c36b06d20ab4182400d81b20af2002c091008a003c0028041001a0cec3e8808b08a600fc4048b8f09221efc4ca847d0ce61acc28e84b50126284a01fc08b06761f4402186a3008a00fc0078005008200341e586c9172612ac223899508fa1ecc4f186b309f60b9c3ea86bf17e21f344d58cb10f3a1f1c16281f9157e049c17243cb86761eac045845306761f4401f800f000a010400681a1026a024e1f083270f25022e02186a3012602440458045001e0014020800d07950cee02186a3012602440458045001e0014020800d06760f2e3d6848b09361efc3e1847d09f6143c3ea899d15dd0cee02280410d2a0cec26f83cb0f66124c3df88ff13290f2e19d83eb0f8e1a6c1e585a50f390fae26f8045007e0e6446983c7089210945f383ea8d370cec5ff80430d46003c002800d0d361efc4d2899d08ea28e234dc4df0d2a01140208447132a31fc4f1867d07061a6c173433b8d2a0244022800f000a01040068809092212943df87b3088e265423e89e30cfa1acc28e82e709ae31fc58283830f8e0cec34dc5350fd50f2e2c38045007e0f2c1cc89ab0f8e16743e6404391561e0c42b87a300861ad43ea86cb0d761efc34d867d0ce6003c002800d0dca1b9c6b384e709b620241f584ff0bee1f243e6478390ae003c002800d0f05238633e867313851e0e18787928087215c6cd82c711561e8c021800f000a0104006830d061e1e0c3c988e105ea19ec3448ce10dce34ec26d83ea91c3003c006800511c21eb417d82fd0f3a1b2406d82db039a1f1c349860f0e5e1b9469286d307d523862768a010dd234b436a861307d5))) (q (q (ReplayFast.packedGroup 6 0x115622a88e8893b0a5c69544558d2a115436986e709da28ea22ac69500b6103c37384e909ae159a207c40f08221af436886f3120101be12b840d11aa01bc336845517ce159c36a8cbe88ab095c20688d500de19b4329845511d21d7c2b386371202128c3f4849d0d411d7e12b840d11aa01bc22a88e909a61a8624d80808cdb1a4c306839488ab1a4c1da85bb0c760e6453684e909ae075c22a80130ebd194e44f825700de0ccc4de4567802a004c005875e80df159c442806f0102095c20688d50b760c3442582ad095212443f488ed00c634a42e288570f8224c40e745678f06227a037c05b0ace01ba24ec257081a23542dd806310520c0443489a101f628e444240258d0e1b4c36a8024882b17141d7854280df103446a890117fe1b4447484a309161fa44768967081a23545ff88e909461fa403189010da2095c2e385bb075e215c287806f14ba1ac44df83970cda0b5a206c40d093e23a2206c40d0bba1a8420a440d882a16a42528081081a20b412b8c21101a23cc2da86970ca622ac42585ed11fa12744ac480d8bca23f426f86e88f070c2c44246538d2e07744d64415894a0204206882d076e095c47c85b9101a24041f58955082a0ec431f857b0d0a081c3c1809a882b10543298a550fd1203602d85668d4316a4610456797f21b2c442440d80b612ac3f485af076e1294249849f010223b44748447081a24043508ac91475103612b88ed088e171428789d701f6044c43486f90652103447c8bfd05120a5c44f81a106d51036287896a84af103448082570a6a159c2b7c84b061a22122b3c8f3177627fa206c05b04ae19a45fc425780b6095c479858b0acd095e02d825711f216442b34257942220b4208840d00b6159c2b7859703da23542df89af101a1fa412b8a55894623a24d7c081135e12a43f449ff91fa0c4444249af8b7e205444f89af056226f24d7c063135e26f618b884a902b0aec40a480d8b7e018c623880d113e0aec4de85571a51203618d831911fa27fc4064a3b910a0c3c40642578d2e095c1cc8cb109ba31fc1d942578d2e0e646588a4f0766111c5828b4504ad284602d85990acf10342088566938713b434a830b062e318a23bc33d08ed269e1dc89a88b370e644d343b98b360ee45e6494380220024078485385fa250a157c67319410a8615782a101351dfe55682050efe2742049c853012522362e283af191902064468311010126de2e18cf2931f0b5458d4985876a1b0a4b9c5bd13bd25ae23d870b024e0faa3bcc3ed071e1de421149278c3a15f2492c2030479248e2e08a86923f0b345df4907833a3462467c19d13111efe67c8783129a1efa460c5bb00c620a2453c68905e50a6e1cc869700c60a6c5cc81d703be0ecc4ec844710e30394235483599f2026a40ac30115c11fc64a1818b12991f061d78c488e9b18043ce472f87d61c1222ac5fb0b6a22aa012c69508aa0092311c6d3079617242ed408181022bba230c1d1136d0ffe2dc82bb0bee172432d41d386021a3c340846103a604f402e89f112d5074e340868f155a06741a4896a82b32ab409d40819aee229c49280810d2a188c4b98835130a11540ac81d30d0e1b545c8861308ca0ab41ff826503aa25fc0e741d3930a115434a86eb0c262e442248daf159220520acc081124a261422a86950fe21b9c49286d1124e22340ac830f1029056649280811aee229c311892302b2261422a8973106a0ab434a8a8d17221b54224872f1316247c2ee859d03a615341c1846486e715143a641d3924a02046bb8985114e188c4b98835055a05645468b910e5e247c36a898b0bba248c2ce8373038a074c22484550d2a016c3e088c10a6614d4446833f101221c43a682d890132e8c51c81fd01fa2fea3a6c5b305a61a421b9c54f120e154a0acc081124a35dc4c28455114e188c4b98835055a248c34a805b0f8223040de81dd03b6075448f88090b3a02f42258daf102a2d4c1b9892708da0e0c4d485510aa619bc29c85dd111a0034375833f0e2a1b543a68b9103fa233c0398ba3049e05644388a8913a126162ff898e827304e40938c668c471a543048bc90c461b924b9c92312e626144c7c6d313162aca4c2c4550dd125ce2d585dd0c1e17fc309891f1722073464e8409120f0e0c337846f03d51bee2c283eb0df502060408d788df71c1c382865b166205f413b89c706ad046e08d817902da0daa040c081120e048c59540818fe2020441a86fb055a2bba4a1c4bb06ce0d245564853938601744f847cb93e20db237dccbb1565059e1a68a54810324940408167124512ee17e836906de0afc4f841678fe212ec0b3890712861f2c06e86fb10291f2e16d82c711191bee0b3891f04322e7c50880d108b62a3c64e89a90bba1eac4c286e889771f2c4464167837a073437d891e81030d6c4838925010207340e3891f10a62eec4938167111902064928081124e1fc4483835b111a0b1c18682db10a6034406e87cb102a0e1448f8a3b151e21c425d8b9109b605545728145131d12ee10c85ff14de2624036897303ce12ea537c36b070e0a2453840818fe2223448382c7061a020416d885310e2037417e881514de290a0b3c925061a214c0e6891f0c1e06f40408871114e16ac187881512e627c40b384a30fe228ec17e8ca505121d64110810f008e04ea0b3c08110e2) (ReplayFast.packedGroup 6 0x107400e8625071e1d943c5477993e2068c32943bd8b3a17a40e482930446154c3258cbd003a0ef43bc4961876214f2054c26504be02a413ec16f04f9257e1ee83e90c29256e248890492b30a9432e4957831e068c04d49558bca1b743348408927b181c6174907921218742c74901885e0f3247ecbbb1b7123e65ac888884fb09f404d407f8b8601fa479c6b30a1e1c2246ac0610475221626984e30dbd20b605086930ccd1fc608982fd034204ec50e805f13e22a723e8c42f0f71103e2178585075e1ee42078531079a2c8467247b98346063c44247778d2e0b0c585477388921344469440d888e17141d7847b0b0a10323a2c4a312221cde3768a931402207a020c5c900811cbe2e3872e87a3171422383d08e67091c2ff825e8c1b2bfc37245678bfe34c20afc61d0a790286306803502be02840ec8c7c82bf00d430681e118f9028601a80a110fa1b4c36a86df0e8a0c3c40285670dd1028601a815e80df01bc050473180de266a396c06f0e651c7e037895a868f01bc1a3429d80de0a7219cc06f0671133e037895e897f01bc602443d80de133a203c06f0e610e56037877686e301bc39b427580de1cb2118c06f0ee5078e037871e82bf1b4c36a86df0c1a1a4c0af830b104a07744fd415f8432078c18588f709de2ec201ac60d037a057c37686d50da608c410c803504ea1e5c5d786fb058e28143ca830f1a7a064c5ac8bdd05fa290a13ac15f0e8a02142cf87450dda00d4118815f0c1a06f413a8a4b05b634944168b590fe109d601a82310432183433e868905fa0dc40898745010a1bb401a823104320e5427f8274872b222c1878d25102509d637686a50c1a1af433e86890dee0ca417888f304ea0d9a1b8c2fd05ea0bcc1a488f2806b1d1401a815f11aa22241878d25102100d601a82310432057c30681bd0daa1b4c3448797002600540058baf0df60b1c25f82db01a2036c3dc875b03261f4201ac2310432057c30681bd0dda1b5436986bd072a1e5c009801500162ebc37d8bdd039e00d41b882c70d3a094419e8793181a0d0c4ae8ba314722bd43af81f10e2e187c58743958e8a1a4c1ca80850462057c30681bd0dda1af433e868511f22224436895d061a0c3c068884f102211dc03984ef0aaa02440ad8407032e10f247cc0851496016c0de808918460b6c06880db01aa037406f88f91a4a1fc247cc05b0a020c3447c880110821f742778a9a91f32e8c51c8c2d03e228f2479c1ad0429227e21485308463227c1184011800e00440f148ed9266082455483b084631d1430686ed0daa1b4c35e867d0d121a143498013002a2ebc3c481cf0ab216d42df8227046230345c08cfd06520bc4627489f913e18340ee815f11da1eee3dd888890b30c3442c48ed8e8a235624d8084913f1d144128d25061e1ff2425c5a91055183634286930c1a1b5436986850d26004c00a800b175e0dec18685610c1e1d02416c80101ba21b23f8c88901ba200a3f4cba305ca2e0c3ef460d8c1a15841fd86e88f8b1b543698687005e002c274846c8dbf25845e040f1829e03c2358c30d1005057e35886930dbe057a3d5c30d10911ac622986b08e8b1b54369860d18ba183c18687408df700545fa46b18daa1b4c37486b10f2e2ebc18780988d631ac42778aae8d6313a4336c30f111112ee3f884ba897f1b543698d7d175d12f625e84be8acf13bc6b8449d8d66143c23d4455831e026a208c43103460202207c3af078901be03789fe881b10bc28483af0f562b7c1e2440b888e31121eac43513110f4e2d883b514590f461d7847a84af14ac05b852880df095c03740878d66143c615408589c61ba203fc42f0cc101be037840d11a901be207889f08aa114c2518001081e115425187e907aa01fc043808507a20f4c24587450b8a0ebc52e890100de1f142d8866d0d62159a037c40f113e01bc416845509461fa41ea807f010e02141e883d309161d1448086ed0b8a0ebc52e841108160c5c425849d18221bec47c48e98a1e1c1242bc0250adf137c373440f881e23e442b8bc90add2246294853102e2068c442c09b129a18b432f4869834214c242bc58508aa126c271842f09a618dc2b3440f80de20b422a805b07aa0f4c1e88087010a01fc208840b0b56103c32286490bba0a24149884b13621ba447981cd0936128c27387e914ea068406e836f12ba0bf4434435f8d520d7a002c35b00091c461ad871088ff0f7423f477f86021dfa049c30101251fc617e87f0902b13b444841fb8d4a07ea406c5c310291e0e18089068e1b0674386475f8d522672350c2fd1279194e17d8ae28a5f16fc4ab452189be33120d2c521034913ce29084f2887b148421e44378a4210da21dc52108751476290851c8a37148428d40818a5e0202296c52d010114ae29580808a5314a404045318a6202020cfc19f0101068e0d1808083130624040418d831a02020c7c18f01011426284808089ab135404044d389a60202268c4d1010106860d08080886b10d404045278a4e0202218c431010110be21780808a4b149404045238a460202288c5110101144e28980808a1b1434040450b8a160202287c50f010110a6214808089bb137404044e589ca0202271c4e301011096212808089c313840404195832a02020ccc1990101139e273808089bf137c040419b8336020231bc5c914c1)) (q (ReplayFast.packedGroup 6 0x8145568652806700cc0d68139044e1eb4085868301c619b440842278066272417b82ff005e1a0c0878a99013608fc1768a788273272455682f705fe04e40178683021e2a64174823e835b0bdc17f81ad13ea2a64100c34b160104e6100875b012604e44e48aad05fe335c54c89f503a50806049813907661d6c4e48aad05fe292466b89d9153227d2019c09305ee0bfc2c3822d044e0c4c35085c30b820ecc01987ab196e0e4c1e3841b05ea0bbc10083c109221e7a1e0c78301d60bdc0de809303aa0f04194870d0e2620a42f4841310b920a64498819861e206a209c69f0c42104a389c92f12562f64447470d967224bc515892a8783067442c420193e210ec1ed83f71596080217ac0930d420ecc1e381a1086227c417a415985fe0562177c2ff069a1ad41778201021e0f940b3439385fe32dc2e082f7044e08b41c181cf07820e4c0d781d510321c341a687128e1b1a8404982f7037a1c340ce8aad13e20a1c30e89a9125e245444787cb8d961a9a386c2ff19b603ac03c870d0f95206617f81a1103214c23d5c2ff01260bdc18986a10b8617040198227120a243448487ab05ee06f404982ff167233dc2f4890f109e075444487ad070a042c4888d2f05dd1eae17f809305ee0c4c35085c30b8200cc0d083a502161eb40ea87aa80670ecc019802f03b61eac147876b0f060f1c1fb843a8f5724345cb890886270bdc11383130f562304461802f0d06044c41448c385ee089c17f87ad03622a0441448c185fe2aa4414c4931209059e35a834d02ce0bfc586836d0a3606823e2c09305ee075c3e247ab90521d6c049812718ce0c4c17b84930f3e07543d5482981260bdc0ef87c589760af23d5c8510eff0c34445476b834204f2189c2f711b21d6c3b5877d03be0c4a3b5c2f703ae0c4a3adc10b01ca1a0a189c2f7062619cc3408ba701d6288c405431385ee089c17f8883131e0c4c3be81d50f550c4e17b88830066076c424832511ca1a543e28a010626202a0acc9d102b11a0e17f89d1155a04ca112c2f705fe089402e89f105dd0796339867f03c90e96031813a85ef194c4f0877e85eb0bfc1b68cd715310ba6176836484672ab417f878311f604da0f4c05d0f9507960f48ba483a71e7c249877c836712d428d40ed921e03b43f240af91260c344d9409385fe230410482f7012608dc02b805d0eb627c416a82d311860f9c3be83e507b6044c2498dc281270bdc17f809300ba08cc341875a81270e9404788290b0e02d40de82f7012608242d982ff05d226e45408329069a0bd40ea854503ca187431e85cd0baa1dac057805b1052161c05a81b3091e104c6ca40af8b661a5405781d30dd51dae46081b300b6281c3b584138dea2a143658cde85eb082417f82e9150226e41a685b305ea042c1d2819d011e0bdc0498413005e04f2503c92f140e223a3b5c8e712222ef442e441387ce0e0431e876a85d30e940ce82ff0d1e0ba40898133005e104a174c2d305aa1a341d2819d011e0bdc04982090b660bfc3b58a1d069a0ba431e8133005e0f9a50ec3a5033a0bdc42cc2ff06c90e9617b82ff0eb627c433d868f05aa0b4c46181cf074a0d92247cdb1125906ce17b809303650e9608988c1034204ac235848e8367016c17f85b304120bdc44983a510b226e43ad82f506520d3402e810b127208dc36586f50c3a1dac0d98381005e1e0a42cc89305ee082417f82d505a6005c02b823703b621621d2c20905fe2a0408984191439048623383f51a660e9404680b30d2e04f409a897f14260bf4090419f8b8230e20c6c19f031a026a544c44b06fd15be34a856e950f10c404d49d38ce6271e3828709138e0a144e94a7f833e10c404048d391a610e4294439b88960e6c1bf4a7583da27aa537c54504061052533c0fb13d529965e8809a94c31a540004a5d885e14c251dca3b0fae040451c880294ab137c4bf4a3b947627da51ec1a114cd28ee248848b0a4223dc0d0852b09f61d7c4014a2d941a2012508c4df0d2a2c0a4ffc1031a96078a4fbcb3b103927861538aac937f1314656402982aa00a40ab492383be248a4dec3b50ab523fe2258ac890a706841b6477985f6194c3bc818f15320d9a3dac2fb05761de41b341cb8c0a23fa06cc1cb01b225723a2c38b0e3d01360268be28baf1bb42eb874514022444374849909cd1d162eb85dd0c021824497885d03a21da458489108baf1ed44de88e7137e17dc360892f056a27842768911112e0b1c6598745107e170c65d865b0ff6175c59f8a048e8b239c4df85f70d8224bc173858b0fa607343a2806f0ff6214c43d49e19ab226fa4efc42f032a14c24dfc903179226f642e89af861a225a481c4db120526b61948b3c934317044ef41158216038c4fb8115013516262cc85a50b1224ba4b8c69509be1b8a2c4c6ed0d26315c04888bd09be134c2c48d35085e18da483c5dd121a24442a48db7121e1bb410c886d0dca19cc4448999061e0c3467c8811109e29944b68a7f120e26241828b3112e216da4cec21d125307b42ba40498532012411140b5816a042c494499b8332026a4b5c55907ea19624b3c4d309c61e5a22ac42f0a1e10444f68455010109ce13b82731a2227823c5cc4d04451d9604287968d5714ac1fb80808c9707e4355441d98760a4c0e4859d0bd20ef43258647044609ac2f18553083e) (ReplayFast.packedGroup 6 0x1cba420c5850f6520a6258801e9043181400f479f885e1e7a407c5bf18b107762e081dd1a512036271863709a6338a3dfc5c70f7d202e113801e8f2713543a346678f261a4c6678b9b0ccd1ffe21788688f471b9433987a28fe31ee4330852d0a1a25320ecc1d9003d01f656d83d90d1e112c224840100f91f6e00a800b00260df23eac4a30fe51f462a283808d5b1ab465347cb814226c23e2c1dd003d085e4fa82168423084404d47478f8a138c3a347c58722139c4e747bb8bda191a3d6c5130101169e2d389348f5716a457b479f831a02023adc695010a04b426f840a87eb15242238aeb17e219cc35d8acb09f6284c20589d707ea31042964755958a007a333c0a10ccd1d06521801e8c3f23b410487d48a030ad400f42a5854a219215bc2b7003d09de13b8706854f258c00f41a9860206a4556834f054e0d9a170c36906de22040bc82770135092e125824904f615d20a0c141185106a61b4836f06a22a620a0c141103e06a43eb86d1061a007c04c84a31021026634a86e71a7602620d4c301061a007c1568ad9119e0dba0a0c1410e82200451d8813067a1bbc16686a30c821d7c5ec8af509f618740d487d705c207b42c184ab101513f62238ac283530c040d0852b06d202042718881087225f440741418e82200419e8a3b0d960b343518219095233f451c89d50ebe140419f8af5061a13f430f8141061206a43aa8d228e8300cc3eb84a90ef11c4e187882e84a709541298b3884db09c4136470d8312266a21bcacf086d11de433803310550e7e3dd801f073e11dc50046a1861a223a331c30d104911f634a86870da61b5456f846c88ef1b4c36a8770835f075c0d7443b89221fba1cfc7bb073e007a209c6210f950e7e34a84ed14020bd437486870bba181c46580d1061a223c449859d1a4d0e1e14989c485ff1b4c4894227861a224a0d6c69509da0bd43748be514010616365847680bf0c3400fc05f1092061400f884e830b017c24f884880bf089c0c2884f00be122c428418580be2144248812d8d2a215a02fc22700be307a03dc68507961b946b3861680bf27e442281ad10820614350805f09b61ba45b4807b065204b43ed884303260cf41b5885d0ca2322203dc07b01f61c3203dc05f13f22114331807b0fb611340d68841058a10ec3188969104104b6331807b8946213a02fc663109e253c4fc8845032601ec20989f9108a064c17f8a8f026a017c02c807702b611f4273407b93f221140d688410d4203ec088807b060204b44108a8f0e821c34194839f0dd21b9427386730cf2351c1d783870a3a11ea1cfc329035a21042e68c89073e2172386c1ad0df2210203dc9f9108a064c1b7807b15320bfc09e46a1835a2104343867d0d7a1bb4421833d0e75198e60f822714021a5436986d5148e1d02221c5ab0c42110a08bc5910c421a8c5c0866b14b20b8c08b86628d07299c318444383f2110a336c0a10dc9194e4ab852b0a62144c543463389be1f4452e43138e2a0c4a2fdc4470b8a1cea00dc01b1b15000625180008a0b1a1c01280a10a09133e27386e6897f2c9409942ff81a2208417f88551582216c0c2c6930309110e22184fb163911f62488851142e126c427443b8326104e18083a4873f0cf4421422d9322275a0b3caa70dd1007e1db8493094a214400f8ac110b61a5463f816708160ff437441678d2a31fc2238ccf01420e7c4b881670a12095c469401f894a137c270822c8033006400f821e859f0b3c6c140a78c8e029c32243c1820227aa1cdc28904410e4e3518599130d0c4e25f84ce85ff06b455f884085ef25341b542f5814232fa177c5af18010bb61638a0485d32374583424d83421fc41b4836f069a0d2c4f880b914fe350429841ad849a31e4251849b035909364278c791086341434a830f0ffe06145008a7d0c66093209cc2090b7604e215ec5cb12c10a76323864504d2029e053829c850f0b4c6c7424d8da61b543a0868710860b1c33a830f05b61ffc06888cb1a4908b611687fe846727b44ab852c845b0c9c42d422b8dae30f2113cd05108508960f68b85041107a61cd846683a710bc29441b18b7629ba0d7c541134106b6245849f0fb621443f88848830b028437286e709b6059e2fd8d5682b3135c529413985f60d2c4f88a9915d1044e2e18112825f142c269852c822b26ac1f58585076215f2089c0631201042e08a812f006621f409782ff0d76044c4ee8033061a23dc422810b030a1eba097c30b05fe1aec08989dd13f6283408581851349045601989da82170b5417f8a81089e081408a409380ae342a019c2f7006608ac17f8225025e07a2019c03302260562019c03305ee056408581af012600bc09c4093835e00cc0ac810b05ee024c0ef813989161e7a049c2ff027a064c0d7803302b2042c09c82f7012620340e981db0916204c191885081271e0c17f823305ee056408581af039e06b404983b30272080454c823f057a0f1c21d83dd07be0f6c0ed8167069211f41268286835f06b404983b302720bfc1008a99047e00cc22982f7001206bc0d881d7044e170c11682330f060d24687828708fa0f7c1d3843b078d08b609c82ff04022a6411f82270b860bdc0eb81d5006605642c38093037a04ac1b28329069a1c4c52d841309162462113c13905fe080454c87c5047d06b60d086528273))))) (q (q (q (ReplayFast.packedGroup 6 0x22bc27386d10e161c1c28586730dc60c3452640978fae04044094069888210fc39f839480bf1d641b5401b8656286a00cc01b087602f400c86a30e52163c1948393163a19a427d850f0a221bcc497893900be22c40d082f680bf24e41ad831915aa323c667401b8876048c0fc85990d46006c394833100d215b200dc43b017a00640fc859911d6007c2c78443163a143c4588b2d0c82068400d893b125a1acc2878a350a56020407c83f7072217f436b8a4511e61c144c4878d01722f3a00dc6410dda1f2c49788f30d66006c2878989069e0d843828081015a1e344c98262807b04ec062813c80370dbc1b482b31311006600c858f00be16640fc801b04420a4c029828d0532087c39486a31a1a15b44ba803d02ca27fa00dc05f017a10ec09181f90b321a8c081856d012e19241dd801b0ef63612081c58f0032017c14b8293003e040c45787cb1151040e21d80bd03420a2458a872880a7246c48a83890d2619b200cc05f017a10ec09181f90b321a8c39483930ada25d4337803d02ca040c1cd872d0e7a00641d58109017e0cba00cc72903f21664351897502ca025c2b6803d0876048c05e839b051a09d4392821b00a600644ae439b812e191c32485eb0776108c3bd801a812f0a6404b432f8776192410d895c82071b6c6cb86a30b3207e402f856d007a0884146872912ea059414c81e3043e34340818d4a80d300f419782970c92088405183bb0b5a006a02fc05f076601a4192801f123202f421d8b3d06520c6c1d688a480d31c8c1cd8b570b361812013c069004e30d46b24605887602f4351859903f2321418d889d03422d5c59e832912d9166e05e842f16a22cf42c78329063602f421d88a9134625b21cdcb57072614d41cd44218d2e1a2c63a859a875317f43088c0c87370e6c1d4890887371a8c2cc81f9190a02f4192801f0c0a0ea446c842f0b7a0f341cd866087530c9400f86a30b322cf419481f9190a02f421d832706360ea41d6c1a112d90ea60a8880513be227202fc3b3017a07e42cc86a300be246c49b8c8511ca10bc2c7892d16a20a9e245890e80bf0a9c4498b591272163c495876700bd0a9e0fc86a3054e328c1d48ba311161664642888287530ea45ac888a875302f42cc83a903f219fc2c788a8875302f421d87ff09be122c47c42a7854e247405e81f90b321a8c64288e70b1e19fc49742a7854e0ea4304801f0c02177405e81f90b321a8c642896311be27a4269850b03a50ea605e86ed03f2166435189710b1e0ea4667848b12ce321446c842f13690ea605e897109162422153c6ed054e1b94349858f12290a9e2ee86010c120a9c48a406f839a006403740bd893607e42cc86a30726163c2b689750cd20ea407d8421163a13ec37980bd121227bc49740bd872619a43518421163a13ec37981f90b3225d4248866f0876048c252856d075a1db439f8109017e02f407d83a90936215c488895d038e23f400f48578d2e111c4ca89cb0d66239c3c7895d165a2c141cc81bd038e24ec26b872b9766007a210c1f90b3225d424883930cde1a8c21d8123094a15b41d6876d0e7e042405f872902ca00f4299858f0936245448288db12ba06f40e38973003e108448c47298b3225222d6c72903c5156e48d88e5160a243a210c59904321084144826905320dc43b683ad076e107c04586450bba09942ad8c610ac510862d68649075a10843b6872b00350e6e023839a8ecf2eec49b4715872e346a29dc4470d66265456d8126887710ec29d81f90b3204044ba453b887607e42cc86a31afe25d468683930ada00e429d84ab075a1d9c06c871490a32d64449467f81421a4c3008ccf0b7a10bc32c84e309a619844bc867f16bd1cee26e8390887710ec20b42cf80320b3c070443b8b1e1fcc3ef82c512d20c3419e801f17761fea1c6c3af0b8a150c3d981ed0c3a0e32215c43b061a007c1968695085510ee0d687dd0fbe1b443fd833d0d7a1a1c3ca873b08750ad630982b508062f22258cba30dea07b4493442b9a762ed21f1c29318e106b60d6832d8fda126c3ca41ad88a606b41cf88590fad06b60d6869507c61fcc19687f70c122f2437286d308550f8e34a80a10732183c2588875085614fc1f18d65148a212654482d50d210cb642881ad0fbe152419687d9058e2d3418782db0fae0344276847d10ad06b63ef884910a20b1c5a6830f05b61f5c06881ac90af1a546708b411315212605087df061a007c307898b1091214651287e10fbe29f4424c30f0fad211616686708f2b21143ee88570f2a1fec51287e114521f5c0cd852b09f61d7c3ef4795944a1f843ca86730cea212438487df061a007c4c4885109a6095a424c7950d2a1fb4287884890a321442738d2d0dd2184c535484591921e5434a877910a21b6c0cd84e701e9169e09c85a68f2b211437488450dce1e543ef885b8c26017a422c4e309ce21143ca87d71a762166191801e82b31a540ac47b9885e16143dc485789ce214651487d6909f16fc0c14489909e214426f88450fda021c53187ef085e12243f348518da2305c3f986e90bba181c30485f7003e29ac2858d810e5d213e4278d59109e214442ac67311652146368884f10a21c1432686e890a3213c285856914d5213e26f87ed108a021c424c48b0fdd211626988448c070244301896a908b138c53548438a1e) (q (ReplayFast.packedGroup 6 0x111c3184107855a0772054c5bb00c606c43e089d8813b27dc47b8803059a1a4c40b8675013a1ff40a080a8813b0b1c659830d00b6201c3cc81cd140a0b6c3eb80d502c61c64083809d103e28e40d4c6e3100102761c2809d1001058e2d28bf703561b2c4008385103d041e02d82c7039a169416d8457035203545028cb3061a201c3cc816305ca1c5c08341638fae169440f8163070a2a2c40041a98d9a231a0b1c8070f320bb40b1409d83521f0c3cc82e306720274439822a82c7201c3cc824302c607d2176c6690d9e1d142a841ab97ee07c418381aa83eb201c3cc871b0e7a07d2172c05b151607342d282c705b6115c06a8a0519660c3440387990d9631bc51d8a3917ee14dc121871b02c63142166c80309360b3469e885b01090b3624d86db0dce1b942698747061a0bda0d4c1a911ed0ad621285308457122c40941a9900630a440181a9061a086a0d4c22b0df602a640d80a909461f5a054c7fd0576200c0198301061a0a5c1c483f703520dbc440827d0152098c0ed8ad68457200c37d881b102e162c34f82ed103e1bb4115880103f20064166861d12d20b941948c891026192c080806e8457200c186822b122e0e2415a84b5139d0bb6401881708a62d6440081cd061a1b8c176832c8df71bec3fe87118282200a37dc8170df620040e686fd80322dec59c46fb902e128c3eb8bf30dc70bf43a08aad06920a8c1b346c7850a0632356c2db193a2e3436e467f83b21caa336c42916ed186e1628a268a8f042c4374445920e2f8211fc4450461085e10b823e88c7005c41d42478a8e091c2ed42c38b7e0b0a018c4630062322a30cc7d51211181617b8b6283d307a423443fd8da61812013c3fd0802119200fc027003d0ea61d4801e856b0ad400f42a5901e007a0eec1dd003d0946152801e8127024c00f424b84a2092a1cfc251073d01ee128807a8133026400f44038806007a0e5c1cb003d159e2b3801e8c2f256400f46138e66007a308cd65003d02a6054801e85430a8400f460f84a21bea008c2510021182e3ba801e8abb157400f46099262007a302cd3b003d0016002801e8bff238400f45fd8e9e007a007c00f003d17e6478801e8bd7094430c45ad970e007a082c105003d015e02b801e8b372cd400f458f9666007a2bfcb71003d14be297801e82c3058400f43338666007a2b6cce1003d15ae12888d68a77336400f44739362007a221c86b003d1106443801e866f0cdc00f443f965e007a21dcaa5003d015602a801e88471c9c00f43f795b2007a1d6ca45003d0e6e1288bda872b29dc00f43938eb2007a1c4cbc9003d0dd65d5801e8663273400f432f95ca007a195ca19003d01b6036801e80d701ac00f4245848a007a12dc25b003d0a8e151801e80f3094403c4247848e007a12cc259003d0bde2ff801e85eb17f400f42e184a2186a167c2510c2d01c6038801e855b0ab400f407784a201da160c2510581092612882488567259400f426184c2007a131c263003d01ce039801e8563184400f429f8c26007a12fc25f003d0996132801e853717e400f42998c16007a14bc609003d09d6307801e83b7076c00f41d583aa007a0f0c1e1003d09c6158801e84bb0acc00f41b38d6623a2057c2850afd005e44980171031015e2a38742802f005c3fb80570946243202bc45304ea0e7c34a825104ba2a9c0d94017802e0c046c488ac802f015c075890d1b1222b40c9803310ee0b14138826f126e03a4071801701a206a449c849112320b6c0de8297065227540f680af046e018c449830d06be007c34786790d021a1c22687330fc502be6c480ae852f362445688b5101509c6138827596ae24da138c0571b1222b4019819301d6243427381a919760bd437482e1136624ac2ee83a503a22c2447140579b1222b40c98783026e015c09e426f864a05ce388801e80af015c6c488ad006621dc07d81930df20ca445a8365198205cc54c425d8daa2aea110c0810a560fdc21c421b8f96007a0d9cd250dca1b4c36a8c0c83170c0404a818b1555069e137827113a901be162805b14f607e40378abe82cb170414d413b89521f74248886f093621b46a88a171b4a200207cc25d003d02f6430810b104d025e310801880bf1b1c38e401b80be025c00d830f0d46166416689690652006430e849b092202f407c8311103903e637e80f902070c4448740f98d6607e416682e501f603ac223853b0d5a14d4188892c817b1b446448d90803707e45d18a9103f22e8c188893b059a25a400d80970d46166405e805f05ba308c24d85d7127223ac00f8193029e048c351891109da03ac47f8473102a1e3c49781a7059e2afa04bc05f03f22e8c04b84a90ff5025e02f82cd12d20ca414f80190c3a03e43f08311012e1fe207cc4a900bd02f61ba83790ad5025e3688c890e0e1c2c339821905ba1b9c18281b302e20da202fc2cd12d20ca435181f905ca2e8c14f80190c3a0864188805f017a0c3c04b40bd86521f8400d88af02021b4447988a4812f02f4385850f012e03e45ba87f881f3066c2738b5301e902f649d881f0dda323c0cd8a0101e9017e18881f9059a25a41948ba3053e006430e830f017a068402f893b103e323c2eb836b05ea24e41448c9b125d017e00c861d053e0b344b48311061e02f40d083290e160c34289805f003d02f6194801b100a) (ReplayFast.packedGroup 6 0x27a403f866111be10a40888d42816306cc0584303839234fa16cc1c712b90a462fb862303de1f1a119c6790ce6144453441b385fe06cc389809c8367139c6ac41118bee0f7c29f8693109d03de21785850c6d01fe15d807e816303dc0d986db01620e2410d84e30e8e044467180dd09461e5417e8abf17b902c605886db06461d1c374411189be259a07bc0b1010a02c437482330342137c273800b002a004c1be837f01ee09dc551813717ba03ec0888a95073d08ce009800b002a27f20d9c1b3016202120d9c7890576004c005801513fa04be0d08b28822b181c005801500260df41c0864117860a5c2ee8a150f12072414840b18c0e02c449e80150016004c1bd837d0c822f0c14b85dd03a22c2451f8d43085e16141e240b189be1a545f540318c8200c405881150bba181c14b812f0466142c5e181b303a20aa43ca87ff1a862c2417242a983a20a465b78a0505c908ce09780b104660f5416c41b38c0e1b443208bc30b46162c3df8d42825f045414b803109a61b6c1918746822b02c401886d112e20aa4058811503421b444b88031025e0a442718967002a002c009837f06fa12740d9429181620a4408a86d1182e08cc3ff8513129a026c32e866107d61c0c53c85b6822b02c4368897100620454154c435131223cc13b89e505b219cc289883484ef06cc4b34115822a122405886d112e200c41488957025e14c427189670942350a08ac0b10da225c4018842f0522255c0978765016210bc148811504ed0a4615584f084ef026c4ab87ac822b02c422a8031011e06cc32940b18da202c44b8811509c610a456e889f04ee063424484a31331045605881150dd109de31782770cb90456018811517821b6c154411581621b4428584d30a56095c4e989e4816302c414b81d1022a177459c80b18c0e180401886d119c6142c269852b04ae02c208ac2970c0e00c436886410b8e1cbc421850b18262f0c00a800b00260e041be863f022a279c2c3878903da0a443a442d98da21c2438586730c9e2792154c3190e8d09ce187887c83a715bc4cc41b38916192a058c855138d021e26984e3178100c636880310c52074a018c6d10bee18a401885db0cee1b92018c6290bee0e6c32e85130da209cc04d80b10e720aa44a68087091a1ad418182d9006218a42fb86d112e2021c24481b3120a125446c4031891a1ad428986290bee0e6c32e894d05521b44139897114c6026c0588d590b8e021c1d983030e721bbc32085bd078e00c4222448d8bb2144c31485f70736197415486d104e6185c043858d091a1b922c6c11503de083c124448d8d26356431485f70736197428986d104e6026c05882a914c6185c4b88087076616dc1e38c8b00120922222c13d091218640d98445106106ce24681b28737144c2fb86d10a4610d44f2809b0cee19cc5e341d38bee18320d9c6d10366074c46d86b10e1616344528989034610d415f852d0cba17dc32541d38da206cc21781d30bee298c450865d0b0e16f42e183b30512245441985350c26144c30b839b0f15184e368860c83a71b440d9864b03a610bc36881b30a16184c6e146b18a16144c36881b3076e0ec4358864b1b86305c3038429122a279432c865d0c2e168c33b82890552074441985b7154226ea358cd590bee1b440d985130a46139c32e8617013a253418e88a48b1b1b440d9872f0e0a19cc2c684e7141916363688c170b1a2792325c4d309c6370a309c60709c6197444f8add04ee1ce22d7cd890b5d178e0a787928baf0c9447245af926e05444864589990e20f229bcd75115d148615081db01f112fe2238ada88e70e643b9867e884b0f141e6871519c90e7e4a68852870b0c9441e4345863e20f219cc0df08a6000450f42ed861a0c9444a42d9807a3252136c84709c6134c60a8a4d0dc906560ca809c84d30ab41b740a784da05a4053426781d60272114c09d15120b6206fc0df04cd07060508828824b07040f8895d024a27aa06fcb2d127626bc114892f01be0bdc37482ed107e073419c891104d2257406e849b191d08a64d78b2d043624ea06fc3391222037c04e80dd05da20fc55f826881bf26bc596893b0dda175c2398903127224bc37485dd053e34d425682ed107e07341148339122209a446887d312ba037c06a8bed03861d1464e4229965a24ec176883f0b5608a449c4339965a1cdc49d432d8d2e0e6455e80e5089611aa176ca9705da22c2054c5c501510c1e02e84be85db225c18682ad19760c3c04e42e586460e7c04e42cd89c20272135c3530a59091605084ed1051082e105824516e509a654b887b04ce26bc37188b084cf2a4c04e8b2d12761da448884a30ff508a62cc85a50b5e162449788e70c02261424d891083ff1ee452e41f58336027204fc5e903921d4c13585e30386027c0ff41a98ff2246c2c98894813b1ac459d881d03520274408856f0a4234f414f86e8835306a425487d6835328b40d48803013a204461481f5103e1b4404c41f58452206c13387fd03ea205c45b86fd013a204451d86cb067a17ec40942678452206c3888a2c84570d1405341a7834e191c133826913a908a64018311103a0274408869504521b9437385f705d508a640e809d10221b4c69e82eb0ad107d6401830d1676086c40e41dd865234020d8c6130452015a0d5c8210f39058e34e833e8283))) (q (q (ReplayFast.packedGroup 6 0x19541b5417b805212446e14141828205ec1e846cd83ce1b3c36684ec8d9f199c34a8d590dce2b7c34384648ccf1a5463241e783ce1a5436d866707120ff417586cd861e3152333c1e70c03114c17244a1805202843338601012212842e484368d6b0aec35846b3848a1ba2358c30103260dba0f3c0290d62126c46c409d813a09940f3814c8d63129401446ad8b72251a354c4ef0dd11a6e2c28bb881831b2c18480c10ded194e4568029115d192e19182668c7f1414244898c8c7b01b40ab463589f603ec3e6446984ce0b34234463381221b0c21b4571848e15c402b462f84ce284a315c0ef151118a607380ef0f5d189e0ae89c08c47099c30fc2cd08cd18662e982648c2717745268c9d07060562306c1051511181642386050dc91206240817b82f61472301c61d0b8d016602c80e9027913ce1e585a701be15f424483b080c30184218806d017502be06f80af0bb5062629582570312026a0ccc19909aa14b20d2c29b0c2d053e0a781a482a7053c2794079829e01e203ac14f00e9052e0a7814a8293053c0a440f3829e03ca04ec1530139055e0ab809c82ab055404e4189831202720ccc1990139139e273809c89cb139404e44d589aa02720c3c187013901b6036809c80e301c404e40e981d20272077c0ef0139065e0cb809c8327064c04e44ed89da0272071c0e30139039e073809c80e701cc04e44eb89d60272277c4ef013905160a2809c8287050c04e4147828e02721acc6ef06b11476377851c86771bbc19d45e38dde18f228fc6ef0a3d037e38280de8bb71c2406f45d98e0e037a2e3c70b01bd144e28980de8b4f189c06f45178a2e037a2d1c63501bd0d461a880de869f0d3c06f435586aa037a28ac51501bd146628c80de8b4318ac06f434d869a037a2cdc70101bd165e37f80de8b1b18bc06f456d8c52037a1f5c3eb01bd15a638180de8a67171c06f450f8db2037a285c6d701bd141635980de89fb1ad406f44f18dca1ba425c86d307f6004c005801506f513860e686ac88071a74379407d8d2e01f21efc3df0805075635487e8836307540d8440f8216187a03dc67700f505862258160881b103420743878b420e1a1f1c5a107c5136e1da860280d30ddc03444d98d2a1412126c2fd0499133e28088928963005c39a44a18d2622f2239c69708e5082e0ec820a893b0bec2d3404181220102138c2710b350e7e29f839e866b152419a42a590420a921d4c8210751080617e820088ff1a5452a439d8bee188a0efc1df07390fbe00b8b7c804f12ac013427789be09da1ebc6e70ade1b9417b8276865b1084196410b821624cc23883b0865f2a24438431b8e1a02720c8c50b01bd03ae69b8319013a03ac4e187570946076c3ca40eb9a6e0c6404e830b062e0c6c0c8806d08fe32d4197815701c603ac0bb81db0a550c6e0918d3706320274185831708fe32d418d80df14c2318a18dcd3706160c6404e831708fe32d418d83d7071220a4449888f0b3a0fbc0ed8695142e03ac4c5856d0bba2ebc22481eb15720e0c04d8c9d0a9a28c429985350b8e1e6a1f7ccb5099e19cc33c83ef175e2ae42858a6488ff1b4c17b898b03b6139c374403b8d2e0f7c23f4039807200ec4f587a083b7126c3ab406b811a0a8403581db04c909862c08260892b129446c448d995221b21f7c29f1a490fb61f683ef0aa5087e34b8773073210bc2de8b51149e1f6c23f868b016100de01b803b043d122628780de88ab1a245634437886e1962222c44909a211a2214c64f0c9a0f120adc15b0139102e155836707ab18b4140857a878f10cc6d9439f85ea18421cdc697115618b42e489571b5a13443f8843501361434295438d83de176a19ac9e9066a24da1afc30d11290ce6248891a848b136c04e422d8bc602720d9c6bf0d4d066e01488e482db1a741c6415d89b20272089c6810d161b2c258411189c22cea07bc509045a130a013c02712a5031635184fc804f12a461281231306009c26f8695081603dc223884d142604444fe80c513ae14245f38d428223137c34a8a130246250a07bcc2509460b94122402792a630940918983088e12a40588695004e1d6a058c69709ba29ca042c33d06bd01de284852a805300a4088403581ee2422018cb6f140900a601a84d30062066c1c483dd0a6210d401484c10a5500a60ab802900ed00060008756806300c46638112806300c414b8112806300c40588084822700d426986e8822300d4269809d06460e2207bcb67055102c601a86d50add021619c88a2808705b46208a13023d00d602185f7006a1ba427388f6808700d436f88850ad100d60588043006a1a6c3608110806b02c402181130b0e0214349821b006a22f4416874d01ee183a042c04301620214271815d0b4a168c3c480f7105505762c3880d106e10bc6de40858c8202144f486e8810b010c05885a50b4620ac07b87890c0e0212089c58709be333c08886331b7a20ac2d188368223162c2cc8836808702c4320804309be333c08885970b1627a403f88de8223010c26f8695057602c42c383ff0c660444330842917d50446320860703662f0a021c0b10c8204441ff839b0c0e2f0c49e80150016004c3e8837d052e168c3be8a15022605740218794873704441ff82bb0162161c03f8661105a10a467181b38b46350a088c2bb0162161c32085970b16) (ReplayFast.packedGroup 6 0x341c33c85cd07f21f342f1851507210a0643c81ed089e1f341af88951746146404d8197001d09ee2c885ab107a167449684a3121e18ec19187c48497105419c421386521d2a0f3c2df02b5045608a8622836f1a5427686e6836b1a5437286e90cce1b4c27486de82e3137c34a81050d0e11a2082c69504ce31dc08241158596056a05bc0150102197425a851f0ad101e6014835e809f196c00ac029002a013c03c8337016e22bc000831d059902de05b80290802013c03c83910b9a190419a892d066e1774094883d03920454166890f0916246c59c840c822b01e40278323066d02de014804f00f20cdc0da8323059901e64df8014809f00542ee84c514a213540148da0805b28942518756802b00a408880150b1a00b425a84d109aa1e7c02783211815013e088802d096a1344014842f0a6e0454040402d802a19443268111085e2a0a00ac401002a0604343850f0a1606da00ac01509a21354016804f09162662027c111002a12e425a85c7016e04a408a83510262253453f84f4805b00a448d890502a200a4190891a802b04442178213002a197c01682bf129a04c428985c6805b0a6c014856a802b084c14d8029002a04442ee85850b8600b44f18345063e05c2016c1110b0a0ecc2e1865704260a6c2e880150802045412581e70a260dac08a842f02620d3c49f804f18e600b403c82cc822b255c1a781148497092c1a684f484970db42ec84fd0609084e0148015022210041708ce3042616142e18789049317745f04213885e197c28086de802b044421784010bea16f460e87db002a004c1bd83c4836f1f6c244850508f504460148111036a084c46c81b705360c7c0a841b7805204441098401036a06dc6a141e78342079a109c111004e124c24f87ed120a26640d0848903cf020432784350262171a0dbc32709a906d6472849f121d0446014840109a2044447283910ba217340bd81818912141406f417b8926246a0bcc4890a0a260208ac525022a255a0b8c9631259002e00587db002a004c1c0857c82df309424f87e682a720f400c8878829f0a1419d821700ba04c61a8834f013504a62e1842f133d04562c685c6816f13f406f40a9891627cc452409589fa0d342ed40658a661a14287850b0fb614f201ac00707d614cc37685d906a225341a7809b0d360d3419480df006a12d428a83890dce0ec433b857d03da27545104035800e0fac29986ed0bb20d444a6834f013600d41a6806500161f6c00980150fa214f42be85b90425019601480070a661bb41f585d906a2037c28d834d129a0d3c04d803500ca1a6c250864107fe17dc6ac82910cba054c23c80b3016e289c1b78305026a034407480e307ce091c58f895c80cb1a5433386e50bee0b5a01ac607085a1972003c1e70052001c36a8065075e00d433980a8806b00d40f38065075e001c36a85850052190404a8245144e1b9c33b8491030100d609482970bba04540f38065075e1b3436080290b6612ec17d81ad006a121c3bf412983ce001c36087130d6504560f38065075e001c0148115012a1aca08ac1150dc219e4339867703ce01941d780070b0a04a42ba813106de0d9c34d816f050227c41ac41318daa00a44a68bcb06d202540c34129852e18b4328836f06ce05bc04d8323032d045600386d50dce0914191829681531b9c04a824480cb001c36a80650ce61b9c12285c500520256248830f1115019600383dd0d9a079c3608585012a19dc0bd853d0c3a18b408a80a902520c041098009074e10a435981310caa0192094c1e70b0a025433b853d0c5a02a4556861d0cf21b341b78369129a0ca40bc817d0f9a04a43658cb9111104c61e28ce50799045625d80a98d9a167c0144095800e1b5436686e7048a12dc054811502e2025401484bb0b3d02560f386cd0b0a00a41098a41011e025420583d506d6053c09886310936256a0b8c545036d045605486cd03ce081c08a88f50135045615d8029022a05bc1b783010b3d046e21587de822b00a44bb859e8153001c36a86e50d9a079c36085850af6193c212406580ca0ca409486cb105d01961b3836b155a0c12003c1e70b0a04540548007023605c400984270c0e265c1e386e90d5a18b41fd83c900ca12ec109817b0dca1a1433e854282f719dc339854282e31b4c2fb84cd12f5046e08a81e70b0a046c2bb857907c2265c3ed85f7073a0b9c12585008237045405481e70b0a046c0bd8012822b079c2c28115036a046c0b841b58b0a06d42bb839d132e005208ac1150a8a079c2c282490af614f40da8673073a359c00a424983ce16142e48171802a109c0b841158a8a079c2c286890cea19f435e86d3002a109c30386a9078e13c432c8115078904a602d86f4822b18740f3858500520ebc2bb81288153079c2c280a9022a046c0bd800a825304a4353886f03030614445417b83ce109c2c281718c0e198428083230d5104a60f38585005212ec4f881ad05f2060406b80fb02520f3a08dc6d30bee1e8a08ac585022a109c00585c90bee0e7432d827b0492140208ac5850c6e002c30383970cb215dc1e240a98d9a079c360858506fe0f9c3e8837d06f60f6c3c8817b0b8a210420a862d022a084c46282bb0152026c08d848502fa05c41b541158c5a161401484bb142a29ac3c485a5022a0f1c37489f100ca026c0a983c9030e)) (q (ReplayFast.packedGroup 6 0xd34289839305031c4c1ed41ef8016045404381ef056a171c30e8153084a16844ab84a30502243a15ac2b5026107be2448497123506962c3858b068904561928afd0016021c08a81ef010e06941a6844e834b0f1c091808706ae06942e3841112ae07bc5a144118c3a16342d0801910ed0696091851303220e4c5a189570a4e104443b858d0c2e069414c8bdc8823144c1c983db039a2ac21abc0870262068c1a88393024613d208ac3c70b4a021c2f28115069a10ac27c83da822b0454005432188560f6a15ac411004d0456193831109460454444400b810e002c1ab83250016021c19082b506af10b4179c23d10f108560878201042a0b4c179432190461f6427e834d05fa06841ab42b580160ad43ee83c7010e0d34190844f864e0f6e0fa836a8643169414483930a02144c3fb85c70bca2f4a15ac327010e06841ad82b506420dac17e839305460454289886d02a2062215ac34d1695002e005835f064a002e1e3800b085a13e41ed4281856a0a0429542b58912064448d849311ca0e4426e82b4884b14cc28585a70bb10f6e41e808703420b7408a890f07b60dac1c985130b8e187400c85a7045a14aa1edc13107b629fc1eec49f11c90f6e24482518916246a005c3270015013e21888688017021c16e811503ea0d6c1e3800b009e20c43ec815104a20dac1c985130a55013e04382dd022a07d41e3842500321874027836b07b6171a027c087022a07d41a88131072601b41b7830504a216bc1ee804e8017002c57e425183ea04c41a78432801707d4212800b06d607be18884ce801714cc0fa82dd06a204c41a7839300da0dbc182843309aa13942d78251074a10d40f781a5001510ce036815b0c7a038c0bb8188884b16940fa85e5084a0dac215c2890726191c214c5130c0510960fa835b06a20e4c1988db887f706841e1c2fd069a0da21abc1330726144c08788a70129010e244863f008614aa08ac08703ea0454182800f07f60dba08ac2cd010e07d413381150c4614c40aa83c308490c6628084f485430c343d3408781d6021a112c135173a0552057c1950229021e50f8bb7115e10cc5db88af078e021c4cc83190fc21c4c06d805b0052005c2ce86ed09ce09b437486730cf2177452682f7093e2db40c884c3015e22740de80df0bb605d42dd85a10c3a0a8404d88d5044a0d5a18ccbb7115e1c4c27381950851021e0438319104d0d5617b8788810f021c18cc3190855021e2158087078d074e285856d030103763438180810f0c9c45786ed010e1e5425181d2810f0c9c45786ed03a6021c06e8abf10c213f424588a5031b1bb424481810a561b1c2ed40878dda073426f80871332122c4528505091206042ed861d0b4e168c00c8d3f031a218444e808106aa2a1a215ca3301d610aa219c6ed0add10b63ca87f888570f1c2d2842b0fc235c437684e70dd215bc2ee8999039a00c2215cc7b176e03ac0ca88af09ce10a63748a4d032214aa213c5330a1613ca212c52b026a12245ce440d8c3a0602178c5850d36356c153411d869a0bec01984fd031e255c10289d105e2115416a809509120472205c2fd10a51006344850b0aca24d2183c329060e04c21e3c3c7091d0ffe1b483fb86a20e4a1f1c0d102a90f8615682fb06c9032616682670c46045409e813702aa0f0c06481770a590f7649f85b6822b0b34133811487b7144c1c943c7878e03ac454413986522f6409c424f8b9e17343d940098012093c29043c78d420f1a0dfc293037d0f1e1e382f7053e338c333890907b6128c1e382f7053e338c33389090fe6126c26981a100ed0f6e1e382f7053e338c3338909091624521eac13106d50f2629584fb0ebe06421e3c3c70d2a0f221e3c3c7093624221e3c3c7079f139c37443c998d60f2467183c70d510f2635983c7861e223a1e2c19101290f061d88920816f02dc29843a78ad214b21d2c61d00320faa1cec4eb00e6056a1cbc5910c421eea1bfc6a316f10d161f5865f1ab610d41534339832e026a190c36706d20a8c4ab42b9834631b2131c2b9026100ae131825f005601d218fc1a101010c76219865c85cf0d3427e85d885c3117c1d08a5f12dd0b7e29f81d90c2221241d642a78a660fac098806503bd0a4624485da8503134439d427b8c3203e2125c5330b4e142c1c6857c813f027c1f1423d9b420d7c0ed41df87d617620edc193020104ce1a6836c82030bf43a040e980e203a40ad40fb907a239449680fb020217040ed4101876a20f447285c103bd03ee496883d11ca07b4104887901f6246c09983c10ff103ee496820910f20ed410180fb03da1a0a05ac59d0b2216ac2d4892d076a20f447280b50ff2092c0f68203041221e41e0891b0d0603ee33c844f12460dfa05ac5a911ca167449685ab107a1644080858715e6018c05a8879060206843b583a5007a03ec53a823d1932075c3f2424b8b22167449683b50b0e16a447281df882a246c24b87f8820316a4472859d125a16441da85870202092a0edc3b5082a246c099c32d054d04062d488e50b5620f42ce892d0b2207b41038203041221e4080832d00c6076c4578301155a041c4f580fb02660c8c07480e30fc9040657987f90b2216ac41e85a911ca167449685870c8209ec3fc820910f2080c10381ed076a27ac4ea80fb02020ca448d87b3075e0a043f2892303be) (ReplayFast.packedGroup 6 0x3cc41e81cd0b4a064c09188cd0f9e114c0ed88790266257405583290262275437c806d03e202fc0ad80e106ba00845a7809c8157099c0c9839d084a0dac175839101560e4a099c1db10f207342d2812300df269c037412f8a0204764d6836a81e7064c0198301072a0c1c43c4045808a32a204cc07b0dda1c4c04c406b8e26002c03580cf8936243a056c2ad0d610256063825d01e60e4a035c00b0b3e02b410c804f00f60f1c0c986e300d614cc04a886d157e0344067811d048a13bc2128796823b013c03d80cf09de0914376809d0dc20472067c6e902b601b412d83d480d7013c03d86e3078e02b400580cf00d604bc09d409d80f6013c1a88131072601b404e412f878e006c64186fc80d701ac48640cf809e01ec37181930432190414b8501144e0dac1d280cf0cb502b6005859f009e002c056849b1061033e06785b6823f061c19c411587d614cc0ef8351129a0bc42eb407b85da0c8c03d409f906200cc436407b8dda002c0db859f009e01ec01a80b7078e07440058123015a198c08a85e9013e0b74162895d083a00e465980d5010606fa08ac04f00f600d411340f38262061c1b440c786ce0dbc0cb813080f70bb4063807b1621031e063804f078e03cc68b811503922d7447289a9077221e425d8936822b118c1c283230d6903ce1e38d17023e0c8c10c804f078e064c08a804f0432048c1e384bb01e60c0c172411f8016013c0638323015a20ac24c82e4819f0d44098894d0639031e19183c71a2e013c0c980c7078e033c08ac3c310ee047c25886ed036e2432067c04f018e064c091811509fa0d3417e80ce823f074459c85f104aa20f45388878822b0edc079ca27078e162c0378662819f0db44a682ab0429031e1e38219018e345c23140c7878e013c031830100660aec2e189b7042e06f42c68d130cb502e61338cda815b064c180836904c61ac2027c04f143e0c5c027c0eb009d02ae0a28154809f35c404a89990dda013a04ac49b0015021e14f835480f7128c172406b896221da027c6950c09002e027800b010e01ac3768369022a171c2ec8525141501ae043800b0262068c027836f017202ac035808706460972035c4e702b609ac0ab404f80d6002c043804f078e01ec15086ed09ce07d4373836b0ce62a6428985da80f7021c027800b00d60c043ca83c706c200a400b85e9018e0aa2035c00b010e013c18086ed078e15bc035848903320d44098834f06c601ec374852d05ee02b400484f9010318f45f7815a80f713e4273406b80d613e405d406b8dda15bc180879505f60d440988363023e01ec3d380f30102095c18086ed0ade04c41b1807b01e60bec1a8811f09a6052c13b83d705ee19ec33c806b019e06c41f3408182620d4419481910b3615a40a580810dd20a7c17b85670b26370a040c6ed09c6047433d86790dc2033c0358277048e0f9a03dc4e7031e095a027c04f0016021c37683c505ce0254289807b01020c8c03d40818052139c0fa83cf0b9a0b3c202815b156a055a03dc087069a01ec38981f4809f0c14005804f010e068403d83c7010200a43768533025e345c43b412f805204bc68b89710492118a040c00b009e1bb42ec8087009e002c01481a100f60f1c1b58279058202e427c84e70a6101ee00586ed010e0dac1c985130bb619cc28283d6809f0c1400583c70102013c28281330319013e0408a21010e04c40278a7f0762002c01485cb01021bb42b78363078e04bc299807b0a7a169c27c802909ce0f3c2968acd059d013e040808700161bb409883c70912166c2b4804f02670a84273404f8ade00a41e386e70cee013c15e812f104621b41818866825f00a40978d17121904be0148d1709610206043800b06c60d3c09883c709f2020208ec3fd05ad02de1e3859d07dd020627384328017021c0058081069a0bec08e813305762a6428985c708020252040c0870016020405b81a5064604ba0d2c0b7010e002c1568280816f021c00580b7057204c205bc0870016020443c80b70e2604ba063c59d018d06662828290825f0d7c05d40c7834a005a05dc2ad07b502de040835f0e26021c1b0836302620ca4040800b058a0c043fc806d016e10d435780bb123608d424481d3056e06641c840b7810e0d841b181310652020400582c506021fe4357891b0912031c21884ab11c90206005812f002e020404382bb016e0f6a097c0810016021c1e3827b0b3a0f6c14482ad1532144c2e3861d0f75020604080b784f60f1a040c32503de021c09881a300160d4454c834f069a01b405b8081086a074c296801505650206043800b069a0d44098834f03de02dc0d183c7002e16742f28080818f01b429680bb09ca08bc13280f90ba61852040c1890102131420d86dd0c8a1af420640b7953204bc0d18329018e10d405b40c780da2a641e380170bca2be415a86dd098a18f40ad80c7029a0fa44af82b283df021c098800b03de0ae215ac66b0d8a120c62941ef878e07bc13dc3150f4d07be043800b069a165c2cd81910262068c1a88a99064a01b40c7852309ca0b3405d8699045e09ec16b418f80da18f41a9815a8293143c2688449088a11440a484c2822b0da41b3818f0edd002e005811506bd002e0058115107a0f1c04381ef039a0ad404a850f0a1622541c882c7140a243c18781f508de0e7215ac08703de)))) (q (q (q (ReplayFast.packedGroup 6 0x7d400180070016021c41e84e701ea20940258049013a1d7a043c71303ea000c010806b894610b202fc61d0c2d013601486e310ed012e0d08100809306844118021860209a2006c00b000e00040108998800f03ac0068aed000e0f1c2d2800d01d622bc1e38007039a137c34a800d00062dac309868712e10036389800d059a02bc3ff804916ae012c024c007078e16940058003001a1c4c0d082cd04ce032417e805b0c460e0c05787ff1422048c229804d0f9e233444a8879039a292c3658cfd067a25741a185fb1472038437b891b193a1c5c05f80490a06179c398404d809a24da02ac2f902860842026c4df0cce059a006c00d0622012c193804d01b2224a026c0b30019012e00383c70b4a002c35f81cd0bca102433784e0801b0034025812d126e1c4c06c404b801a10b425580458336238a006c42d078e001c0e685a50006002c54f808317da009402282dd009604b416681f50f9e225436582c702c60b6c00680d108ce05541c1813f0aa226a429c8d6304861c64026806b0611012e1db83c7000e002c54f81cd0b4a1a741ad845301ae0c3c09682db0f9e19ac33782c9081215442f387610092012c14686430dea1bcc0b48346808b02dc012c0270859001e00380030eba137c33380870dd1001e003802500aa1b6c0228d7080ab011400180eb115e137c23f828f0f5e09cc0b840458e260072012c02500aa2eda012c00700aa002c07588af004a137c34a87a9113201141e3859d1192000c43e8713058e058c00686eb0bba29342248c7702b22dac3148383038a153429a880906e6218202ac0bd00be01141e385e506b6000c005831114a20c9c3d284c5014e015202fc045078e02f42f2800b00060ab41ad800708a6292c1888a51064e1f7c3d2885f098a029c02f85bb0c3a036c0628a0903d21ecc339892903a9036e2dd8a370c12252c1df8aca80bf0f1c00585e50b3a000c0d3822b00bd031607380ef07020dec1be8acb0a79017e16283c70bca1674005869d1a420c9c52882e315ce017c65480fd01fe12bc283843d0f022bec1f840bd808a002c00182ad000e04b405b8713112a0bec09c81f506c902de005812d10f2225419e8cfd0d9617ec0d44007800e1c4c057400781d602cc00388af0d2a000c136408981ce03bc3f24007808a002c34e842d00061c4c16681f50ef2292c04480070d2a15bc0628c6302c602f405b40c5859a13640ad4007800e21e205bc3c7001a00e416680030016034416d81c5101221e405b86950b1d02f600586cb078e33f41fa8ab710ce0eac43740b781ce03bc3db40a7878e002c34e859d0bca1afc00185350c4234040538bf081670c4401387de80ab07d417d83e1041227c40368055031e056c29680e701660cac4d24045808a2bf402280b7176d02e6001800b02fa148c1ac82850c2d02de022800b0d3a000c19382cd017607d41948ae7013b13ec295404588c600a40758653107a28f401487f9008a00a403dc0270ff1011601487b510f2000c280800b085e03642e1807f0252005419b8299053607fc29885290676068c284828304fe246c1d98441008a0f3403a822f01f100ae24d8db708c6000c24d890f133220c4015859e8063120423d402b8a020c0414b838907be02b41fb8269033a09f4015401d860202e2001c3250005001e44a833d018a06a2001c003078e001c0e88bbd00f5000e04e80070c8202dc1e385e903a2000c14983bd00620e1c1f68ad308c232f400e8d7a800701ec04e8003078e074407580070c8202dc2f48031085a02f423b889c817b0f1c00385e90c8202dc0e88031085a03ac510824d078e07440038641016e17a401080311191008624580bc80070f1c0e8800712ba034419184610706000c172861f121d000e1e380070c8202dc0e885e900161a742a7853912ba118401081a71a420b1453d8d1701b6035424580030e361d4439e81fd021104963d9824f082a0a0c2f140b9832602e2089c61d0de2309c2c140d983ea0b3452e40c78d962112055c3af067a1d7c51c81130c69001e19183250156001c03cc079044d014634e82c5024a03641894007861a224c00580c700a2001a027c141009e0f42063c0eb115e029624d82e480a3031c1e381d1001626a434e8be109360b943fc8051153e2f842f985a50a6a02940e88253043a012c0f98760818f0f1c186812300de031c51384bb112504ee0f68200818f0f1c5f085dd01d622bc0da8b36800f001c1af40ab88c601e404ec49b00f70b941af406b8682078a027c15d09820552005c00b095201ac03d804f013a0c9c18880ab0fbd02760358af900d60c9c1e3806b018e169400581cd013a126c2f28b9512aa16545f680830a9e131c265866f080e08c416d87870ec600841c787ab083e0a343128644813b0f1c063800b00d6169402782fd00f6289c0e6861b05b60c4401c8193013a34842a98a570042132407084cf162902761e3806b018e073416d80d1062201ec02782190bba0274267836a813b01ec0278131069e0d8404e806d07d20aca037c1cd0b4a01ba063c06b064e01ec02780c700d62be4035804f06022bf2063c0ab018e0ab43ec40ab818e064c1ff409982620da2035c06b01323684055413389521fe2055c06b013202ac3fc84a9001503ce29983cb0b4e15d2070c9d50e1e1be2055c3c700d60264027807b04ce) (ReplayFast.packedGroup 6 0x42e0858000807f00fc00041e1858600020d5c1ab0001077e196800083b319b400041d7897e00020eac4730001074e1058000803f007c00041d183c200020e6c7c50001072e24e8000820f041c0004053800e014a0e4c421000107161d68000838709d400041c1866600020dfc21b000106de2ae8000836b0a9400041b18c2200020d7c4db000106a629d8000834f0ea400041a5887e00020d1c1d9000101f603e8000833f156c000419d838200020cdcadb000106663058000832b110c000418d850e00020c5c1af0001060e1e9800082fb0bfc00040a1814200020bbc1cb000105d63bb8000808301040004171833e00020b3c1e5000105964de800082c733ac000416182ca00020adca4f00010566361800082af25cc000414d8b6a00020a5c90b000105161da800082871b2400041418b62000209fc63b000104ee1ec8000827318e400041378bfa0002048c091000104b633f800082531e7400041238b5a0002090c2710001046e2bf8000822714bc000410983060002011c023000104160b0800082072c6400041019b5a000207fcb05000103f621d800081eb108c00040e999260002070c6b70001036e3aa800081b322fc00040d594da0002064c2f50001031e2af8000818b075c00040c38b7a0002060c2b1000102fe2ab8000817b155400040b98742000205bc559000102be2b080008153158c00040a78a82000204fc53f000102764a08000811f208400040878b7e0002041c693000101ce1cc800080e31704000406f8d2e000202ac50f0789013e0008697142607d40aa815b19de01c403689f10f62226c16a8054809300042d9849d05f6103a01dc001065a0ed42da8a6d0d2e11a401d868115120ec410187c8807700042e2830104ce064c0c5813715562a6408682070fd500d600083b50d2e15844de8dad049615cc213402b8002068434b8267059a0554074897f02ee0484296402180020ed41e985b10bfa049200ec001076a18ec2d881bd1339004e0008091104214041cd865a801700041da8091007614cc1f582a700ca15d429e80df011e0afc34d8c43076214543bb40078a920002001c3271b410006389800700022664001800b09da1a540758846801735c4000c00106f20ddc0058c6f10fd000600984a90001004e0018001001600d400e802b002606b42ff86bb00421fda009c2dd0016001c0c982fd0976021c486809f11121b2c5c0832900260d92015c417013a007601a8003000e002c00e802b0fda1f7427683890fee33f43ef402b806a0f1c00e80010016001c043886d00de00ac67e8888803b105c01a804900161a94001819304ce013c039801d058a20f41808213072901ce0018072803b002c35f83c70326099c3528535058a19c4188808303ce0074412408380060f1c000800b0922064c00384c514a217842f78825072a0ca417183f3018608fa027c035078e013c0378878809f00d41e381cd167201bc2f28a268093001c1e387ed10da01bc0274035800e000400580830b66012401a81ad03260bf40198087111220c4486801306ca0ca41a4834b141e24141748494813b000c0ed408380020124041808709221fbc2e2811a810f1a5427680030326099c0ad80e9010e0b2c0f5846d0d0e1832043c2670d2a13b423e810503d1020e003886d0002002c24889050d3a1254003800b01562222039c0ad1045013e0038003015a20c2026c15d08d9012620b80490002002c0038193009a243c48d8267009e01a625288e4809b0124026819304ce000400584a512a2013c6cb404d800e36e2024c491000100863ef84130fdd004e00183c705120e4c09d8c9a800f126c000c0070002222400380010206004c3898007000226640fa800309ce1ba40ed829f05ee21b41e487968027004c389800700022224081899903ea139c3904013800e00044188713133207d40018021000e000441887ed1b721c4c0038001133207d4001800b0052139c3bc86e9121a0dd405d886d053e0bdc33a867906521e5c2468bcb111224141ac8cfd15ea1d7c284808f0226003621c852c8003000436d80131ae100063898049032a004c006800b000e000432988af09ce21f416383c7039a16940268c9d08b60b6a026c00310fa002c1e386cb02461ea444c85a50d3a17742f385df039a0b1c03482db10c2034406a8bf708ae056c0aa8073027e305437586791966116438f80a909f612ca024c01309462322009c04900261c4c0fa8003000a2d5a024c01300160f1c00685e514a2169464e845d1805004e024806b00261c4c0fa8003001a0f1c27386e9009a2a9c2958abf09820f8a024c06b00261c4c00189370a020f6c0ed8049002a02e418f842f07b901260358013126e1ffc1ee40138e2600341e381cd0106128c21685a517da07d4001804909ce1ba40ed85dd053e0bdc01c8a4b0386327465982db0716034406a871f02b60554256825b002605340ba83da8093002c389800d078e073404184a3085a16945f680030d3a1f3c44a86cb058e0cfc65982db01aa2fdc12182f314720cf438b80c0801b01245db8049010e128c006842c810f002c00380010092194c413887d19fa1d7c57a849f0916227408988a480d30f1c2ef85e700161a7400186cb14720cf419f875f0e2e01a416880c7161e152c4ae404980922bf4024871303ea000c0b940498e26)) (q (ReplayFast.packedGroup 6 0xee0fa814d0602018c01e805913b203144924007829a00d41db821904de001a01ac001028a22243f6833d195205b448240318432001a010c5330b42008200ec001121e00046db400b803a002a017c02f093600c417281c2806300044ad8083012a002c24a4011800207341568011036d00be00080cf062200045b0402382a236da00ec14502820492009c0db00230e8c132400b8b8a05140a083af1242050a000c0010c0206fc000cd710016004400083fb00260d7c19280138016000411e800b00220d34011801d0002004c0188311064e20940c982670bf1008e00082fd030604fc0d181d104b22a241b2819b02561062010c2070295002e176800a802b109c0a080f2801b068418082b90131002e008800100de05140058015001a00bc44a830b115e06840248021036200d404281a3017a0cbc3f24021818203241c840158016004444a830b115e008c0178068801b0004037814503be053406a81cd032a06a408d80150892143c0c884d10292130c046816b0019002e0088d710002002c01d802080930644268852a8077008c0cb802f8a6600040a28141027e021449081a303a211241be80e50335008e299800100de0514180814d01aa0734156811b048208e4224850f00ba081c10186910262026c55683e5019a032c28b817e802700040ef810a802335c4009835f002200040098895061e076a009c3250022004c0004021864e02ca009c32703b50046009869d010e218a000c03b0002004200ec06f028a0fac04781af03d5004620b804d0ad60134010803b00de0d34024801d00aa1094192883d004600440f188ef11c9008e0378049107a060c01188e511de24da008c13f03ce004430785eb02760fe401780f103ea14c200ec06f0076012402680210b660c9441e81c7009e0edc0c185dd003a031a027c06518d22392026cd71004200ec037834d009212a402a8425009a177406081a70f120e442d58327064101360378101025a16cc0a28183036202bc0de804d107a23941c887e505de137416a8d0915a10136080806f025a06c45448311175e269426e8327030d008601d8021000316cc0d686010142070c4b881450386060c2d9819d0386028403784d709d2000425380af03de350a011c06f028a02440f280230251008620b82ed0041008e05b86b90022073a010c0210076008c07588af1b4201bc2d98145059a013c04480f505a6083c0d181bb03a6015c41c84bd0311008e010802700de01cc0c18141027e07540cc80c1019207440268022804300845014043862203a2010c03b0b6612a43fc8325027e05040c181450042030406481a303a21fbc026815f0365007605a801c807700ec02180511199010e0288042817f0b940df409585ca0702028c601037d010e05f803b00a20d7c01d87f901d622bc43c8043037a07344ae830501ae0252021c03b01d622bc6d0804280cb14cc0a2893707d602440d78065086e037c29e81e30a2a0ec2005c3eb02ee002a00ec29317a60072063c0eb115e24dc0f1850f022902fe0098601038602840288970807700ec43186a306f20ddc48f887e810f0b145bf403b8db60c9401d4077810e005a01dc03b002607341828d71064e025201dc325002600ec6b88327008704fc299814500de0b3404a8043060a0ec40a680d50332051c2a1820306f500ee5a580130a6600ec0de832512ba0c44068832700ee0552042c1d103460734299814500de24841be8123016e040428585a7071a03ca03bc1d103462a240e6814500de01cc0c1814108da0304064892102ba1f6a028c9451406111c44681d6807704fc501401f80de036423588bb019230da00ac14500de099c23482cd088a1a3c3438a89020a046c0d28570802735c4028801f10f20214009864b002a0c8c0a2806f007611a416686230c5e1a0409d80bd078100563258015126e02d40d0806f00ee053441e82930b120c8c02382cd0c5e089203bc06f088a04fc0a28165018e04042e68323028a01bc23482cd0c5e1a044b04015827e06840a2806f08a602440948175002a1114448897f00ee14ac21a864f01a603b2009c879010a004c6d080b2810b0d7c248891b088e008404288948167099c166813b0055007e0598051003e02fc192806f03460744544832708d102fe192813f064e00aa018cbe903e6118a00fc051026a0c94193819309220434188888b03a2068c54481cd04ce01bc2e28021006211ac1be80bf003d04d609f8196823701bc063811b02010436133806f02ba284c6cb40fb864a02b2069c50d0762026c106857a816701441928091028a01bc09b808f035606540d880b70346004c1bd83270922064c188888b003f039403785c5021a28d431381350a3a023400f405181660d7c02840b3864a014607d80b310f21f3c49b87f9016a07c40de81cd12ba20f40698bc500a107c63fc813f004d02ce0f880b283e72fa4425419786221294441418781ce11b20aac883094e1f7a0a3c0e700de06640a6811b02020ab40a280d502ba051c0aa8187032e019c04d8207047507c60378073030604fc2ee81bd034607445448a51098a11b4525846e809b2a24039806f0fb60df419380e7009903ee09b807b026e02ca000c2e10001001e00380fa83df0b7c00041eb8c660002058c0b1000107a61cf800083cf087c00041e5873600020f1c3350001) (ReplayFast.packedGroup 6 0xc004c4711305000e000801d0072000c0048833006a151a004c00b064a0c8c0008009107a00cc00d400b800206fc00580478096006a005c327000206fc0d0800b009620f443c83950652045a005c64101660684002835b002620c4198825d00160e4a009c00103ba0e52001c039003a000c3de80470092004c48d404780a60c9c00080531a020ca441981f507c221bc01accfd1115000e00e8003064600241764027804e05bc3f64003806a06fc0014035800200740df80390c4219040fa8047107a1afc20184fb009a00d4418404d83ea001422382cd003e02c4296825d0871011e0df8005055a007c03d82ad03ea0d6c1988db6803f0004093806f088e0b34058884d003e03f45f585091302363433e80f6807300e400e846300520bb201cc001003a118c014835b011e140402781a10072246c419833100ee07340198301120a196c023836c807301340d08463145e0004280808f000a049c03b8113036a073401983010cb6058c624803906da08e40a7837b00de111c2ea81b8809b0684231850100520d6c003883d10660cc40268830809f00042318501003a0014093802713061f9c3ec849f00ee06d40e687ed03b201bc4c081e10a1229aa026c06f059a18ba024c0010bda1afc1cb8b8117e22944145829502d212bc1b88d1e808f053c03781e0800f048421a8077015a02ec4f88006806300040c982fd00610106192832700020ab40e6830103260e54098805d00da08dc2c080f8802304bc00040078022001a01ec86719fa220a01cc001000a0c0400b807705760734089808f04720e8c130401d89360072003c005002e0aec003402f82f62392010c0051105007e0378228803b02fc0028069000a065a003c1cd002e01dc003401b805e21e2008c001057600140478113039a099405c825f00da1604033823a800b00140df8323037e02840418d670dce05f41228770800b00446d0800480230c9c002c00506be0084083883d0002076c00e8878800b0c94002400f85260e5a002c001000a008401c859903ea0d6c00f800f05fa36e41988289072608040878b64801f2d2c002800f004200e41ad803b00360544008401b8002007c00d403b8002025c4284039864a041c57e402180420d7c01080050ff200e4604402f99fa2252010c00500420c9401c802d83ea0d6c0174021800a0c94016802115f9003e061800e805b0c940fa8039005a05cc01a402d807200b4418403980de01cc16681d508ce18ac232402d800200e40fa802d08c6164434f835b00761afc3108d010de605a401e85dd053900f60e68071015201cc6db402d8632023c03f4005800a126c016403186ca0a8c10a8392805b00040c9802d121e05841338031107a24dc2cc801f038e0a4c475822303f2011c43c82fd0279007e0c9801e805b0c940164031818601bc03982670206056c45d82af00f900b60c98db9003f01bc03982670392066c45d82af073a189c347844b0f0a071400f401b80362222010c071055a073417d823919e208144f8811f07c1001624d8004803b006c44a40059b720014010835f000201cc03783b7003a029c0d1812d02ae11240ae8937112a067c209802c803b0004039806f0112075c00e891b05d6027c0f480c91512056401e8937112a104c27e850b0d210086010832500e601bc096844902ba03fc04e402d89fa143c0c64021864a0c4401080ef01ce2692010c073062201bc0eb801d098a13ac0ae802d09fa00845d780c90a1607bc057402d80020c4435f8a510bba2ebc445809f09fe05645f88892800b0004002807300de0edc01687f910f220f416281f906fe246c0cf81d702ba034404482d9025900b62548af880431a14346809f0f090076037846d0d0201bc23688b90d161a1c2248a89036207a40608784800b00141af8325000b062c0e6817101de022407387f4800300040028001001202940df8000800b0c8c0df40019ae2000c0008005047a0004002832503b500060018001005a35bc010800103ea00c400e816f121d0076000801d04de00d201ec67b05aa07140574031804207d400281cb006200040358035805a1992018c001005a243c418802f80461c82010c01d09ee04ca002c02f000a00560df801386460026050808309ce1b9a003c08f002500160028da1064e00166b88005000e0bb4017835b0002002400884d509ca08b40a88796801305142d3850b01920022008c1f50a5607d4289818f072604c41ed4009871a0052002cd7105da00bc004801d07ba07d41ad8005066209741c9800b0916365a005c511044100266b88007000200bc0058009064a243c41e8011126e02d447581ed02720942008c7ff085e0104116400b800e016c0178009001621e444a80ab14721d7c23a80528017050400781f506b600046db83310726002c0008db7062232e2005c2330015003e2178501011e1982004c02f000e0024216887901c22252004c1f506b600043328141000200d443640079ae200f4018800705da00bc010831b00020ab40e6800f00220d4409880c1019201b407c80091072135404040319ae200c401ec0ad01f60d7a018c14d005e00c42168879112a0cf40a28ca9123617140c2403183ea0c9400081731b71001e6b8802f000e008418d83b700620c9401dc2ad0176018409840079ae2000401781f50076001c436826f10f1))) (q (q (ReplayFast.packedGroup 4 0x4c421a803f0cbe04441d34003800200741ad80030b32001c004800f0c42025c0098293038e0c344758037044619240fb80a300420eec52c81fb068e19a40b48bf080270004007862104321a7c0028127037e23940a988950d96124c379805309f62d6a007c079037e24dc0008501037e068434f800f10f2102c44a86cb0025003e08e80008013000400380030432007400280090c82022c00780010012025c6808329064e000432081a10b32086400280b3169600c42fc80e30086059a004c325064e000435f869f16ae0004280801b07b6186c58b8a26800f007400380050049001e0028009000d006e280801307b5001e00080030d7e00740038bf1064e0c9427d86410db600b40268d96800f0c9400080070db6000c00e8005024e006c48c86bb064e07d400f82a304ba04644ca85af0e41007e002835b03ea0cc400f890c8037000435f869f0a02113c009c08f06520d2c4f886f5086a017a003c003003a001c01d8876800f1404003800100172cf45a540078652113a001c01d000a000c005801b000e00140198493007a0002003c4630052001c51e883c800f0c9400081a1037e001c02380050026006e249882a800f06fc2318007107a118c57e80078002140404780770242001c0198301039a024c0ec8435047201d4130400b800a) (ReplayFast.packedGroup 3 0x11ec60386ab0d1619e4343844d0f0a04242e68180801f001400a802e801b0074001800d0011001e0008005024e0114003800f002221e401488768023000400c861d09260044244850501ba11ea008c91b00522462007c463005220f2005c01d0012000c007832500020104008832900162bf2008c3270002164432081a1000a0d6c1ed802b05120e4c28985c70c3a192420d80230a59003e1928327000e06841ad8a27001e04c41a7843302a20b3448680111061003e000800f07b6118c1c984290031001e0d080770602005c0038af08013007400180050011003e28083da80130004093898302f2009a003c2bb000a)) (q (ReplayFast.packedGroup 1 0x6fc00140018002287a001c00300022bca001cbb700030074001800907f6000400e80090342000c00281270016001c320800d0116003c0bc84890a0a) (ReplayFast.packedGroup 0 0xeb0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479176 : (runProg 6 (evenMask 217) (s2479176,get4 s2479176 0) p2479176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h26 h28 h30 h44 h58 h60 h64 h90 h93 h128 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479176 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3963,(R u1 Z15 1),(R u1 Z15 1)⟩,Z945,(R u101 Z1939 101),Z2790⟩,⟨⟨(R u7 Z312 7),(R Z4052 u93 93),(R u7 Z312 7),(R u7 Z312 7)⟩,(R u71 Z1172 71),(R Z2220 u108 108),(R u121 Z2937 121)⟩,⟨⟨Z503,Z4130,Z503,Z503⟩,Z1437,Z2392,Z3256⟩,⟨Z771,(R u101 (R u65 Z1704 65) 101),Z2644,Z3753⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3980,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z995 u28 28) u148 148),Z2031,Z2811⟩,⟨⟨(R u7 Z340 7),Z4069,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1209,(R u44 Z2238 44),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z545,Z4148,Z545,Z545⟩,(R u30 Z1516 30),Z2435,Z3327⟩,⟨Z803,Z1758,Z2660,Z3905⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4000,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1022,(R u57 Z2070 57),Z2859⟩,⟨⟨(R u1 Z398 1),Z4089,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1231,(R u101 Z2317 101),(R u57 Z3110 57)⟩,⟨(R Z621 u5 5),Z1569,(R u121 Z2523 121),Z3443⟩,⟨(R u26 Z866 26),Z1856,Z2689,Z3925⟩⟩,⟨⟨⟨Z186,Z4035,Z186,Z186⟩,Z1125,Z2150,(R Z2911 u128 128)⟩,⟨⟨Z462,Z4109,Z462,Z462⟩,(R (R Z1363 u28 28) u155 155),Z2368,Z3201⟩,⟨(R u7 Z714 7),Z1637,Z2592,Z3632⟩,⟨Z909,(R u101 Z1895 101),Z2758,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3967,(R u65 Z22 65),(R u65 Z22 65)⟩,Z952,Z1958,Z2794⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4056 u93 93),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1182,(R u44 Z2225 44),(R u121 Z2941 121)⟩,⟨⟨Z515,Z4134,Z515,Z515⟩,(R Z1473 u157 157),Z2409,(R Z3260 u128 128)⟩,⟨Z788,Z1728,Z2648,Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3986,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1001,Z2051,Z2834⟩,⟨⟨(R u71 Z362 71),Z4073,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1215,(R u60 (R u44 Z2242 44) 60),(R u57 Z3012 57)⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4153,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,Z1553,(R (R Z2482 u108 108) u128 128),Z3353⟩,⟨(R u1 Z823 1),Z1765,(R u60 Z2664 60),Z3909⟩⟩,⟨⟨⟨Z153,Z4005,Z153,Z153⟩,(R (R Z1070 u69 69) u93 93),(R u121 Z2096 121),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u65 Z424 65),Z4094,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 (R u26 Z1244 26) 57),Z2341,(R u57 Z3117 57)⟩,⟨(R (R Z646 u69 69) u93 93),Z1584,Z2541,Z3471⟩,⟨Z877,Z1867,(R Z2698 u124 124),Z3930⟩⟩,⟨⟨⟨Z190,Z4039,Z190,Z190⟩,(R u7 Z1137 7),(R Z2166 u108 108),(R u57 Z2923 57)⟩,⟨⟨Z477,Z4114,Z477,Z477⟩,Z1379,Z2372,(R (R Z3208 u94 94) u128 128)⟩,⟨(R u7 Z725 7),(R (R Z1655 u94 94) u128 128),(R Z2616 u179 179),Z3645⟩,⟨(R Z915 u90 90),(R u101 Z1901 101),Z2766,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3971,(R u65 Z31 65),(R u65 Z31 65)⟩,Z961,(R u37 (R u7 Z1974 7) 37),Z2798⟩,⟨⟨(R u71 Z327 71),(R Z4060 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1193,(R u60 (R u44 Z2229 44) 60),(R u121 Z2945 121)⟩,⟨⟨Z526,Z4139,Z526,Z526⟩,(R u30 (R u26 Z1507 26) 30),Z2415,Z3317⟩,⟨Z795,Z1735,(R u60 Z2652 60),Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3990,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1011,Z2055,Z2843⟩,⟨⟨(R u71 Z366 71),Z4078,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1221,(R u37 Z2291 37),(R u121 Z3036 121)⟩,⟨⟨Z578,Z4158,Z578,Z578⟩,Z1559,(R (R Z2487 u108 108) u128 128),Z3385⟩,⟨(R u65 Z845 65),Z1813,Z2674,Z3914⟩⟩,⟨⟨⟨Z161,Z4009,Z161,Z161⟩,Z1076,(R u121 Z2109 121),Z2889⟩,⟨⟨Z440,Z4101,Z440,Z440⟩,(R u57 Z1253 57),Z2356,(R u121 Z3132 121)⟩,⟨Z696,Z1589,(R (R Z2565 u58 58) u178 178),Z3505⟩,⟨(R u26 Z882 26),(R u37 Z1873 37),(R u101 Z2734 101),Z3936⟩⟩,⟨⟨⟨Z290,Z4043,Z290,Z290⟩,(R u7 Z1149 7),Z2170,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R Z487 u90 90),Z4119,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1389,Z2376,Z3231⟩,⟨(R u71 Z740 71),Z1659,Z2627,Z3663⟩,⟨Z919,(R u37 Z1910 37),Z2771,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3975,(R u1 Z37 1),(R u1 Z37 1)⟩,Z970,(R u101 (R u71 Z2000 71) 101),Z2803⟩,⟨⟨(R u71 Z332 71),Z4065,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1201,(R u44 Z2234 44),(R (R Z2998 u90 90) u124 124)⟩,⟨⟨Z538,Z4143,Z538,Z538⟩,(R u30 (R u26 Z1512 26) 30),Z2427,Z3322⟩,⟨Z799,Z1752,(R u60 Z2656 60),Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3994,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1018,Z2060,Z2853⟩,⟨⟨(R u71 Z370 71),Z4084,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1225,(R u101 Z2310 101),(R u121 Z3040 121)⟩,⟨⟨(R Z596 u108 108),Z4164,(R Z596 u108 108),(R Z596 u108 108)⟩,Z1564,(R u57 Z2497 57),Z3412⟩,⟨(R u65 Z853 65),Z1822,Z2680,Z3920⟩⟩,⟨⟨⟨Z182,Z4013,Z182,Z182⟩,Z1115,(R u44 Z2130 44),(R Z2906 u128 128)⟩,⟨⟨(R u26 Z454 26),Z4105,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u30 (R u26 Z1305 26) 30),Z2362,(R u121 Z3143 121)⟩,⟨(R Z703 u94 94),(R Z1605 u93 93),Z2588,Z3545⟩,⟨Z897,(R u101 Z1889 101),(R u101 Z2745 101),Z3940⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4048,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1165 71),Z2214,(R u121 Z2933 121)⟩,⟨⟨(R Z492 u90 90),Z4124,(R Z492 u90 90),(R Z492 u90 90)⟩,Z1393,Z2381,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1678 1) 37),Z2640,Z3691⟩,⟨Z926,(R u101 Z1934 101),Z2783,Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3964 u93 93),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z947,(R u101 Z1940 101),Z2791⟩,⟨⟨(R u7 Z314 7),(R Z4053 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1174 71),(R Z2221 u108 108),(R u121 Z2938 121)⟩,⟨⟨Z509,Z4131,Z509,Z509⟩,(R (R Z1442 u90 90) u124 124),Z2394,Z3257⟩,⟨Z780,Z1712,Z2645,Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3982,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z996 u28 28) u148 148),Z2033,Z2815⟩,⟨⟨(R u7 Z341 7),Z4070,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1210,(R u60 (R u44 Z2239 44) 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z546,Z4149,Z546,Z546⟩,(R u30 (R u26 Z1517 26) 30),Z2463,Z3328⟩,⟨Z804,Z1760,(R u60 Z2661 60),Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4001 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1046 u5 5),(R u57 Z2074 57),Z2863⟩,⟨⟨(R u1 Z402 1),Z4090,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1233,Z2325,(R u57 Z3111 57)⟩,⟨Z626,Z1571,(R u121 Z2525 121),Z3445⟩,⟨Z868,Z1857,Z2692,Z3926⟩⟩,⟨⟨⟨Z187,Z4036,Z187,Z187⟩,(R Z1126 u94 94),Z2161,(R u57 Z2919 57)⟩,⟨⟨Z467,Z4110,Z467,Z467⟩,(R (R Z1364 u28 28) u155 155),Z2369,(R Z3205 u128 128)⟩,⟨(R u7 Z716 7),Z1638,Z2593,Z3635⟩,⟨(R Z911 u90 90),(R u101 Z1896 101),Z2760,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3968,(R u65 Z23 65),(R u65 Z23 65)⟩,Z954,(R u37 (R u7 Z1962 7) 37),Z2795⟩,⟨⟨(R u71 Z319 71),(R Z4057 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1186,(R u60 (R u44 Z2226 44) 60),(R u121 Z2942 121)⟩,⟨⟨Z522,Z4135,Z522,Z522⟩,(R u30 (R u26 Z1501 26) 30),Z2411,(R Z3261 u128 128)⟩,⟨Z790,Z1729,(R u60 Z2649 60),Z3824⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3987,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1008,Z2052,Z2837⟩,⟨⟨(R u71 Z363 71),Z4074,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1217,(R u60 (R u44 Z2243 44) 60),(R u57 Z3013 57)⟩,⟨⟨Z573,Z4154,Z573,Z573⟩,Z1554,(R (R Z2484 u108 108) u128 128),Z3359⟩,⟨(R Z833 u145 145),Z1773,(R u60 Z2665 60),Z3910⟩⟩,⟨⟨⟨Z155,Z4006,Z155,Z155⟩,(R Z1072 u69 69),(R u121 Z2100 121),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u65 Z427 65),Z4096,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u57 (R u26 Z1245 26) 57),Z2343,(R u57 Z3118 57)⟩,⟨(R (R Z649 u69 69) u93 93),Z1585,Z2548,Z3475⟩,⟨(R u26 Z878 26),(R Z1868 u108 108),(R Z2699 u124 124),Z3931⟩⟩,⟨⟨⟨Z285,Z4040,Z285,Z285⟩,(R u7 Z1139 7),(R Z2167 u108 108),(R u57 Z2925 57)⟩,⟨⟨Z479,Z4115,Z479,Z479⟩,Z1381,Z2373,(R Z3209 u94 94)⟩,⟨(R u71 Z733 71),(R (R Z1656 u94 94) u128 128),(R Z2618 u179 179),Z3649⟩,⟨(R Z916 u90 90),(R u101 (R Z1904 u69 69) 101),Z2767,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3972,(R u65 Z32 65),(R u65 Z32 65)⟩,Z964,(R u101 (R u71 Z1988 71) 101),Z2799⟩,⟨⟨(R u71 Z328 71),(R Z4061 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1195,(R u60 (R u44 Z2231 44) 60),(R u121 Z2977 121)⟩,⟨⟨Z529,Z4140,Z529,Z529⟩,(R u30 Z1508 30),Z2418,Z3318⟩,⟨Z796,Z1749,Z2653,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3991,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1012,Z2056,Z2845⟩,⟨⟨(R u71 Z367 71),Z4080,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1222,(R Z2299 u173 173),(R u121 Z3037 121)⟩,⟨⟨Z593,Z4160,Z593,Z593⟩,Z1560,Z2488,Z3386⟩,⟨(R u65 Z847 65),Z1814,Z2676,Z3916⟩⟩,⟨⟨⟨Z163,Z4010,Z163,Z163⟩,(R u30 Z1087 30),Z2117,Z2892⟩,⟨⟨(R u26 Z443 26),Z4102,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u121 Z1276 121),Z2358,(R u121 Z3136 121)⟩,⟨(R Z699 u94 94),Z1597,(R (R Z2567 u58 58) u178 178),Z3506⟩,⟨(R u26 Z884 26),(R u37 Z1879 37),(R u101 Z2736 101),Z3937⟩⟩,⟨⟨⟨Z293,Z4044,Z293,Z293⟩,(R u71 Z1158 71),(R u44 Z2175 44),(R u121 Z2930 121)⟩,⟨⟨(R Z489 u90 90),Z4120,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1390,Z2377,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1666 1) 37),Z2630,Z3665⟩,⟨Z921,(R u37 Z1913 37),Z2772,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3976,(R u1 Z38 1),(R u1 Z38 1)⟩,Z982,Z2011,Z2804⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4066,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1202,(R u60 (R u44 Z2235 44) 60),Z2999⟩,⟨⟨Z540,Z4145,Z540,Z540⟩,(R u30 (R u26 Z1513 26) 30),Z2430,Z3323⟩,⟨Z800,Z1753,Z2657,Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3995,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1019,Z2061,Z2855⟩,⟨⟨Z386,Z4086,Z386,Z386⟩,Z1226,(R u101 Z2311 101),(R u121 Z3041 121)⟩,⟨⟨(R Z597 u108 108),Z4167,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1565,(R u57 Z2503 57),Z3424⟩,⟨Z859,Z1825,Z2683,Z3922⟩⟩,⟨⟨⟨Z183,Z4015,Z183,Z183⟩,Z1118,(R u44 Z2132 44),(R Z2907 u128 128)⟩,⟨⟨(R u26 Z456 26),Z4106,(R u26 Z456 26),(R u26 Z456 26)⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2365,Z3158⟩,⟨(R Z704 u94 94),Z1606,Z2589,Z3551⟩,⟨Z902,(R u101 Z1890 101),Z2748,Z3941⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4049,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u71 Z1167 71),(R Z2217 u108 108),(R u121 Z2934 121)⟩,⟨⟨Z493,Z4125,Z493,Z493⟩,Z1425,Z2382,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u71 Z749 71),(R u101 (R u65 Z1692 65) 101),Z2641,Z3696⟩,⟨Z938,(R u101 Z1936 101),Z2784,Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3965,(R u65 Z19 65),(R u65 Z19 65)⟩,Z948,(R u101 Z1941 101),Z2792⟩,⟨⟨(R u7 Z315 7),(R Z4054 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1175 71),Z2222,(R u121 Z2939 121)⟩,⟨⟨Z512,Z4132,Z512,Z512⟩,(R (R Z1444 u90 90) u124 124),Z2401,(R Z3258 u128 128)⟩,⟨Z785,Z1724,Z2646,Z3757⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3983 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,Z999,Z2048,Z2832⟩,⟨⟨(R u7 Z343 7),Z4071,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1212,(R u60 (R u44 Z2240 44) 60),(R u57 Z3010 57)⟩,⟨⟨Z548,Z4151,Z548,Z548⟩,(R u30 (R u26 Z1518 26) 30),Z2465,Z3351⟩,⟨Z806,Z1761,(R u60 Z2662 60),(R Z3907 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4002,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1050,Z2086,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u65 Z415 65),Z4091,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 (R u26 Z1239 26) 57),Z2329,(R u57 Z3112 57)⟩,⟨Z629,Z1572,(R u121 Z2529 121),Z3469⟩,⟨(R u26 Z873 26),(R Z1865 u108 108),(R Z2694 u124 124),Z3927⟩⟩,⟨⟨⟨Z188,Z4037,Z188,Z188⟩,(R Z1128 u94 94),(R Z2164 u108 108),(R u57 Z2920 57)⟩,⟨⟨Z470,Z4112,Z470,Z470⟩,(R (R Z1365 u28 28) u155 155),Z2370,(R (R Z3206 u94 94) u128 128)⟩,⟨(R u7 Z722 7),(R Z1653 u94 94),Z2594,Z3639⟩,⟨(R Z912 u90 90),(R u101 Z1898 101),Z2764,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3969,(R u65 Z25 65),(R u65 Z25 65)⟩,Z956,(R u37 (R u7 Z1971 7) 37),Z2796⟩,⟨⟨(R u71 Z320 71),(R Z4058 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1189,(R u44 Z2227 44),(R u121 Z2943 121)⟩,⟨⟨Z523,Z4136,Z523,Z523⟩,(R u30 (R u26 Z1505 26) 30),Z2412,(R Z3262 u128 128)⟩,⟨Z791,Z1732,Z2650,Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3988,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1009,Z2053,Z2839⟩,⟨⟨(R u71 Z364 71),Z4075,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1219,Z2276,(R u57 Z3014 57)⟩,⟨⟨Z575,Z4156,Z575,Z575⟩,Z1557,(R Z2485 u128 128),Z3382⟩,⟨(R u65 Z840 65),Z1787,Z2666,Z3912⟩⟩,⟨⟨⟨Z158,Z4007,Z158,Z158⟩,(R (R Z1074 u69 69) u93 93),(R u121 Z2102 121),Z2886⟩,⟨⟨(R u65 Z430 65),Z4099,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u57 Z1248 57),Z2345,(R u57 Z3123 57)⟩,⟨(R (R Z651 u69 69) u93 93),Z1586,(R (R Z2562 u58 58) u178 178),Z3500⟩,⟨(R u26 Z879 26),(R Z1869 u108 108),(R u101 Z2729 101),Z3932⟩⟩,⟨⟨⟨Z287,Z4041,Z287,Z287⟩,(R u7 Z1146 7),Z2168,(R u57 Z2926 57)⟩,⟨⟨Z481,Z4116,Z481,Z481⟩,Z1384,Z2374,(R (R Z3210 u94 94) u128 128)⟩,⟨(R u71 Z736 71),(R Z1657 u128 128),(R Z2619 u179 179),Z3651⟩,⟨Z917,(R u37 Z1906 37),Z2768,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3973,(R u65 Z33 65),(R u65 Z33 65)⟩,Z966,(R u101 (R u71 Z1997 71) 101),Z2800⟩,⟨⟨(R u71 Z330 71),(R Z4063 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1198,(R u44 Z2232 44),(R u121 Z2978 121)⟩,⟨⟨Z531,Z4141,Z531,Z531⟩,(R u30 Z1510 30),Z2420,Z3319⟩,⟨Z797,Z1750,Z2654,Z3895⟩⟩,⟨⟨⟨Z88,Z3992,Z88,Z88⟩,Z1016,Z2057,Z2847⟩,⟨⟨(R u71 Z368 71),Z4082,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1223,(R u101 Z2304 101),(R u121 Z3038 121)⟩,⟨⟨(R Z594 u108 108),Z4161,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1562,(R u57 Z2490 57),Z3388⟩,⟨(R u65 Z849 65),Z1817,Z2677,Z3918⟩⟩,⟨⟨⟨Z179,Z4011,Z179,Z179⟩,(R u30 Z1091 30),(R u44 Z2121 44),Z2895⟩,⟨⟨(R u26 Z450 26),Z4103,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u121 Z1277 121),Z2359,(R u121 Z3137 121)⟩,⟨(R Z701 u94 94),Z1598,Z2583,Z3519⟩,⟨Z891,(R u37 Z1880 37),(R u101 Z2740 101),Z3938⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4045,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1161 71),(R u44 Z2177 44),(R u121 Z2931 121)⟩,⟨⟨(R Z490 u90 90),Z4121,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1391,Z2378,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1672 1) 37),Z2636,Z3666⟩,⟨Z922,(R u101 Z1932 101),Z2780,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3978,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z992 u28 28) u148 148),Z2025,Z2806⟩,⟨⟨Z334,Z4067,Z334,Z334⟩,Z1203,(R u44 Z2236 44),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z541,Z4146,Z541,Z541⟩,(R u30 Z1514 30),Z2432,Z3324⟩,⟨Z801,Z1754,(R u60 Z2658 60),Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3997,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1020,Z2062,Z2856⟩,⟨⟨Z387,Z4087,Z387,Z387⟩,Z1227,(R u101 Z2313 101),Z3105⟩,⟨(R Z598 u108 108),Z1566,(R u121 Z2516 121),Z3427⟩,⟨Z864,Z1831,Z2685,Z3923⟩⟩,⟨⟨⟨Z184,Z4016,Z184,Z184⟩,(R Z1123 u94 94),Z2135,(R Z2909 u128 128)⟩,⟨⟨(R u26 Z459 26),Z4107,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1341,Z2366,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z710 7),(R u30 Z1608 30),Z2590,Z3610⟩,⟨Z903,(R u101 Z1891 101),Z2753,Z3943⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4050 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1169 71),(R Z2218 u108 108),(R u121 Z2935 121)⟩,⟨⟨Z496,Z4128,Z496,Z496⟩,Z1426,Z2385,Z3251⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1698 65) 101),Z2642,Z3701⟩,⟨Z940,(R u101 Z1937 101),Z2786,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3966,(R u65 Z21 65),(R u65 Z21 65)⟩,Z950,Z1957,Z2793⟩,⟨⟨(R u7 Z316 7),(R Z4055 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1177,(R u44 Z2224 44),(R u121 Z2940 121)⟩,⟨⟨Z514,Z4133,Z514,Z514⟩,(R u30 Z1456 30),Z2404,(R Z3259 u128 128)⟩,⟨Z787,Z1726,Z2647,Z3820⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3984,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1000,Z2049,Z2833⟩,⟨⟨(R u7 Z344 7),Z4072,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1213,(R u44 Z2241 44),(R u57 Z3011 57)⟩,⟨⟨(R u44 Z550 44),Z4152,(R u44 Z550 44),(R u44 Z550 44)⟩,(R u30 (R u26 Z1519 26) 30),Z2470,Z3352⟩,⟨Z811,Z1763,Z2663,(R Z3908 u93 93)⟩⟩,⟨⟨⟨Z141,Z4004,Z141,Z141⟩,Z1056,(R u121 Z2093 121),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u65 Z418 65),Z4092,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 (R u26 Z1242 26) 57),Z2332,(R u57 Z3116 57)⟩,⟨Z632,Z1574,(R u121 Z2532 121),Z3470⟩,⟨(R u26 Z875 26),(R Z1866 u108 108),(R Z2697 u124 124),Z3928⟩⟩,⟨⟨⟨Z189,Z4038,Z189,Z189⟩,(R u7 Z1135 7),(R Z2165 u108 108),(R u57 Z2922 57)⟩,⟨⟨Z473,Z4113,Z473,Z473⟩,(R (R Z1366 u28 28) u155 155),Z2371,(R (R Z3207 u94 94) u128 128)⟩,⟨(R u7 Z723 7),(R (R Z1654 u94 94) u128 128),(R Z2615 u179 179),Z3644⟩,⟨(R Z914 u90 90),(R u101 Z1899 101),Z2765,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3970,(R u65 Z26 65),(R u65 Z26 65)⟩,Z958,(R u37 (R u7 Z1973 7) 37),Z2797⟩,⟨⟨(R u71 Z321 71),(R Z4059 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1191,(R u44 Z2228 44),(R u121 Z2944 121)⟩,⟨⟨Z525,Z4138,Z525,Z525⟩,(R u30 (R u26 Z1506 26) 30),Z2414,Z3263⟩,⟨Z794,Z1734,Z2651,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3989,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1010,Z2054,Z2841⟩,⟨⟨(R u71 Z365 71),Z4077,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1220,(R u37 Z2278 37),(R u57 Z3015 57)⟩,⟨⟨Z577,Z4157,Z577,Z577⟩,Z1558,(R (R Z2486 u108 108) u128 128),Z3384⟩,⟨(R u65 Z843 65),Z1799,(R u60 Z2667 60),Z3913⟩⟩,⟨⟨⟨Z160,Z4008,Z160,Z160⟩,(R (R Z1075 u69 69) u93 93),(R u121 Z2106 121),Z2888⟩,⟨⟨Z436,Z4100,Z436,Z436⟩,(R u57 Z1251 57),Z2351,(R u57 Z3124 57)⟩,⟨Z652,Z1588,(R (R Z2563 u58 58) u178 178),Z3501⟩,⟨Z880,(R Z1870 u108 108),(R u101 Z2732 101),Z3935⟩⟩,⟨⟨⟨Z288,Z4042,Z288,Z288⟩,(R u7 Z1148 7),(R Z2169 u108 108),(R u57 Z2927 57)⟩,⟨⟨Z484,Z4117,Z484,Z484⟩,Z1388,Z2375,Z3211⟩,⟨(R u71 Z739 71),(R (R Z1658 u94 94) u128 128),(R Z2620 u179 179),Z3661⟩,⟨Z918,(R u37 Z1908 37),Z2770,Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3974,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z969,(R u101 (R u71 Z1999 71) 101),Z2802⟩,⟨⟨(R u71 Z331 71),(R Z4064 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1200,(R u60 (R u44 Z2233 44) 60),(R u121 Z2980 121)⟩,⟨⟨Z535,Z4142,Z535,Z535⟩,(R u30 (R u26 Z1511 26) 30),Z2424,Z3321⟩,⟨Z798,Z1751,(R u60 Z2655 60),Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3993,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1017,Z2059,Z2850⟩,⟨⟨(R u71 Z369 71),Z4083,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1224,(R u101 Z2307 101),(R u121 Z3039 121)⟩,⟨⟨(R Z595 u108 108),Z4163,(R Z595 u108 108),(R Z595 u108 108)⟩,Z1563,(R u57 Z2493 57),Z3390⟩,⟨(R u65 Z851 65),Z1818,Z2679,Z3919⟩⟩,⟨⟨⟨Z181,Z4012,Z181,Z181⟩,(R u30 Z1094 30),Z2126,Z2898⟩,⟨⟨(R u26 Z452 26),Z4104,(R u26 Z452 26),(R u26 Z452 26)⟩,(R (R Z1282 u90 90) u93 93),Z2361,(R u121 Z3142 121)⟩,⟨(R Z702 u94 94),(R Z1600 u93 93),Z2586,Z3524⟩,⟨Z894,(R u37 (R Z1888 u5 5) 37),(R u101 Z2742 101),Z3939⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4046,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1163 71),Z2188,(R u121 Z2932 121)⟩,⟨⟨(R Z491 u90 90),Z4123,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1392,Z2380,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1677 1) 37),Z2639,Z3670⟩,⟨Z924,(R u101 Z1933 101),Z2781,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3979,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z994 u28 28) u148 148),Z2028,Z2808⟩,⟨⟨(R u7 Z339 7),Z4068,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1206,(R u60 (R u44 Z2237 44) 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z544,Z4147,Z544,Z544⟩,(R u30 Z1515 30),Z2434,Z3325⟩,⟨Z802,Z1755,Z2659,Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3998,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1021,(R u57 Z2067 57),Z2858⟩,⟨⟨(R u1 Z389 1),Z4088,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1228,(R u101 Z2316 101),(R u57 Z3106 57)⟩,⟨Z599,Z1568,(R u121 Z2519 121),Z3430⟩,⟨Z865,Z1848,Z2686,Z3924⟩⟩,⟨⟨⟨Z185,(R Z4034 u93 93),Z185,Z185⟩,(R Z1124 u94 94),Z2148,(R Z2910 u128 128)⟩,⟨⟨(R u26 Z460 26),Z4108,(R u26 Z460 26),(R u26 Z460 26)⟩,(R (R Z1362 u28 28) u155 155),Z2367,Z3192⟩,⟨(R u7 Z713 7),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2591,Z3613⟩,⟨Z906,(R u101 Z1892 101),Z2754,(R Z3944 u93 93)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4051 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1171 71),(R Z2219 u108 108),(R u121 Z2936 121)⟩,⟨⟨Z499,Z4129,Z499,Z499⟩,Z1428,Z2388,Z3253⟩,⟨Z754,(R u101 (R u65 Z1703 65) 101),Z2643,Z3746⟩,⟨Z943,(R u101 Z1938 101),Z2788,Z3961⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479176 ok2479176)
