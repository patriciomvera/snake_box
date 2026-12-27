import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478301 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14362001487) (lf 286725) (lf 286725)) (lf 1531963) (lf 8389369941) (lf 8523833435)) (node (lf 1677893637) (lf 125908377215173) (lf 7181475939) (lf 3187075)) (node (lf 14966579351) (lf 15906480269) (lf 7315742763) (lf 3228003)) (node (lf 59926672416781) (lf 531472590289027094) (lf 140203907735787) (lf 11543273516))) (node (node (node (lf 22541666230281) (lf 117661971955796) (lf 22541666230281) (lf 22541666230281)) (lf 4362575917) (lf 53332690034775) (lf 68727664902236)) (node (lf 14429708439) (lf 44535120437257) (lf 55531914428452) (lf 3211535)) (node (lf 53330676293657) (lf 62128917192777) (lf 68726792478821) (lf 11543085063)) (node (lf 12819243183) (lf 119311441666201) (lf 508967238280806448) (lf 12482895930))) (node (node (node (lf 647215) (lf 126458870415456) (lf 647215) (lf 647215)) (lf 17114325179) (lf 140202699612375) (lf 572024230805094494)) (node (lf 14698373275) (lf 8560262142083443753096) (lf 531481387455791142) (lf 3178801)) (node (lf 24741763391493) (lf 6107603027) (lf 132507057873125) (lf 10201071640)) (node (lf 62125695672361) (lf 9150593986187843141784) (lf 974947) (lf 14362001472))) (node (node (node (lf 10805715085) (lf 139654083887216) (lf 10805715085) (lf 10805715085)) (lf 581699) (lf 123710025179345) (lf 141304359002361)) (node (lf 2214846487) (lf 6241787981) (lf 128108608659657) (lf 3195211)) (node (lf 22542538801160) (lf 121510599237843) (lf 8855504637150434525356) (lf 524328)) (node (lf 1507492) (lf 9224371956933029675162) (lf 8523800663) (lf 16643981379)))) (node (node (node (node (lf 2483101701) (lf 15301640271) (lf 2483101701) (lf 2483101701)) (lf 4501275802401721630746) (lf 139103322218715) (lf 17114833147)) (node (lf 1253525) (lf 125358554284229) (lf 7181459491) (lf 3252619)) (node (lf 6509830175) (lf 647239) (lf 16040960235) (lf 3309933)) (node (lf 130303739125925) (lf 999917878962176150) (lf 140203773485287) (lf 116559775957036))) (node (node (node (lf 79791760533807327459983364) (lf 131955623329876) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1564735) (lf 53332690001951) (lf 68726725247036)) (node (lf 144128933447761928) (lf 43985364615176) (lf 130307497681093) (lf 3326223)) (node (lf 88521290481808) (lf 101553310987325458780586000) (lf 62129722662989) (lf 14227767303)) (node (lf 16040452267) (lf 123709622493337) (lf 141303419363565) (lf 123157785346106))) (node (node (node (lf 1695889) (lf 139653010145376) (lf 1695889) (lf 1695889)) (lf 17114325151) (lf 1843297) (lf 572022031244836926)) (node (lf 6241345557) (lf 876623) (lf 128108608413863) (lf 3244351)) (node (lf 15369347237) (lf 1745107) (lf 130307900350637) (lf 13892780056)) (node (lf 35737416572945) (lf 6376087579) (lf 811091) (lf 16107044928))) (node (node (lf 11879456905) (lf 46734412161093) (lf 123709890961617) (lf 141304358969569)) (node (lf 4228112411) (lf 7315497029) (lf 136905372803301) (lf 3342667)) (node (lf 32438613270563) (lf 119311307415701) (lf 69826572574827) (lf 1695784)) (node (lf 12819308711) (lf 6510321755) (lf 141303956185273) (lf 13893173320)))) (node (node (node (node (lf 4630814725) (lf 16107044943) (lf 4630814725) (lf 4630814725)) (lf 137451705688234) (lf 139103322218701) (lf 17114816747)) (node (lf 1237015) (lf 98530627489893313900199942) (lf 15772475619) (lf 3178761)) (node (lf 2214797329) (lf 1695943) (lf 16040943843) (lf 3285391)) (node (lf 1062946280693858444) (lf 123709622509781) (lf 9372022478413690945710) (lf 126455380754476))) (node (node (node (lf 1155085) (lf 123159664394326) (lf 1155085) (lf 1155085)) (lf 69823350956079) (lf 105784551419033653416149022) (lf 1153060609606910172)) (node (lf 17593863929864) (lf 128107668906183) (lf 1062977070778040484) (lf 3326231)) (node (lf 3422855203) (lf 132506252353741) (lf 62129722466349) (lf 15435874311)) (node (lf 1450033) (lf 136904298930377) (lf 141303419347153) (lf 136351925076026))) (node (node (node (lf 1187857) (lf 138553766936676) (lf 1187857) (lf 1187857)) (lf 35738356162593) (lf 436900847076114464) (lf 140204578824415)) (node (lf 6241624085) (lf 1794253) (lf 131407143297191) (lf 3195205)) (node (lf 56627600613411) (lf 1744981) (lf 132507057823917) (lf 125354526933016)) (node (lf 91882494582086001678942224) (lf 14832853203) (lf 2056419) (lf 13422362691))) (node (node (lf 1237141) (lf 55530236715013) (lf 9445746397716005191888) (lf 141304224686305)) (node (lf 6375858207) (lf 3984911095072614285324) (lf 1117024664621465828) (lf 3293521)) (node (lf 102816082665643) (lf 972894631594852500) (lf 69826572574767) (lf 15301640232)) (node (lf 12752191654) (lf 53332555767885) (lf 136904768684216) (lf 125357748158536)))) (node (node (node (node (lf 581639) (lf 16912449615) (lf 581639) (lf 581639)) (lf 4362575931) (lf 1135030266232520908) (lf 16846119099)) (node (lf 1253527) (lf 117661570236615) (lf 55531981545509) (lf 3178765)) (node (lf 6509830161) (lf 53331750395977) (lf 1941613) (lf 3187075)) (node (lf 4228243495) (lf 123709622509769) (lf 62129856716849) (lf 139649520484396))) (node (node (node (lf 253969) (lf 136353804124246) (lf 253969) (lf 253969)) (lf 11732417495893935505438) (lf 140202833862875) (lf 140754468831452)) (node (lf 6107389979) (lf 7969930299079227113608) (lf 1892455) (lf 3227943)) (node (lf 1351717) (lf 132506252353681) (lf 68726792233005) (lf 17046683655)) (node (lf 62125695688745) (lf 9150593986187843240136) (lf 9445818464107209818288) (lf 13422362688))) (node (node (node (lf 5435957257) (lf 138553901154406) (lf 5435957257) (lf 5435957257)) (lf 292768064666468384) (lf 53332488618016) (lf 1153061709118554302)) (node (lf 414364153214615564) (lf 1925339) (lf 1071984270166769830) (lf 3227975)) (node (lf 15436464295) (lf 50583239802900) (lf 139104127590605) (lf 138548666662936)) (node (lf 97318457409680) (lf 16846151899) (lf 8523817079) (lf 15033172035))) (node (node (lf 1728663) (lf 97926681079912863791333380) (lf 9445746397715736690848) (lf 1157564759124345056)) (node (lf 10671579287) (lf 14832738501) (lf 1117024664621449416) (lf 3244383)) (node (lf 128655344124075) (lf 47834326425623) (lf 110620845065368920025317422) (lf 16912449576)) (node (lf 1515673) (lf 6510321741) (lf 8389615723) (lf 138551887888456))))) (node (node (node (node (node (lf 548899) (lf 14362992726) (lf 548899) (lf 548899)) (lf 34638576115739) (lf 8389369933) (lf 8523833403)) (node (lf 5704458261) (lf 125908377247941) (lf 6778806307) (lf 3195139)) (node (lf 14966841503) (lf 8707854109071898083468) (lf 7449960547) (lf 3178861)) (node (lf 59927477723173) (lf 531476438915268630) (lf 140203907735783) (lf 109962706092076))) (node (node (node (lf 40133852274697) (lf 123159530176596) (lf 40133852274697) (lf 40133852274697)) (lf 68723839311917) (lf 69825498701915) (lf 68727664902204)) (node (lf 1253401) (lf 43985364631620) (lf 59380406452260) (lf 3244303)) (node (lf 53330676293649) (lf 53331750363153) (lf 59930565189677) (lf 12482723847)) (node (lf 16040468655) (lf 136903762043033) (lf 62129789599792) (lf 13893058618))) (node (node (node (lf 9961593105864873607174) (lf 131956428636256) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 140200551866543) (lf 8265145767599913156766) (lf 572024230805094462)) (node (lf 119859250970779) (lf 647245) (lf 531485236082032678) (lf 3309873)) (node (lf 55528357437477) (lf 6107619411) (lf 139104396091627) (lf 10201096216)) (node (lf 35737416605713) (lf 9150593986187708924056) (lf 974931) (lf 15033172032))) (node (node (node (lf 11879456909) (lf 138555109113976) (lf 11879456909) (lf 11879456909)) (lf 680003) (lf 141302345490649) (lf 141304359002353)) (node (lf 4228128799) (lf 7315529805) (lf 136905372803303) (lf 3244363)) (node (lf 26391030841352) (lf 119311307530437) (lf 9298240007368015970476) (lf 548904)) (node (lf 1507476) (lf 1810525) (lf 7986798679) (lf 16912449603)))) (node (node (node (node (lf 4630585349) (lf 15302516836) (lf 4630585349) (lf 4630585349)) (lf 4501284809600976371738) (lf 139103053766869) (lf 16980599019)) (node (lf 14295441557) (lf 125358554316997) (lf 106993846205060452603936802) (lf 3285391)) (node (lf 35736342749209) (lf 778319) (lf 15906726115) (lf 3342701)) (node (lf 1062946280693907620) (lf 972895731106496662) (lf 140203773485231) (lf 117659287601196))) (node (node (node (lf 79791760605864921497911300) (lf 136353669906516) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35738356244527) (lf 69825498701855) (lf 141304224768237)) (node (lf 17593863946260) (lf 114912455614661) (lf 130307766132901) (lf 3211543)) (node (lf 123156108132504) (lf 101553901283135817486237712) (lf 62129722662957) (lf 14362001415)) (node (lf 12819226791) (lf 136903762026697) (lf 132507192074449) (lf 125356808634426))) (node (node (node (lf 1433759) (lf 126459138850916) (lf 1433759) (lf 1433759)) (lf 1144019321196232862) (lf 53332690051105) (lf 141304358985967)) (node (lf 4093911061) (lf 876635) (lf 131407143526599) (lf 3277119)) (node (lf 15302230181) (lf 14698602707) (lf 139104127639725) (lf 116558433779736)) (node (lf 62126769446953) (lf 6107586587) (lf 811059) (lf 16643981376))) (node (node (lf 11879587985) (lf 55530505183301) (lf 141302345474265) (lf 141304358904033)) (node (lf 6375596059) (lf 5167947789) (lf 132506789388489) (lf 3178833)) (node (lf 58827831877675) (lf 121510330671253) (lf 62129856929839) (lf 14227767336)) (node (lf 12416508055) (lf 68725718605909) (lf 140754200363224) (lf 116561655005256)))) (node (node (node (node (lf 73735) (lf 16107823216) (lf 73735) (lf 73735)) (lf 137451705688218) (lf 139103053717709) (lf 17114816731)) (node (lf 47830836387863) (lf 98531217785703672605851654) (lf 128658297356515) (lf 3211529)) (node (lf 4362346521) (lf 1827023) (lf 16040943787) (lf 3309935)) (node (lf 3288719399) (lf 119311441764553) (lf 1974385) (lf 131952938975276))) (node (node (node (lf 5167751181) (lf 125358687682646) (lf 5167751181) (lf 5167751181)) (lf 69823350956063) (lf 105785658228184424664121374) (lf 140754468946156)) (node (lf 7969822190145161576596) (lf 119311039013061) (lf 1044961022799544484) (lf 3195163)) (node (lf 6644080675) (lf 132505178579089) (lf 68726792429645) (lf 16107044871)) (node (lf 26941189365801) (lf 123709622395033) (lf 9445818464107210014928) (lf 138550948364346))) (node (node (node (lf 1140957193) (lf 139653278580836) (lf 1140957193) (lf 1140957193)) (lf 292768064666468384) (lf 53332622934048) (lf 140204578693311)) (node (lf 270233571573268492) (lf 1925325) (lf 1071984270166999238) (lf 3227973)) (node (lf 56628003282983) (lf 46734814781461) (lf 139104396091597) (lf 126454038577176)) (node (lf 91882494649641645491191824) (lf 16846135515) (lf 2056403) (lf 1695811))) (node (node (lf 1269909) (lf 55531042086981) (lf 8302034753247350751392) (lf 141303956250849)) (node (lf 10805829783) (lf 14027432133) (lf 1080992019110461640) (lf 3342673)) (node (lf 129205167038635) (lf 990909030104334484) (lf 69826438324327) (lf 15435874344)) (node (lf 12752191638) (lf 68725987057749) (lf 1153058409375531192) (lf 126457259802696)))) (node (node (node (node (lf 1122313) (lf 16913129596) (lf 1122313) (lf 1122313)) (lf 68723839311931) (lf 1135028616763703500) (lf 2072701)) (node (lf 14429659287) (lf 126457663258823) (lf 59930162274341) (lf 3195149)) (node (lf 6510092321) (lf 62127843418185) (lf 62129722712165) (lf 3219847)) (node (lf 7449468967) (lf 136904298930391) (lf 62129722499121) (lf 12482773050))) (node (node (node (lf 385041) (lf 138552827412566) (lf 385041) (lf 385041)) (lf 11732696719070832476190) (lf 140202833862871) (lf 2089087)) (node (lf 1270064576834289691) (lf 8560226109437932765320) (lf 61029808365639) (lf 3309863)) (node (lf 24741763391523) (lf 8855378520966094717072) (lf 110016382146554406048989228) (lf 10200875032)) (node (lf 62126769446959) (lf 8265118743802991411352) (lf 9445818464106941382832) (lf 647232))) (node (node (node (lf 3288604689) (lf 139653412798566) (lf 3288604689) (lf 3288604689)) (lf 35738289045536) (lf 123710025212121) (lf 1153061709118423230)) (node (lf 414364152811913228) (lf 128657491869900) (lf 1071983720075411622) (lf 3260743)) (node (lf 26940786663433) (lf 46734747664404) (lf 139104127590573) (lf 139648178307096)) (node (lf 131953275027600) (lf 14967070875) (lf 8121147495) (lf 15301640259))) (node (node (lf 1728667) (lf 97926681115943859833552900) (lf 9445746396616225063072) (lf 1157564758855909600)) (node (lf 12819095707) (lf 15906480325) (lf 1925227) (lf 3277151)) (node (lf 1417261) (lf 52232641372183) (lf 110621361578709332567638062) (lf 17046683688)) (node (lf 2039993) (lf 8389402717) (lf 8389615707) (lf 139651399532616))))) (node (node (node (node (node (lf 1161964990027055108) (lf 15033172047) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 4501284810151336230954) (lf 105181121531399715726983244) (lf 8255266875)) (node (lf 46730922074117) (lf 116561924391109) (lf 7181492323) (lf 3219847)) (node (lf 1318945) (lf 1695823) (lf 7181459499) (lf 3195245)) (node (lf 3984766962290204639244) (lf 119311441748167) (lf 132507192058031) (lf 11543371820))) (node (node (node (lf 40134926016521) (lf 125358553464916) (lf 40134926016521) (lf 40134926016521)) (lf 8389140541) (lf 53332690034719) (lf 68727664771132)) (node (lf 18143619768341) (lf 40136872591368) (lf 130307766132963) (lf 3260687)) (node (lf 123705863954585) (lf 62127843385361) (lf 68726792478765) (lf 524295)) (node (lf 11745452199) (lf 123709622493385) (lf 62129655382064) (lf 116560715481146))) (node (node (node (lf 1302673) (lf 136354475212896) (lf 1302673) (lf 1302673)) (lf 140200551866527) (lf 9371954918371161129118) (lf 572024230804963390)) (node (lf 2214813717) (lf 745549) (lf 128108608643239) (lf 3195187)) (node (lf 55528088969221) (lf 14430150867) (lf 132507057873069) (lf 109961363914776)) (node (lf 62126769446957) (lf 1794139) (lf 1007715) (lf 15301640256))) (node (node (node (lf 14026940557) (lf 139654620758136) (lf 14026940557) (lf 14026940557)) (lf 811075) (lf 141302345490641) (lf 141304359002337)) (node (lf 6375612447) (lf 5436448781) (lf 132506789404873) (lf 3260747)) (node (lf 26391030824968) (lf 121510599237829) (lf 1957999) (lf 13422362664)) (node (lf 12349374612) (lf 53332555817045) (lf 2039929) (lf 17046683715)))) (node (node (node (node (lf 2483200005) (lf 15435874383) (lf 2483200005) (lf 2483200005)) (lf 138001260044443) (lf 123709890928845) (lf 16980599003)) (node (lf 1745045) (lf 1630279) (lf 15504023779) (lf 3326211)) (node (lf 53328528793625) (lf 909391) (lf 16846266603) (lf 3162479)) (node (lf 1062946280693907596) (lf 999917878962077846) (lf 8855513644349823500462) (lf 123156845821996))) (node (node (node (lf 110511187435657) (lf 138552693194836) (lf 110511187435657) (lf 110511187435657)) (lf 35738356244511) (lf 69825364451415) (lf 141304224768221)) (node (lf 13745371906056) (lf 119310502125765) (lf 130307497435301) (lf 3227927)) (node (lf 123156108083344) (lf 101553901350691461298487312) (lf 68727060930637) (lf 15033171975)) (node (lf 16040452263) (lf 119311307448473) (lf 141303419347177) (lf 126456320278586))) (node (node (node (lf 1695919) (lf 131956697071716) (lf 1695919) (lf 1695919)) (lf 35738356260913) (lf 53332689952801) (lf 141304358985919)) (node (lf 6241394701) (lf 12175328519692063703106) (lf 131407143526567) (lf 3350935)) (node (lf 1368103) (lf 1761491) (lf 139104396091621) (lf 117657945423896)) (node (lf 62125695639569) (lf 4501428942933745877018) (lf 679987) (lf 16912449600))) (node (node (lf 14027071633) (lf 55531042054213) (lf 141302345441489) (lf 141304224751857)) (node (lf 4228112407) (lf 7315628109) (lf 136904835899593) (lf 3211601)) (node (lf 58827831861283) (lf 990910679573217476) (lf 69826572574823) (lf 14362001448)) (node (lf 12819161239) (lf 6241869909) (lf 140754200363192) (lf 117661166649416)))) (node (node (node (node (lf 188423) (lf 16643981391) (lf 188423) (lf 188423)) (lf 137451504222362) (lf 1008927827197329612) (lf 17114816699)) (node (lf 1252017190694215686) (lf 98531217821735768159698950) (lf 1876069) (lf 3227913)) (node (lf 6509830169) (lf 1958095) (lf 15772442795) (lf 3342703)) (node (lf 4228259887) (lf 136903762043093) (lf 62129856946257) (lf 136350985551916))) (node (node (node (lf 9887797121270329483268) (lf 126458199326806) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 69823216705583) (lf 105785658223678075989245982) (lf 140754468946140)) (node (lf 7969822186296669536392) (lf 128107668906181) (lf 1062975421309026468) (lf 3277083)) (node (lf 3422871587) (lf 132506252353737) (lf 68726792429613) (lf 16643981319)) (node (lf 35737416622125) (lf 136904298930329) (lf 9445818464107210014896) (lf 139650460008506))) (node (node (node (lf 2214731785) (lf 131956831289446) (lf 2214731785) (lf 2214731785)) (lf 35738289143856) (lf 436900847076114464) (lf 140203773386943)) (node (lf 414348759649124364) (lf 1794255) (lf 1071984270166999206) (lf 3342661)) (node (lf 10847144907794593103878) (lf 51132995510293) (lf 139104396091565) (lf 131951596797976)) (node (lf 132503030849709) (lf 14832853147) (lf 1859795) (lf 14227767363))) (node (node (lf 1728661) (lf 55531042021381) (lf 9445746397716005191840) (lf 1157564759124410608)) (node (lf 12819112095) (lf 14832771277) (lf 1117020816129425608) (lf 3178845)) (node (lf 102266259734699) (lf 990910679573102740) (lf 69826438324271) (lf 16107044904)) (node (lf 12349390998) (lf 6510321749) (lf 2056315) (lf 131954818023496)))) (node (node (node (node (lf 22541666164741) (lf 17046683727) (lf 22541666164741) (lf 22541666164741)) (lf 68723570860077) (lf 1135030266232471756) (lf 68727732019293)) (node (lf 14429659287) (lf 126458200178887) (lf 59380406698052) (lf 3326221)) (node (lf 35736342700049) (lf 62128917192781) (lf 68727060930667) (lf 10200743943)) (node (lf 7449600047) (lf 123709622509721) (lf 62129789829200) (lf 12482797626))) (node (node (node (lf 647185) (lf 139652339056726) (lf 647185) (lf 647185)) (lf 12819325103) (lf 123710025162911) (lf 69827243663455)) (node (lf 12550660251) (lf 8560262138234951729288) (lf 531485236082262086) (lf 3326247)) (node (lf 55528088969251) (lf 1728595) (lf 110016824881924623630434348) (lf 94568200896536)) (node (lf 35737416605737) (lf 9150593986187843240088) (lf 9445818463007429755056) (lf 1695808))) (node (node (node (lf 5436088337) (lf 136355548954736) (lf 5436088337) (lf 5436088337)) (lf 35738154827808) (lf 123710025212113) (lf 1153061708313116862)) (node (lf 414364153214566412) (lf 1679437) (lf 132506789404901) (lf 3342663)) (node (lf 26940786647049) (lf 414377900465750036) (lf 130307497500845) (lf 11543085096)) (node (lf 3959840803) (lf 14698569883) (lf 8121147479) (lf 15435874371))) (node (node (lf 115459056910484) (lf 117111747322053) (lf 1859683) (lf 1157563659344281824)) (node (lf 14966579355) (lf 13758931085) (lf 7449976939) (lf 3318163)) (node (lf 33538393350181) (lf 531476438915366982) (lf 110621361574202983892762670) (lf 102266124582956)) (node (lf 16711622809) (lf 68725718556749) (lf 8389615675) (lf 14227767375))))) (node (node (node (node (node (lf 872488965) (lf 15034081376) (lf 872488965) (lf 872488965)) (lf 4501284810151336230938) (lf 123709890978005) (lf 8255135803)) (node (lf 5704425477) (lf 125358017413317) (lf 6913024035) (lf 3227907)) (node (lf 4362346527) (lf 663631) (lf 4501501009324950700074) (lf 3244397)) (node (lf 97318390292645) (lf 999917878962176198) (lf 140203907735727) (lf 13892943916))) (node (node (node (lf 40134926082057) (lf 126458065109076) (lf 40134926082057) (lf 40134926082057)) (lf 8389107757) (lf 69825498701911) (lf 563017030879117372)) (node (lf 18143619768329) (lf 43985364631560) (lf 128108474425509) (lf 3293455)) (node (lf 123705863905425) (lf 62128917192721) (lf 68727060930661) (lf 1695751)) (node (lf 12819226795) (lf 136904298930389) (lf 132507192107241) (lf 117660227125306))) (node (node (node (lf 1433745) (lf 138553498501216) (lf 1433745) (lf 1433745)) (lf 17114325167) (lf 9371950412022486253726) (lf 572024230268092478)) (node (lf 6241394715) (lf 745551) (lf 131407277777063) (lf 3227955)) (node (lf 55528357404677) (lf 14698586323) (lf 139104127639781) (lf 10201194520)) (node (lf 62125695672337) (lf 6376104027) (lf 1007699) (lf 15435874368))) (node (node (node (lf 10805715081) (lf 139654889193596) (lf 10805715081) (lf 10805715081)) (lf 1613893) (lf 141302345490593) (lf 141304358969585)) (node (lf 2080595991) (lf 6241755205) (lf 136904835915977) (lf 3293515)) (node (lf 1400875) (lf 121510599237781) (lf 62129856929895) (lf 647208)) (node (lf 1343636) (lf 68725987057755) (lf 141303956185305) (lf 13422420040)))) (node (node (node (node (lf 4630683653) (lf 15436734566) (lf 4630683653) (lf 4630683653)) (lf 104466155389082) (lf 139103322218709) (lf 16980598971)) (node (lf 14295441557) (lf 56630687899719) (lf 15772459235) (lf 3350935)) (node (lf 53330676293663) (lf 1712335) (lf 15906726059) (lf 3211631)) (node (lf 1062944631225090188) (lf 999917328870719638) (lf 9372026984762365821102) (lf 125355869110316))) (node (node (node (lf 10201727113) (lf 139652204838996) (lf 10201727113) (lf 10201727113)) (lf 69823350956091) (lf 69825364418591) (lf 141304224653533)) (node (lf 17593863946248) (lf 119311039013063) (lf 1062977070778040516) (lf 3277079)) (node (lf 2617548835) (lf 132505178579145) (lf 68727060930605) (lf 15301640199)) (node (lf 16040583343) (lf 136903762026649) (lf 132507057856721) (lf 131953878499386))) (node (node (node (lf 113261375897744) (lf 136354743648356) (lf 113261375897744) (lf 113261375897744)) (lf 35738356260897) (lf 53332622934096) (lf 141304358756543)) (node (lf 6241624097) (lf 1695949) (lf 127008828350631) (lf 3178821)) (node (lf 25841275035683) (lf 1794259) (lf 132507057823949) (lf 123155503644696)) (node (lf 62126769446929) (lf 14967087323) (lf 549504032302579762) (lf 17046683712))) (node (node (lf 14027202705) (lf 46734143692805) (lf 141302345441441) (lf 141304224751841)) (node (lf 6375596055) (lf 6241755149) (lf 136905372803273) (lf 3244369)) (node (lf 10994520702001000833058) (lf 990910679573217428) (lf 62129856897071) (lf 15033172008)) (node (lf 104465954029718) (lf 8389369947) (lf 140754200232120) (lf 123158724870216)))) (node (node (node (node (lf 319495) (lf 16644694136) (lf 319495) (lf 319495)) (lf 35738222026797) (lf 1135030266232520916) (lf 16846250171)) (node (lf 1252047977422446598) (lf 127008023060679) (lf 59930162520133) (lf 3326217)) (node (lf 4362346513) (lf 1712209) (lf 9224444023324234498218) (lf 3252619)) (node (lf 7449485359) (lf 119311441764505) (lf 62129856946225) (lf 138550008840236))) (node (node (node (lf 13691388045) (lf 131955757547606) (lf 13691388045) (lf 13691388045)) (lf 69823216705567) (lf 123710025195735) (lf 139105000063196)) (node (lf 1269787) (lf 8560262142083443769540) (lf 1062977070777794724) (lf 3211559)) (node (lf 3615787041520735256611) (lf 132505178546321) (lf 59930162339885) (lf 16912449543)) (node (lf 35737416622121) (lf 136903761928345) (lf 8892402629997261095088) (lf 548928))) (node (node (node (lf 3288473609) (lf 136354877866086) (lf 3288473609) (lf 3288473609)) (lf 35738289143840) (lf 53332622835744) (lf 1153061709118554334)) (node (lf 414364153214615572) (lf 1925327) (lf 1044962122311188646) (lf 3211591)) (node (lf 15503581351) (lf 50583239802948) (lf 132507057627309) (lf 136349643374616)) (node (lf 132503030833297) (lf 14967070931) (lf 16779067602) (lf 14362001475))) (node (node (lf 1269911) (lf 97926090784102505085681668) (lf 9445746397716005126304) (lf 1157564759124410592)) (node (lf 14966595743) (lf 15906513101) (lf 1117024664621465800) (lf 3211615)) (node (lf 128654538801323) (lf 1761367) (lf 69826438291503) (lf 16643981352)) (node (lf 12752044182) (lf 68725987057741) (lf 8523849851) (lf 136352864600136)))) (node (node (node (node (lf 40133852209157) (lf 17047347326) (lf 40133852209157) (lf 40133852209157)) (lf 8389107771) (lf 1826911) (lf 68726792364093)) (node (lf 1761431) (lf 1646665) (lf 59380406698020) (lf 3162383)) (node (lf 53328528744465) (lf 62127843418129) (lf 62129722712109) (lf 327687)) (node (lf 4058562945784431853606) (lf 136903762043081) (lf 62129789829168) (lf 109963645616186))) (node (node (node (lf 647199) (lf 125359358771296) (lf 647199) (lf 647199)) (lf 12819325087) (lf 140202833862815) (lf 69826438225983)) (node (lf 120409073901723) (lf 8560262142083443769480) (lf 531485236082262054) (lf 3309867)) (node (lf 55528357404707) (lf 5839167571) (lf 110016824868412175078228012) (lf 102264782405656)) (node (lf 26941055115281) (lf 9150562459341049888920) (lf 1007735) (lf 14227767360))) (node (node (node (lf 5436219409) (lf 138554572243056) (lf 5436219409) (lf 5436219409)) (lf 565315) (lf 141302345490653) (lf 1148555359906676926)) (node (lf 1302559) (lf 5436448837) (lf 136904835916005) (lf 3162443)) (node (lf 26391030841380) (lf 50583239688212) (lf 139104127393965) (lf 12482723880)) (node (lf 168229171781666) (lf 16846119067) (lf 8523800679) (lf 16107044931))) (node (node (lf 1220629) (lf 125907840344261) (lf 6913040483) (lf 3162371)) (node (lf 12819095703) (lf 15906611405) (lf 7315742819) (lf 3342687)) (node (lf 59927477755949) (lf 531476438915366934) (lf 132507192090855) (lf 11543248940)) (node (lf 16711622809) (lf 6241820749) (lf 8523833451) (lf 14228774996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x114a434c28106d9 0x1162435c3e90842 0xd5a436c31d07f2 0x1eac3d2886f84da) (w 0x1c6436048718f3e 0x17f431146c18d3e 0x1a1c38b86e290e7 0x79a43ac005059a)) (q (w 0x104416d487780fe 0x104c16d48798812 0x7ec2f6487b8816 0x14344868690fb) (w 0x1a0c38d86a08d0f 0x7d2344c0050086 0x22060ac887f80e2 0x17ba441c33908ed))) (q (q (w 0x221e0fe8885875e 0x78a444c12104ad 0x524258488b80fe 0x99c1ad488d8aa2) (w 0x22461fd8452911f 0x1a3e021868f0d51 0x1c6434846a98dba 0x224e021802b0d3e)) (q (w 0x189244ac1ff0bd9 0xd241b748978802 0xd141c3408b8116 0x64403285bc9133) (w 0x18ca032c55103ae 0xd1c2eb489b8a32 0x227e2ac82da913b 0x1902450c1fb0be1)))) (q (q (q (w 0x2340f348a3883e 0x229e089825c914b 0x114a454c3490bad 0x15b42cf48ab884e) (w 0x22be30785d6915b 0x22c61fa811b08a5 0x7ca459c08f03c5 0x1cc10948b58132)) (q (w 0x22e60a481e0916f 0xe2a45dc08d03c5 0x137c2f648bd868a 0x230627485ec917f) (w 0x17aa461c6090c65 0xb6420c48c589d2 0x1a8438d86e08833 0x17ba463c043059a))) (q (q (w 0x7ec0f148c9872a 0x79403a85d69197 0x233e04481e4919b 0x7cc468c1ab02b1) (w 0x137c2f548d383ea 0x235e0fd85ee91ab 0x20aa44fc547113d 0x2366411882f0cd2)) (q (w 0x1f246dc6650f85 0x17541b648dd8692 0x238627685f091bf 0x78a471c55b0c65) (w 0x23446e48e58112 0x1ace38d86b291cf 0xd6a474c3f506bd 0x182c43d48eb867e))))) (q (q (q (q (w 0x17c2476c6330c72 0xd1c1b748ef876e 0x23ce2aa863291e3 0x68447ac0f5009d) (w 0x23de23f84a08343 0x1892268c4d10cbd 0xd241b848f98bfa 0x17dc29a862291f7)) (q (w 0x23fe14b838a91fb 0x196236dc7110db5 0x182431849018b06 0xbec17c86309207) (w 0x5242ad84b0920b 0x242624684ae920f 0x17aa485c3b70be5 0x183416d490d8cc2))) (q (q (w 0x962488c60b121f 0x13bc2f549138452 0x245e2138644922b 0x2466307861510cd) (w 0x196a48dc5d30711 0x247e332891d8876 0x24861218245009d 0x18d2491c2170f65)) (q (w 0x8f410849258cc2 0x24a637082cc924f 0x18da495c297071d 0x15b42ce492d8ba2) (w 0x24c614084ae925f 0xe22493c171124d 0x19c44794933867a 0x24de0fc81e2926b)))) (q (q (q (w 0x24e641486711045 0x191e32485bf0c8d 0x1112324c33f06fd 0x4b249dc0fd07b6) (w 0x243a095c12b008a 0x18e431a85430aa6 0x6bc0d48210825b 0x188a49ec5090b1e)) (q (w 0xf6c32f493f8bee 0xc9c2d249418426 0x1a0a4a2c1cf1287 0x11fc24f49478e36) (w 0x15b421386469293 0x1a0436f82cc9297 0x253e2a982da929b 0x253a04dc09b0711))) (q (q (w 0x9f41b649518a86 0x2406304890092a7 0x12ba4aac5d10cb1 0xdb24abc541091e) (w 0x41412b4959868e 0x15fc24884d292b7 0x257e2a185b292bb 0x12ca4b0c5530b65)) (q (w 0x258e246828109c2 0xdca4b2c34706e5 0xa0c1b64967811a 0x3dc035804e92d3) (w 0x25b6293862292d7 0x25be35287110d95 0x10a4b8c0430476 0x95402a819901c6)))))) (q (q (q (q (q (w 0x102c4b2405584ba 0x18cc17c891092cb 0x17143114973825a 0x182c43c4975893e) (w 0x7d24bbc6390c66 0xc841534979813a 0x25f62e2849e92f7 0x1d6a4bfc0910155)) (q (w 0x260612e811303f2 0x174424788790c61 0x260e01380ac90f3 0x174c13e839306d9) (w 0xb3434586e4930b 0x1b9610b82548d17 0x5040b24987838a 0x262e0d6858e9313))) (q (q (w 0x26360fe83b50bdd 0x17aa4c7c0270161 0x99c1af499189da 0x265608a898e9327) (w 0xd7a4cbc09d03e5 0x9b4475499984da 0x26760e5825c9337 0x267e25085c906b5)) (q (w 0x268623f852b093d 0x2aa4d1c3f51331 0x5340af49a58242 0x26a613684a2934f) (w 0x134c26b866d1315 0x182c30485d10bda 0x78c03f899e9317 0x11fc24e49ab84da)))) (q (q (q (w 0x26be09c81e0935b 0xcfc1ab49ab9356 0x26ae0fd89aa9363 0x72c4d9c02702c9) (w 0x19c44748848936b 0x154c1af83e30c72 0x125440f891109f2 0x57a4dbc07f0c12)) (q (w 0x6f410b816500aa 0x1a1438186a10a7a 0xb3436f86e10d02 0x19c43e7884907ca) (w 0x12041ab83e30c72 0x154c25084a30b92 0x4e43bd84f90b26 0x1ce440e861b03ce))) (q (q (w 0xb7430787b50fca 0x182424a881f1222 0x44c12b4055936e 0x1b7e37182cc8d03) (w 0x9b44d5829f00a9 0x1b8e10c868080ab 0x135a4d5c09f03e9 0x584152814d051a)) (q (w 0x23dc3ad885b004e 0x21dc0f1813903f2 0x15413685d100fe 0x25a02ac6090ef6) (w 0x260c35580b10216 0x1f3c3ad8685004e 0x78400281f90d06 0x23ac09c813d028a))))) (q (q (q (q (w 0x1f9439c8055133e 0x156304877b04da 0x267a342c32108b1 0x7ec0f049b784da) (w 0x26ee03f88ca9373 0x26d24dec66f1091 0x7ec4dfc1e10272 0x270e11481f29383)) (q (w 0x12c24e2c0831329 0x6f412e49c789ba 0x9c0de81649393 0x4e40a4875b0f32) (w 0x2c24e5c1e111ca 0x4e443b89cd8226 0x18243ad802702ca 0x274617e84b4939f))) (q (q (w 0x6f43cc81490322 0x79a4e9c5d10362 0x7e44e749d58292 0x214c2ac89cb13a6) (w 0x182440f891100aa 0x18243e786090ef6 0x12c42f481e080ab 0x1c40f149cb8ba2)) (q (w 0x274e19f8358939f 0x275e17b82f50c71 0x22040fa81ab03e5 0x2766273888180e2) (w 0x9724edc67112ed 0x72c4c049dd8236 0x1c6434f49818432 0xcac4efc0430dd6)))) (q (q (q (w 0x95c22c822d13c3 0x46c4ee81c9036e 0x154c4ed884907ea 0x1ce440e898110c2) (w 0x15440f891105ba 0x1f3c30787b50432 0x270a02ac6090ef6 0x86408d825700e2)) (q (w 0x270e2a989da9303 0x57c114814d03e1 0x21840e5825513b7 0x24444c088491386) (w 0x1ed410c8139103e 0x18243bd87cf0c1e 0x23924c0c05503c6 0x27642f849c383fe))) (q (q (w 0x278e1cf89d983c6 0x17ba4f2c229132d 0x269c0fb49e78762 0x260402a81e093d3) (w 0x260627385ea80ab 0xa92476c2fb11d9 0x11fc25e49eb84ce 0x24424f7c28f13db)) (q (w 0x154417881f11da 0x7144ee48ed8c12 0x174c476896693e3 0x182c02a882f10f6) (w 0x7ca476c609103e 0x23441749f383f6 0x10a4fac60900aa 0x71412e46a18d42))))))) (q (q (q (q (q (q (w 0x27e6046836e93ef 0x24442e9828312cd 0x182c02a882f10f6 0x10a4fdc609103e) (w 0xa3c26046c18d82 0x27fe0a884c093fb 0xe3a500c39b0bdd 0x146425a4a03883e)) (q (w 0x9b44d64a0584ce 0x281e2e38358935b 0x17ce27783b10be5 0x1892504c26d06b5) (w 0x6ac47a4a0b8436 0xf8247ac1f503e6 0x146431b4a0d8816 0x17bc2778678941f))) (q (q (w 0x1ba41664a118be2 0x284e1fd86248dd3 0xd2c2224a158bfa 0x134a50bc38b071a) (w 0x90432c4a198b06 0x1a5638b86949437 0x1b4a50ec4e109a5 0x19fc00246d38e2e)) (q (w 0x17dc322467f8e32 0xd0c210837c943f 0x288e28981769443 0x2896246848f0b21) (w 0x289e048841f0711 0x1892514c48d1431 0xb4420b4a2b8bee 0x13ac2574417883a)))) (q (q (q (w 0x28b619085a4883b 0xd5a517c33f0701 0x28ce3128a318b8e 0x28d618a830f0b75) (w 0x28de1238249009d 0x228a51cc5d30cad 0xf3c1c348a38aca 0x142416d4a3b87a2)) (q (w 0x28f62dd85bd05fe 0xd4e2e483530941 0x10ec1cc891b0cb5 0x28fe00d82be9237) (w 0x290627285830b75 0x16e2383c6d30e0d 0x109c3d34a438aae 0x84a522c7a90f6a))) (q (q (w 0x2862523c3d307aa 0x1a924aac58312aa 0x25bc02146a58e22 0x25be14b838c8e23) (w 0x1eb2524c5890cb1 0xd4c1ab4a4b8ada 0x10bc21688c6949b 0x29462848658949f)) (q (w 0x16e2529c551096d 0x188252ac2f505fe 0x5cc1084a578bee 0xe3252dc61714b3) (w 0xf3c32d4a5d813a 0x2840f94a5f87a6 0x1b8438d870e94c3 0x842370c2cd0af2))))) (q (q (q (q (w 0x7540274a638c2e 0x13440fb4a6583ae 0x68603581a089a3 0x197a533c3f30c41) (w 0x1640b24a69883e 0x1a0e341800494d7 0x73411cc7110471 0x6e4320859f01e2)) (q (w 0x197a388c6430b3e 0x251c3554a6d8c2a 0x1a940214947800a 0x29be14b84d28d4b) (w 0x12fa538ca070c49 0x24ea539c56d08fe 0x6a4511493b8626 0x164618a85909447))) (q (q (w 0x111a221c3130885 0xc542c744478626 0x111618984448b1f 0xcea2c6c3150b19) (w 0xc4c4b5433b861e 0x17ce33985f292d7 0x2892536c24114d9 0x5404b4a25862a)) (q (w 0xcb6183832c812f 0xa42194c3070651 0x6414942918032 0xa5600c82948527) (w 0xaa014c0130051 0x97c13b402b8026 0x9ee12f827a84ef 0x10c2219c30b0865)))) (q (q (q (w 0xc2c21a44318616 0x15f6186857c886b 0x9e22bcc30d0af1 0xc1c195427984be) (w 0x15ee186857a8657 0x252245c2650915 0x5c0aa4095802a 0x28361a38a0c82ab)) (q (w 0x2502449c0131125 0xc5449e49418c32 0x27c611089f0927b 0x28f2370c30d0dc1) (w 0x1a340024a35946a 0x1a363518042800b 0x10a34fc69f0085 0x1b140ef40438d4e))) (q (q (w 0x77e36381de8d47 0x122a166c6e70599 0x1c64386448b8e02 0x1a7e38c869e8d4f) (w 0x1b4234dc71b0d35 0x1c6c38246c58e36 0x1a0e38d86828d8f 0x1a8a368c71b1251)) (q (w 0x1c5c36c46a38e36 0x1ab638b86ac8db3 0x122a35cc7170d71 0x1c5c0ef448b8e2e) (w 0x1b9e37e86f083bf 0xb32021c6fd0085 0x1b3434b42cd8dfa 0x1a76366869c8d2f)))))) (q (q (q (q (q (w 0x1af2358c6cd0d61 0x1b3400246bd8d9a 0xa461308290800b 0xa52149c2610525) (w 0xc24148429584c2 0xa4e18482928523 0xa6a14ac3090529 0xc4414c429b8622)) (q (w 0xa76188829c8533 0xb6a366c60d1419 0x852378c7ff02e6 0x1b7a37ec6190182) (w 0x188c1f784030bf2 0x149c3ba47018c52 0x120c2e747058ee2 0x1c5e24085ce8e1b))) (q (q (w 0x1c6612086150421 0x186438dc0c10425 0xbfc17d83729253 0x28f624785d6941b) (w 0x1bfa53aca5b05b5 0x10c402d8a778d1e 0x95431280e5078e 0x29e62fb8a1f04ae)) (q (w 0x29ee0dd851d118d 0x1f64402872d0d11 0x29fe2e9836e94fb 0x2a063b387630d11) (w 0x52a541c58909a5 0x50c0b24a858956 0x2a2627185ea950f 0x2a2e10c82210ef9)))) (q (q (q (w 0xa524d0c1431341 0x169214ac3090d52 0x50c4a44a8d8382 0x2a4633787c2951f) (w 0x182c306855f05b5 0x25ea549c6350c72 0x6f4372497b804e 0x2a5627185ec8dcb)) (q (w 0xc744634a978cda 0x2a6e1cf85ea9533 0x2a4a54ec52b1351 0x1ef416d4a9f8f46) (w 0x2a8e2af854b1543 0x2a9631a860d0c72 0x1e4a553c6610f9d 0x2a4a554c787129e))) (q (q (w 0x121c09b4aab8ffe 0x47c058416982d2 0x10ac4634aad8042 0x205c5494aaf8846) (w 0x2ace2aa86389563 0x58255ac39f1321 0x1b641494ab7829a 0x15b43214ab98d1a)) (q (w 0x139c2f84abb8bbe 0x245a55fc39f157b 0xa341514ac18bc2 0x159425784d304ce) (w 0x12342d285a30a32 0x99c31584ae9587 0xa341c282a30bae 0x2b1e1a685d6958b))))) (q (q (q (q (w 0x137c24681fb1316 0xc8426f8ac29317 0x19b455f87450eaa 0x2b0e337874f03f6) (w 0x72c56189b70ea1 0x2afc3a287550e82 0x222c0fd866d0ea6 0x22040f14ac383f6)) (q (w 0x2b2e0fd84b91593 0x7ec56589af1585 0x2b3625c81589587 0x8bc5618ac10e99) (w 0x1d043a7875b0c06 0x2b0e39f866f0cc2 0x1cf2567c5190c71 0x2b460e081cb154a))) (q (q (w 0x18d2569cacf0b49 0x2b445694ad580aa 0x1d141cd874f0642 0x2b460fd85ef073e) (w 0x11fc569c9af0941 0x13a43a9875104da 0x2b4456bc75509c6 0x17b42f7839f0e8a)) (q (w 0x26bc24f4ad183f6 0x1d4c3a8847f159e 0x11241dd84e709da 0x26a256cc5ed0bde) (w 0x2aea4d7cacf135e 0x2332567c603045e 0x15431884a50956 0x1d4445f8753159e)))) (q (q (q (w 0xec43a285ed135e 0x7ec2f78ad90e9e 0x1d3c1d8874515ae 0x7ec2f685ef15b2) (w 0x18e454281e0919b 0x17b456888cd154a 0x233639f81fb1586 0x1ba24d7c22f04a9)) (q (w 0x1282561c3e507e2 0x6b42c74ad184ce 0x23fa56bc4d309ae 0x4e44dc4ad9869a) (w 0x7ec4ed86e295b7 0x180c56049db8396 0x276e56d89da95bb 0x233256fc8d103e9))) (q (q (w 0x2b142f849db93b6 0x1ef424684df1316 0x7ec55f87b90642 0x9b41544ac59522) (w 0xc8456287c515c3 0x2a440fd8abf0f72 0x2b1401387b8958b 0xd62562c1fb157e)) (q (w 0x27ca571c08307ea 0x2b0411489cf939e 0x2a445538ac50f82 0x27c4694ac583f6) (w 0x109c3204ae583f6 0x15b457287c115cf 0x180c56287c70bbe 0x23344ed8a91154e)))))))) (q (q (q (q (q (q (q (w 0x2a9e19085a293b7 0x7cc562c22904b5 0x78c03f89a50122 0x1ea40e5812103f6) (w 0x19bc46689db0f36 0x2b9603f898e93b7 0x210c09081fb03c6 0x2bae11786e295d3)) (q (w 0x276c3d787c910c2 0x276e46686610cda 0x72c576c12104b5 0x18d457588ec95df) (w 0x2bce284858c95e3 0x7d403f80910159 0x58c09c814d03ca 0x50c24f4af582ca))) (q (q (w 0x180c1178ac095ef 0x233657888cc95f3 0x2a1631c8a851371 0x2bc60fd85ed153e) (w 0x2a142f648cd919a 0x2bee5528a8583f6 0x52a466c9db119a 0x204c16d49db8aaa)) (q (w 0x2bfe2aa855f15fb 0x143794b019552 0xcac4a686ea9607 0x8c4119868c960b) (w 0x1eb42b68aa6960f 0x2c2627684df0f3e 0x2c2e00a80130159 0x157c31a8813121d)))) (q (q (q (w 0x7da487c5550a96 0x2c3e0a68b0d8122 0x18d428c88ad11d9 0x72c12d4b118c72) (w 0x20a4090822f1627 0x19b43df8823105e 0x2a1258ac66f0cc2 0x1e943a58b151556)) (q (w 0x2c564768634950b 0x18da466c8cd1509 0x1352542c60b0a8e 0x127c0af847d029a) (w 0x2c662f08838962f 0x62c0c7806303b5 0x55c0af81790272 0x8644534063829a))) (q (q (w 0x72c3ab87b11637 0x2c7e37187b0963b 0x2c7a590c14b03cd 0x21743318865045e) (w 0x2c763d88757163a 0x2c7e13f84e1095d 0x1b9258ecb1d0f95 0x1e543e58b23845e)) (q (w 0x2c7431a88ed1562 0x205c0964b1d8f62 0x107613f841c825b 0x167a592c2370c89) (w 0x191a593c5690a36 0xd62594c5a3089a 0x127a595c34107ca 0x191a596c51b0902))))) (q (q (q (q (w 0x1902597c4570b32 0x2c72598c56d0bbe 0x8a44f948cd919a 0x2af61d88abc963b) (w 0x8bc599c21904a9 0x1f3259bc7cd166b 0x97259bcb370396 0x2cee10c8b398242)) (q (w 0x2cfe3e68b3d8396 0x211a5a0c1cb02bd 0x219c3348b3f967e 0x56259bc759166e) (w 0xec459f4b4389ce 0x2d160e58b38967f 0x1fe457ac02715e9 0x1f340e58b3f168f))) (q (q (w 0x1d640fd8b370bde 0x9b447b4b378f66 0x1fe442c8adb167f 0x2be441d4b4990a2) (w 0x211c333839f10ce 0x13bc2f985ed0be2 0x211c11788889697 0x864333867310ce)) (q (w 0x2d3e090898e969b 0xa3c1524b519116 0x211c1cd883b16a7 0x214442c826d16a2) (w 0x17b42f784e909c6 0x2d2c3fc8027169a 0x2cdc42f81fb0f9a 0x20b43ac87b310c6)))) (q (q (q (w 0x2b3c3b948cd919a 0x1dec3b08abf159f 0x12ba59bc76d0ebe 0xe142eb862b111e) (w 0x179c3b4898b091a 0x1db45048771159e 0x1d84330877b15f2 0x12821c2c66f0ede)) (q (w 0x1724569488f8272 0x71412c498b84da 0x18ac4e581490eba 0x2b3c3b0848d0bae) (w 0xe1419e898b0ee2 0x1dec090822f03f6 0x864337876f0cc2 0x137c56742598ec2))) (q (q (w 0x1dc44c58a08870b 0x9642f88385870a 0x19843bd81fb1116 0x2be459b87650ec2) (w 0x19843b0876f0ef6 0x9660fd875f0cde 0x1db43b78af915a9 0x7ec2f7839f0762)) (q (w 0x2b5444583849317 0x1dac4c587650ed6 0x96457d81fb0bda 0x9663af876b0e76) (w 0x13a431c89db1371 0xe160fd866d0bda 0x1db41cd83f50edd 0x222e1ad835f067e)))))) (q (q (q (q (q (w 0x96612c83850ee9 0x1dda1c2c76905b5 0x966466877904b2 0x9e2466c92d0969) (w 0x9cc368492d87e2 0x272e59684a31317 0x276e09e81450d05 0x276c596898b133d)) (q (w 0x8d42b886429317 0x1abc04b4a098c06 0x2ac5568acf8d4a 0x98c13285ce95a7) (w 0xc34185864095f7 0x38c0728644966f 0x2d3617382789697 0x2c9630180ef1649))) (q (q (w 0xcfc4a3c947012d 0xf9421183cc96a3 0x2cac4c54b558682 0xd041e3835896af) (w 0x42c07780aa96b3 0x72408e825a96b7 0x2d2c59280aa96bb 0x1bdc2184b258c06)) (q (w 0x2d862ad863696bf 0x2d8e3e786630f91 0x2d960db822b04a9 0x745b3c0970159) (w 0x1b3c357827916d3 0x2dae585869f0d4a 0x2db640286711021 0x2dbe085822d04ad)))) (q (q (q (w 0x2b4c4e9892d11d5 0x1a7c36786a116ae 0x2c400e898f1616 0x98c12f835a925b) (w 0x24b608a892c95a7 0x2b4c5928603166e 0x173a5b8c5d91412 0x2b4c4c584830682)) (q (w 0x2dd65ac843096e7 0x173c1ff84890da1 0x28725bbcad306b2 0x15b43e3848d052e) (w 0x260c32087b90aca 0xcfc3e080970862 0x28762ec8b3716ee 0x2e41f68b590799))) (q (q (w 0x33c1ac40b98682 0x1b44282820896f3 0x173c1ff80c7019e 0x2b404b833f13a6) (w 0x2c9450e8683003a 0x2cdc05c898b0f8a 0x17643018b0b15a6 0x19041bd84bc818f)) (q (w 0x584056856902aa 0x9bc00e86d116d6 0xd6c34183ff0022 0x172c2e681dd06b2) (w 0x2b4c05c898b018e 0x1bec02186bb0d42 0x2c2c50486a50d5e 0x17645928603166e))))) (q (q (q (q (w 0x23ac5b98b4c818f 0x2b4c04b868313a6 0x1abc34f86cf0d42 0x774341426f8d4a) (w 0x2c400e826f0a0b 0x2dc406380ab131e 0x180c59b8a090d42 0x17645698b251616)) (q (w 0x9be24086d0818f 0x173c32084bb0525 0x25c19f842706fa 0x1a3436c86a50d5e) (w 0x1a8428284bb966e 0x14165698603166e 0x23a42e5c2df08b1 0x25c35586d107e2))) (q (q (w 0x2b742ba8b2b15a6 0x7428282350c86 0x4544c780ab0162 0x2c945858603166e) (w 0x19c43e442358bb2 0x31c11a85058f86 0x8d635b8154818f 0x5041af82ed0a7d)) (q (w 0x1b1c4ed86830022 0x15b40978ad3046a 0x58c2d1816509fa 0x16c01d8b0b0b4a) (w 0x8d601080b100ba 0x31e0638aad0a0a 0xb9e1ac82e706b5 0x113a063caeb018d)))) (q (q (q (w 0x23a2282c31d07e2 0x2da44e286b784f2 0x2b8c19f84350a0a 0x2c2c5698b571656) (w 0x1bec350869f0d9e 0x1aee58586a50d5e 0x57a4c5c2e70da1 0x15bc0cd848b0932)) (q (w 0x125c13c448b8372 0x122c2d1859f0642 0x6e44a686df0d9e 0x140c27f859e8917) (w 0x4cc0af448b8916 0x440b24133829e 0x4cc2454497803a 0x146c13c41338372))) (q (q (w 0x15ac2d1859f0642 0x1a1c33f86df0d9e 0x125c09985cf03ba 0x2cac569835b05ce) (w 0x1ada099c1b91616 0x58c0af8027027a 0x1b3c5698005029e 0x2cac56986e9129a)) (q (w 0x15ac507859e829f 0x141400e814e8917 0x4cc19f843516ce 0x1aac0dc8b0b1656) (w 0x171c57141338dee 0xba41af41338266 0xc741f885a5029f 0x6e424581330da2))))))) (q (q (q (q (q (q (w 0x1543dd8b630d76 0x1a1a099cb2b15a6 0x9e424085cf03ba 0x2b4c1ad82e70da2) (w 0xcfc04b448b9656 0x122c30286d0892f 0x1b3c357849705ce 0x1a7c35086a50d1a)) (q (w 0x115a245cb2b15a6 0x122a24cc3070616 0x744c789a51616 0x140e09084990162) (w 0x6dc2b5c22b04b5 0x4cc09085030d57 0x18140b6820a8267 0x1bb434386d103ba))) (q (q (w 0x114a0b6c32b0dde 0x43405580ef07ea 0x126c2cf41338266 0x6e40cc819d02be) (w 0xcac21a84568417 0x1a7c35286eb0df6 0x263c355c6ab0a07 0x48424c46b78242)) (q (w 0x28762ad884c8d77 0x2b8a56ec01d0161 0x4ce0998b4d8b86 0x1bac28c83290b49) (w 0x2c4c115869f0c6e 0x44c58581cb131e 0xb7c1af4b5780aa 0x14642d28b6785c2)))) (q (q (q (w 0x72c02a8b570c6e 0x8b40858b1296af 0xc1c18685a296d3 0x72c5b48b5716d7) (w 0x1994331884296af 0x2184338884896d3 0x236c3e74b7196d2 0x4cc5b88b5711b7)) (q (w 0x2d5e08e80b08267 0x4cc0108aad11b6 0x1162063c259018e 0x4e40f341338656) (w 0x114a5bdc16516e7 0x4c0574425884a 0x25c0574b7d802a 0x2e061f2845296ff))) (q (q (w 0x20fa5c1c02702c1 0x31a5c2c78d0292 0x8644ee40c78106 0x57c0048162970f) (w 0x1d540e58b868013 0x199433187410e9e 0x4bc0aa4b898eb6 0x2cce0e58b329717)) (q (w 0x95a5c6cb89045e 0x2e4610c8b8f8236 0x2e343aa86710e9e 0x11625c4cb89045e) (w 0x1d2448841198232 0x31c5c487409223 0x2ac0768970818f 0x25142cf819d0106))))) (q (q (q (q (w 0x1e8439186370a32 0x72c0908b1300aa 0x198c3d487af0e7e 0x58a5c4c7b50cca) (w 0xca401389b31716 0x2c1c34786b90de6 0x2d5a5c5c2330396 0x15b45c54b578042)) (q (w 0x72c2d2859f16ce 0x18c5254b8b8462 0x24419481f70b46 0x974055898f1516) (w 0x183416d82dd0226 0x2e2c28c86370c16 0x8c4119868f0de6 0x1e8439187a30452))) (q (q (w 0x18e0e5859316ae 0x18c525c1131625 0x17942c9867b0892 0x9bc24f40638c76) (w 0x1eac0a1899f04e6 0x14642aa854d0efa 0x57a137c7a10f3a 0x12ec0a681df0262)) (q (w 0x9bc31b85f503ee 0x8c41198b070d42 0x1e84391825b0452 0x2782137c0911656) (w 0xfd4229845916b6 0x182c30682db05ba 0x6dc3be85550c6e 0x1c8c3d1826f037a)))) (q (q (q (w 0x26943d78b570f42 0x19c43d48121131e 0x20c2ec80630f5e 0x2aa031c73f1712) (w 0x12ee086826f81da 0x1e6a4f0c13d093d 0x18e12c80c700c6 0x31e0e081cb0efd)) (q (w 0x24b25c4caa50efd 0x180c59b823515a6 0x24b62ec8a09164a 0x2d9c2b480b90da1) (w 0x2b4c30185a50b3e 0x31a5c5cb0b0d42 0xcfc4c54aa5954a 0x190c5ac84310ad2))) (q (q (w 0x262e5698b370c8a 0x18e428c8aa51715 0x1a84496898b045e 0x282411a868f0dfe) (w 0x180c59b8b251616 0x8d656a80830bb2 0x24b63c9854d0f1d 0x28724c5c5dd0c91)) (q (w 0x202c4a74a1d8aaa 0x156457e494f909a 0x4440584aa58a9a 0x154c3e441118042) (w 0x6fc0b24b8b9542 0x2aa45918b8a971b 0x18d4487860b0c1a 0x2a944a7490f8c72)))))) (q (q (q (q (q (w 0x182c3068aa0929f 0x8d44878ad49553 0x243e2a68630846b 0x1e9c23d8a4506f9) (w 0x136c14682970562 0x1e7c0a685c9162e 0x57c24f87ad0aca 0x50c588859f1366)) (q (w 0x1df43d787ab0382 0x275c28c85530ab2 0xb6c2ec8639153e 0x1824305860d11da) (w 0x8d43d186350ba2 0x1d0211ac06304b2 0x1d24549873d1646 0x18c11a873f15aa))) (q (q (w 0x208c59e882880c7 0x8d633286630f7e 0xb6a158c13d0d0d 0x2bac3df49d78ffe) (w 0x1e9411a882f15ab 0x2c465918788846b 0x2c543df87ff1526 0x2c5630686349527)) (q (w 0x1e943a582351525 0x206c16d406380c6 0x2a4e4ef8328846b 0x21d259ec1510d0d) (w 0xca25c9c5290a36 0x2c340574b959606 0x2e5e0e58b1a961b 0x18c3ac8b998f66)))) (q (q (q (w 0x272c29486d09737 0x176c25e49cb965a 0x18c5cd87cc973b 0x2e7e58781629737) (w 0x177417386b70f99 0x206439b85c30bb2 0x7424546b79656 0x2e8e58d87cc9743)) (q (w 0x58a5d2c07703ed 0x4842b54ba782aa 0x2e8e5d187588ad7 0x6dc4c78ba10161) (w 0x1f345568121134a 0x206439b8aad0d6e 0x1f3457588668d6f 0x217c35b88470cd6))) (q (q (w 0x1ade3ac8ba30106 0x5b25d0c5d91649 0x114c22b801d05c2 0x2d6c4c780b101ce) (w 0x43459584bb134a 0x219c33588470f9a 0x20643f187371742 0x4ca01cc03910be)) (q (w 0x4ce139826d06aa 0x1d6435b80830071 0x18c41687b31736 0x4bc0b1403984b2) (w 0xb9c374412f82ca 0x5b62e386050c0e 0xd5600e814502c9 0x1d643d98b9710bd))))) (q (q (q (q (w 0x48459586aa8d6f 0x174432b843b108e 0x1fe4272829709a6 0x2d5c2c988190e6e) (w 0x1aae43385831076 0x10ec4418a370cb9 0x263c09088471107 0x20ec42c85830d56)) (q (w 0x17742ed82e710ce 0x1aae40d85c30bb2 0x7424581b70ad5 0x4844d2898f0162) (w 0x7742e7448b96ae 0xdf4149868708fe 0x107c21d883b067e 0x26dc3fc833508ee))) (q (q (w 0x1a8436e816d13b6 0x1f8c39b868f0d1a 0x9c57049b79032 0x276e18b83350ff2) (w 0x26dc570c1b71635 0x10ec41d88eb04ea 0x219c5ab89db08ee 0x1ecc355848b108e)) (q (w 0x1d62245c7371032 0x125c5bb49b79636 0x34c05582030d0e 0x86408986e30172) (w 0x15440a481910062 0x26dc0d881bd0f2e 0x1abc350868d10a2 0x2d5c347816d0d4a)))) (q (q (q (w 0x1f8c40c87590e6e 0x744e64203905a 0x122c57087590406 0x1ecc01c86b70d56) (w 0x964031882d0eb2 0x18c3ac87b315d6 0x80e14884c08073 0xe412cc22d0dc5)) (q (w 0xe603187590f66 0x1a32245cb9f015d 0x9c5bd4497823a 0x20b404180388d57) (w 0x262201cc0630eb2 0xe43e646b7803a 0x6ec2b5403980c6 0x2c475809680c7))) (q (q (w 0x15ae34688930d5a 0x12f24c4ca0f1289 0x12242e749b78ace 0x1b4419f8a8103ba) (w 0x1a1422b83f1086a 0x5b42b5801f0642 0x1a84352868f0df6 0x2cac3b1871f0ece)) (q (w 0x18c09080b1134a 0x1dbc5a6898904b2 0x2bac3bd80550cca 0x1cec04187750ef2) (w 0x2bac3bd401f8ec2 0x1de400f86630ec2 0x1d7200fc76b0e76 0xe14117855f130e))))))))) (q (q (q (q (q (q (q (q (w 0x18d4305860d11da 0x7c3bc87610c72 0x150c306838480c7 0x1dd431c86350aa6) (w 0x7e00f877900c6 0x1d72031c34b0bad 0x15641c2416d838a 0x1d7a12cca850c1a)) (q (w 0x231a00fc039003e 0x122640487db0e5e 0x15ae5858ad3118d 0x262624684e10961) (w 0x146430f89930969 0x273624189e09327 0x276e183830d0b39 0x2c41af801d04f1))) (q (q (w 0x97c1ab49e1931e 0xc2c2274a8184c6 0x87c44b4a85860e 0x15a43214ae18bfa) (w 0x2d3601382a49617 0x7c5cb8ae10f7d 0x1764117864296ef 0x20fc335885296f7)) (q (w 0x47412e4b9b909a 0x1f644634ba18392 0x1f944634ba38e5a 0x15d43214ba98e72) (w 0x113c08684348aeb 0x1bb437b832b08b2 0x274c55689990da2 0xd041ab4bab9656)))) (q (q (q (w 0x2ebe5c281e6975b 0x2ec62fe821f0c45 0x14ec5d9c2cd0e11 0x2ede36181d2976b) (w 0x20bc33583fb1045 0x188c31284fd16f6 0x2ee63df821b0bfa 0x20bc2ec822f143d)) (q (w 0xf9c1e388230cd6 0x1a3c1768bb90dd2 0x2dbc5d086230c4a 0x17f43df821b16ca) (w 0x20a43fe87d50e52 0x2dde00f8b7715c2 0x2ee613a8145133d 0x2ddc5ddcae10e95))) (q (q (w 0x8943cd4b77803e 0x42c0ce88c6977b 0x9542fc85fb07fa 0x2e84311862904ba) (w 0x1c8c0e5859f177a 0x1e6c39f87a10f3a 0x2f065de801e977f 0x19ac3d44bc396ee)) (q (w 0x24fc31487b507e6 0x7c5df87af1786 0x9525dfcb770f4a 0x95a5e2c1b70462) (w 0x2f14463810b0466 0x1ea433587b5178f 0x1e7439183f307d6 0x2eaa5e4cba10f42))))) (q (q (q (q (w 0x1ea437681210266 0x1ed42fd866b0da2 0x2f2451586251466 0x149c29085330f5e) (w 0x4ce5d087a10f3a 0x1ebc5d5c1cb114d 0x1e925e4c79b0e7e 0x6f459c4bcb8802)) (q (w 0x19ac5da87a9179b 0x1ed42fc85fb05d2 0x2f2c51586251466 0x2f0c0998bc90b26) (w 0x1e943d0879d003e 0x2efc5bb879b0e7e 0x2dde0a488768267 0x28aa5dfc40114e1))) (q (q (w 0x1ea43da8bc387e6 0x2f2e10f86249793 0x1a1a441c5831105 0x20325e7c6df0906) (w 0xc2423e848d173a 0x100400f4b9d861a 0x1604308865697a3 0x17f45e88bca97a7)) (q (w 0x3844c74bcb803e 0x120424e4bd19306 0x2f5e0cb86e097ab 0x57a5ecc1490969) (w 0x209a5edc19b032e 0x176c41788211106 0x220e3ff85d90bba 0x231a386c1dd0e19)))) (q (q (q (w 0xbb43ea852107de 0x209a5eec7290ffa 0x140c4c485dd097e 0x2c40ad80270fd6) (w 0x1ff4394812104ba 0x1fac4c488268a07 0x2c40ad8027097e 0x208c44181131636)) (q (w 0x2e845b78b650a06 0x13fc5bd8b771052 0x14ec0a482cb09fa 0x1c2428c82ed0f12) (w 0x1ff45d08b650086 0x20943df8b6f0e52 0xb2c0de8b1a8597 0x17f4311862517ba))) (q (q (w 0x86c5b78ba116ca 0x7c3df8b970f7e 0x1bfa099cbcb0266 0x3bc22942cb8d62) (w 0x4cc5dd40e181c2 0x140e5e08133803e 0x2f1a29dc48115ed 0x140c44b46b19742)) (q (w 0x220e099801f0f4a 0x140c3d284010c51 0xd62281c133003e 0x171c281861d0106) (w 0x1e9400f873f1106 0x123444641338266 0x18764028ba28a07 0x28aa441c3f30c49)))))) (q (q (q (q (q (w 0xd3c2eb4b1b8802 0x2dee10d862296ef 0x299a505c5fd1415 0x7ec0f24ba38a4e) (w 0x2b6604f8ad89777 0x13b45e0c3b11141 0x2f2e1f58624978f 0x20c5eec113131d)) (q (w 0xcd41d8847a97bf 0x17241ab4be18ce6 0x5245294be3893a 0x2f9629a8af694a7) (w 0x2b9a5f3c1491371 0x159425e4ae78bc2 0x12bc2d9847d17d3 0xa941538267062e))) (q (q (w 0xdc25f5c28f0bc6 0xccc5214bed8baa 0x24c3444a4383ae 0x2fbe1a188748d13) (w 0x14ea5f8c1f903e9 0x204058453b8a46 0x2b7c4f9401d803a 0x1aa41484adf8122)) (q (w 0x2fce4e287788d53 0x289e0558a2708a5 0x12fc25e81530d51 0x13bc2748b488d53) (w 0x1b6436f4b4989c6 0x1a825fbc29117eb 0x37407480350d36 0x2b144f94bf981ae)))) (q (q (q (w 0x2fee13382b8958b 0x72c041897f1589 0x2d2442f87cd0226 0x13bc14d4b498ef2) (w 0x2ff633985eb09c6 0xa425ffc1a502ed 0x6b432c4c018dae 0xe5444c4c038356)) (q (w 0x301e2938628980b 0x1ea43d787ab07e6 0x43c12b4c098f4a 0x30361d683709817) (w 0x12b61b984ad0c6d 0x243a607c0270551 0x1e8c44f4c1191da 0x305648282869827))) (q (q (w 0x305e1b782f9050d 0x18d260cc6610bdd 0x304a60dc40f0cde 0x307631a86330812) (w 0x304c16d84110c71 0x1e8c60e860d0c16 0x307e337887c983b 0x1962468c8d113e5)) (q (w 0x15b43da80550cc2 0x2bbc55382290aca 0x17442574c218396 0x25ce2a6863312e6) (w 0x21ea611c66d10f9 0xd142eb487b8f46 0x18e4305887a984b 0x152c43d4c278c66))))) (q (q (q (q (w 0x1162614cc27153e 0xfd41908c2b8236 0x30be1d385ee985b 0x19b4618c4e910f9) (w 0x25de3d189769867 0x21c261ac9e70f3d 0x1e9c1f1833f06a2 0x111a61bc66f1402)) (q (w 0x19bc4bb4c3981ee 0x7ec3378c2e92ef 0x139c61b8af0985f 0x30d2578c66f183a) (w 0x1eac57887ad135a 0x7ec61787a5183a 0x25de4bb85190cde 0x307a578c1af0b19))) (q (q (w 0x11341c1497792ee 0x182c319444d815e 0x18245f48656983f 0xb6a5f4c41f148a) (w 0x150c2a9887b162a 0x1e7a43dc7a3184e 0x72c5164b15945a 0x30de56d849e986b)) (q (w 0x23b432c822915d9 0x167c2b2856d0f6a 0x30d43cf84e70f5a 0x1e6c0e589770f52) (w 0x17bc1db8b14986b 0x1ea461a873f03fa 0x21f43cd81cb12ee 0x109c21586a8962b)))) (q (q (q (w 0x11fc2d18453064e 0x1eac3d6856d0bbe 0x1e7c43e8b0909ce 0x1e941f18055138a) (w 0x1e8461386390c66 0x2c5428c81cb0e46 0x1e6c4bb87a90242 0x154213844e9613)) (q (w 0xc8431c863307c6 0xe8c3d2879f0f4e 0x7f42f78885076e 0x2c5428c8b090e7e) (w 0x1df2584c9770f52 0xeac4c04a9f953e 0x183420586349303 0x309e14784bc962b))) (q (q (w 0xdf2584cb090ebd 0x178c147833f17d2 0x25dc2f783a30f4e 0x22525f4c1ff08fe) (w 0x1ebc5f487ab09d2 0x221c3d24be99612 0x138c44a4be997d2 0x2c243d78be90f5a)) (q (w 0x13bc1db85ea912b 0x2c243d788950f3e 0x2a6e2778a9a912b 0x16f42d981a30b21) (w 0x2c2443d87ae8347 0x13bc4e2879e8b23 0x127a43dc5ed0ebe 0x7ec43d4be98272))))))) (q (q (q (q (q (q (w 0x16443d28b090f5e 0x25dc3d488950e7e 0x21ee1938a988b23 0xdba44ac6010c81) (w 0x12442eb4a998816 0x128400d8bfa9613 0x25dc08d87a897f7 0x18044634c358f36)) (q (w 0x72c61a825a9877 0x1e6c2c8866d0f5e 0x191c2ff8aae987b 0xdb261fc56d1576) (w 0x310e1f18c41868a 0x2a9a61ecc3d0ebd 0x30843af4c458396 0x72c31f8aa69843))) (q (q (w 0xc8461a8456988f 0x19b43d7875f188e 0x1ed461e89770f52 0x30d63cd85910cc2) (w 0x1ebc623c1cb0b45 0x31263cd85910cda 0x22b2625c5df1129 0x3124625887b0a36)) (q (w 0x1ea4391879d0f42 0x1eac61e82310466 0x139c3d6856d09da 0x1e7c3af81cb0f6a) (w 0x19844bb85f1186a 0x1e6c2c8866d0f5e 0x11fc11986a89893 0x168a625c5df0ada)))) (q (q (q (w 0x31242138c4b064e 0x1eb43af856d0396 0x1e7c27684e70f56 0x1e842f88c3d186a) (w 0x1ed43d787a90e46 0x1e6c2c8866d0cc2 0x18fc12d4c3592ee 0xc8409081cf0b46)) (q (w 0x2abc1f88458987b 0x312619085710ad2 0xa8c2d181bb0529 0x8c40dd825a9897) (w 0x10ac2138c4a989b 0x1e743918c490642 0x48461e8c210f42 0x1e943cd83a30e7e))) (q (q (w 0x29141cf879f072a 0x1ebc33087b5186a 0x25dc3d485910cda 0x1ebc610879a987b) (w 0x25dc3d485910cda 0x304c31580629843 0x30843d6848d095e 0x30f4133826d0f56)) (q (w 0xe5439f879f0f4a 0x198452283a3073e 0x164461a85e712ee 0x291619f837c8c57) (w 0xeac3d387a50bc2 0x15c43234c13873e 0x1b643478b071843 0x17fc61d4c3d8dba))))) (q (q (q (q (w 0x252c57382311877 0x24c61e82930ada 0x1e743d08c130c92 0x1cfc18e83270e46) (w 0x17841d587a5076e 0xc843cf839f0f4e 0x15a4573494b88ae 0xf942274c138bfe)) (q (w 0x30861188c20987b 0x1a846098c3d0da1 0x1e9419085051842 0xe8c1d7879f0f4e) (w 0x484091873f076e 0x1e84315894b021e 0x1ebc3d487230f3a 0x1e6c33686610f6a))) (q (q (w 0x14162c88c3512ee 0x29822c8c285095d 0x18ae1c68a170206 0x190a282c1fb0a09) (w 0x252e2cc887b0bfe 0x25de55d85c50979 0x18da50bc32108ad 0x952530c6350b5a)) (q (w 0x11fc61b4c138446 0x19a449f87b49843 0x279e11281fb13ce 0x30d6213842912e1) (w 0x113261bc14d17e1 0xa9c013828f0bc6 0x21c2226c027051e 0x21c6442887d09d2)))) (q (q (q (w 0x23ba61ec5c50c41 0xf8c31248ef83fe 0x312e04f88bc9893 0x313e0f9864f0711) (w 0x313a327c64f03e5 0x279a627c09d068a 0x1ecc27687ab0a4e 0x15b44f749e78a0a)) (q (w 0x5240f249ef8bc2 0x14bc3d5877d011e 0x13240fa4c518a4e 0x6ac12544c98536) (w 0xe3421e81f303ea 0x1e9c04e84c98992 0x177c2b689ec98a7 0x31561fd8a2a93db))) (q (q (w 0x1e6c3da8c57844a 0x1ea428287b30cce 0x14141fd87b298b3 0x14143d986250f52) (w 0x141462887b298b7 0xfec3144c5183fa 0x14143d98c5118bb 0x43c214845498a3)) (q (w 0x942d1856f118e 0xa9c134875f0396 0x31443d283f30546 0x1e743d08321051e) (w 0x1e6c28287b30e46 0x1eac2938c2088ab 0x17ec22a879f09da 0x14143d98c5b0bf2)))))) (q (q (q (q (q (w 0x1ebc0fe85f10f52 0x14143d98c59177a 0x72c2d244558f4e 0x14143d985270f36) (w 0x1e7c3d5875f0642 0x138c27384df0f5e 0x1ea422a87ad1843 0x1eca22ac1fd0be2)) (q (w 0xe32628c505177a 0x3022327c09d0c9e 0x13b428287b30b26 0x19e4627864f0536) (w 0x314461085050b26 0x7f43d485f108aa 0x13bc14d862a8c9f 0x308432787af0cce))) (q (q (w 0x1e8c2f88455013a 0xa9a22ac7a903fa 0x15bc2d1464f851e 0x134c2b28aa69813) (w 0x29ec60487ad091a 0x48c3d586e90d1e 0x1164293852d0852 0x17e42fd8629089e)) (q (w 0x199c3d783211106 0x1e743d082251792 0xa643cf85e70e46 0xfcc1d187a7076e) (w 0x1ea422a83af0f4a 0x11563cd85050f66 0x137c3d58527127d 0x17c428287b3044a)))) (q (q (q (w 0x1e6c33987af076a 0x115433487b503fa 0x2f261188aba954f 0x9601283250c9d) (w 0x14b40128a4f0c81 0x1d7c49f851d1792 0x178455387ad0ada 0x894391879d0f42)) (q (w 0x1ecc33487b50bee 0x17c44f3879f0a0a 0x1e6c33987af076a 0x279c62981fd08aa) (w 0xed43cd87af0be2 0x7f422a86690ce6 0x279c04f84c8804b 0x18ec28285930cf2))) (q (q (w 0x95222ac5e70bd2 0x26743af44c98396 0x1ea42f4c1210bcf 0x11543da86690c9f) (w 0x1ecc11280250e7e 0xe6c45044558a0a 0x302603f8a26954f 0x17a439f4c4f87c6)) (q (w 0x14143d98225004a 0x17a455387a88bd3 0x11563d3879b08aa 0x1e9c1cf84ef1141) (w 0x2ba553c4550f5e 0x314e0138c518122 0x308414d875f0c56 0x4843d387a30be2))))) (q (q (q (q (w 0x9439f86730f52 0x11543d786670f36 0x2a9e0fd8aa70f3e 0x1e92610c14d0985) (w 0x1e9c55383951106 0x1e6c33987a9044a 0x1ebc33387b50bee 0x115628287b308aa)) (q (w 0x28aa553c1151121 0x1e6c3da8c59844a 0x316e28287b30cce 0x317e2b88569118d) (w 0x30d2630c3ab0be1 0x30d612b825d0376 0x231c631c5f90c45 0x318a53dc1bb14f6))) (q (q (w 0x8943124c638a3a 0x1ecc5de862898cb 0x316c3d7852d0a0a 0x2ef628287b307ee) (w 0x116422983271869 0x48422a87230f42 0x316c3d780250e7e 0x115628287b3044a)) (q (w 0x14843be8be70f55 0x24fc28287b30a4a 0x1ac428287b3044a 0x894391879d0f42) (w 0x11541f380250e7e 0x1ed45de85050f66 0x11562f487af0cce 0x231a2f4c26706e5)))) (q (q (q (w 0x1d7a358c2310466 0x9ec154445588aa 0x115622a879a8f3b 0x10b42f0856d0c81) (w 0x944e0873e977b 0x1ea43cd86730f5e 0x1e7a012c75f08aa 0x11543d480251782)) (q (w 0x1ebc012879f13ce 0x11543d486730f36 0x115661e849c804b 0x22143d28c2d0f35) (w 0xed43d483b70f3e 0x221601281fb0bde 0x1e6c4e0c2251755 0x1cfc3af85050f66))) (q (q (w 0x1c44f94885910a 0x2f062fa85d693cf 0x1272442c8850f5d 0x7ec45d4c358b8a) (w 0x13bc5ef879e98b7 0x94442875f10fa 0xcfc1f9887098cf 0xe8c1da87a70f52)) (q (w 0x13bc2f78c670e7e 0x940fd888510fa 0x7d2282c5050f66 0x13040a6844d0122) (w 0x1e9c3d4828f0bc6 0x221c46483a70e7e 0x1d7c2f785050f4a 0x1eb423f84ef0f3e)))))))) (q (q (q (q (q (q (q (w 0x23043d5887d09c6 0x1e6c01281fb110a 0x10a421088c6804b 0x141613682a2889b) (w 0x21c60e4812304b9 0x1b7a2f8c4df0be1 0x189431182ed07ce 0x319e2fd8624910b)) (q (w 0x199c2f64c6987ce 0x31b6042868298d7 0x31be3d585270b3d 0x21d2638c07f0161) (w 0x1112639c521027a 0xf3c51a4c75879e 0x19c0348be108f2 0x19cc19a82bf005e))) (q (q (w 0xfcc229402f8762 0x17a61f185e897c3 0x188a219c6f70865 0xdba63bc5f90a4a) (w 0x274a63cc345072a 0x30d43114c7b8106 0x28a626e8a28986b 0x169263ec00b04f5)) (q (w 0x135263fc05700b2 0x29ba640c57f0922 0x140a641c57f0922 0x1374484450389ba) (w 0x24063318900990b 0x1a32643c6b90d19 0x1164229805f01e2 0x1b3c13b4c89832a)))) (q (q (q (w 0x30a43be4c8b8cfe 0x32c06884589853 0x319e1f78c66991b 0x323e04e83971179) (w 0xdca648c56d097d 0x12045e74c938ba6 0xfa42118452979f 0x325e2e4849c992b)) (q (w 0x14843114c9986b6 0x281c3104c9b8bf2 0xc0618089d0993b 0xc4c18a8a39071d) (w 0x184c03149d18622 0x183c30c823480c7 0x254640b89509473 0x190244fc817113d))) (q (q (w 0x178421384bd0b8a 0x10044e94c9f851e 0x10e4309865a9943 0x21ec2cc85069947) (w 0xc5418986568b33 0x178448b8822994b 0x32a62ef8a72994f 0x2ea655c52714ad)) (q (w 0x69c0bb4cad8792 0x32be33987c8834f 0x32c63e786670f91 0x32ce3e4866d0f99) (w 0x32d63df81c50f11 0x84a65bc22311f9 0x99c4754cb98c1e 0x20c20083589977))))) (q (q (q (q (w 0x32fe2fb8aba997b 0x177c11885770c85 0x29bc45183869983 0x1c41b948a3852e) (w 0x4e40f24cc38692 0x1162663c07f198b 0xdc2664c11507f6 0xfec6154c17982e)) (q (w 0x195c08184429997 0x5ac2834ccd8cb2 0x185450d4ccf8ace 0x2b042e3837c9437) (w 0x9c443a4cd1884e 0x11fc4fe4cd384d6 0xd3404f838e99ab 0x3366143837299af))) (q (q (w 0x16424d1c0831345 0x134c56b82d30a12 0x151c3194ad7891a 0x18e412c863499b7) (w 0x109c2118bf684b3 0x24a40d3821497ef 0x20e20d3c0c105b2 0x1662494c82b068a)) (q (w 0x207c16d45998b36 0x337e2a5863299bb 0x852670c28106e1 0x19b44794ce382e6) (w 0x1ba414889b699cb 0x26de1a080050dba 0xda3d8c0250f61 0x185c51c403785fa)))) (q (q (q (w 0x339e40b82da9473 0xb6a674c7a305b5 0x12445414ceb8f0e 0x24b650e892c9507) (w 0x2bfa50ec5471549 0x15346424aa58a96 0x320e2728c8295ff 0xa52642ccaf0f85)) (q (w 0x153c20e42958032 0x2c7e2468b1e883b 0x271a5aac60116a9 0x18640d349c7891a) (w 0x5a60ee8168834f 0xba5e5c5fb1795 0x87c50a402f89de 0x2ea640e8ba8942b))) (q (q (w 0x2fba5a8c01516a1 0x18045de4bef84c6 0x322e12f8c8a977b 0x2aba5fbc30b17ed) (w 0x17843204aaf8616 0x2e630380b899db 0x1a22303c30b149d 0xc2c2264689802a)) (q (w 0x21ee183887a889b 0x3342527c30d18bd 0x97c6694c5f8bc2 0x322624c8c8899a3) (w 0x29ea2ccc3070b31 0x2cdc3884a7b839e 0xc4418a84d88e23 0x18443098ce899a7)))))) (q (q (q (q (q (w 0x98c5a84cef8c2a 0x2fde1308bf696a3 0x18c24a5c3071295 0x145a678c8ed0816) (w 0x33ce0b985450afe 0x33d62ab85450469 0x8d267bcc0303ed 0x318267cc54f0a82)) (q (w 0xd244fc4cfb89de 0x26e1a6809a99fb 0x298a67fc5430c65 0x10c3894a638a1e) (w 0x47c01080ae9a03 0x34161368c989a07 0x16d2683c29b071d 0x29aa2ddc5bb05ee))) (q (q (w 0x2fdc25e4a6b80be 0x342e19e83589a13 0x113a649cc930c6d 0x180421186410b2a) (w 0x34360428bb88b2b 0x217220cc2d30831 0x343e43288450cd6 0x344631982ff0c69)) (q (w 0x2aa689c6610c12 0x345612782310d12 0x210a68bc5270945 0xca268cc76f0396) (w 0x2ca412d4d1b8dda 0x19fe33f86909653 0x58a348c07f1939 0x155c0c640a7814e)))) (q (q (q (w 0xe6c14c4d1d94ca 0x8943114d1f8762 0x24fa691c5f71a43 0x198c6524d25844e) (w 0x197440f4d278c12 0xc5412a893f0452 0x70c4634d298626 0x33a4536881e9a57)) (q (w 0xb3c18a85fd0bee 0x34b616a82d70626 0x1ffa564c1fb1591 0x5640fb4d2f98b6) (w 0x88c69686229a63 0x28743c3881b0f7a 0x146440982d50aa2 0x203c4d38cd29a67))) (q (q (w 0x1e1c0a181bd1292 0x269e3de880b0a32 0x3482669c5191a45 0x34de3de8d359a5a) (w 0x269c5528d3519e9 0x34cc28c881305aa 0x136a4d3c7690f7a 0x57c57b814d08fa)) (q (w 0xc540de8949101e 0x34ce40585190622 0x136a69ac34906e5 0x32944e885d103da) (w 0x207c40788030cba 0xc542ec85db0bba 0x33d20f6c3110626 0x146416a8aa51a6e))))) (q (q (q (q (w 0x50c69949d19026 0x202c3de89d10f0e 0x88c69449d18ed2 0x1e1c40d87bd037a) (w 0x16b44e88551143a 0xb5428c8769134e 0x335c40145ad9026 0x274611289dc934f)) (q (w 0x18ec33b85b90362 0x16b4409830f062a 0x329622487bd0c36 0xfcc694c26d1465) (w 0x34de04789369a67 0x207c5368a150f45 0x32961898315194a 0x19740d8822904a9))) (q (q (w 0xc4c18a866b0b72 0x34e62d68813061e 0x11cc1d488a70e91 0xc3c189825d020a) (w 0x29e427e86069a77 0x1c9c18286450c86 0x29e631282ed0fa6 0x13743f48c27101d)) (q (w 0x13f4290880b09d6 0x10c43204d3d89fe 0x319c46384fd1a7a 0x29e4119868f0dfe) (w 0x1c9c1828d3b0392 0xbb41f188070fa6 0x2f1469686230c4a 0x29e420087fe94f3)))) (q (q (q (w 0x204c3128d39103e 0x207a53ccd2d100e 0x7b62ec81ed0cd6 0x201c0f68a790ed1) (w 0x32943de82251026 0x5dc10841ed902e 0x105240bc04d05ae 0xb3c0fc81e3011e)) (q (w 0x109c4d34a7985aa 0x18dc1f1811b08a6 0x16b418883130c1e 0x2be44d34ca5900e) (w 0xc441898ca50f46 0x206c693881f100e 0x32960f687bd1026 0x33a469cc60f0c65))) (q (q (w 0xb3c693881f166a 0x16e40d882d505ae 0x16b418a88130ce2 0x7b440d8ca5061e) (w 0x8843c341ed8f7a 0x29e431b4ca58f7a 0xc542d986710c1e 0x29e62d68813061e)) (q (w 0x349e026804903b1 0x61c69dc07303cd 0x8a410882131a4e 0x29e43a4812104b6) (w 0x201c3de81b10c1e 0xc542db85b30ce2 0x7b42d68813061e 0x61c59a87a2830f))))))) (q (q (q (q (q (q (w 0x198c40f87bd0362 0xc3c18a85b70b66 0x61e0f685ad1026 0x79253cc089126d) (w 0xc4c52e4b3583f2 0x89440d4d278622 0x6c445387bd030e 0x16dc3de8a790e92)) (q (w 0x204c187831503da 0x89c51541878b5a 0x220c40341ed87f6 0x61c443898d0ffe) (w 0x220c6974d3d9a5a 0x34f433988071a5f 0x34f669681871026 0x1d2269fcac9030d))) (q (q (w 0x6c43b48d3d15ea 0x16b418a88130b72 0x34ba57ac225061e 0x2bd43398807044a) (w 0x2bd669681871026 0x201c3ff83f318c9 0x204c27785f318c2 0x1fa2630c1871a5a)) (q (w 0xe0a57acc6115ea 0xa3c1be4c618122 0x16cc2718d3e9a5f 0xc5457a881b0cda) (w 0x61c2d68813061e 0x204e23f8be48b5b 0x61a2d6c5ad0f79 0x4da0c3c5ad03f6)))) (q (q (q (w 0xf8c1ab41378906 0x1ffc61687e88b5b 0x263444383b7100e 0x2bd60fd85ef030e) (w 0x1c43f48b4303e9 0x21f402681e3137e 0x61c57a874903f6 0x225c3ff49bf8f7a)) (q (w 0x34b411281e3011a 0x22c257ac7bd03f6 0x1ffc4018b43884e 0x7ec0f1808d19ae) (w 0x19bc3308807103e 0xc441898af51036 0x206a4dfc7bd137e 0x61c28c85270c6e))) (q (q (w 0x34b606589d295eb 0x205c039818903cd 0x84c108860f0c66 0x19ec1178ce90c1e) (w 0x182432f4817903e 0x205c69ec313062a 0xb5416b82cf0452 0x205e4df81870b26)) (q (w 0x201c40b811b04b5 0x61a40bc1870396 0x1ffa3d1c7a31666 0x200c1f1840f1a5a) (w 0xc3c1898d2708e6 0xf8c6964473820a 0x2de60658b789a4f 0x134c23e8af50939))))) (q (q (q (q (w 0x13e44f7826d101e 0x1fa46938b611016 0xe741d987ff1006 0x95465284730752) (w 0x72c2c983111626 0x207c3078817030e 0x26fc18a831314da 0x11ce6438154862b)) (q (w 0x1e8c18a8a4b0e91 0x7ca18ac81b030e 0x1d24114807703f2 0x8bc674860f0426) (w 0xb3c1148d3d103e 0x2eac3a4c2d705aa 0x62445247a3830e 0xb5c207863702ee))) (q (q (w 0x1fa63078211009a 0x273403f8b571a29 0x62440581e71a1a 0xc1431b8b610a32) (w 0x8a430782110fa6 0xb54167822f19d2 0xf8c63d480385ae 0xc4c4d38803101f)) (q (w 0x1d243f487ff0622 0x34f440f822f19d2 0x8a416b82d5059e 0x8443d18177102e) (w 0x207c1178ce90c1e 0xb3c18a82291a7a 0x206c16a804d05ae 0x1fc49b43118f7a)))) (q (q (q (w 0x3440658452862b 0x1e8e29786228e93 0x25d438080110d0d 0x1f4c3938305186a) (w 0x61c1888527139a 0x1c9e11287bc860b 0x18a2182c311060a 0x89c0c2825d019a)) (q (w 0x31c09c87bd0a5e 0x202c4ea81e70f0e 0x61c1888073060a 0x14b42018628819b) (w 0x8a426487bc830b 0x17d42fe8ce90426 0xb5416b82cf0c46 0xb561888187019a))) (q (q (w 0xf8c23b811b100d 0x17d467786250cea 0xc4c16782010426 0x33430d8593061e) (w 0x954114825d020a 0xc444df81870396 0x5e40a4818a819b 0x12416b81db019a)) (q (w 0x202c28c8593009a 0xb5429787870a4e 0x1263de8311030e 0x128a026c7270621) (w 0x122066c13904ce 0x1b72024c769009a 0xc9c08c404d800a 0x61e09089f68233)))))) (q (q (q (q (q (w 0x18da0edc66f0bdd 0x1e5442e860f0aaa 0x1ab404b42cf90c6 0x114c170845685ab) (w 0xc16140837485af 0x24ec22281030425 0x175a187c61705b2 0x19cc46b431187b2)) (q (w 0x182c3068ce68627 0xf661c9886886eb 0x1b76248861719e5 0x339a393cc1506d9) (w 0xb6a3b4c40b0826 0xe223c3c049148e 0x152c66e47bd9276 0x13e024804e8fa7))) (q (q (w 0x23d23f4c04910f1 0x12453247ff8092 0x201e02489209007 0x682405c049146d) (w 0x12453a41a18092 0xb6e02482da902f 0x18aa40dc04912e5 0x12468e462b8092)) (q (w 0xf661a283d88093 0x27d43168a7f105d 0x7a426c481f80aa 0x22f20f4c9550b06) (w 0xb6a43cc0af0122 0x23d61b284af091e 0x1352490c4131541 0x178c41044d58b06)))) (q (q (q (w 0x20bc330882c92e7 0x26fe03b8212934f 0x28de3308669108d 0x26f651b89bd10cd) (w 0x29a251bc5e31079 0x8a40f74a658452 0x28dc42d41ef829a 0x29d607680ae946f)) (q (w 0x56253fc2290cb5 0x161c0274af59806 0x321e331890e982b 0x2e2e3e485431715) (w 0x2862652c6150bad 0xa5c5144a1989ca 0x762677c8211052 0x13942d9406b80d6))) (q (q (w 0x19ac42f41d98b06 0x33bc4134cf38cca 0x34442058ce699df 0x62438c4d158c6a) (w 0xa0c2ae84b69a3b 0x34b62ac89029a4f 0xa0c16d4d3d8826 0x34b62088d2c9a7f)) (q (w 0x104c6a0c40b19b9 0x35162ac82da9a87 0x146424e4d478a8e 0x352e12081f69a93) (w 0x18d26a6c41305b5 0xab41b94d4f8cc6 0x184451e42ad86de 0x354e2b28a1a9aa3))))) (q (q (q (q (w 0x355641c85e310ad 0x35542ed85dd1069 0x355e2a384b49aab 0x195a6acc54b19cd) (w 0x1d4a6adc6090cca 0x20d26aec75b0bbe 0x28de51b85df0bc2 0x357e3e785e10f81)) (q (w 0x35863ad85e10e99 0x1e1a6b1cd3f1211 0x13f45eb4d658822 0xb6016804e9acf) (w 0x34fa6b4c41f0cb9 0xaac0ec4d6b947a 0x28a42a68aff0532 0x35be2068ce69adb))) (q (q (w 0x1be2d9806f0b69 0xb6a441c5bf1105 0x35ce3c68d718a96 0x35d630984410cad) (w 0x1e542ab854519cd 0x219c2f0883a9aef 0x21242f088309af3 0x219c2ef88589af7)) (q (w 0x21842f088369afb 0x360629786289aff 0x12d2524c6111491 0x198c6b64d838a92) (w 0x11ce00b84729adb 0x2b626c2c3e308a5 0x2c6443243a18742 0x308e2718c229633)))) (q (q (q (w 0x1fb63fd85e10fd9 0x361e41785e11041 0x1f2584c60b1611 0x1ef61a6809f0f7a) (w 0x22842f784e30cf1 0x24ec66b4d8983f6 0x1f61a6809f00fa 0x362e0ab823d03ed)) (q (w 0x17b26c6c22f1721 0x137c56b4d8f8cda 0x3646028804e95af 0x31925ddc14b1775) (w 0xa1457f4c6587f6 0x365608784529b27 0x29361368a4d1331 0x365e31b85550cf5))) (q (q (w 0x366641d8af90f65 0xb6a6cbcd970c69 0x102c20983611612 0x364e17c8d9286c3) (w 0x1a3458381b704b5 0x36760de89dc9b37 0x180414982df17e9 0x317c4d8844f0bfe)) (q (w 0x1f5a5fac4271582 0x2ae262fc26118be 0x109c5224ab98612 0x302e1198c0a9b3f) (w 0x368624084fd093d 0x368e08381170d19 0x262a6d2c1c9160d 0x45c3474da78122)))))))))) (q (w 0x31dc4e486e9020e 0x5626d4c22518ce 0x7dc10881a5834a 0x36b63568b069b57) (w 0x262c22980950246 0x2565428233084e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1842008533760000004),(4,26391030841349),(14,22542136057861),(15,8117522257818525302908),(18,16711630906),(20,9740205143287027277828),(21,9740205152083120300036),(22,905319193217540233),(23,9187564039926101622936),(27,13221625997),(28,66498742336049359281422377),(33,14942214005766452543494),(36,8892253976570780434572),(38,1472713364315619332),(39,11678236816),(42,139105066270805),(49,140202900938967),(50,77380144830940814427586705),(53,97318457409697),(55,9445818464107210014865),(62,1144037465084444820),(69,120960776315033),(74,21103948844835757459800455032948850694),(75,152837887868951),(77,122060287959193),(83,1771072099553774870551),(92,50033483800596),(99,94565583691817),(102,108312969183333),(112,53332488216599),(136,22541666254865),(140,62128917282833),(149,15033704600),(150,9445872512800632045688),(151,26391030816776),(153,66498742336049359281397801),(155,3726467505962992566307),(167,490942942623146004),(170,1324114368627269666),(180,3800295016303744548899),(182,774681262677172264),(194,68727060668476),(195,4169401045560368406553),(208,12819243169),(209,633902075796053851399440351440),(210,15436439719),(211,14698373292),(236,77380661380311127124738249),(237,1139547610023657656),(239,218256950845474),(244,77380661380308928101400761),(246,69827377766445),(247,101165136601127),(257,98531808194118316653608998),(261,4169419062158102487081),(282,1135035763589218428),(284,193137991266184144307630505990),(300,1153060608197492776),(311,283744370790965268),(315,11953868503918762827780),(316,11953940561512800755716),(317,11953940565911115702276),(328,179226167279687),(329,179227241021511),(330,3763523139640452431888),(332,14362935495),(333,15436677319),(334,15436792007),(342,8117526774615044055188),(344,119989614136314952796913668),(357,2875671),(358,14942340130748496445506),(359,74961518225740749127680044),(362,218258829721623),(363,53332622811168),(365,15705260236),(371,46734747738132),(384,1031448573240443021),(386,8449599696438547783828),(391,1144043513002582203),(392,124259781009618),(393,136905372737752),(394,1253397),(404,12396644407632368042000),(405,12396716465226405969936),(406,12396716473473078755344),(413,1080978823225868432),(425,454910297178931221),(426,454889953395154949),(432,1139537714150580437),(442,1139548711078690936),(450,128657491853352),(464,127008023060633),(492,1031445275377049801),(523,138553499295956),(524,138554237518045),(526,1085493419445952713),(530,436899747496984607),(536,12913153249393756520478),(537,14462814860124271362078),(538,12913288357382577635358),(545,1008928926708973726),(546,1144037465621479582),(547,1144036915530088606),(550,2150175607069896720337866078683142),(554,563009333827960900),(569,30830486299435568262791184),(580,564532698138107373520033136656),(581,7009978943333879455752),(587,980472087565787576298069237766),(588,6510207008),(598,626473226191728028211454714004),(605,436883800551792660),(612,508942496182009897),(616,77078245412923037732814998),(618,9408924972660920434854),(641,132506655170733),(642,454910296977907782),(669,58830650449961),(693,17614096571487847502423012084151386128),(698,4686022498755132506159),(700,13503521126143666995246),(701,13503584177088541573166),(702,13503584176538450182190),(710,1080995317913796782),(711,1144046262788374702),(712,71335183677961896250147016),(714,38387748713332559537995867),(716,1360499281025226840769628169463433708523732998),(726,121501739794500),(733,9445818464106941358256),(741,436899746557763616),(755,6862697737916000976928),(756,959382179283705925),(760,1121523316177961144),(761,1121528813467541688),(771,2576128491667288936085706539925510),(782,554629177676250378731163729936),(789,76775054659769704774041750),(803,69826371108926),(804,531476438915391510),(807,67706708596157149784522777),(831,1193490187418648580),(832,35738289143833),(833,1769950939722072068),(834,508960090381426720),(835,1787965338231554052),(836,1764762774112797123438590556241924),(837,14794766178158820032578),(838,14610172612439680614406),(839,15089787958356128956422),(840,671105071203450965),(842,3252489),(843,3350793),(845,3219725),(846,3350797),(847,14351918195407746891782),(848,14462598659850004201478),(849,216057927589922),(850,14794640053176776130566),(851,3187055),(852,160631556160955848766570368327061680029702),(853,666572880246808601),(854,3252503),(856,21103644591356310488466182758950109190),(857,3219739),(859,216197523877076997),(860,3252519),(861,53331616079897),(862,3350823),(864,11252865191024542220294),(866,3219781),(867,3219821),(870,1139532766214004890),(872,14499618272979467206722),(873,3252549),(876,3252551),(877,3285319),(878,1085496718316232877),(879,14610298737421724516418),(880,277332120402588647808542720046),(881,35738289135641),(882,292768064599334953),(883,3318097),(884,15053020595190753755202),(888,65894279507321682803384404),(894,14698373290),(896,14610384315710249123900),(898,1080989263283986472),(899,2990405),(902,4501537034272000925731),(904,21103969179245190470663636961108238342),(907,4501537037571811065906),(908,17114292394),(909,137453651869883),(915,5192923331760982463072209833967816),(932,53332622680085),(948,9335169522662314254456),(963,1053963822531330235),(974,802215371701830118003735330820),(977,563017031214399533),(984,12483231802),(990,1144037465151692948),(1001,76776124665503221772820606),(1012,9445872506202757030113),(1014,1144031966519025736),(1023,101165875511440),(1025,132503030833310),(1027,140200551866512),(1029,17114325136),(1031,121501874036761),(1033,563006585048506409),(1035,981896881705017517),(1037,1153060609002897637),(1039,9482770507297128644734),(1076,8449599696438547857609),(1077,53332421566496),(1078,62128917159968),(1079,454914145604223049),(1080,436884902009708561),(1081,68726724984891),(1082,262470492037476332791580901380),(1083,1343509),(1084,65289927318517244970082312),(1085,2292174757820739162940200003551238),(1086,17181909224),(1087,12349390997),(1088,15436546197),(1089,563015380873420860),(1090,980486294547367123758996799548),(1091,140754200207513),(1092,436884902144081945),(1093,9187455876560304013332),(1094,1085495068914892973),(1095,90716488089668),(1096,68725987065888),(1097,193140408490553001469529890820),(1098,572022031244836955),(1099,68727664713788),(1100,999917878962200774),(1101,140754468946029),(1102,137454121869525),(1103,9335169524312118607992),(1104,16712007896),(1105,38552297673995191534375228919312760950),(1106,1745060),(1107,35738154827801),(1108,16779067605),(1109,572010485164728352),(1110,572019282331623472),(1111,139103389237435),(1112,53332622876737),(1113,14295695513),(1114,12752191641),(1115,137451705688213),(1116,15369437357),(1117,1745080),(1118,972895731307823254),(1119,1153058409308528824),(1120,1153058409979617464),(1121,140754603188460),(1122,1153058409979617496),(1123,2150158270771006118235229424582662),(1124,1153058408234655928),(1125,2039956),(1126,9335115476717939490980),(1127,12349374617),(1128,136904634065046),(1129,15436546198),(1130,1153058409308528856),(1131,17181909208),(1132,9482581286284998475860),(1133,1157564200911634496),(1134,117108324352148),(1135,1022438076189417668),(1136,1121522215793795256),(1137,1153060609606852781),(1138,1507481),(1139,14295449750),(1140,53332018757652),(1141,47834460618772),(1142,140754468954238),(1143,136904768561305),(1144,990912329042010260),(1145,1153060609606951085),(1146,584377824689841339382474907852),(1147,56631627382820),(1148,68725651243067),(1149,118761551593620),(1150,572025878931275821),(1151,8523368657784919367830),(1152,1148557009375518910),(1153,1153061709319864540),(1154,1153060609606656197),(1155,1139538264443338925),(1156,1062977070912282820),(1157,9445854489603344892057),(1158,1148557009912398040),(1159,9445872513900143747292),(1160,1139548708125474840),(1161,860223266982592544),(1162,1153058409979510985),(1163,4686022498754461622334),(1164,138001259675772),(1165,77380661308241986201305238),(1166,9445881521098324631742),(1167,9408979025751650787518),(1168,9335106465120504160320),(1169,9297996750854388424749),(1170,1148557009979646172),(1171,137451504263341),(1172,1117008714118381652),(1173,8523395679382683590806),(1174,1139541005369638956),(1175,572019282331623504),(1176,8707908163813708046537),(1177,999917878961684563),(1178,1139548160853287085),(1179,1253524),(1180,9482765981148183789652),(1181,139653010940059),(1182,9372072021308731138235),(1183,69827377856572),(1184,1148548761561579707),(1185,508966138030718993),(1186,508966138030858257),(1187,25994340245071138465562628),(1188,59380540940324),(1189,1416257952161194309489453994390389930370252806),(1190,14352044320389790793794),(1191,9335119983066211024996),(1192,9335169526511678734456),(1193,8117540287063797637321),(1194,77380661380308928101400766),(1195,1085496718383685828),(1196,990912329042010308),(1197,88515048620092),(1198,1085496718383702214),(1199,77380587593335932066791632),(1200,77380587593335931865268429),(1201,1040457422299799716),(1202,1139531116543770772),(1203,120960574963908),(1204,8449599696438547857613),(1205,122607426191521),(1206,563017031214735420),(1207,8523395679932774949014),(1208,311984466277949301900057903110),(1209,963886876476629076),(1210,563009333827698724),(1211,38387748713333109696282686),(1212,118209849376921),(1213,4169401049959085973529),(1214,67627213692964),(1215,83015275585556),(1216,1153058409308397769),(1217,328785314464317460),(1218,9261256435132012273865),(1219,508942496182001709),(1220,1062976521022021796),(1221,544987237797502998),(1222,140754200305817),(1223,328785314934104084),(1224,1153058409174204617),(1225,567044848352607458511412502548),(1226,436889298781020180),(1227,118210252177561),(1228,454914145604149268),(1229,454911396825079828),(1230,508942496047636512),(1231,454910296172298260),(1232,508963389520060457),(1233,454916894383218713),(1234,436884899660742676),(1235,9482747966750614061140),(1236,486444290798067748),(1237,14429913254),(1238,486445391383535689),(1239,571992890830970928),(1240,50583374045252),(1241,328789163828871193),(1242,4169292959168036372505),(1243,88308405924919262911138901070064552338829990959300612),(1244,2039972),(1245,2039829),(1246,1157562001888608352),(1247,137451705688215),(1248,563012080190693401),(1249,2039961),(1250,436895897998401561),(1251,1085497268072390820),(1252,292766964148150304),(1253,973055026759360682935169073188),(1254,59380406231075),(1255,16711663800),(1256,68725986828336),(1257,50583374045204),(1258,15369347220),(1259,1053962173800874068),(1260,136903694819512),(1261,7584186447),(1262,53330676514864),(1263,12433456811741953523718),(1264,6571748327399428433339004699746324),(1265,136903627710648),(1266,118209849270335),(1267,16711663765),(1268,855766395794038820),(1269,108306794856456),(1270,572019281996062790),(1271,4685981958111746515017),(1272,62128917061677),(1273,16711663766),(1274,139105066459262),(1275,508942496047669280),(1276,120960776315090),(1277,139105067114622),(1278,4353895526038982172710),(1279,4353895526037841059875),(1280,1153058408905760952),(1281,968389381894357087),(1282,1031448570488528965),(1283,67626139820052),(1284,572022031445876783),(1285,68725651284027),(1286,1067470223769706644),(1287,139104999932013),(1288,76776087826061569222582456),(1289,68727664812092),(1290,8389402683),(1291,508960090515644448),(1292,9408924972110828871878),(1293,140754603065531),(1294,1139541013222342768),(1295,572025880072405054),(1296,531478088451285062),(1297,16040427691),(1298,1144045712361414830),(1299,534855084482157975776111304724),(1300,1148550411634647238),(1301,69827377725500),(1302,508966138030923824),(1303,531472590490353686),(1304,67626139820100),(1305,563000536661000252),(1306,77380144830936419401334960),(1307,139653413519479),(1308,138002401026172),(1309,995415928669397190),(1310,137454725931218),(1311,8560262142083443769353),(1312,77380661380308376802107568),(1313,9445818464105129156753),(1314,531476438915391558),(1315,121510733267131),(1316,1153061708111863998),(1317,508942496181854233),(1318,454914145604149284),(1319,2576145827663652890332513010057222),(1320,9445881521099130101950),(1321,1085495068914647213),(1322,9445818464106203160752),(1323,69827377856604),(1324,1126029112211103917),(1325,129205368479917),(1326,999917878962077849),(1327,1153061707172241598),(1328,1139548160853352668),(1329,130307900031163),(1330,1148555359905636415),(1331,563017030879158357),(1332,1148555359906414687),(1333,44532972683281),(1334,140203706269883),(1335,8781695141208057897161),(1336,563000536660934676),(1337,4686004481607575838758),(1338,283744370790965256),(1339,12949965645805820968966),(1340,153),(1341,170159960631519699615196763131395841441798),(1342,67703387880465662587568132),(1343,1153061709118423103),(1344,6174711875),(1345,1148547113166889158),(1346,6510313551),(1347,454889953663721480),(1348,1153058409979633880),(1349,102266124640317),(1350,508966136889843753),(1351,486445391383207977),(1352,1157564209166024768),(1353,1947311891813782304172406491709446),(1354,1153058409979633848),(1355,1139547611097522360),(1356,9335038908376978964628),(1357,1153058409979502793),(1358,4169419070954866581540),(1359,9445872497403776942124),(1360,128657491853376),(1361,1139541012483776576),(1362,1139541012483776624),(1363,68725987065881),(1364,139105066909760),(1365,9445872497405522714708),(1366,436871705521192977),(1367,2576128492272046993798200480104454),(1368,9445872512799222374520),(1369,1153060609002799277),(1370,1153058409174196425),(1371,91811972677640),(1372,30830265051100522454581254),(1373,572024230469492798),(1374,1121523315909402808),(1375,1121523315238314168),(1376,572024229395619902),(1377,123314344747336099095494722),(1378,1121478774949806112),(1379,16779067607),(1380,2040038),(1381,2039911),(1382,11678310503),(1383,25994783020972103023329286),(1384,108308674134052),(1385,5704802324),(1386,954832945628536857),(1387,628948804444721803117698023622),(1388,127008090284233),(1389,2039845),(1390,184665178586120197),(1391,136904634204183),(1392,8389304379),(1393,53332018872345),(1394,671076479404343321),(1395,572024230268117079),(1396,616566683377942042966927679513),(1397,69823350923289),(1398,436884902143983641),(1399,4169401045560502591513),(1400,1080995317913796799),(1401,1080995318115123374),(1402,1153061709118488743),(1403,486444291670253609),(1404,572010484829003835),(1405,67078128689202),(1406,1080992568060772464),(1407,1139543212379906244),(1408,9335119983066211024940),(1409,1517749360589324292),(1410,2271892346101135253292025345753104),(1411,119688341966159519812812806),(1412,139103993389266),(1413,4686022498755535527998),(1414,855775190813188104),(1415,12751003671),(1416,64079414691540038872162345),(1417,508942496181854240),(1418,140754468692181),(1419,589329584920260865686243713060),(1420,1144050659156230263),(1421,69827377668156),(1422,16711335999),(1423,1062976521022054601),(1424,15302230164),(1425,571992890763747369),(1426,4686004451915929427988),(1427,572019282264498224),(1428,38387564232374424342872112),(1429,53332421550100),(1430,62129588445220),(1431,38387564173825979718180896),(1432,572024230469492830),(1433,508942496182001705),(1434,11007107220),(1435,69827176611919),(1436,436884902009765913),(1437,436884901942657049),(1438,119989687923291247769337860),(1439,463926292661215268),(1440,508942494772543524),(1441,572010484829167681),(1442,4169401045560368373785),(1443,76169706162081626205790233),(1444,9298280537558256099353),(1445,572024230804463647),(1446,328801260268757017),(1447,3578997148809330630676),(1448,3136320309993406652420),(1449,463918595274473480),(1450,572010485097603098),(1451,292756517445337105),(1452,52232909922324),(1453,427877700808679444),(1454,292768063391211537),(1455,14462679751585358856222),(1456,1139548160047939757),(1457,1157564200911765568),(1458,292766965087723561),(1459,46734680629268),(1460,1157565308946219104),(1461,7583948848),(1462,1157564199972110415),(1463,292766965087592473),(1464,1157564200911765600),(1465,1212453),(1466,105784551419031454325391380),(1467,16779067611),(1468,46734747607073),(1469,563017030878896187),(1470,2147688455),(1471,10256777032144664076296),(1472,436900847009046560),(1473,328785315336847385),(1474,1008897032951955500),(1475,53330676506672),(1476,1153060607592235052),(1477,1139541012483276864),(1478,202684525636100104),(1479,53330676531260),(1480,53330676531259),(1481,2292182186669900681325678885388292),(1482,1947311891209171793384306454347780),(1483,508942495980527641),(1484,76169189383025538523013145),(1485,9482653343878499565664),(1486,125909316083791),(1487,855710320231112712),(1488,292766963879583761),(1489,4612235519711112863829),(1490,12752044187),(1491,88859811093664354722398216),(1492,628911625031406149845175746576),(1493,508942496047636505),(1494,50583642480708),(1495,1008887687103119404),(1496,8389492795),(1497,13466600604851732316226),(1498,2271899778577775274351287710793772),(1499,122105640140007374858846224),(1500,454910294360227845),(1501,136904499888276),(1502,572019281995980887),(1503,68725181480980),(1504,15168323707),(1505,572025878663045180),(1506,571992890830872617),(1507,136904567431369),(1508,4686022496006085025839),(1509,68725584339004),(1510,3578961117263801163801),(1511,250093812170447533426222350340),(1512,328785314866995220),(1513,1153061708514549982),(1514,59380809375812),(1515,277332120402588647808542720049),(1516,1062975421309026477),(1517,61026049794084),(1518,328798509677617172),(1519,382846104863318041),(1520,563003286044188704),(1521,486444291267928132),(1522,563005485335552041),(1523,16711983277),(1524,90716957876322),(1525,5192893616968946859717265602453512),(1526,1022435876964696212),(1527,262469585527588075253608267780),(1528,11141324950),(1529,9297717512835426754585),(1530,21103563479053288078062407182604320830),(1531,38387305919409498479984711),(1532,1025940459859831897639683445871024984561860612),(1533,534852968530387125362879660041),(1534,1121528813467664583),(1535,128654404575399),(1536,215510050996295),(1537,1153061709118038183),(1538,1121518367436087494),(1539,563012082607030332),(1540,534855084482392165709540229145),(1541,572010483352567839),(1542,7859258841836089974932),(1543,360328106927792153),(1544,9445872508951536042110),(1545,562985691710357549),(1546,1148550412170936464),(1547,8412688192243150422164),(1548,1148557009912266936),(1549,1139548161390158037),(1550,9445872502354197561402),(1551,140754468831467),(1552,752166016339730502),(1553,139104932995303),(1554,137454121836757),(1555,4353927053985891147849),(1556,9445872493555486244908),(1557,53332488618049),(1558,508960089911664705),(1559,139104932864213),(1560,140754200436965),(1561,139104932995301),(1562,563009333827764284),(1563,10268885031),(1564,1144036915530088609),(1565,2576170576490284032236265043787782),(1566,68726725304412),(1567,172882219830605574496700169146098136514566),(1568,990910679707459780),(1569,972895731307806813),(1570,4169459609948582846505),(1571,508967236401635369),(1572,121504424476732),(1573,118761685950662),(1574,572019279445483552),(1575,547234787291443061017828130841),(1576,83015275585544),(1577,680083678659084313),(1578,69827377766460),(1579,69827377766465),(1580,69827377725505),(1581,2040021),(1582,68726725287996),(1583,963840145755758654),(1584,680108421227929670),(1585,68727060914236),(1586,68727664812097),(1587,8389353532),(1588,68725987041340),(1589,1148554810352271544),(1590,118780098020886115820675078),(1591,68915634469841366122184752),(1592,81915763957768),(1593,170159296240658023963203384199825284186116),(1594,1144037465621504158),(1595,68726657876013),(1596,1121517267924459668),(1597,50583374045209),(1598,11953940565911115702281),(1599,62129654865929),(1600,1085496718383702182),(1601,1085496718316462281),(1602,1157562000948854848),(1603,9408979025752724644060),(1604,119687235224564391571881990),(1605,25390246441303525124259844),(1606,53331683155989),(1607,118211795796121),(1608,4686004481607575814182),(1609,9335115471769667403924),(1610,69825498669088),(1611,59380406575172),(1612,486444290798026772),(1613,68726658211900),(1614,563009333223923732),(1615,4685968447312595968073),(1616,68725315903508),(1617,1153061707440677054),(1618,140202900865211),(1619,67707667889930715357937726),(1620,572019281996062758),(1621,572025879736918108),(1622,1270067325613359131),(1623,1157562008532287552),(1624,1157562001888510016),(1625,1157562001754292288),(1626,954857686586523697),(1627,572025878931316781),(1628,139100973129882),(1629,108307734503444),(1630,68725181661209),(1631,572025879736934462),(1632,572024229798092847),(1633,120960574849175),(1634,12349243429),(1635,12348334101),(1636,68725986951193),(1637,68725986951233),(1638,77380661420844622813020374),(1639,302091525725015562062389534765),(1640,262473817026211141840735059974),(1641,130300651741249),(1642,4353895527688249614374),(1643,14899929286),(1644,68916889244808478203642004),(1645,1153060609606901989),(1646,1144042962843959422),(1647,1153060609606901933),(1648,8449581680390569533588),(1649,1126029112009662618),(1650,1139548161390289069),(1651,1117021365079736440),(1652,1053962173263855674),(1653,1053962173263740972),(1654,572024230268092503),(1655,631418638861041650076253601876),(1656,9445872506202085826686),(1657,1157565307067269232),(1658,9298244510966569345148),(1659,9445881521095975493782),(1660,9298244510967307911292),(1661,1121528812662235320),(1662,14765719765),(1663,1153060609606951147),(1664,13540261456164526620678),(1665,436871705521209361),(1666,486444290798067732),(1667,8486502191235264479382),(1668,21103888029797619356932096288879116360),(1669,116004651442196),(1670,454910294360268805),(1671,9482743415871583944800),(1672,140754468946125),(1673,140204713124045),(1674,77380587633873826204000376),(1675,563012082606833700),(1676,1080987062314213425),(1677,14462679743887837822992),(1678,1148548209658142885),(1679,136904298930375),(1680,68727664902209),(1681,69827377856577),(1682,69827377856557),(1683,8560320691627646886052),(1684,4612140932572992053308),(1685,144294678971646624732516993322805295824902),(1686,9445881522747860590797),(1687,4353895523839958990921),(1688,126456589303958),(1689,4612140935321771122748),(1690,120960574849172),(1691,1745049),(1692,140754468831419),(1693,1343643),(1694,9445881522747860492493),(1695,1053968221517553861),(1696,76776124651994072762384510),(1697,9372085528807870210174),(1698,1139541013557977306),(1699,139104127590618),(1700,130298906689604),(1701,140200283259030),(1702,1139539363418030293),(1703,1148557009979580636),(1704,140203505000658),(1705,140754602647663),(1706,136354878636151),(1707,9335110973118714773668),(1708,76473708743158827383627896),(1709,1148557009174143198),(1710,1144040759390822424),(1711,139652338999360),(1712,1144031963297800216),(1713,71335257478451739890499797),(1714,9335106467319728554171),(1715,277332120513269112250800029745),(1716,1153061708312854623),(1717,9224403481030506987717),(1718,9408979020804251230422),(1719,74962034905764931726647416),(1720,1139541012484030637),(1721,76473302856242410617045036),(1722,1153061708313092311),(1723,9150670558376892497964),(1724,1144052858179518583),(1725,1144037465016688736),(1726,1144052859253260407),(1727,1144046261109710960),(1728,563012082002788397),(1729,8671001163216125796516),(1730,121502545199136),(1731,1144031967324332116),(1732,9372081033455251226840),(1733,127006143799446),(1734,69825498456123),(1735,1139547611097530552),(1736,11678236689),(1737,626470506182461408385477181637),(1738,436900847075991583),(1739,76776124724066510945616045),(1740,76170222679924543696150593),(1741,8032148663392491718352965956927494),(1742,436884902009741353),(1743,4686004472810408943686),(1744,61030076817444),(1745,14610172622886114959366),(1746,980486897386778786308777385990),(1747,680110070495371349),(1748,2535494342074613157971242221117446),(1749,1126026363432034454),(1750,84327261742431616452657158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478301,get4 s2478301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5c22b81c91609 0x8846ce4daf84b6 0x18d42a6867a9b3b 0x109c1be4db18c6e) (w 0x98e13082630fae 0x7c26d9c24f08a5 0x6426dac211034a 0x234a6dbc5511006)) (q (w 0x36ee0fc8db98132 0x36f62e2863d097d 0x190c6608573155d 0x19140f784c09b7f) (w 0x7be1be85c70b92 0x2e026e0c70f0af5 0x24cc1ac4b818846 0x371602f84569b87))) (q (q (w 0x1ffa6e3c2211391 0x2ce05a80b300ce 0x12e46dc40b5813a 0x13ac15b4db983f2) (w 0x6f43be4dc98502 0x23ee14088fa9b97 0x368c12b8da504b9 0x22405a4da3978a)) (q (w 0xdfa6e6c1f91b4b 0x102c4904dcf81da 0x2c6e1128b1a9243 0x26ba315c09d0c55) (w 0x31840f74dd18396 0x374e247851683df 0x19241c1828f0fd5 0x12fc2e28b308c93)))) (q (q (q (w 0x30de04c8c369bab 0x96c5ed81c90d41 0xfc422586430da2 0x128452685c50902) (w 0x375e215842304da 0x1b426ecc2750941 0x18045fa86d707e2 0x2b0418482930bfe)) (q (w 0x2fd61bb8c5f1b3e 0x34e202dc05b1b89 0x150c1c24c5f8ab6 0x12ae25586329b3f) (w 0x22bc0f3847d111d 0x26c417684a2911f 0x6f46094dc584e6 0x113c16f83569bb7))) (q (q (w 0x48c3478c3b1586 0x13602682929587 0x952149cd3f06e5 0x241a6eec1bd0442) (w 0x96a483c4e1091a 0x35326efc1c9022e 0x43c5614de18816 0x18042bb856d1b5e)) (q (w 0x191432385c70bfe 0x2ece5d9853c9587 0x36be4a488f704e6 0x37626f1c0090051) (w 0x18f46844145828a 0x70c12d463d8bfe 0x15cc6d78d098246 0x18f43218abb1b7e))))) (q (q (q (q (w 0x108c47b826d04e6 0x1b0c0e8463d88fe 0x36be02f80431296 0x275a6ecc4e711dd) (w 0x7fc2f74de58a86 0x37a633688c49bcf 0x191c3228601149d 0x293c61d86429bd7)) (q (w 0x37562b68dd49bdb 0x1df26f7c2e31765 0x95a6f8c7970436 0x37d608d8df3844a) (w 0x2bee3f185f715f5 0x31d26fbc8f70f8d 0xa6c602838b0202 0x301663c83710502))) (q (q (w 0x95a63ac54305b5 0x191a63cc11b0442 0x11626fcc30d0616 0x37ee091825b00be) (w 0x96c22c81971b5d 0x36562158d949b5f 0x31026fec33d070d 0xd1c54c4dff850e)) (q (w 0x355e2478d569533 0x25da700c55318e9 0x185c14949778ada 0x1912149c5d30c32) (w 0x36ce30084231b66 0x380e30084230c89 0x11626d7cdaf0c85 0x18da4a5cd951296)))) (q (q (q (w 0x12042834e058abe 0x141e61d88c7149e 0x293a703c48f0961 0x2d441ac4e098856) (w 0x10ac5974e0b9b2a 0x2cbe626825b1bda 0x10520e8c6c103a1 0xf8c68546c1948e)) (q (w 0x34443604d0b8bae 0x364c57f46c18c6a 0x1b4c13b4d93921e 0x383e0dd8b289c1b) (w 0x9e2199c3330b6d 0x25c21388eb05ae 0x34ae63b8d2a9c23 0x38263218e090c89))) (q (q (w 0x1bca709c60f0c69 0xa84195802b0d2e 0x1164058805916ce 0x66425f469786be) (w 0x15a46d9887a9c2b 0x2ca412a85a50336 0x15a66ca81cb02be 0x52452785310e79)) (q (w 0x15a40f38b290b2a 0x1c743a1873b0396 0x383a2cacdfb1b2a 0x37ac2118aaf149e) (w 0xd4c596835704e6 0x1d0c03f85950ea2 0x16566fd8d950e3a 0x382417485690e75)))))) (q (q (q (q (q (w 0x2cac1ac835f0b8e 0x1c743a18dfb0b2a 0xf5453182da8ad3 0x32e431986351a22) (w 0x8bc39f860f0b2b 0x342439e487b8452 0x17d44888e090abe 0xfc41f286350c72)) (q (w 0x19ec43d856907c6 0x29e43a7871d0e86 0x2ca646585698b26 0x6242a586fd05b5) (w 0x2cb630786331a22 0x1d3c038811b1589 0x2ca42b481cb14f2 0x273a2b4ca790e76))) (q (q (w 0x2b1611489cf83f6 0x79c0a48c790e79 0x2b0a594ca790e9e 0xa5c03e463d8c7a) (w 0x1d4c5fa874d1587 0x19125fac7450c7a 0x9b46eb84a10b8a 0x186c594875117ea)) (q (w 0x1d3c38e87430e8e 0x1ef43a64b2994f2 0x1d3c38e83c3012a 0x27c6d54bf58eae) (w 0x2543a68ac30c1e 0x8bc39f871d17ea 0xfd43ab874f0452 0x25653c874f1652)))) (q (q (q (w 0x1d4c6df8b671855 0x99c38e874315fe 0xd642e3864506be 0x13f43704ac380fe) (w 0x18f4139849f17b6 0x190c5618751149a 0xd7c1ac85c70b92 0x1d0c3a3861b1bf6)) (q (w 0x1fc59587550e3a 0x29e43a7856907ea 0x1cc65c463d812a 0x8a4117873f0dc3) (w 0x1cec53c80950c7a 0x26643a2409594f2 0x1d445a1874d1536 0x1fc1fa866d1866))) (q (q (w 0x1d5404a874f1196 0xe204aca790ad2 0x23444d545698c5a 0x2c34b462d80e2) (w 0x2cba31ec8e90162 0x2a1a34bc25b039e 0x17fc2ba48d1837a 0x1bb437586d10d3e)) (q (w 0x1ab45bf45758656 0x2c415085749333 0x37ec04188e916ce 0x37e45408d9508b2) (w 0x1a5a2bac1211702 0x2a0422c8575063a 0xfd40908b811bf2 0x2542bac12116fa))))) (q (q (q (q (w 0x26ae0e587768d2f 0x2c404b80591b59 0x116421380830156 0x8cc090849908a6) (w 0x4845be8697149b 0x183c54f4697812a 0xfd434b4a9f8c6a 0x2ca630782108d2f)) (q (w 0x92597c22104b9 0x71412d4b4395d6 0x2d6c53b84309703 0x29de12d8645036e) (w 0x29dc11982d5160d 0x1dbc08980ab0222 0xd6450389d30682 0x1cb44028d9707c6))) (q (q (w 0x2bac3d4860f0106 0x29de6e3876e85ab 0x25408982d50f1a 0x346412d4bf58d2e) (w 0x7d40d58159152e 0x7ec465807113e6 0x1a5c5fa8ac50226 0x36546d74095812a)) (q (w 0x2fd662b87588d2f 0x2fd2615c2e308b1 0x15d653c80950aea 0x18825facb1b0eb1) (w 0x14843104d098a66 0x4845be8a4c9b5b 0x4845974a4d87ea 0x15d45268bf49b5f)))) (q (q (q (w 0x1a5a2baca79012a 0x1914211830b1502 0xd3404f83888d2f 0x2b760428adc949b) (w 0x16dc0c581711449 0x15d20c5c551111a 0x2b3a2bac63b06a2 0x574576488d802a)) (q (w 0x4e40f3807f0162 0x34ec65c4a258242 0x4e453c8759159f 0x4f41fa8e0a9b67) (w 0x2c1c36986ad1c22 0x8cc4c789a5155a 0x21dc6dfc12115ba 0x4845be81391032))) (q (q (w 0x48424c8dbe9baf 0x375c09c8ace9b7f 0x15d458d82291b66 0x36cc56787789b67) (w 0x15d458d82290272 0x1d7c43b8dbe959f 0x8bc567873f0e46 0x2b3e2ba813914f2)) (q (w 0x1d426d9c67910f9 0x366c5618687027a 0x445898d950eaa 0x23a408d83f51bbe) (w 0x1fc3a387430e3a 0x2b3c2ba813903ce 0x1cec53c8b1b0eb2 0x2b3c51288e994f2))))))) (q (q (q (q (q (q (w 0x281c34b4a258aea 0x96a34bc12107ea 0x1a5c090888902fa 0x28940908b7d00fe) (w 0x5f62ba8acf11d2 0x5f60be8b730ae9 0x211a2bac0711195 0x18ec1a880951636)) (q (w 0xb54423409582fa 0x273c3a782d59636 0x18ec53c817d0452 0x1fc5ab8a7c8d2f) (w 0x1e340a0813b03ce 0x8c453c874f0d2e 0x25409c817d0466 0x25656d80948d2f))) (q (q (w 0x2543a782d50f19 0x377431d8a7902fa 0x47435040958d2e 0x5f404a876e85ab) (w 0x5f61e580ba812b 0xb8c1928485118d 0x2ef42d1859f097a 0x28ba1e5c28f0ada)) (q (w 0x28043a2874d051e 0x21f22f9c6730be6 0x25da34bc67309c6 0x76c1d88745051e) (w 0x2543378a010e9a 0x1d5456f85f291d3 0x17ce04a84b911d2 0x23a6457807503c5)))) (q (q (q (w 0x92c07a85ad003d 0x1314474857513e6 0x21f431d835102ae 0xcfc45f875104da) (w 0x1d143378a010e9a 0x3d63ac81db0762 0x12f20abc33f1a5d 0xf2a125c26104ca)) (q (w 0x72c0ab842f1792 0xf2e112889682af 0xd722bac26d1a2d 0x254460f45ad992e) (w 0x4b4208840919ce 0x25463828622912f 0x232a470c3b111c1 0x5c0b148819102))) (q (q (w 0x9c54949778026 0x5940a98a018042 0x58a503c1cb1682 0x347c56b4a25804e) (w 0x1272470c5f111c2 0x1fd2517c25f04ca 0x29f60fd8abd17be 0x2a4e58d89c30eb1)) (q (w 0x72c0fd8abd168d 0x2b2404a8ac390be 0x2a4e5498b1b0ef2 0x125a567c12f174d) (w 0x2ff401744978216 0x4d40b0402f8762 0x2f1435086a30262 0x19cc4c641319742))))) (q (q (q (q (w 0xc341858cec826b 0x4d45494adf9002 0x2d2443e4135812a 0x2c6c09a87590ce6) (w 0x232a09ac0951526 0x17cc3a980f510fe 0x186c4c6887b03f6 0x3d604a81350cde)) (q (w 0x33aa255c4ab03c1 0x34442a384090442 0x24422f9c6330c6a 0x155449a86390822) (w 0x2a4e20482da931b 0x18d46888b418a86 0x23a25a3c60f0c66 0x8bc0f88025098a))) (q (q (w 0x2c0a5d3c1fb0452 0x4e455b4b038906 0x232c4dc887f156f 0x18e25dec02703f6) (w 0x3d25e4c4110abe 0x131443f4bbd977a 0x1322474c1e311d2 0x19bc43e84f3174e)) (q (w 0x13ce3fa8095026a 0x8845d3cd710f05 0x18d43198d110812 0x183416d4bfd8c1e) (w 0x2ff410c8024992f 0x4d43378bbd09e6 0x308c44044f3812a 0x4d4279888183f6)))) (q (q (q (w 0x1fa414284b489e7 0x1fa62ad81491792 0x2a2c2f9c60f0be5 0x30c25dec66f0fd2) (w 0x183c2554bfd8cde 0x26bc012887d03f6 0x2ff45ef87f50396 0x12ae3378351177a)) (q (w 0x3d404a813509e6 0x8540398b2089e7 0x76a2b0c5610a1e 0x13cc1d88c3183f6) (w 0xe12279c135012a 0x2f242a586350812 0x1582676c60f1a72 0x183c67686331a22))) (q (q (w 0x13cc07a866f1686 0x222a2b0c095026a 0x1d943b8826d0106 0x158407a80a3005e) (w 0x4d461884f3012a 0x1fa43ae402f812a 0xe1207ac9af038a 0x18cc68884090a8e)) (q (w 0x3d212cc60f04b2 0x9640128775177a 0x2541a88bc70cde 0x2ff401784f3026a) (w 0x9604a8135005e 0x16ca017c10b05a9 0x142c24940f58a32 0x966089825a826b)))))) (q (q (q (q (q (w 0x279216ac5551a71 0x331c1ad44f383f2 0xecc15b826711ee 0xa3419f89ef0ff2) (w 0x25e441d456193da 0x168c0a683170ac2 0x72c2b681f914e6 0x1de4428885f0eb2)) (q (w 0x9427880951636 0x26fc6d545618972 0x222e1fe8d088fd3 0x2e4c1a083c706ad) (w 0x2cc41198a070936 0x21d24bcc2e31576 0x54417189790c02 0x29cc59385a30b3e))) (q (q (w 0x217c0e5856d1a1a 0x1cdc3f1881910a2 0x2c6c04a84490ef2 0x7e445c45618ac2) (w 0x20ec1ce847892f3 0x231c598842d083e 0x45c0828bc51876 0x371c28f8221020e)) (q (w 0xc5c17188b90f2e 0x15b40fc85a30b3e 0x206442f87590396 0x2c6c3bc87370fc6) (w 0x18ec0128675012a 0x31c40f349af8ac2 0x4e45d5824f13cb 0x33041198a01140e)))) (q (q (q (w 0x167c2d182e31576 0x281a4f6c56d0396 0x96c29f82330306 0x54c017870304ba) (w 0x180425f86d1129a 0xb8c4f685c50bfe 0x72c2b685a30b3e 0x1cdc3f1881910be)) (q (w 0x12544d78b1b0ef2 0x14fe04a84490ac2 0x8a42b0c1f91169 0x22d658780ae8e07) (w 0x106a4d7c12f18d9 0x11d423c83c505ea 0x20ec37f839d0862 0x33c6ef89d30d1e))) (q (q (w 0x1cdc22483510196 0x15c420f81051032 0x25432186451696 0x72c12d82550eb2) (w 0x1b445af8dea85eb 0x41c1ae89d304e6 0x112406580cf1bbe 0x2c9c12d8255012a)) (q (w 0xbd42e386010396 0xbd640c87e30e6e 0x214411089790f2d 0x1d64381825505ea) (w 0x217c0e5863b0cea 0xbd60128b1b0ef2 0x7dc0a682b102bd 0x8a404180ab0122))))) (q (q (q (q (w 0x122c0108add160e 0xac60e58229049e 0x5244468cbb0965 0x20c11080ab0f2e) (w 0x123427088511032 0x9c3fc82b110a2 0x2eac127848b0042 0x1cdc11482310466)) (q (w 0x72c42c88190fc6 0x217c0e582f504b2 0xac629f8b1b0ef2 0xbd608e81cf04b5) (w 0x12ce5ad8b590ad5 0x14fe08980830155 0x1bfe2e382e71875 0x97206dc2eb01b5))) (q (q (w 0x25e60e782eb822e 0x94539ca790ead 0xa6c66b874c9687 0xca422f829f02ae) (w 0x146417186371876 0x12e42b6859f0b46 0x1d0c30780950892 0x8c434f86eb0396)) (q (w 0x55e3a3871d0466 0xf361a083ed0799 0x293c1ff80db06bd 0x1bfc5ba8641079a) (w 0x7da06dc6a50df6 0x4e40af814d013e 0x1d3406d807f03ce 0xf363a387430e3a)))) (q (q (q (w 0xfb41508a4f0b45 0x1fc4e988eb05ce 0x2409c802903ce 0x1dc0fb814d02be) (w 0x1d0c38e83cd067e 0x55c567873b016e 0x97434a86b9022e 0x8c404a84491b46)) (q (w 0x72c3a3871d0466 0x1cec1148cb910f6 0x55e2088a928013 0x157c1e6c0c105b5) (w 0x1cf452d81570c6e 0x25465c80090442 0xac42b0860f0452 0x29e439f40098452))) (q (q (w 0xca2004c009045e 0x21ee2cf85a305c6 0x5c38f81cb02c5 0x2d9c6f64b598026) (w 0x169416d8571078a 0x14642af854b0b3e 0x1d1c3a1871d0c6e 0x11ac22f8a4c96bf)) (q (w 0x2d7c0ab854b1a72 0x32c08389d30e9a 0x95412d873d019e 0x2540e58ddf1bba) (w 0xd72065c73b0c1e 0x29e406541578b92 0xa1a065c2b10012 0x153467c435d85fa)))))))) (q (q (q (q (q (q (q (w 0x2e4e2aa8cf496bf 0x34b240fc81f11d9 0xe6c1894bc78cca 0x30c63048d4e8627) (w 0x2ae2638c5e319a9 0x16fc6de4ab98032 0x225e33888969977 0x2f3a302c605199d)) (q (w 0x178c324426584ca 0x2f3e2ef8dd48c93 0x2632663c3071bdd 0x19c45a3498d8ce2) (w 0x17ce62f85f2968f 0x37b2009c0131401 0x88c6954a019bf2 0x26de2e189b698bf))) (q (q (w 0x181240fc609103d 0xc1c00946058a3e 0x281e1838a068027 0x26da62fc1b518bd) (w 0x164c06549b7867e 0x333e264873a8197 0x1cfc10c85930012 0x16b2004ca790196)) (q (w 0x2802065c2730a52 0x227a2d6c3ed07fe 0x2afc3a2489f834e 0x28066ae8d610eae) (w 0xae266ac3a31b49 0xe6c0ed402d805a 0x1d642df83ca83b7 0x30b45004cf58012)))) (q (q (q (w 0x358467a81db0e9e 0x17643ab81fb0c76 0x35f2004ca790012 0x164c158863b1382) (w 0x2b0c6d94a018012 0x28042c989c11692 0x1dca500c63b0012 0x28042c982b10bbe)) (q (w 0x22fc47086789587 0x2b0c3bc822512a2 0x18ec1a881fb1402 0x23862c982b10b7e) (w 0x176400489c110c5 0x1ddc47085930562 0x164c15885d911c2 0x8a4576884091c3))) (q (q (w 0x183c51b8db503b6 0x19bc571883092a3 0x7ec2e188e910fa 0x26d457687ee9403) (w 0x2afc4e782290396 0x4e44a88a0103b6 0x25460fd81cb03c2 0x2544500caeb0f61)) (q (w 0x942ef85e50bc2 0x254631d800911c2 0x8440d28ba51971 0x2b0e11488e10c1e) (w 0x30ec09c887716ad 0x168c4f682e3140e 0x11242b6824b0b3e 0x2dac1188233012a))))) (q (q (q (q (w 0x1c8c3d681cb0012 0x1a2243bc22f1586 0x14fc088815f027a 0x4e469d49ed8106) (w 0x7dc0a68a0782be 0x238465c81cb00ee 0xe6456c4ac38452 0x22325d2cbdf0fee)) (q (w 0x8cc041853f0222 0x72c0048b6b0462 0x2b3c35c849699eb 0x291467a448b8916) (w 0x1a7c375887b0c7e 0x122c01380211572 0x12e456187230f42 0x8cc118822f10ee))) (q (q (w 0x112400481cb0452 0x292c004448b812a 0x19ec360448b8916 0x8bc3d8860f174a) (w 0x242c983510452 0x215c31d8b1911c2 0x122c2ec89510bbe 0x177c5d28856892f)) (q (w 0x18ec00489511632 0x211235cc48b0bb2 0x176424b86b915da 0x72c00489510916) (w 0x125e0ed876c8917 0x178424b8ae30edd 0x2401281fb0b86 0x122c3bb848b11c2)))) (q (q (q (w 0x117c2358dc2892f 0x2d6c37f46b987c6 0x8a417a8abb0c8e 0x1d9c3b9856d1b56) (w 0x3134470860f0916 0x20c569811316fa 0x21de004853f0122 0x11240e7824d01b5)) (q (w 0x44c5be8c4d012a 0x1764004808315a6 0x145424940db8466 0x141c05f8d908a2b) (w 0x157c3b88519070a 0xfb40bb848d0c6e 0x2c2445782e707c6 0x1db403d833f13a6))) (q (q (w 0x59c0418ad30c1e 0x24ac3b241778ece 0x326413684370696 0x14642af8771070a) (w 0x3594283c63716c2 0x974110875d14b6 0x362c0bb837701b6 0x21dc04a848b0ece)) (q (w 0x44c5be8c4d0106 0x125c2ec853f0122 0x183c10882330012 0x23841148cb9016e) (w 0x5de1cc896e81b7 0x20c04985ad13a5 0x18dc2a585068b5b 0x1d74676876d0d72)))))) (q (q (q (q (q (w 0x96c0e285ad0c1e 0x2b4c04880db05ea 0x20c29f8c4d16fa 0x2404a848b0226) (w 0x21dc47084970bb2 0x141e575875e81b7 0x2606d80090916 0x44c5d5816d04b9)) (q (w 0x39e073888c81b7 0x1c520b6c5330939 0x335441b448b8d7a 0xa6c31545ad8eaa) (w 0x379c450867309de 0xe8e6ae8a370746 0x1d3c315c2251105 0xe8c34b8a790eb2))) (q (q (w 0x1784004863b0b5a 0xe8a35cc1fb1686 0x1ae40fd85ad152e 0x2d0c2f080090c76) (w 0x5c26043a394e6 0x23945fa40198032 0xe8c45d874a8983 0x154c48843a394f2)) (q (w 0x7ec0fc87568b5b 0x34fc1b643a38746 0x1af60e482ea8d73 0x18da43bc60f16c1) (w 0x101c6b748e18c1e 0x361c0048d7e91cb 0x26d441449518c76 0x25be01287eb0ed6)))) (q (q (q (w 0x20b44128527093d 0x29f442a4a378012 0x177c51b88290eea 0x25be56d896f0b82) (w 0xe8c4b786971591 0x208c62b882c92df 0x29f64b78025146f 0x9b42e189bb06b5)) (q (w 0x26ec31587ee9377 0x26ec315883e9377 0x1fe44e288468c57 0x28dc1d1862b0ef2) (w 0xdf2315c96f14fa 0x1ac21a1c3c70686 0x44c057496f8a66 0x18ae62d862a9377))) (q (q (w 0x1e2251bcc5113e5 0x1dac0fd88b91bb6 0x29f63158ac51636 0x13f4561c4850979) (w 0x2b6e30c8d3e959f 0x227253ecc5b14f9 0x242469f8b438c32 0x134c33c85a90afe)) (q (w 0x235626f848d11aa 0xa6c60280711179 0x153c2574b5b868a 0x217c1898d78974b) (w 0xc4e31d8009004a 0x29f41898c5b1059 0xa3c0fd81ee8627 0x109c31d8d790ff2))))) (q (q (q (q (w 0x285c42f41ef9076 0xd8c51c85d6980b 0x2d0c5af42838506 0x235460282831212) (w 0x216424684df108e 0xa643fc812103de 0x20b4423883b084e 0x366431d8d79004a)) (q (w 0x29f418988470c56 0xe545ad41ef8746 0x18ec6be8025105a 0x18645af8d628507) (w 0x17ac2eb86790c2e 0x2f7c4168395068a 0x18ec14184df091a 0x95a141c7790ff2))) (q (q (w 0x8bc42381210432 0xe8c0f782830f62 0x7be53e83130c56 0x218a098c1310b9d) (w 0x31840fb42839636 0x12f40a6863f0627 0x8a4147847f18e2 0x1a7c375832c86c7)) (q (w 0x18ec58c83628c57 0x44c6f943639072 0xd8c46ac3a30cf3 0x7bc3fb8863109e) (w 0x8cc31582a686c7 0x9ac1524a7d8462 0x9740e58a7c854b 0x44c01382a51742)))) (q (q (q (w 0xe8c22488150e6a 0x2eac1d142a5844a 0xde4241813094fb 0x8c411985f70d12) (w 0x15e40ef87168263 0xde409886410002 0x10c38989bb06f6 0x1cd43f08ba1160e)) (q (w 0xe8c10085f7102a 0x4c611282310466 0xa920efc1130745 0x18ec58c80270262) (w 0x89453e83a31072 0x218c1b188d5109e 0x7bc3bb81ef0fee 0xa9647289f88263))) (q (q (w 0x2f7c41589290722 0xe8c409879514b6 0x7bc43183770fee 0xde65ef83a286c7) (w 0x27243ca86dd0549 0xe4453e81df10ba 0x215c1bc882b1252 0x213c431822506c6)) (q (w 0xddc0f787f70eee 0x27e2098c2290262 0x4c433c41df87c6 0x4c60f788630746) (w 0x1a02152c39113f1 0x8bc43183a30436 0x4c60f781310f62 0x218c0988c571089))))))) (q (q (q (q (q (q (w 0x2e7c056413183de 0x20ac5ef8776815b 0x7bc1b1c7f70746 0x6f445383a286f3) (w 0x1c5e04689d486f7 0xdea39ac6171479 0x1c5c3ca8863044a 0x2112098c1ef0262)) (q (w 0x4c41bc437b9672 0x1ba2098c1ef0eee 0x218a0f7c5390a4a 0xf9c0f7437991aa) (w 0xbb41e38d668fc3 0x12da46ac93f1456 0x19bc1dd49bb8a9e 0x52c4748b2d1142))) (q (q (w 0x26e4465807111a6 0x23a662d80a303f6 0x29f62138121142d 0x943b58b331051) (w 0x154c4eb4b2d92a2 0x2cce305860d0c72 0x20a2440c8811659 0x1faa596c951004a)) (q (w 0x1fb631d87ed004a 0x944108a7d1045 0x208a4a8c951165a 0x1e4253ecd7b004a) (w 0x30bc4404b43837a 0x96c6c68d1896b7 0x30165ad8b9f8226 0x31463b68af90edd)))) (q (q (q (w 0x17bc55983671195 0x1e32630c66d03f6 0x96c0de8c611b1a 0x2d6c6028c510226) (w 0xe8c47487b11102 0x275a440cac50262 0x344431984090a8e 0x19bc60d84ab0c6a)) (q (w 0x12ac62d89508957 0x316c3f644ab9866 0x1dd2255c60f0956 0x1dbc2138765142e) (w 0x316c3b547ed8eda 0x12ac3b685e1004a 0x2cb45de8dd08957 0x30cc5cf8bfd185e))) (q (q (w 0x182c30686b891d3 0x30bc3b546b98ba6 0x17863b685e1004a 0x17843b781210fd9) (w 0x12ac3d88c3311d2 0x2b1409883a31102 0x1fac00487f48957 0x76e0fd81da8bc3)) (q (w 0x208a3f6c4ab0262 0x2ba400481cb15da 0x23460b45e18bc2 0x1784440c395068a) (w 0xe8c2558ac50fda 0x2546611884091d3 0x4846118b4304b5 0x183c67285df12a2))))) (q (q (q (q (w 0x2094468878892a3 0x25440124ae9804e 0x25463078ce515d2 0x942ef8c230fe5) (w 0x2e444114ae98fd6 0x25443d88ae917be 0x2b1409883a315d2 0x23223f6c7ed11d2)) (q (w 0x12ac3f6895183f6 0x1fb609888e90cda 0x1dd42ef8c230ee5 0x1daa474c009004a) (w 0x4c425588e91102 0x2b142f047ed8fda 0xe8c09884ab03b6 0x76e3f681311866))) (q (q (w 0x7ec62585f10535 0x1fb40ed85e1872a 0x17843b541db8956 0x1fb409881db11d2) (w 0xd9c31a41db8956 0x225c42e436783c6 0x20ac00480950957 0xa1a2f0c1db0262)) (q (w 0x17542f8c373141a 0x27bc42b84d3011a 0x18dc49e885d09f2 0x1fdc14c8839112e) (w 0x2c642f0840f109e 0x4c4307863b03b6 0xe8c525885c8fdb 0x1ec411781db0eee)))) (q (q (q (w 0x4c40ed88970fda 0x76c50b87f68fdb 0x200a440c3a30242 0x16dc52d893d847e) (w 0x327c22b8565062e 0x109c3fb885709ea 0xb3c2aa87690dba 0x9c30d88d10f2a)) (q (w 0x109c440885d109e 0x1fdc31d8b190bc2 0x4c41d181211072 0x76c3bb87ed108a) (w 0x17846c687b08bc3 0x17860ed87ed108a 0x103c43b889f0c6d 0x225c42e84971056))) (q (q (w 0x76c098860f0bc2 0x109c6c28db08fdb 0x183c3f688450242 0xe8c41c863b0262) (w 0x261a3f6c5e103b6 0x21743f687b1045e 0x22060ed8131112e 0x79c46683690d71)) (q (w 0x1e542ad814916c2 0x125c415840f1102 0x17840ed889710ba 0x363442243698262) (w 0x1fb43d881db06d2 0x24a420782a486d3 0x9c46842a59056 0x217400482a4892f)))))) (q (q (q (q (q (w 0xda41bb81db112e 0x76c1b142a58262 0x1b7414d807c86c7 0x34e410a867b00e6) (w 0x365c3b4854b02e6 0x23443ca8a010c1e 0xd8c3bb87f7004e 0x4c40ed8369054a)) (q (w 0x76c427863b0746 0x36c439a87688bc3 0x178450083450c1e 0xda4098863b06c6) (w 0x4c60ed82a50746 0x18ec01288831af5 0x20b46bc802483b7 0x23a43b540258c76))) (q (q (w 0xd8e31d8a7c854b 0x279a1b4c1c50ee9 0x17860fd887f0356 0x2c720edc22503b5) (w 0x76c4108ca700e2 0x21fc2f08159157a 0x17dc09881fb1196 0x17840ac4025804a)) (q (w 0x232c55e81db90fe 0x17544fc46b983f6 0x1ae635c81308fdb 0x220635c81fb1421) (w 0x4c431d80250756 0xe7c31d8880804b 0xb6a012c131004a 0x22061b6827d84fa)))) (q (q (q (w 0x5646118aef1659 0x2b14465887f0bc2 0x1ae41b182a503f6 0x18b2012c3a3004a) (w 0x7ec4f142a583f6 0x2762012c131004a 0x4c401283ab03f6 0x27fa141c283004b)) (q (w 0xa0c41543638522 0xcfc65e4283804a 0x9465b88628bc3 0x296c4728cfc8c5b) (w 0x94114822f0f62 0x1e541bc8131074a 0x213c14180250c5a 0x23447d4379804a))) (q (q (w 0x4c414183a50c5b 0x3154422437986f2 0x894012886306f2 0xdc21bcc02510c6) (w 0x107c66b46b9811a 0xa5c44b88451162 0x2541de85df10ae 0x4c41d180a3112e)) (q (w 0x20ac004885d06f2 0x2b6442b487f804a 0x220e31d85df1632 0xde441580090955) (w 0x220c04a44ab804a 0x9441581310956 0x254c1ba44ab90fe 0xe94207887f8ba6))))) (q (q (q (q (w 0x103c3f688a89107 0xde42558883074a 0x61a441c131004a 0x211442e83a30442) (w 0xdd466f4187804a 0x1e5455884130ed2 0x9431d867b030e 0x1dda0c3c3790956)) (q (w 0xe8c08980251392 0x2343de43758442 0xf8c45548979072 0x20e46c687b1059e) (w 0x12ac30d81310726 0xde42c983a30226 0x21fc6cb42cf804a 0x2934455883890ff))) (q (q (w 0xc3e422863b061e 0xc3c3d88af9112d 0xb3c43f83e30ed2 0x18ec0c383750f2a) (w 0x44c1bc84ab0262 0x4c601288450746 0x61e22b82d70655 0x265a098c8830261)) (q (w 0x7e426042cf83f2 0x29e404a874a861f 0x2fd21bac1310bb2 0x2c8c39d430f861e) (w 0x263439f873d0747 0xdd40048755168e 0x18e2187ca79061e 0xfac5d643758b5a)))) (q (q (q (w 0x130630582da8957 0xc3c2d6ca790e95 0x21fe13f89ba861f 0x952441c2250eb1) (w 0x2bac60e48978e06 0x20da44fc6710be6 0x117c4e983591266 0x17cc47083e308d6)) (q (w 0x14fc3d7892d0122 0x2410c82210106 0x176404a889f092a 0x88c49145f38262) (w 0x36aa466cdf1113f 0x107451c48e5927a 0x23940c548e98ba2 0x52419a84eb11d2))) (q (q (w 0x1e5c04887f90a06 0x88429f8bdf0f66 0x25431d8219044a 0x4c42ec85f30562) (w 0x62c11287788317 0x185c671418b8be6 0x1284639849c8be7 0x325a255c4ab04ca)) (q (w 0xe6445148e58c16 0x5644f684e51076 0x174c0b881f7029a 0x84c10786ff0ba2) (w 0x8a41198231049a 0x2445698b7d012a 0x1e5c40c82b10a7e 0x2b7410c87b30442))))))))) (q (q (q (q (q (q (q (q (w 0x21440418b570226 0x1de45ef87f90316 0x83e11281310bb2 0x190c3228da10965) (w 0x17644cf827316ae 0x2ecc24f42b18262 0xac42e285ff0c02 0x5740db899f04e6)) (q (w 0x884158c00904b6 0x20c56981130162 0x62c11288511032 0x12cc69d820e8967) (w 0x27a2107c2250ef2 0x12cc09c8229049a 0x2441128779041e 0x8a4370420f8a7e))) (q (q (w 0xac2259c20f03ce 0x44c0588221044a 0x205a158c08315a6 0x62431b80c10822) (w 0x8a42598cb90422 0x20443c987750562 0x243078b47109a 0x62c09885d9012a)) (q (w 0x33a20c5c20f0442 0x24d45e4860b0c1a 0x2a2c158c7af0ce2 0x24107818b0432) (w 0x62e09885d9012a 0x34c06b82ef0069 0x32e435080b70d36 0x95c56e82290466)))) (q (q (q (w 0x2e845e281130106 0x24d439988110eea 0x176404a800902f6 0x83e307818b0262) (w 0x19c43c989c90ee9 0x2dc06b83e30c6a 0x20c12b82291972 0x176404a80090226)) (q (w 0x83c307818b0262 0xbbe2a68632841f 0x1d7a158caeb0561 0x44c575825d1b96) (w 0x254004820f0562 0x83e0c581310bb2 0xfb405dc0bb01a5 0x1a9435a8bf9006a))) (q (q (w 0x35a069c69f0d32 0x5f61ff82e702fa 0x5f44e48add01a5 0x2c402b86a50d6a) (w 0x2c6c40c823104ba 0x95c1198b7d041e 0x1de40c581130106 0x1282069c20f1636)) (q (w 0x804069417d84ca 0x2cdc2fb881881a7 0x12ce099875e8563 0x34c1178b1b0f65) (w 0x34e0c58681041e 0x2a042fc82e90d15 0x2f2c31286291466 0x83e334891c8317))))) (q (q (q (q (w 0xff4300c5330c51 0x1a665e58c9b118e 0x1b2a370c19504b9 0x32f20c5c23b0316) (w 0x84a365c3cb0b8e 0x35c1e580b70bea 0x1bfe11480830802 0x231a451c51317fd)) (q (w 0x3292395c7d70e56 0x44c37f47d7899a 0x177452246ff844a 0x248e57087b091d3) (w 0x110c27782d90b19 0x300c08084c70776 0x196c32c887d11ae 0x131e0fd81f113e6))) (q (q (w 0x3052491c6ff1245 0x19ac32d8659087e 0x168c02c8b7e9253 0xddc21d865f0aca) (w 0x13c0488cf6927b 0x196c20f843f1316 0x119c22f84b2930f 0x21413c44b386a2)) (q (w 0x187c29380b11362 0x167c18f8059064a 0x12cc32f85650b46 0x179c49e87a7130e) (w 0x1ab449487af039e 0x14408e86c90da6 0x248c05189710476 0x1e84391822901a6)))) (q (q (q (w 0x179c3d740858dfe 0x1fc4ea8c6e8477 0x8ec12688cd0156 0x19ac32f87af0aca) (w 0x262c3d3891d0876 0x8a407180ed01e2 0x8ee49186ff0c36 0x65418fc225114d)) (q (w 0x62a042c23b010a 0x2f820c5c3f301a6 0x2ce40ca818b01e2 0x2143d482250242) (w 0x2002042c6ff0f42 0x8ee184818b948a 0x212259c99d0ed9 0x2b843da408595c2))) (q (q (w 0x21637f808501a6 0x10ec2e9891b1a0d 0x187e40185b88bcf 0x214356c5f50795) (w 0x1b260828132810b 0x262a37fc8010e55 0x9ba391c0ed01e2 0x18543d9426f81c6)) (q (w 0x2d04618472b8c12 0x20ec41b8d110c66 0x246e3958cf3123a 0x3444220858105b5) (w 0x198c491c65b0cb2 0x291c63a493d908e 0x198c6188d110c66 0x1cac41d87a7130f)))))) (q (q (q (q (q (w 0x12ec3708970931b 0x206439b812116ae 0x261c06980850ef2 0x2143958229127a) (w 0x344467446e18106 0x196c32c84410b02 0x1b8439587b30cc6 0x1b860428229131a)) (q (w 0x20c49ec3f501ad 0x2dc4218121130f 0x1b8442f87af1972 0x1b8611480851236) (w 0x18d4108850f1525 0x20ec3328d110c66 0x26365d587788a1f 0x26324cbc99d0ef1))) (q (q (w 0x8a4287891d0cca 0x16624ddc0850e56 0x2c1ad85c70b92 0x10d422b8a171126) (w 0x1bec59580b115a6 0x4844cb45998d4a 0x1dba4ecc085108e 0x2dc4c389e3933a)) (q (w 0x261e4ec82291972 0x25c44f3c199140d 0x944402872d0ede 0x261c085811d0242) (w 0x8a406989d91972 0xaa085c6e11376 0x10d40b78a170002 0x1a540588b2b0b32)))) (q (q (q (w 0x1afc35286fb0d1a 0x247c32740018086 0x8a408587b30f4e 0xae37080850e56) (w 0x20ec423820f10c5 0x9c4d789828217 0x1bac3bc887b111a 0x474128802f0d3e)) (q (w 0x1f8c40c8737132e 0x197c2b2891d19e6 0x21441d88470876 0x105c00f402f8452) (w 0xd44051811d8256 0x8b40178449010a 0xbe01582010456 0x160c041897f0bcd))) (q (q (w 0x217c21d8cf30cba 0x8a41a880a3023a 0x26341008113010a 0xac042883b005e) (w 0x4ec0a88168805f 0x5a60a1815e823b 0x247c5b489231085 0x344452f841482df)) (q (w 0x39c29f420f923e 0x1dd40418b5701ae 0xd4410786631022 0x7c1f180d300aa) (w 0x2141a880a30256 0x34c02a891f0402 0x5ba00fc2290456 0x34c02a801f0242))))) (q (q (q (q (w 0x39c49e401f8452 0x4844ee80ab039e 0x26743b389e30106 0x8a40698055123e) (w 0x10561a08358841f 0x8ac00f8113041d 0x18c200fc02f0056 0x235c43e845b0b4e)) (q (w 0x198c32c865b098e 0x154c20889028057 0x83e3318ca305b6 0x160410788b11061) (w 0x198c32d8659083e 0x12ca107c0d300aa 0x7c10788370226 0x14fa00fc229005e))) (q (q (w 0x218c11489f30122 0x244698402f810a 0xdfa259c98b041f 0x196420f8583041e) (w 0x24a467980470cb6 0x83e5718846808f 0x177419f8229008e 0x1a22023c08510be)) (q (w 0x7447582790e1a 0x2d5c35086c517be 0x20c08985dd067e 0x1f8c40c87370ef2) (w 0xb74116822b010a 0x184439582350a7e 0x21402385f50c26 0x72c053899c808f)))) (q (q (q (w 0x2440fb8779029a 0x8a401780470a7e 0x2bd2017c01f010a 0x7dc42e86631202) (w 0x107c1bf404793e6 0x2404015865b1aaa 0xddc1a880a30cc6 0xae0698055067e)) (q (w 0x24401589cf10b9 0x34c02a8229008e 0x18cc2848ce68057 0x2ce44228ca31a22) (w 0x1544e789ab0cb2 0x11e015822901a6 0x26ac023866506f5 0xae114802b139e))) (q (q (w 0x11e28981a90b19 0x1dc2053c50905b5 0x18ca0d4c75d0292 0x1964053cd11014e) (w 0x15433282291946 0x297c053427981a6 0x2da2053c6590c6a 0x210a1bdc33f15c6)) (q (w 0x161c25944c79162 0x196420f84c71202 0x8a413c837b0cb6 0x29a13cc0d300aa) (w 0x12ce06980550cca 0x12cc0898ae313c5 0xcfc114802b04f2 0x9e657a81f68057))))))) (q (q (q (q (q (q (w 0x7e00f802b005d 0x27143fc839f1141 0x8a40858b490ef2 0xae04288631076) (w 0xac017c2190e55 0x22c2015c01f010a 0x247432d8847083e 0x211a085c0850452)) (q (w 0x12ce20f843b1162 0xcf42eb84cb071d 0x1fe42d182a106b6 0x246c335858d02ee) (w 0x2b441d865f0aca 0x20ec21d80ab0122 0x5de4bf8daa815b 0x19f4259865f0b06))) (q (q (w 0x93c1268779015a 0x5c40b980830bca 0x8643d982290422 0xac08582210f2e) (w 0xbc00f80851076 0xaea015c085003e 0x131432f865908ca 0x1fe42eb84cd099e)) (q (w 0x7dc3bc81a517be 0x84c133801b00f6 0x23ac05880910422 0x864041853f0f66) (w 0x83c042824f0452 0xac00f8085067e 0xae00f8085005e 0x247c28782190f4d)))) (q (q (q (w 0xb2c21a402f80aa 0x2b8a056cb2b012e 0x13441c7810b867a 0x197c055858d0122) (w 0x1e4c20f8a5b124e 0x5bc11080831162 0x34c02a80a70cc6 0x82c5a8835a82df)) (q (w 0x241c0af883f027a 0x25c43f78dab0332 0x2b745ab898f0122 0x20c3c680ab04de) (w 0x1cb4402876f0442 0xbc02a824f049a 0x6960698229010a 0x36ac266810b0bad))) (q (q (w 0x107c048865f03ee 0x69404188b10156 0xac02a824f02de 0x696114801f01a6) (w 0x22c405584bb0159 0x93c0d287a90106 0xac0698085005e 0x7c10c8229003e)) (q (w 0x1fa43eb81f6815b 0x197c03b807b034b 0x22c43d3841f1972 0x15405688310432) (w 0x21400f802b005e 0x29a017c0d30452 0x159453440ad8cc2 0x1162107c5a308ae))))) (q (q (q (q (w 0x203c31a42cb864e 0xaf43f744658cca 0x1fa42628bdf099e 0x6c6a58ca50ede) (w 0x2c4048807b04ce 0x20c29f8cb911d6 0x28c23283bd0f52 0xddc069805506a2)) (q (w 0x8a40568ae30432 0x34c02a801f049e 0x7e015802f067e 0xae04183f513a5) (w 0xbe48285591211 0x18cc2048a6319b9 0x18ca056c6351a22 0x34c042886700aa))) (q (q (w 0x150c43042bd803e 0x1dec2048cdd133a 0x44c15e86351a22 0x15405687b50432) (w 0x34c04288670452 0x15c44640ad803e 0x207412e89a50162 0x8ac090801f01a6)) (q (w 0x27243cc43bd845a 0x1dec4ce88610aaa 0x219c09082bd08cb 0x7c0568849010a) (w 0x1b043da821901a6 0x1541a88229015a 0x34c00f808510ce 0x2dc45d5877a815b)))) (q (q (q (w 0x7c069808510ce 0xef43da42bd815a 0x20c49e80b71972 0x219c11482bd0242) (w 0xaf600f80d3010a 0x33743da8a590f31 0x102420882190442 0x24aa1dec6371092)) (q (w 0x2446d58359067a 0x24ec4e287fb0156 0x86404187b51972 0xf8c127883d0ef6) (w 0xaf41de84490c6e 0x7c042886700aa 0x277a1dec0d30452 0x167c1398329033a))) (q (q (w 0x14464c8d050b4a 0x2fc055804f01da 0x214c224886119ba 0x365c2aa855f02e2) (w 0x32e41088a6316c2 0x20c11087b50f32 0x207439c82290432 0xef4317851900aa)) (q (w 0x21400f8867015a 0xaf4127824d01a6 0x274a05fc229139e 0x119415ec63707c6) (w 0x34c042886700aa 0x20c08980bf003e 0x16941058012877b 0x14642ad88530ef6)))))) (q (q (q (q (q (w 0x23ac173879916e2 0x88457182bd0162 0x219439180ad0106 0x21400f886700aa) (w 0x93405f833f01a6 0x8a44e783bd049e 0x2166248132803f 0x16ca056c95b0265)) (q (w 0x7c205fc54f09d6 0x91c0ac420b8482 0x16f2126c9f303ea 0x150c426424f856a) (w 0x95a15aca1d129e 0x1fe21dec113003e 0x7ec1264465935a 0x1e0c2af8ba6849b))) (q (q (w 0x12ee2008c068967 0xeea223c3d7088d 0xeee43e88d709de 0x1e4a262c66311e5) (w 0x131e5528b010a86 0x1fa2265c0e11119 0x90433586590b06 0x134603989d4899f)) (q (w 0x2e4c2728333009d 0x25043fc80fd102e 0x9042c18bf314da 0x211c12d81b102ee) (w 0x1de4589885f099e 0x1e5c12089270426 0x1b2c08980830442 0x1eca0bbc3bd003e)))) (q (q (q (w 0x5dc11283338432 0x1b2c1994177877a 0x5de1de81770c2a 0x198c1bd816f106d) (w 0x34c02a8241014e 0x20b7c3bd02ee 0x96c17a80e10376 0x1c7c1fa89d30156)) (q (w 0x2e04041876f0ece 0x80400f816f1626 0x15412080a70cca 0x6089817701a6) (w 0x7c3d78b130ebd 0x131408983bd0432 0x2a2c069817700aa 0x1dea000c3bd0002))) (q (q (w 0x7c49a88611626 0x8843cc89190226 0x41de822510ce 0x132c29f416f81a6) (w 0xfd40698001103a 0x6dc4308555057a 0x96c3bd8b131bbe 0x24643cc816f1092)) (q (w 0x894041822110ce 0xef400f80d30226 0x8643da401f8002 0x34c00083bd003e) (w 0x7e3048c868003 0x34e36f85fb1109 0x23d20b7ccff1a29 0x18ec2a6801f19e2))))) (q (q (q (q (w 0x280c50b41779a7a 0xbd669f8ba4857b 0xcce048841f0705 0x2eea1bdc0010ed5) (w 0xe4c14d4383811a 0x132e2af8d58877b 0x381a267c5271049 0x34042bd450f8a92)) (q (w 0x38c53a4513861a 0x15262ee89fc8a7f 0x28f22bdcdf70f89 0x31dc3c745998692) (w 0x8743cd45a79936 0x179e46687cd0efe 0xda2317c80b0cbd 0x182431b464f837a))) (q (q (w 0x1dfc0a187608d13 0x14d44ba46bf8f8a 0x319c4b786228d83 0x1b2e2fb82250d7a) (w 0x1264078805f12e1 0x2df450a8aa708b2 0xfec5158b39032a 0x18ca24cc121044a)) (q (w 0x7040b446e19522 0x1c3603985f282d3 0x30621cac3950531 0xeac4c843af875e) (w 0x20bc000875a8e47 0x29e43a0472b8262 0x1fa60fd81da8faf 0x356a407c4ed11dd)))) (q (q (q (w 0x46c59748318872 0x95c0838a7a90f7 0x2b0a442cc6704aa 0x2bc465145678ace) (w 0x2b3c5da48319062 0x2286311862505da 0x111a466c60f1b2d 0x165c46a48f581ee)) (q (w 0x287c3218255127e 0x165e2fb81310bb2 0x165a46ac6170bad 0x1bba480c22f0436) (w 0x20c53846ef8da6 0x17e46d649058802 0x14bc11386289233 0x247630b8ada9237))) (q (q (w 0xe7c3e08d5f122d 0x8a46c489c50f72 0x1d8403889f311a6 0x7ec4658c5b0f7e) (w 0x19b453c87410bee 0x316c3df48d38cce 0x32144698cb0922f 0x234e65787c91966)) (q (w 0x21f2482c21f1209 0x1a5c0ed491f91a6 0x26520edc7c903f6 0x1d040ed87c300fe) (w 0x1a5e4698761110e 0x1f2443e84e30549 0x29e41dd42a591a6 0x1a5c15288d30f92)))))))) (q (q (q (q (q (q (q (w 0x13bc48f41db83b6 0x76e0ed87b90f92 0xaea152c4ef10f9 0xcac228406980d2) (w 0x5dc46242bb8dda 0x76c465417789d2 0xeee2c18a1a83b7 0x1ee2228c4010c41)) (q (w 0x198446b469784da 0x15bc0a984c2910f 0x15be551877e8987 0x6144638a7b05d5) (w 0x2492175cc6318ce 0x13bc48548d38c12 0x5bc30587689217 0xfec48d412d825a))) (q (q (w 0x4ec0a0887482df 0x50661e849e8277 0x295a48fcd530979 0x93a2f4c4a30bd2) (w 0x93e1b783730566 0x8422c805f02c9 0x60c4d9411f823e 0x1341be417f82fe)) (q (w 0x1fcc6078752809b 0xe941d48267065a 0x1b441b783730dda 0x4e44ba85330692) (w 0x112440687dd03ce 0x1af4633808d1936 0x205a491c84b044a 0x17f43d682570452)))) (q (q (q (w 0xf8c20684070c4a 0x1d4a491c2251246 0x210412b84991a6e 0x248e112899d1246) (w 0xd446380e901b1 0x97412b8145032a 0x14cc374869d0d7a 0x10041e586290b8a)) (q (w 0x1f743988923104e 0x319c64d817b101a 0x225a074c2251096 0x1f743988699036e) (w 0x209a34cc225101a 0x45c08386991a6e 0x3a408987531096 0x14d40a1897481d3))) (q (q (w 0x89407487910d33 0x1f8431140e99096 0x3a442c47318c4a 0x1f8607487728fbb) (w 0x4406cdbb0ea5 0x12646fa484b8f8e 0x22bc28a87188933 0x52410c83490f5a)) (q (w 0x21544f88791133a 0x1dcc452811b0cc6 0x225e3e3884b104e 0x248e42c84991019) (w 0x1f1a44bc7c7112e 0x150c42a49239246 0x102c11482db1626 0x18cc31a8d11014e))))) (q (q (q (q (w 0x441381210ee6 0x36ec476885b0ea6 0x1f1c42d88971246 0x1f41de87bc814f) (w 0x12b46cb814a80fb 0x183c0f388ab07c6 0x1f441a8d8d0f5a 0x254413808d0692)) (q (w 0x176453c87530242 0x18ec2248ac910ae 0x216204ac7c7014e 0x29e43a980950932) (w 0x103c3ee40958f8e 0x17c447040a786de 0x2bac42c87ad081e 0x209c05383a501d2))) (q (q (w 0x25442087730002 0x209c1a4808d10b6 0x29e3e3880d0002 0xe940de86ab0fe5) (w 0x103c4ea836f0f22 0x1dcc1a480951082 0x4413808d014e 0x2722074c7c7101a)) (q (w 0x1e4411183bd8226 0x4413808d13aa 0x3a442c87730f8e 0x34fa053c80d014e) (w 0x35441b78371080e 0x6b452a837281d3 0x7dc69f82db02b2 0x8a433580911946)))) (q (q (q (w 0x95c42a80af0362 0x44c5d5802704ba 0xea41d287530fe6 0x1dcc1128d5101d2) (w 0x254420808d0692 0x3a642c87c7014e 0x18c42a3883105b5 0x19943048bc7003e)) (q (w 0x25442080e9081e 0x182431a40e9814e 0x254420840f0cca 0x1f8442c4095814e) (w 0x2563e380e9012a 0x25604a884b104d 0x15a2053c0911305 0x42422940e98c36))) (q (q (w 0x5661cf85ee8213 0xe7e200821f1455 0x5022b4c21d0f45 0x1ada355c5350286) (w 0x14bc54646b78382 0x17ec1f386208ea7 0x1dce275893087cf 0x131a3c8c6631205)) (q (w 0xfd408447a38816 0x1eb61f988f88213 0x15a23dec6611999 0x288c10845698bfa) (w 0x15f23e3c6150cb2 0x4e4568448b8916 0x1f86000830e8fbb 0x360a3f9c5270b39)))))) (q (q (q (q (q (w 0x1052406c149091e 0x15042d943eb87d6 0x20c61f9886e904f 0x13da41ac8bf0129) (w 0x138c04a44f78972 0x137626e809489c7 0x13c214dc4b90535 0x12e414e44f18972)) (q (w 0x12362468094853b 0x124a248c4910129 0x133404a44938972 0x160e2c18094899b) (w 0x252269c4d30129 0x136404a44d789ae 0x136e26d809489b3 0x2522c6c4b90b19))) (q (q (w 0x138404a44e589ca 0x139e273809489c3 0x25227ac4b909e9 0x15fc04a44df89be) (w 0x16262c480948aff 0x2522c2c5850129 0x23fc04a4297852e 0x212e4b180949083)) (q (w 0x25242aca410129 0x2c5c04a48579506 0x216e4c4809490b3 0x252437cb1f0129) (w 0x28a404a489795b2 0x23fe57f8094917f 0x252491c9810129 0x320404a4925938e)))) (q (q (q (w 0x24d664180949253 0x25249dcabf0129 0x255404a49099212 0x253e5378094927b) (w 0x2520d1c4b90345 0x24ac04a45038a06 0x1b7636e80949257 0x2520f4c1e90129)) (q (w 0x286404a49559ada 0x7660ec809492b7 0x2524b1ca490129 0x2c2404a43a18742) (w 0x25d654b809492df 0x2524c0cad70129 0x12e46d54907920e 0xd861b08094930f))) (q (q (w 0x4d24c4cd930129 0x2a2404a41358972 0x25764ae80949317 0x9e2017c02f0129) (w 0x12e412642798972 0x263625c8af2849b 0x15ea26ac4d50129 0x12e43f4457b8972)) (q (w 0x26466ec80948fd3 0x2524cbca950129 0x12e402340958776 0xeee25c8514808f) (w 0x4c203ec4b900f9 0x171c31044b98bb2 0x14561f985271062 0x167a189cd690625))))) (q (q (q (q (w 0x8a465c48318382 0xe4c1c349a5816e 0x10ac5a584529357 0x5600a8946935f) (w 0x21d2267c4cf1051 0x28324a3cd0d07d6 0x13b425749bb811a 0x7f441a49c784fe)) (q (w 0x273e14689ea83fb 0x1be32c806f1015 0x2766116810704ad 0x2102440cde11101) (w 0x8844fb49df8726 0x160c32b49e38226 0x27b60898dc693d7 0x27ce3b78a790e9e))) (q (q (w 0x2d24fbc11314ed 0x369c5f840b5872e 0x1d3a4fec15f029a 0x208c00089ff94f2) (w 0x280e24685d69403 0x281e12d8b7904a9 0x28361b88267111d 0xba413b87070a79)) (q (w 0x2c4c1b0888f1292 0x152c52d88e10452 0x2382383c35109f6 0x1c1c6f088cd1a3a) (w 0x4e45c28a0d003a 0x23445283490226 0x27cc3c6876f0bca 0x1d3c4238a01053e)))) (q (q (q (w 0x2eac5b8470794f2 0x182c319821915d6 0x104c6f0840b1ae6 0x183413e48cd908e) (w 0x128423e896f0bae 0x23341b9826711ee 0x79c09c8b850692 0x27cc3b7874f011a)) (q (w 0x1c1c3d488471402 0x1f41b0470794f2 0x1f62aa84c50c6e 0x1f4306860f0185) (w 0x34640a681f701f6 0x27c47389b302c2 0x5241a48c170782 0x1e342f281e70272))) (q (q (w 0x1fbc013884713e6 0x4411876f0e0e 0x208c0468a790e9e 0x1f0c53c874f0002) (w 0x13160a18a9c80fb 0x18cc6b9840b1401 0x21240bd88d31a26 0x4c44de884711da)) (q (w 0x1c1e03e88450f86 0x210c38384c50f19 0x26f46f383b70fde 0x1f0c000874f0262) (w 0x208c3b7807d108a 0x25443de43b7907e 0x18cc6f0840b0a12 0x211c42488ed11a6))))))) (q (q (w 0x1f0c09889bd076e 0x208a1dbc07d108a 0xedc67280010706 0x4c44de884711da) (w 0xe0e03e88450f86 0x25d44118b3f0fdd 0x1d3c0ff83af1216 0x1dbc3c681430706)) (w 0x212441f83b719ca 0x4c44de884711da 0xe0e03e88450f86 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(2,1842008533760000004),(4,69826572361793),(9,237708971094752496350132379657),(10,3173137236947160457220),(12,64878099054599),(14,22542136057861),(15,1148557009375502556),(18,136897721466945),(20,9740205143287027277828),(21,53332153114649),(22,534852968530387177594783252633),(23,77380587633865029775368294),(27,13221625997),(28,66498742336049359281422377),(33,14942214005766452543494),(35,131957435752551),(36,8892253976570780434572),(38,19608181976366106143532830172054077444),(39,11678236816),(42,139105066270805),(45,53332622581777),(49,140202900938967),(50,77380144830940814427586705),(52,70125372288515545213837457),(53,97318457409697),(55,77380661420846273020133608),(62,123153624801376),(66,4300331398031409449139686190055465),(69,120960776315033),(74,1153061708514156646),(75,152837887868951),(77,122060287959193),(83,680083678659026964),(86,4462655055600683461754910040096809),(89,972878684850667668),(90,968391030222299284),(92,50033483800596),(93,698225385201766319417270108172),(95,77380144857962414540955849),(99,94565583691817),(101,4169419074803962847252),(102,108312969183333),(105,980486293957030770558150131772),(109,774681262677262361),(112,53332488216599),(115,3173191286739557343248),(116,636377654011996476981967519785),(122,9445818464106941382765),(132,53332622876703),(133,116004986986521),(136,22541666254865),(140,62128917282833),(142,463903200232415267),(143,3579082704007775592465),(149,15033704600),(150,9445872512800631988344),(151,26391030816776),(152,8523808833),(153,66498742336049359281397801),(154,130307430572135),(155,3726467505962992566307),(157,2150158270771006118234680407138310),(160,563009333827960868),(162,454917444138770437),(167,490942942623146004),(170,1324114368627269666),(171,445906946349367316),(172,1153058408234557624),(180,508962286250303526),(182,563005485335814212),(183,68727060832301),(187,77380661434361470150025429),(190,250091091644622531142235504644),(191,4021719004379605180441),(194,68727060668476),(195,101553901355202207348424720),(197,7895737939986469216326),(208,12819243169),(209,633902075796053851399440171111),(210,77078245448945237078007958),(211,14698373292),(212,90716420538408),(232,2271823009066154195719340926566406),(236,77380661380311125581176934),(237,16711024704),(239,118761551708253),(244,77380661380308925886701670),(246,69827377766445),(247,123315045777652445849600045),(254,1153058409173688422),(257,98531808194118316653608998),(261,140200283406502),(263,631424984909541562621178019872),(282,1135035763589218428),(284,193137991266184144307630505990),(285,963835197752254543),(293,64878568857667),(294,140204443877479),(295,5192893616968504065860734058627220),(300,35738289045529),(305,963840147165290563),(306,30529029805962833669701636),(311,34636696854548),(315,11953868503918762827780),(316,9445881521095975288935),(317,11953940565911115702276),(318,1053962173867958469),(321,1135023662853718081),(328,179226167279687),(329,9261296970277437530260),(330,3763523139640452431888),(331,118210990497894),(332,14362935495),(333,13423403111),(334,14362927207),(338,140754200436937),(342,8117526774615044055188),(344,138546988892239),(346,1139541012483276900),(349,7950981892520174259282466782314512),(350,532377692803829541500300632096),(357,508960090381090833),(358,14942340130748496445506),(359,14429962393),(362,1153060609002528941),(363,53332622811168),(365,15705260236),(371,46734747738132),(373,2535580998481826044405496395579398),(375,1153060609606951141),(378,596757829656321447083443396813),(384,1031448573240443021),(386,8449599696438547783828),(391,116556755902488),(392,124259781009618),(393,633902377916621087640570748998),(394,1253397),(399,68723839205401),(404,12396644407632368042000),(405,12396716465226405969936),(406,12396716473473078755344),(409,1004385737951076422),(413,1080978823225868432),(417,531475889428029510),(425,454910297178931221),(426,454889953395154949),(430,125357748953229),(432,1139532216323973222),(433,807172572726217250026364936227),(435,9445872513898533003448),(436,1080899647985524776),(442,77380587638373576600649752),(444,138546988908609),(445,116552594948121),(449,125359358967904),(450,128657491853352),(458,1121515618522693831),(463,69827377668155),(464,118210990121062),(465,5608382191298467438616),(477,125359560679527),(478,292766964148150297),(485,68727664713793),(486,128656552190107),(492,1031445275377049801),(499,68726725288027),(501,68725584338964),(522,50583642480660),(523,138553499295956),(524,138554237518045),(526,1085493419445952713),(530,436899747496984607),(536,12913153249393756520478),(537,14462814860124271362078),(538,12913288357382577635358),(545,1008928926708973726),(546,1144037465621479582),(547,1144036915261628574),(550,2150175607069896720337866078683142),(552,68727664902229),(554,563009333827960900),(562,76169705891856856162017365),(569,30830486299435568262791184),(580,564532698138107373520033136656),(581,10884146518071693852718),(582,15369789542),(584,15772442726),(585,128658163130471),(587,3726571101399275610137),(588,68725986828313),(597,20771236167982662869043316256166428676),(598,626473226191728028211454714004),(601,9335119974268909715500),(604,8523800641),(605,563012082606972988),(608,139105067024588),(609,4353940564782893883433),(610,4169419070954866581545),(611,1139541012483276844),(612,508942496182009897),(613,9335169524311380041848),(614,131406874599526),(615,8855464092652247294036),(616,15369347227),(617,1071984269831225446),(618,9408924972660584398950),(619,1044959371652808806),(620,1071984267951915110),(621,1071980969417031782),(622,132506789388390),(623,136904835899494),(624,128108474212454),(625,136905372803174),(626,132506789159014),(627,136904835670118),(632,1117024664621449319),(633,14429659199),(634,1117020815994978407),(635,1117024664621219943),(641,132506520494182),(642,454910296977907782),(643,837739354041679897),(647,1058473471150235812),(649,311994743918519630106273644550),(650,4612194980717128228937),(669,58830650449961),(671,34636696854536),(676,4464575990481239482406),(688,1556633),(691,531486885618180166),(692,68727060521005),(693,17614096571487847502423012084151386128),(695,1139541012482883628),(698,4612194980716322824228),(700,13503521126143666995246),(701,1026877344453230628),(702,13503584176538450182190),(703,132507192090726),(705,140203907735654),(706,132507191599206),(708,140203773485158),(710,1080995317913337959),(711,1144046262788374702),(712,71335183677961896250147016),(714,1153060609606533307),(715,38388006918186353922916412),(716,137454725931221),(723,1026915281429946428),(726,14227767320),(733,9445818464106941358256),(741,436899746557763616),(752,68725315903513),(755,138550948757565),(756,527425930801910036836127645732),(760,71637267518373420261245076),(761,129205167038618),(768,563005484933161020),(770,4169446102449913290797),(771,2576128491667288936085706539925510),(782,554629177676250378731163729936),(783,77380144857966262831390878),(789,2271867584580155762065474714730502),(790,125908578640073),(791,1148555359906676880),(798,277327888645634573858154684436),(803,69826371108926),(804,7822320263809481760790),(807,131945757810733),(828,68723839320089),(831,1193490187418648580),(832,35738289143833),(833,1769950939722072068),(834,508960090381426720),(835,1787965338231554052),(836,140204713017564),(837,14794766178158820032578),(838,14610172612439680614406),(839,15089787958356128956422),(840,671105071203450965),(842,3252489),(843,900775456516120640),(844,563005482785415209),(845,3219725),(846,3350797),(847,14351918195407746891782),(848,14462598659850004201478),(849,216057927589922),(850,14794640053176776130566),(851,3187055),(852,160631556160955848766570368327061680029702),(853,563005484932898857),(854,137997098590273),(856,21103644591356310488466182758950109190),(857,3219739),(859,508931499656159237),(860,118761551708356),(861,53331616079897),(862,35738154770449),(863,125355868815397),(864,563005482785415204),(866,3219781),(867,3219821),(868,66498742336044959153856545),(869,21104029996759812524586166966089490438),(870,1139532766214004890),(872,14499618272979467206722),(873,3252549),(876,3252551),(877,3285319),(878,1085496715363328102),(879,14610298737421724516418),(880,9335178538108911878208),(881,35738289135641),(882,292768064599334953),(883,3318097),(884,15053020595190753755202),(887,2761029),(888,65894279507321682803384404),(894,14698373290),(895,529870376669163829950157144080),(896,14610384315710249123900),(897,1253439),(898,1080989263283986472),(899,123156913160288),(902,129205167038613),(904,21103969179245190470663636961108238342),(907,15369674925),(908,17114292394),(909,137453651869883),(913,1153058409174180041),(915,5192923331760982463072209833967816),(917,1144030863786180673),(920,1010196855490175707513763627053),(922,129207985914043),(932,53332622680085),(937,563012081197359145),(948,9335169522662314254456),(953,8892393618949313044681),(963,1053963822531330235),(968,1148557009375559900),(974,802215371701830118003735330820),(977,9335119975919049900076),(982,563003285440004155),(984,12483231802),(995,1153061705091604652),(1001,76776124665503221772820606),(1003,524312),(1006,108312969125986),(1008,116556756066369),(1012,16711327847),(1014,124809335472341),(1017,563012083211083856),(1023,101165875511440),(1025,132503030833310),(1027,140200551866512),(1029,17114325136),(1030,129207985799341),(1031,136904567234713),(1033,563006585048506409),(1035,981896881705017517),(1037,1153060609002897637),(1039,139105067008126),(1043,77380144857965714686648528),(1048,508967238280519721),(1050,1153058409173942374),(1056,7969961829224621981798),(1061,1031441426146426982),(1066,77380661380295731948421222),(1067,1148547113166618726),(1068,589329580382334801955929792548),(1069,1062975419631042662),(1076,8449599696438547857609),(1077,53332421566496),(1078,62128917159968),(1079,1062975419899781222),(1080,436884902009708561),(1081,68726724984891),(1082,262470492037476332791580901380),(1083,1139536614571597997),(1084,65289927318517244970082312),(1085,53330676416557),(1086,17181909224),(1087,8892375604549394178212),(1088,76473192148755271688798409),(1089,1134990673343651864),(1090,2535580998482194983793320067039238),(1091,140204713124056),(1092,436884902144081945),(1093,563017030409297997),(1094,3173191286739758669840),(1095,9334998360033051058244),(1096,68725987065888),(1097,193140408490553001469529890820),(1098,572022031244836955),(1099,118761685852262),(1100,999917878962200774),(1101,140754468946029),(1102,137454121869525),(1103,1135009365041324077),(1104,1393962652311606187065145190311540412868165676),(1105,131403183644839),(1106,1745060),(1107,35738154827801),(1108,16779067605),(1109,572010485164728352),(1110,572019282331623472),(1111,139103389237435),(1112,53332622876737),(1113,14295695513),(1114,855705371824824328),(1115,137451705688213),(1116,15369437357),(1117,1745080),(1118,972895731307823254),(1119,1148550411500175462),(1120,1153058409979617464),(1121,140754603188460),(1122,1153058409979617496),(1123,2150158270771006118235229424582662),(1124,1153058408234655928),(1125,2039956),(1127,12349374617),(1128,454899299512557576),(1129,140204713124060),(1130,129207784587451),(1131,17181909208),(1132,9482581286284998475860),(1133,1157564200911634496),(1134,117108324352148),(1135,1022438076189417668),(1136,139104060407995),(1137,1153060609606852781),(1138,16980598988),(1139,14295449750),(1140,544987237797503046),(1141,47834460618772),(1142,140754468954238),(1143,136904768561305),(1144,990912329042010260),(1145,1153060609606951085),(1146,1144036915261628577),(1147,56631627382820),(1148,68725651243067),(1149,1031443076219478164),(1150,572025878931275821),(1151,1139543212245418086),(1152,4686036000755170156603),(1153,1153061709319864540),(1154,68725181472793),(1155,1139536613296414822),(1156,1062977070777794662),(1158,1148557009912398040),(1159,9445872513900143747292),(1160,1139548708125474840),(1161,860223266982592544),(1162,1153058409979510985),(1163,16710795328),(1164,68726658211932),(1165,68727060791341),(1166,1130529414847176891),(1167,77380661137051867469856838),(1168,1139539363417989184),(1169,1153058408100339814),(1170,1085497267937640550),(1171,137451504263341),(1172,1085496718383169638),(1173,8191322758109136601190),(1174,1139541005369638956),(1175,572019282331623504),(1176,8707908163813708046537),(1177,999917878961684563),(1178,1085496717242605670),(1179,1253524),(1180,9482765981148183789652),(1181,1121514518205628518),(1182,77380661380308925886742630),(1183,69827377856572),(1184,1148548761561579707),(1185,508966138030718993),(1186,508966138030858257),(1187,1393940871414966068996982304517558162585452550),(1188,59380540940324),(1189,11601985144104503823924709250167291015323552317446),(1190,14352044320389790793794),(1191,8781695138458540515430),(1193,8117540287063797637321),(1194,9408979020804116889702),(1195,1085496718383685828),(1196,990912329042010308),(1197,9408924969360372056166),(1198,1085496718383431782),(1199,77380587593335932066791632),(1200,77380587593335931865268429),(1201,1153061708111528038),(1202,1139531116543770772),(1203,120960574963908),(1204,8449599696438547857613),(1205,122607426191521),(1206,563017031214735420),(1207,139103993217126),(1208,311984466277949301900057903110),(1209,963886876476629076),(1211,3221561351),(1212,62126769537041),(1213,4169401049959085973529),(1214,67627213692964),(1215,83015275585556),(1216,628948804444712786571789123686),(1217,328785314464317460),(1218,9261256435132012273865),(1219,1126004372997849191),(1220,633901773896662856316933963878),(1221,1153058409979510886),(1222,1080995318114664551),(1223,328785314934104084),(1224,136902687793254),(1225,567044848352607458511412502548),(1226,436889298781020180),(1227,1153058409979248742),(1228,14647102121687537360904),(1229,454911396825079828),(1230,508942496047636512),(1231,454910296172298260),(1232,508963389520060457),(1233,454916894383218713),(1234,139100770787355),(1235,9482747966750614061140),(1236,486444290798067748),(1237,8191322759759008440518),(1238,486445391383535689),(1239,4686022498754461663263),(1240,50583374045252),(1241,328789163828871193),(1242,4169292959168036372505),(1243,1260132316336918792846868206885571883733925892),(1244,2039972),(1245,130306423800013),(1246,1157562001888608352),(1247,137451705688215),(1248,563012080190693401),(1249,2039961),(1250,436895897998401561),(1251,9187541524128665805001),(1252,292766964148150304),(1253,973055026759360682935169073188),(1254,59380406231075),(1255,109414628007944),(1256,68725986828336),(1257,50583374045204),(1258,15369347220),(1259,1053962173800874068),(1260,35738154917919),(1261,7584186447),(1262,53330676514864),(1263,7933059333877948137574),(1264,6571748327399428433339004699746324),(1265,62126769414169),(1266,90162101166088),(1267,698092580080312361),(1268,855766395794038820),(1269,9445881521099398430822),(1270,35737148137497),(1271,4685981958111746515017),(1272,62128917061677),(1274,139105066459262),(1275,1008859097451569177),(1276,120960776315090),(1277,139105067114622),(1278,378846225495749452409109553188),(1279,15033171992),(1281,137454323122278),(1282,1031448570488528965),(1283,382851052665815088),(1284,572022031445876783),(1285,68725651284027),(1287,139104999932013),(1289,68727664812092),(1290,8389402683),(1291,508960090515644448),(1293,140754603065531),(1295,572025880072405054),(1296,531478088451285062),(1297,16040427691),(1298,328789163828887577),(1299,534855084482157975776111304724),(1301,69827377725500),(1302,508966138030923824),(1303,7248584771),(1304,67626139820100),(1305,563000536661000252),(1306,77380144830936419401334960),(1307,1121500762967580680),(1308,138002401026172),(1309,995415928669397190),(1310,137454725931218),(1311,8560262142083443769353),(1313,9445818464105129156753),(1314,531476438915391558),(1315,121510733267131),(1318,14899937495),(1319,2576145827663652890332513010057222),(1320,9445881521099130101950),(1321,1085495068914647213),(1323,69827377856604),(1325,129205368479917),(1326,999917878962077849),(1328,1139548160853352668),(1329,130307900031163),(1330,1148555359905636415),(1331,563017030879158357),(1333,44532972683281),(1334,140203706269883),(1336,563000536660934676),(1337,16643981336),(1340,153),(1343,1153061709118423103),(1344,6174711875),(1346,6510313551),(1347,454889953663721480),(1349,102266124640317),(1350,508966136889843753),(1351,486445391383207977),(1356,1139531116745236628),(1357,1153058409979502793),(1358,4169419070954866581540),(1359,1153060607592185900),(1360,128657491853376),(1361,1139541012483776576),(1363,68725987065881),(1364,139105066909760),(1365,9445872497405522714708),(1366,436871705521192977),(1367,2576128492272046993798200480104454),(1369,1153060609002799277),(1370,1153058409174196425),(1371,91820294217736),(1372,3763460089245669244944),(1373,572024230469492798),(1376,572024229395619902),(1379,16779067607),(1381,2039911),(1382,11678310503),(1385,5704802324),(1386,954832945628536857),(1390,382828510462550021),(1391,117656267997263),(1392,8389304379),(1393,53332018872345),(1394,671076479404343321),(1395,572024230268117079),(1397,69823350923289),(1398,436884902143983641),(1403,486444291670253609),(1404,572010484829003835),(1405,1134976933005123634),(1406,1080992568060772464),(1409,12433560423672857018372),(1410,2271892346101135253292025345753104),(1411,119688341966159519812812806),(1413,4686022498755535527998),(1414,855775190813188104),(1415,12751003671),(1416,64079414691540038872162345),(1417,508942496181854240),(1418,140754468692181),(1424,15302230164),(1425,571992890763747369),(1426,4686004451915929427988),(1427,572019282264498224),(1428,139100973129898),(1429,53332421550100),(1432,572024230469492830),(1433,77380587638373576601141332),(1434,11007107220),(1435,69827176611919),(1436,436884902009765913),(1437,436884901942657049),(1438,119989687923291247769337860),(1439,463926292661215268),(1442,4169401045560368373785),(1446,328801260268757017),(1447,3578997148809330630676),(1448,3136320309993406652420),(1449,463918595274473480),(1450,572010485097603098),(1451,292756517445337105),(1452,7583834119),(1454,292768063391211537),(1455,1085497817693896828),(1457,1157564200911765568),(1458,292766965087723561),(1459,46734680629268),(1461,7583948848),(1462,1157564199972110415),(1463,292766965087592473),(1465,1212453),(1466,105784551419031454325391380),(1467,16779067611),(1469,563017030878896187),(1470,2147688455),(1473,328785315336847385),(1475,53330676506672),(1476,1153060607592235052),(1477,1139541012483276864),(1478,202684525636100104),(1479,53330676531260),(1480,53330676531259),(1481,1085497816955330684),(1482,1947311891209171793384306454347780),(1483,508942495980527641),(1484,76169189383025538523013145),(1485,9482653343878499565664),(1486,125909316083791),(1488,292766963879583761),(1489,4612235519711112863829),(1492,628911625031406149845175746576),(1493,508942496047636505),(1495,1008887687103119404),(1496,8389492795),(1498,2271899778577775274351287710793772),(1499,122105640140007374858846224),(1500,454910294360227845),(1501,136904499888276),(1503,68725181480980),(1504,15168323707),(1505,572025878663045180),(1506,571992890830872617),(1509,68725584339004),(1510,3578961117263801163801),(1511,572019281996005414),(1512,328785314866995220),(1513,1153061708514549982),(1514,59380809375812),(1515,277332120402588647808542720049),(1516,1062975421309026477),(1517,61026049794084),(1518,328798509677617172),(1521,486444291267928132),(1522,563005485335552041),(1523,16711983277),(1524,90716957876322),(1525,5192893616968946859717265602453512),(1526,1022435876964696212),(1527,262469585527588075253608267780),(1528,11141324950),(1531,38387305919409498479984711),(1533,534852968530387125362879660041),(1536,215510050996295),(1540,534855084482392165709540229145),(1541,572010483352567839),(1542,7859258841836089974932),(1544,9445872508951536042110),(1545,562985691710357549),(1547,8412688192243150422164),(1551,140754468831467),(1552,752166016339730502),(1554,137454121836757),(1555,4353927053985891147849),(1556,9445872493555486244908),(1557,490945691871977504),(1558,508960089911664705),(1560,140204713058524),(1562,563009333827764284),(1563,1253415),(1564,1144036915530088609),(1565,2576170576490284032236265043787782),(1567,172882219830605574496700169146098136514566),(1568,990910679707459780),(1569,972895731307806813),(1570,4169459609948582846505),(1571,508967236401635369),(1572,121504424476732),(1574,572019279445483552),(1575,547234787291443061017828130841),(1577,680083678659084313),(1578,69827377766460),(1579,69827377766465),(1580,69827377725505),(1581,2040021),(1582,68726725287996),(1583,20771013044145257318815120054573842438),(1586,68727664812097),(1587,8389353532),(1588,68725987041340),(1589,1148554810352271544),(1590,118780098020886115820675078),(1592,463926292795432998),(1595,68726657876013),(1596,53330676531245),(1597,50583374045209),(1598,11953940565911115702281),(1599,62129654865929),(1604,119687235224564391571881990),(1605,25390246441303525124259844),(1606,53331683155989),(1607,118211795796121),(1608,4686004481607575814182),(1609,9335115471769667403924),(1610,69825498669088),(1612,486444290798026772),(1613,68726658211900),(1614,563009333223923732),(1616,68725315903508),(1620,572019281996062758),(1621,572025879736918108),(1622,1270067325613359131),(1626,954857686586523697),(1627,572025878931316781),(1628,139100973129882),(1629,572024779554152486),(1631,572025879736934462),(1632,572024229798092847),(1633,120960574849175),(1634,12349243429),(1635,307042983687591156904517713964),(1636,68725986951193),(1637,68725986951233),(1638,77380661420844622813020374),(1639,5608319140903885701144),(1640,262473817026211141840735059974),(1641,130300651741249),(1643,14899929286),(1644,68916889244808478203642004),(1645,1153060609606901989),(1646,1144042962843959422),(1648,8449581680390569533588),(1653,1053962173263740972),(1655,631418638861041650076253601876),(1661,1121528812662235320),(1662,14765719765),(1663,1153060609606951147),(1665,436871705521209361),(1666,486444290798067732),(1669,1126024166488317972),(1670,454910294360268805),(1671,9482743415871583944800),(1672,140754468946125),(1675,563012082606833700),(1676,1080987062314213425),(1677,14462679743887837822992),(1680,68727664902209),(1681,69827377856577),(1682,69827377856557),(1683,8560320691627646886052),(1684,4612140932572992053308),(1687,4353895523839958990921),(1689,4612140935321771122748),(1690,120960574849172),(1691,1745049),(1692,140754468831419),(1695,1053968221517553861),(1696,76776124651994072762384510),(1697,9372085528807870210174),(1698,1139541013557977306),(1699,139104127590618),(1700,130298906689604),(1702,1139539363418030293),(1704,140203505000658),(1707,1139539913710534820),(1717,9224403481030506987717),(1722,1153061708313092311),(1723,9150670558376892497964),(1728,563012082002788397),(1735,1139547611097530552),(1738,572010485164548127),(1742,53330676391977),(1743,9335137999113988702248),(1748,2535494342074613157971242221117446),(1751,436884901204434969),(1755,8892362062961434673292),(1756,1253479),(1760,14462814868921438257198),(1762,454911396825112612),(1763,35737148137504),(1764,72846230213461798211363014),(1766,14497276057),(1767,4353854987594686259231),(1769,9224444023324234522794),(1773,562985691710332969),(1774,35738289020969),(1775,35738288988177),(1776,139103926198485),(1777,653654103178505948025053118473),(1778,76473450488741795987030100),(1779,140754200232089),(1780,1139547611097506008),(1785,68723839320096),(1786,68725986828350),(1790,999917878962077779),(1791,68916889258322026468835528),(1792,139104396091610),(1793,572022030372397118),(1794,1139548159443837101),(1798,14647093138680357363716),(1801,140754468700347),(1802,4353927053985890951215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478301 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26f41c18db903f9 0x1f442287c30262 0x44c4898a3683fb 0x1c8c3f780271a32) (w 0x1c1c3c682210ede 0x208c424838302ee 0x26f40fe874f0002 0x211c03e8131108a)) (q (w 0xa0435c407d8f86 0xe0e00087c283fb 0x11421d7cc5b1046 0xebc4ff43b78a4e) (w 0x11462c18658875f 0x135626e848d09a9 0x1c0400884011c19 0x127424f8629030a))) (q (q (w 0xca20c2c6230b8a 0x1bbe16f82770dde 0x174c1a283471999 0x1c1e30985d68e03) (w 0x1d3c3e189f70f19 0xc54538472394f2 0xe0c3a7807d0802 0x1b5c10143159046)) (q (w 0x9b44a386d102a2 0x17241f5835f1232 0x8943e1438386b2 0xc5603e83150f1b) (w 0x1d3a1d7c3af1089 0x1f43b78a791382 0x23418a47bd8f86 0x18e24980629047)))) (q (q (q (w 0x1854422c9bf130d 0x1f0c112807c908f 0x242e41181e6919b 0x124c5e049478272) (w 0xdcc1f184190c4a 0x23dc133808d0692 0x1f418a861b092a 0x5ec5d74419928e)) (q (w 0xc5420c808d0e46 0x1c8a20cc07d0f1a 0x10643de88430a06 0x251e19781d88f1b) (w 0x1a024a8c823126d 0xf0404f81f70452 0x5840a68349182e 0xc540f38139119a))) (q (q (w 0x1dbc01385e51046 0x1f0c3f7878d0e9e 0x1d3e4a88681875e 0x1ea2155c2ab06e1) (w 0xab41f180951416 0xc542c1870103d2 0x1ef4421874f09ca 0x1f0c0f1807d0832)) (q (w 0x1b2c2cb47019046 0x1c0442488cd1936 0x20143ec872d0f86 0x1e3441f84190ede) (w 0xabc155470180fa 0x201c0d581788557 0xf3c01b865f031a 0xc54391836f06e2))))) (q (q (q (q (w 0x1ef442185831046 0xf3c31740378832 0xb6c01b82b306e6 0x256c42b84d90ba2) (w 0x16c419b832f0556 0x10642728583062a 0x208c3de88430e02 0x11f45f481e6806f)) (q (w 0x894314418d92b6 0xab4157c3e30557 0xdc2db8519031a 0x208c03e883f062a) (w 0x106427285830f1a 0xde3de88430f86 0x1af412a81990c39 0x2164299822518ce))) (q (q (w 0x2464485813902be 0xc543b782ad07c6 0x160c3c6807d107e 0x208c3e1841909ca) (w 0xdc40180df0362 0x37e3de88430e46 0x7ac32f80fd11cd 0x256c26c85d11016)) (q (w 0xdc0eb880301be 0x10642728583062a 0x208c3de884303c6 0x1a0418a83490e46) (w 0x1c0433b8823126e 0xebc2f2807d0c36 0x18d42a58d40806f 0x255c66e407d9a22)))) (q (q (q (w 0x13a4209840b06ca 0x113206fcde91822 0x63622c845300be 0x75e49183950bd5) (w 0x12f20f5ccb51051 0x311a156c309061a 0x1ff2159c30d060e 0x172415643158002)) (q (w 0x9c153433786fa 0xe56184830706cb 0xebe18483070a09 0x207420cc1310f75) (w 0x113a226c8150cd2 0xc1c1da803707e6 0xac440e44d98616 0x18761f98a848b63))) (q (q (w 0x1794226c44d006e 0xec61d880368c5f 0x2202340c3150e8d 0x1c062e9860b0c1a) (w 0x2072391c7e10ff9 0xc342fa86090c82 0x15fc4af472d8616 0xe961d280368e9f)) (q (w 0xda334c669006d 0xe9c01b466f8cde 0xe6e1cd8036874f 0xda332c665006d) (w 0xed401b46718ce2 0x103e2078036876b 0xda1d4c3a9006d 0x11ac01b46738ce6)))))) (q (q (q (q (q (w 0x118e231803688d7 0xda22dc45b006d 0x104401b466b8cd6 0x103620680368823) (w 0xda198c331006d 0x10ec01b445f88be 0x10e621c80368877 0xda21fc43f006d)) (q (w 0x10f401b446788ce 0x117622e8036887b 0xda19ac335006d 0xce401b446d88da) (w 0x11a623480368673 0xda230c461006d 0xe6401b43b38766 0xe761ce80368733))) (q (q (w 0xda237c46f006d 0x101c01b43918722 0x10262048036880f 0xda21bc437006d) (w 0x49c01b4125824a 0x11ee23d8036824f 0xda238c471006d 0x11dc01b447588ea)) (q (w 0xde23c803688ef 0x110a20bc449082d 0x112422244438892 0x4ae224812a888b) (w 0x19ea23cc4490cf9 0x11241e0467b8892 0xf0e22483c28783 0x19da1dcc4490771)))) (q (q (q (w 0xe9438044498892 0x2fe19780be8cef 0x2f320bbc66d02ed 0x178c697467d8446) (w 0x1dbe10c89d88e03 0x37a3c6c3a51101 0xb4417a40df82ee 0x616293818482ef)) (q (w 0x18d2168c2251109 0x10ec32b42f5881e 0x1ef64ed88108f53 0x102416d47c38a86) (w 0x1fbe31a8d110fb3 0x24343a383ab0629 0x4c4273881d11de 0x1d1a18ac7bb102a))) (q (q (w 0xeae1d683a50d76 0x23a2273c40f0115 0x1bfa35dc30b0612 0x435d87470742) (w 0xb0c020803f007a 0x1eec18a82c9058e 0x1aee04687fc862b 0x25bc13e4805862a)) (q (w 0xeac54c834906e2 0x20143dd83150ffa 0xeae69f8722862b 0x201647f84dd12ba) (w 0x208e5b581cb0ecd 0x1eec402883f9022 0xeac1a6896e900b 0xa64411881111fe))))) (q (q (q (q (w 0xb1c01f8489100a 0xb2401e80410586 0x2dda1d5c7bb062a 0x122424683ab0c1a) (w 0xb0c020803f007a 0x1eea1d5c2c9058e 0x1d9c1868307188e 0xf8c5428670900b)) (q (w 0x1e8428c88e10c66 0x2cdc2e28603093e 0x204409c85d90e5a 0x106620c83ab100a) (w 0xc1c151826d0d75 0xeac18a87e70612 0x1ef21d5c41903ce 0x182431985191312))) (q (q (w 0xebc24483ab103a 0xfc18a87e70ffa 0xf402082c3058e 0x20fc3dd43158592) (w 0xc5435dc6630833 0x207218ac3ab103a 0xb6a35dc3ab0d76 0x18d428c840b0f86)) (q (w 0xc5435d8d110c66 0xc561d5881d0c12 0xeae3dd80010e8d 0x1bfa35dc3a711ad) (w 0xc2419b472d8876 0xc5419bc5e30616 0x29143fe47a19002 0x1f0e23f82ac8f7b)))) (q (q (q (w 0x17142df82ad0629 0x20161d787fc8b7f 0x1f9c46088c91012 0x7ec3d0866d1536) (w 0xacc408466d902a 0x19b63b387bb0cda 0xacc244801f1021 0x113c23f881d07c6)) (q (w 0xc3418382ad0c82 0x10401f803d0616 0x16fc16482c70586 0x19b43dd83150bb6) (w 0xe444fc42b38ece 0x243fe8345081e 0x263dd82b30f42 0x195c0d7898d0c65))) (q (q (w 0x1824332843b0cb6 0x1e842c98009103a 0x1f62004c3150566 0x19b615985bf8822) (w 0x1e841ce83910d01 0x3042340c7bb0566 0x1ff41d784890e46 0xb0c020803f007a)) (q (w 0x1f9c3dd82c9058e 0x2db43408471066a 0x1f6615980091022 0xd141b7808f0251) (w 0xa6c1c680f30fb2 0x11d4238806d066a 0x204434087a1062a 0x3ce159800916da))))))) (q (q (q (q (q (q (w 0xc5618483070545 0x1e3433b85430c61 0x19dc18a87e68cef 0x1a041a28c4104ce) (w 0x10dc0048b6d1022 0x1c8c15987a101e6 0x1e84079843b103a 0x33fa079c2b30f76)) (q (w 0x2db4079866d0c16 0x2615980091022 0x1b623a806d08e1 0xc52079c2971355) (w 0x1f9c35c82b384ce 0xc561c88345052e 0x19b618683070fe5 0x1222340c0091032))) (q (q (w 0xc5414d868103fa 0x10401f803d1132 0xd1416482c70586 0x24c20fec8110722) (w 0x18b218ac4e1091a 0x19b4408462d874a 0x2052340c0091032 0x1a0440447238d76)) (q (w 0xcf413386b88f1b 0x1f9c35cc37d0546 0xc2c18483070c5a 0x1aec40a88010bba) (w 0x1d9a0fec1fd0f1a 0x1d1c3f382a7004e 0x7f43d0c3a9074a 0x1e820fec309060e)))) (q (q (q (w 0x1ae23d0c309060e 0x1ae61858309060e 0x103423847d98f42 0x2f4c2d847f38662) (w 0x1bfc6ff840705b6 0x10401f803d0fb2 0x1fcc16482c70586 0x1f9c3d081fd0012)) (q (w 0x160c6ba82da8fb3 0x177440e86ff17a6 0x262c40a87d90bb2 0xb0c020803f007a) (w 0x1e843f982c9058e 0x17742d847d983fa 0x15fc0d088010cba 0x101c16d8a35126a))) (q (q (w 0xcd440a8471006e 0x1fcc3ec892309ca 0x68600481fd0f42 0x68423f85db0559) (w 0x235c40a41a19012 0x20520d0c7a10342 0x18b43f342ad918a 0x208e20382da8fb3)) (q (w 0x20fe1a3840713f1 0x2074421c5d90561 0x7f4156800917a6 0xb6a0d0c7a10342) (w 0x1e843f981a1107e 0x1cb440e41a183fa 0xfc01e85d90bba 0xb2416382c30082))))) (q (q (q (q (w 0xac600482b083fb 0x200414c8337117d 0x7f4158881d0876 0xdb219bc1a1053e) (w 0x10721b6c3cf07ae 0xdb416d840d11be 0xe9414084eb12ae 0x20541d382ac86db)) (q (w 0x6841b687e7066e 0xa8c502859c855b 0xc341848307173a 0x5243a98784866f) (w 0x20641838767066e 0xde440e436d8012 0xdb43ec43798f76 0xab615688110e46))) (q (q (w 0x2064156866d1011 0x50c42c436d8012 0x14643b387850cdb 0x7642c181b11006) (w 0x10fc3e184e510aa 0x202419a82b1103a 0x20440d081fd055a 0x1ae43f341d986da)) (q (w 0x20040d081fd03b2 0xac440e41d98f42 0x6840fe81d90876 0x19a41bc41a18e46) (w 0x6844218009102a 0x19ac20c41d98012 0x6860d081d9103a 0x76640e85d90561)))) (q (q (q (w 0xc2c18383fb089d 0x2440c81a1055b 0x2415688188343 0x1d1c26c8de6855b) (w 0x1ff40048819072a 0x7fc1d542b18342 0x20121b6c1a10ffa 0xdb42f643798342)) (q (w 0x13bc276878c86db 0x2440c862f06da 0x1f9a1b6c1a10ffa 0x11343b3836d0562) (w 0x1ff400488190bca 0xcdc40a42b18342 0x19ac2d843378562 0x1d4c3b3436d8012))) (q (q (w 0x204419b81490f0a 0xc1c1d7848906da 0xb0c020803f007a 0x2440c82c9058e) (w 0xcde15681a10ffa 0x43a3839d0135 0x17740fe86ff0f76 0xfc01e82ad066e)) (q (w 0xb2416382c30082 0xac440a81a10ffa 0x7f452e83aa8137 0xa5c0d087fd0732) (w 0xb0c16385dd0dfe 0xb2401e8041007e 0x187415888150bb6 0x2440c81a10ffa)))))) (q (q (q (q (q (w 0x2fc20fec09b0fce 0xc2404e83a11842 0x23a4400430d861a 0x20541858309061a) (w 0x1ff400087470562 0x26c3f387bb0342 0x6843de409b83fa 0x20042ee83090616)) (q (w 0x7f615888150742 0x6843fe80010f75 0x2f620fec1fd0e8e 0x276c13387850a32) (w 0xc2418382a30ea6 0x1f9a186c0091032 0x762159c1fd0566 0xb6c1a785d70c26))) (q (q (w 0xacc4ab84af0a9e 0x1d9c186881109ba 0x205424681fd0fce 0xe6415b41d98562) (w 0xc2c11d81fd852e 0xcd427281a10ffa 0x1a42dd423b855a 0x24f416d880b065e)) (q (w 0x160c14b89351aea 0x17642ee881d0dfe 0xb0c020803f007a 0xac440a82c9058e) (w 0x11c201ec4e50136 0x190201fc47b12d6 0xe6401f40418bb2 0x17dc56f83af0fce)))) (q (q (q (w 0x16f42c18585103a 0x206417c82fb0b66 0x26c0d087fd0012 0x68414581d91012) (w 0x1394144403f83b2 0x7640d082ad007e 0x1a628287e6807f 0x1ff4184830709ca)) (q (w 0xa260ec88090342 0x160c13680f50939 0x176401e881d0fce 0x20540d087fd0b82) (w 0x764404809b0562 0x202201ec289007e 0x1f9a04dc1d906f2 0xfc01e809b0476))) (q (q (w 0x206430e8334807b 0xf40d087fd0012 0x1ff4184830700d2 0x1a040ec88090342) (w 0x293201ec1d91012 0xe7452e403f8732 0xa6c3b383950e8e 0xfe01e803f0fce)) (q (w 0x2401f843b0b61 0xac440a803d0bb6 0xc2c0d087fd0316 0x205401e85db0612) (w 0x159a004c2ad0562 0x1bdc36c86d10522 0x10d401ec0090df2 0x1cf4000877e807f))))) (q (q (q (q (w 0xf741ef85d680d3 0x3d61eb83108137 0x35120c5c33f140d 0x259a0d0c60d0c16) (w 0x182c69f88e50826 0x26ca0ecc60d0ba6 0x23ac3e0423b8382 0x1d2a144c07f0fc2)) (q (w 0xe2414487eb131e 0x414095846708de 0x183c2e9863901d2 0x764044807100fe) (w 0xbe413f826713f6 0x17444728559096a 0x3a40ec876a81d3 0x7643f0876084ff))) (q (q (w 0x79c4fd827f01d2 0x147c557801281d3 0x168c0a980210a62 0x57c0b289770b3e) (w 0x11ea13fc56d0382 0x2444942898662 0xa4600489708517 0x1b7a156c0090d19)) (q (w 0x2434f42b18012 0x10e00480428567 0x1a9215bc0090d41 0x2434742c38012) (w 0xb2600486e8858f 0x1a2a17dc0090da1 0x244a643078012 0xb3600482cc8613)))) (q (q (q (w 0x272a185c0090ad5 0x245da430d8012 0xcbe00488c68623 0x1aa219bc009160d) (w 0x245f7433f8012 0xde60048c3e86db 0x26da1cac00919a1 0x2411c43a18012)) (q (w 0x99600482648473 0x36a21d5c0091875 0x2444643af8012 0x74600481d087af) (w 0x1ac21eec00918bd 0x2407344198012 0x5f6004817c81cf 0x21d2226c0090c55))) (q (q (w 0x240f744678012 0x11be00484aa83df 0x1b2a09dc0090275 0x2416844898012) (w 0xbae00482ea85a3 0x2282255c0091609 0x2423944d98012 0x13b6004873088e7)) (q (w 0xe0a0c2c0090309 0x2406943838012 0x1f8458887a48013 0x5244fd81d90c1e) (w 0x1f843b540d381d2 0x34e4fd81d901a6 0x15cc66b86070f81 0x1c943228643083e)))))))) (q (q (q (q (q (q (q (w 0x31b44c145058f6e 0x8dc0fb82b70122 0x5340a885050452 0x9c0d981bf02c2) (w 0x1c9414d87b91366 0x9fa282c5d90f6e 0x1f2455d8b31046e 0x36e43a08505083a)) (q (w 0x5243bf87b705ba 0x3a409c85f50ba2 0x182c30689fb05b6 0x1efc3e5860f0f36) (w 0x34c3b080d303b2 0x23fc4e784d6846f 0x5843e4814d09ba 0x4e42e880270476))) (q (q (w 0xb6c43787b901d2 0x1f5c0d0860b0c1a 0x3a607481490efe 0x1d8213fcc3702bd) (w 0x34e069823701d2 0x34c0d085d1138d 0x8de1da85ee81d3 0x183430580e905b5)) (q (w 0x141656580d281d3 0x137c4c089cf095d 0x164c3a080270a0a 0x17440ed8a790f72) (w 0x940d081d90c12 0x3a406985e513f6 0x17944fd80250ec2 0xed46f340e981a6)))) (q (q (q (w 0x20ac46c82368343 0xb9401a41d98506 0x6741754007800e 0x974071852f0b3e) (w 0x1fb461242378446 0x3940e4832e8507 0x287c12a8257078e 0x137e36982b081cb)) (q (w 0xd14079450584ee 0x15ae2bf882681e7 0x151c2eb834f05b5 0x25fc495457f81d2) (w 0x20c3fd89d3107a 0xf3c2048115138a 0x214c66e8a8f07a2 0xf8c28c854d0a86))) (q (q (w 0x15431a86331a22 0x161447987988b0b 0x2184000805516c6 0x16c623e85d68b0b) (w 0x2d8c177c0e905dd 0x101c66e45bb90c2 0xf644ab85ed881a 0x101c434461d8502)) (q (w 0xe746e6462b868e 0x7e404e87fe8c5f 0x185c30c89d6813b 0x21c416384ec8c2f) (w 0x17dc2cb82310466 0x88c281878889db 0x1a0620489d68c33 0x3a4338890f0e9e))))) (q (q (q (q (w 0x140c1de87888d17 0xbc34543bd8c32 0xbe41680e90ce2 0xef626e8335077a) (w 0x1a2e07486711311 0x113415482671211 0x24fc5d082ed0a32 0x20b42fb86190c4a)) (q (w 0xef43f580270d16 0x164c39482310466 0x18642cb43bd89ba 0x1f54345882d0d1b) (w 0xbc3ea868c8d17 0x13741de868b066a 0xb6c2b28960805f 0x18d42fa860d0c86))) (q (q (w 0xcd4272874f0b7e 0x1e921dec6710bb2 0x1e242aa8d3915d6 0xef43f5802711a2) (w 0x1efc01788250ce2 0x20b41128596877b 0xef63df87d5077a 0x12261128c9b0911)) (q (w 0x1a2e3df87290faa 0x1554346c5bf0c71 0x1b74345882d0ce2 0x8bc3d2802f104a) (w 0x2732345c7bf077a 0x24a423985bf141e 0x1fac0a6802109ca 0x26cc0af81650c1e)))) (q (q (q (w 0x32dc0a181bd105a 0x8cc3d2868b0f12 0x20941de822f0462 0xbe3df830f005e) (w 0xef617684fd0621 0x1a2e2a0854f13ad 0x275a347c43b0cb5 0x195c5e98a430c26)) (q (w 0x275a34fc65d1016 0x150c34046a197a6 0x24e431986351a22 0x154c6f246819052) (w 0x34e069890e8d4b 0x11c2354cb331059 0x1aa431a4437886e 0x8a444446a9905a))) (q (q (w 0x184c4f584510872 0x34442a589d688a3 0x692358c82d0c66 0x84c03d80770c2a) (w 0x149c0a041a58c2a 0x286c32a81a48d73 0x287c24487be834b 0x1ca43ea882b0bb2)) (q (w 0x1dac4178825083e 0x179401287be8d97 0x134626886cb004b 0x1ac6416860f0d61) (w 0x1f543b58489143d 0x20ac41285d90e52 0x20bc26886b08d97 0x2aaa268c1a507b6)))))) (q (q (q (q (q (w 0x1b4641686b1079e 0x229a36cc4b9143d 0x1d2c36fc2250362 0x157418085610322) (w 0x4c42f286cb0292 0x174430a8617105e 0xc063df82290426 0xc043df86d9105d)) (q (w 0x69420f84d10da2 0x694120865a834b 0x348c41643018c2a 0x1d2a268c5190aaa) (w 0x185e0f081f90cf2 0x293466b83990535 0x14cc3038aaf1042 0x2094187894916ba))) (q (q (w 0x15cc30b81390292 0x1ca43ea86d90c86 0x17dc3b58cc10972 0x52424488248c2f) (w 0x2ea365c7290faa 0xb0c0c886b50062 0x134412e86bd0362 0x1d2c112811318ce)) (q (w 0x1b2c0f3856100fe 0x330430b82290466 0x17dc10087290ed6 0x2ee180882f034a) (w 0x20b20d2c4890cf1 0x175a05dc0bb05aa 0xf4410a84d18776 0x1834471863507aa)))) (q (q (q (w 0xbaa1e8c82d0d62 0x32fc1eac2310466 0x2ec41483d1044a 0xc0441787290faa) (w 0x8941ea85968177 0x1ca43ea85031052 0xf560d2876a87a3 0x1f541e88825061e)) (q (w 0x2ec180882f0e52 0x96c0dd894a8177 0x102441482290236 0xb541e28a4707c6) (w 0x20b4358860d0c6a 0x1ca43ea84b90176 0x2ee3df8301105e 0x29fa0ddc2971475))) (q (q (w 0x184c24c86790872 0x17f45bd87be8603 0x25b21e8c0bb0f4a 0x16c424f46178bfa) (w 0x1d2c5cb87be8d63 0x20aa35ac76b14f2 0x1ad43d246cb90fa 0x20b42aa88290176)) (q (w 0x2b543a543d187a2 0x23b405d87a514f2 0xf461e886b58c66 0x6440c781d502f1) (w 0xb4c0a48a5305fa 0xf445d8882c82f3 0x332a0c7c0bb0f4a 0x2f9c26741918642))))) (q (q (q (q (w 0x9441788c3105a 0x762012c18f0a32 0x17f42f287bf18ca 0x44c62941d5905a) (w 0x1fac0ea874b049a 0x21f40fd84ef09c6 0x4c441788c30ed6 0x1e940c785190bca)) (q (w 0x9601287bf0176 0xb420eac21f18cd 0x86c3b782eb0456 0x56c00e879c83b3) (w 0x4141ce825d0e96 0x20bc21d847708e2 0xa3c41084310c82 0x13f427f84d9097e))) (q (q (w 0xcbc37d86cf1936 0x1af416182b3089a 0x1dbc39487d516ca 0x189417683e303aa) (w 0xcd217ec21b0bfa 0x76441443d1942a 0x189417687290faa 0x7663d2821b0bfa)) (q (w 0x275c40584390cb5 0x5e403281a30ba2 0x20940a484eb0962 0x75419784fb1936) (w 0xf4450a876f0d7a 0x2d9431282ed03b2 0x146439487d50ed6 0x1e9410d85fd031e)))) (q (q (q (w 0xc0441740658176 0x10c40fc86410e96 0x13640a4828f03c2 0x326c27e89d7104a) (w 0xb0c19786fb09f6 0x1af40ea82fd0662 0x1ca43ea8a150ede 0x2d940ec859302f6)) (q (w 0x1fac2ed862505da 0x9441585fd00ca 0x63c05d87a50436 0x240441740258ed6) (w 0x202c4b140658faa 0x187c19c833113ae 0x1a7c6328439087e 0x63c28c80650b06))) (q (q (w 0x9405d87a50bfa 0x38c11582ea804b 0x1dac10d899d0992 0x1ca43ea80251052) (w 0x216a012c0bb0f4a 0x18444eb40658292 0x13944a3806f0c26 0xa6426940bb8b06)) (q (w 0x9601287be82f3 0x20b40c785190d69 0x371c3b54025804a 0x943c487bf0236) (w 0x2c15086ee831f 0x59425185a518fe 0x76629581430382 0x63c3b580250f12))))))) (q (q (q (q (q (q (w 0xa420c7c8251052 0x1f1a150c59f033a 0xa940c742c38482 0xa9424b87ea854b) (w 0x1efc3b588250e96 0xa9653c80250f12 0x23f2175c30f0f7d 0x125c3b542fd844e)) (q (w 0x943c482eb0f7e 0x125c3a54301904a 0x10c60fc83d18ed6 0x814075816b0a25) (w 0x66c2e685c7040e 0x85c324838100a2 0x244114880b097a 0x82c0fa81f10f4a))) (q (q (w 0x176c3948c71029a 0x20bc147829f08fe 0x816208863082d7 0x943c4843102d5) (w 0xa94415818f0b26 0x5ae3df8301104a 0xe1c2df80a10889 0x18ec2e9860b0716)) (q (w 0xf0c2df42079476 0x1464319860b040e 0x28c0f081391292 0x20940c7830f0d52) (w 0x208414f829b054a 0x81e41687bf02d6 0x18cc352854300c5 0x81c41788ed031e)))) (q (q (q (w 0x18e0b58821105a 0x286c10588a30421 0x17d42fe87a50482 0x14d465b8623105e) (w 0x1e243df80630446 0x1efa031c825004a 0x1e2403181f907a2 0x21ca031c825004a)) (q (w 0x2fec0b2416b843a 0x23b444d8948840f 0x50c31d8813105a 0x1dac0128789104a) (w 0x20bc05182ea8417 0x182c340420b8416 0x32dc41686a90b7e 0x63c2c980250f12))) (q (q (w 0x88c3144217904a 0x10444eb421d8a6a 0x87441683018812 0x10ec2388bd307c6) (w 0x1a821c3c3350732 0x116c204838b8822 0x14d4103882d1206 0xe1c14e8a8f0a32)) (q (w 0x63c19a8217105e 0x50c03187eb08fe 0x1dac3df81bd104a 0x6f46d780250f12) (w 0x82c3a5876b0f7e 0x1a02031c0250f12 0x88459c802f11da 0x164c0128789037a))))) (q (q (q (q (w 0x20ac4168063031e 0x12ac22c4207854a 0x81e10387be8417 0x27ac31983cf0d49) (w 0x1daa10bc6091862 0x85c0c74207840e 0x20ba031c82d00c6 0x18e103806305d6)) (q (w 0x1dac0c7c2230d31 0x1efc03180250f12 0x11444eb4063904a 0x123405d841d0a82) (w 0x28943f5420780c6 0x18c26a814d040e 0x81e0128789037a 0x81c41784ed005d))) (q (q (w 0x1e2439487d50c32 0x1dac3df8063004a 0x16cc1798590840f 0x123426e80bb1212) (w 0x1b2a05dc58300c6 0x81e03184dd040e 0x81c10bc81b1059 0x27aa103c06309ba)) (q (w 0x35d434542a58872 0x22fc2c180bb0532 0x186449f42eb80c6 0x1efc28c854d105a) (w 0xf0e30c84ec870f 0xbe43b586a9005e 0x1f541c389090b22 0x137401287890e52)))) (q (q (q (w 0x20bc3df8063091a 0xbac417813105d6 0x1f541e142eb8f7e 0x85c01787bf0e52) (w 0x137401287890ed6 0xbac4c8882b00c6 0x1c1a017c2070e96 0x123405d868b069e)) (q (w 0xbc41740bb80c6 0x88c49f402f8176 0x1e2428c854d105a 0x2ee3df8063004a) (w 0x1dac39487d5075d 0xbc49f85391982 0x1efc01287890446 0x2ec69c882d0bee))) (q (q (w 0x1e940128b108177 0x2ee3b587bf0176 0x81e27481ff18d5 0x85e204843b0715) (w 0x16ac2fa8c4908ed 0x376c114865d0cb6 0x6f4111825d020a 0x20b410b801e85d7)) (q (w 0x1efc012878905d6 0x18c3b580bb105e 0xd3e0748632842f 0x19f46ed84f30e95) (w 0x18c3b582ef105a 0xe1e01287890f7e 0x20bc1c3843b042d 0x185404242178176)))))) (q (q (q (q (q (w 0x8a432d82cf0bea 0x6f412e81051bb6 0x1e24416876b0446 0x1efc05d882f004a) (w 0xbbc10b887d1056 0x1a2c1a7408580c6 0x2ec41780850882 0x2ce43a5438780c6)) (q (w 0x19543b582cf037a 0x1104345843b00de 0x85c05d882f010a 0xe1c416822300c6) (w 0xe1e3df80250f12 0xe2e25782f30b65 0x275c1c385d10ca2 0x354404284410d16))) (q (q (w 0x20bc0318217069a 0x17242a440858176 0x20ac1898701029a 0x194c328838b09d2) (w 0xa3c3458973083e 0x184c4eb841d0fd6 0x174405d882f0c22 0x214410802f00c6)) (q (w 0x8a4372876a842f 0x1efc01287890cba 0x2ec41786150f4a 0x8ac1974313842e) (w 0x2884438810f069b 0xbac12e86e50a4a 0x1f543b58623037a 0x25cc3df87890e52)))) (q (q (q (w 0x179c3d2882d0bea 0xb7401286090c2a 0x275c20e87eb051e 0x2ec41786110c26) (w 0x208401780630ba2 0x4ca10bc217010a 0x1dac6dc85bd00d6 0x12bc41582f305f2)) (q (w 0xc4c2c3821710fa 0x184430a868b13ae 0x18c01285d10c26 0x1ae05d882f005e) (w 0x7c40fc88a70e95 0x6f45668ddb0452 0x943c48223005e 0x1bc2c3876b0f7e))) (q (q (w 0x1be05d882f00d6 0x18c03782ef1059 0x85e035863280df 0x17142fe891f0f49) (w 0x85c41682230c4a 0x20bc012878907c6 0xa3c3df89730176 0x208427587eb005e)) (q (w 0x85e031806f010a 0x8a432d833304f1 0x85c00f42799bb6 0x1fac1478279105a) (w 0x1e2403784eb0ed6 0x2ec4178063004a 0x2144b988210f7e 0x1e9200fc06b005e))))) (q (q (q (q (w 0x20bc31185fd0586 0x1e2411185190176 0x7c2a6882d004a 0x336a00fc7bf00c6) (w 0x704516402f81d2 0x102431a406b8a5e 0x2162978d2480df 0x18cc2a389f10601)) (q (w 0x943c480e90c6a 0x1efc00f882900c6 0x85e11b8c128177 0x1efc0f580bb105a) (w 0x943c4801f1052 0xae2012c7290faa 0x103c31840bb866a 0x9e617d8dc0846f))) (q (q (w 0x21c1a9813f08cd 0x4fe1ab835f0682 0x141f683ff0591 0x1724241800d06ae) (w 0x127468284a317aa 0x33140a0400584da 0xdcc1d28286801b 0x27520a0c08d13f2)) (q (w 0x18dc6a1880d06d6 0x18ca161c0e90ab6 0x175a03ec8ed00fa 0x9cc23342eb8926) (w 0x18842e2849d028a 0x512177c919139a 0x516043827502ae 0x30e20abc57d0b41)))) (q (q (q (w 0x11ec2388347068a 0xc061d3840f0e4e 0x14ac0a189a9105d 0x114223806c8627) (w 0x1c9c17b83450676 0xe9c20783010c62 0x12544de88ed0626 0xc4e4338861053e)) (q (w 0xbdc3cc83470fa5 0xc0418987270c62 0x103c14f84950cde 0x18c217bc867103e) (w 0xc0417b85eb0b5e 0x103c14f84950cde 0xbde1d38867103e 0x16a180c3070df5))) (q (q (w 0x153431b405b884e 0xc4e074890e860f 0x16ca199c48d0961 0x22cc1874341866a) (w 0xea427343538146 0xe1e19a847a86d7 0x102457e43c3874a 0xc3c02a43d18822)) (q (w 0x13a1ffc00106a2 0x2242092c127024a 0xbec219412781e2 0x2ce0fc80b2883b) (w 0x22405944318132 0x99c05d40b38132 0x2ee24a88f709e2 0x10c2223c533065d))))))))) (q (q (q (q (q (q (q (q (w 0x26c1f04451811e 0x11de248851688b7 0x22f207cc0f907c1 0x29e439e447b8722) (w 0x133e2058958892f 0x1c0417d80930865 0x24e14783430702 0x265c27181d703d1)) (q (w 0x7a662d879483af 0x28c0f480690f11 0x40422241e9892e 0xe0613388f68687) (w 0x2262219c49111a9 0xd0e14b88410686 0x104c205896f19d5 0x29e4034449793f2))) (q (q (w 0x12245e280e480d3 0x23ec0a540e59456 0x7e404783ad03ca 0xa7405d82be83cb) (w 0x14fc04a801b02ba 0x6943cc82910cd6 0xcd433c862d0f1e 0x26740db81c90f26)) (q (w 0x1e043908377114e 0xe94089875d0bca 0x25610081e90932 0x1e6430a866b0d1d) (w 0x37cc3c98229034a 0x12643c08721030a 0x2ee14f878f0226 0xf6439a840d19d5)))) (q (q (q (w 0x1e2c1a280bb0c56 0xe94112875d012a 0x18b42d340958932 0x8b41f78403065e) (w 0x1b8c31281b70392 0x2543be85fd114e 0x1c843ae8499044a 0x1e240f2873d0f02)) (q (w 0x2563bf879700d2 0x54c0db8231033d 0x32ec32340bb8aee 0x15dc0a982311982) (w 0x19c419a8470830b 0x107c213840f074a 0x6961208986833f 0x198c61887a30c65))) (q (q (w 0x1a44528788857f 0x182415f8792875b 0xe4c0d28896857f 0x199407e844300ee) (w 0x32e4511894114da 0x2a2c11487190f8e 0x44c15f899d1626 0x33aa0d2c75d0c12)) (q (w 0x8a42058a8b14c6 0x2bb431a86331a22 0x7a42f28b390cf6 0xf6606385930efe) (w 0x122620783a519f9 0xf64117860f0ef9 0x1dfc3cc80c715da 0x1366074814a87b3))))) (q (q (q (q (w 0x331c3c583450d61 0x1e0464a88ab08b2 0x138c2cc878e89c7 0xf8c2098ceb09f6) (w 0x138e30d84c70c6e 0x138c20583070295 0x4841ec879309b2 0x1cf40d287990912)) (q (w 0x2541d681390eba 0x1dfc034878903ca 0x1e4406d8792812b 0x223c24e8a8b0a32) (w 0x1e3c39e837304ce 0x280c046839706c2 0x36e2eb847d092e 0xafa0d2c1b707ad))) (q (q (w 0x79c3ae8139136a 0xa6c647873d011a 0xdca06dc78301b6 0x8dc04681350952) (w 0x4d62eb840f0cca 0xdc454c8d6b182d 0x28c09a83c1011a 0x4d60f480db0bca)) (q (w 0x4d40f2cd370e79 0x19946a48236826b 0xdcc1338d370782 0x280c04683610f1e) (w 0x11f406d8135092e 0x36e0f485e50bae 0x12b40d3841319d5 0x28f4575877d114a)))) (q (q (q (w 0x36c3cc808d1642 0x1a43c4877f012a 0xd24034878903ca 0x1cf206dc0690f12) (w 0x1df41178d370dc6 0x36c304860f0f32 0x36e03487890efe 0x1a60348d370f11)) (q (w 0x2440f38ab703ed 0x263c057822900fe 0x1e5c3ae80270cf2 0x44c04a878301b6) (w 0x1a6034873d0efe 0x72404ac53f0521 0x2c3206dc195004e 0x5844d9814d04a2))) (q (q (w 0xe4427c8178826b 0xe4c1a14179874a 0x3a450141e5868a 0x53e1fe814e83d3) (w 0x5b62e4816d08dd 0xafe2fc85fb0561 0x12745ea847f0af9 0x43608684248687)) (q (w 0x18a464d8c67088d 0x2c05843618d7a 0x58a007c277001e 0x48c16542779bc6) (w 0xc9c403820e8597 0x73e02881cf0246 0x79c17d807f1655 0x57c13b81390d26)))))) (q (q (q (q (q (w 0xeb61d2862a872f 0xf661a2839106dd 0x110a212c5271869 0x1eaa07ec3db01fa) (w 0x16721edc60f01d2 0x9f41b944438a62 0x111e2e9860b0c1a 0x4fa0e3c1c71285)) (q (w 0x14dc291826d1502 0x11be0ce8e14827f 0x43e0878123056d 0x1d32091c4231129) (w 0x226224bc74b0722 0x239411b44a98722 0x97c26f827a895b 0x14641338c9284f7))) (q (q (w 0x137e1d385ee89b3 0x7f619a84e503f9 0xbba271c11f0955 0x2452177c6210bf6) (w 0x1a7416444e78cce 0x13be64d832e89db 0x9b4686816d06ad 0x121c0a88c9082db)) (q (w 0x54436d820289e3 0x25c00a86af090e 0x17642178644802b 0xcd421b8676812f) (w 0xfac1808b748407 0x10be09280368603 0x1812214c4291b9d 0x3a44714437890a)))) (q (q (q (w 0x1d340008820890f 0x144e000875089e7 0x1f12032c06500d1 0x76a28bc8530262) (w 0xb6a292c8610262 0x31f41514549881a 0x2fdc26142a3854e 0x10ac19f8485155e)) (q (w 0xc84193831d084e 0x10a460042a78ada 0x17fc1d584bd05f6 0x19040a985c50b8e) (w 0x48c1538bcf0c8e 0x15b41908327063a 0x10be19a842e854f 0x65e2d281970b39))) (q (q (w 0x1a62242c40f0c6d 0x1cc1b944bd844e 0x103c66c44c380f6 0xf242764577874a) (w 0x1164029800705ca 0x2c406e80d708a6 0x72c39d4007822a 0x1d040e589d080a7)) (q (w 0x1d6c333887c81af 0x1d5427485e50262 0x35e39d874101ae 0xd8206ec55100d1) (w 0x37d412e81b7024e 0x46c112871d0e86 0x99c267412787f6 0x14642a582db093a))))) (q (q (q (q (w 0xf2620784851c0a 0x14cc25c822501c9 0x203403440e58a42 0x1546559806889db) (w 0x41c01a840501a9 0xc9415b869d0dea 0x15c417d82c90612 0x14c2cf8b270b4a)) (q (w 0x99c135896500fe 0x1d0c24f849d0022 0xf1430d83510e3a 0x4618786cd016e) (w 0xc9430384190c89 0x16942b884b90636 0x171424080530b3e 0x1d0c23184970022))) (q (q (w 0xf1418783510e3a 0x4414384ce8023 0x461878495053e 0x1d141d285b10791) (w 0xd1c28c82f50022 0x152c2078e0505b6 0x461878069090a 0xc3c1a881d90e75)) (q (w 0xe8c39f40118022 0x8dc2aa80691c26 0x103c00887550ce2 0x19c44874011861e) (w 0x2de242830e80a7 0x7141a388ad1405 0x156c2ac806905b6 0x1d5405b85190a8e)))) (q (q (q (w 0x103c008875100a6 0x8bc6674011861e 0x14e008860f0e7e 0x86402986710ea9) (w 0x1cfc187840f0c72 0x24444dd80110c1e 0x4618780110ba6 0x14e43a1871d075d)) (q (w 0x1d641118bc5127e 0x1d42029c73b0022 0x1c743a180e50e2e 0x1a40088759061e) (w 0x1d6449f873b00a6 0x8c42cb40538022 0x220a05bc5f71982 0x284c008c0530022))) (q (q (w 0x331a029c2250bee 0x19ec22c84fb0b26 0x238469c83e31bc2 0x4e43588c950a32) (w 0x46c4ea88a50ea2 0xc3c31d87430692 0x1a400881310bca 0x23402987590c1e)) (q (w 0x86439f40e5861e 0x1cea072c22101ca 0x4418dc11b1b8e 0x205c6f08e04864b) (w 0x84410981730182 0x1a402987590c1e 0x2e3a029c30f064a 0x39400880530452))))))) (q (q (q (q (q (q (w 0x8bc5c8801080a7 0x222a029c0530e7e 0x1b22072c2731462 0xc96312899d07c6) (w 0x253a0a4c14900d1 0x10ec4f543a389ca 0x290c03443c98cd6 0xe2e2a7838a880b)) (q (w 0x150c2a9806f05b5 0x33fa231c8c30c12 0x19c420885bf1222 0x125c1ba8634892f) (w 0x131439d43758ce2 0x125e1ba87550ea2 0x15fa25cc1fb1069 0x3542252c4a50ab2))) (q (q (w 0x129431885bf00f2 0x23b43ad887d049a 0x19bc25c874100a6 0xec44434079892e) (w 0x14c3ad80790e8a 0x1aec3a540798e82 0x16fa03cc66f00f2 0x19bc46188d30a96)) (q (w 0x1a43a080530eb6 0x443a0407980f2 0x936332875b0023 0x1d6c461854b0fdd) (w 0x125e126801111da 0x16fa0c5c18b0e99 0x23b4319863514a2 0x129612680110eb6)))) (q (q (q (w 0x8a432b843b0315 0x14243a081c5094a 0x18d417a85bf0e96 0x1d6c1ba87550c66) (w 0x1a4126801111da 0x9366ce818b892e 0x93403485551185 0xdd6029875b0cc6)) (q (w 0x22946f0818911c1 0x664148449780d2 0x2c4c0788397094b 0x167c48387510a36) (w 0x107c53685650b1a 0x1d1424b874b1162 0x21b40e7820f0642 0x9340348a5b124e))) (q (q (w 0x1d0c39f82410e32 0x14c3ad86090e3a 0x1cec1ba87550396 0x72c5c3818b0236) (w 0x62c39d83750eaa 0x9362958a8c841f 0xada107c20f0e81 0x1fa45dd4375861a)) (q (w 0x125e0298740872f 0x852262c6610eb6 0x1bca2bfc8af0776 0xd141014597858e) (w 0xfb41854203881e 0x20c088835905ce 0xc2e0218bb685cf 0x14642ad80c70b3d))))) (q (q (q (q (w 0x18d42048aa28b33 0x100c13c459d9186 0x754311862509fa 0x20ba13cc5fd043e) (w 0x169e33289390ada 0x114a2d5c5ff1615 0x108c5aa8b2b018a 0x5c60b88068818b)) (q (w 0x2422243c48700d1 0x6bc2c645af85e6 0x18e430583d0835f 0x89c5df45b18c66) (w 0x1f222e6c0830b67 0x2e322f3c8290002 0x107c4fe45eb8042 0x195c3278143106e))) (q (q (w 0x142415a84c70f52 0x16c431a83d10812 0x19943ba87c907fe 0xf443f0886087a3) (w 0x179c3aa88290f92 0x179c53c875487a3 0x16c64ea8068898f 0x43c01481b702c9)) (q (w 0x9d417d869508b2 0x2f2c00484ab0936 0x34cc3148a3310e2 0x261f9891901ca) (w 0x1a2006c6910019 0x155403442758ab6 0x155e2ab80688aab 0x1a22a2c54500d1)))) (q (q (q (w 0x1574034455b8abe 0x5d60bd81748abb 0x1a20a5c17b0295 0x152c03441898312) (w 0x157e0bd85628a97 0x1a20b9c17300d1 0x296c0344563924e 0x181640180688bcf)) (q (w 0x31a303c6f100d1 0x22e403440c782f6 0x18ae52980688c33 0x1a20d3c17b034d) (w 0x12403446459726 0x192669380688093 0x1a2327cdb700d1 0x17cc034465190ee))) (q (q (w 0x194e38b80688be7 0x1a2287c50f00d1 0x5ec35f44cb8996 0x1a2e38680688cab) (w 0x1a2347c90700d1 0x1b7403445038a06 0x7ae0bd81ea8d23 0x1a2161c2c300d1)) (q (w 0x1f403442d585aa 0x1a66702806880fb 0xe5a30fc61f00d1 0x1674034417b82f6) (w 0xe5e0a588ce80d3 0x1d6a2cec72b0f7d 0x19bc4338a791382 0x179429281310ef6)))))) (q (q (q (q (q (w 0xedc28b469d8ce6 0x179433985250c32 0x1a743e687cf0bee 0x1a7448b81fb0cde) (w 0x182c2a586e0876f 0x1caa292cb890b7e 0x179426f85ef076a 0x1f042f080248cdf)) (q (w 0x1f3446b839b074e 0x7ec33787d70a4a 0x144c3e243b7876e 0x1d344cd87448a27) (w 0x1e400080688a4b 0x137c012863b00aa 0xedc33485ef076a 0x1ee42ba87cc80ab))) (q (q (w 0x1492034c00103b6 0x15403481e300fe 0x78409c81490a26 0x941cd83b1076a) (w 0xedc33484df0bde 0x152c16d405583f6 0x1e606b875880d3 0x1caa06bc5131049)) (q (w 0x17943aa81db0cce 0x185412088b683c7 0x1f34482839b8f62 0x316c2f287d70f7e) (w 0x27043b543b59196 0x316c000882d076f 0x8943d6839a8a4b 0xed4292874b0eb2)))) (q (q (q (w 0x17943308667098e 0x270c4658c5b00aa 0x17dc5d187508737 0x78c3ac875b0c32) (w 0xe6c02a874b098a 0x1f020f1c9c318b6 0x6ac566893b13a6 0x1c43dc81f303ea)) (q (w 0x5241fa85171346 0x1cac0f1859d03c2 0x1542f289c30736 0x7ec465807f18b6) (w 0x1fc1128bbe80e3 0x316c03880251196 0x78610787588357 0x316c03880250002))) (q (q (w 0x6ae46580890356 0x1ee43e081fb02b1 0x121c3e289a313a6 0x9446583f500fe) (w 0x6ac3eb8c5b00e2 0x2e8c012415980aa 0x1a143dc41e383b6 0x78c3e28ab503e7)) (q (w 0x1fc2fb89d30f82 0x232c0ed811507ea 0x1f5c62d8071004a 0x6ac02a81590f9a) (w 0x1541da87ce80ab 0x12d202ac1ab02b2 0x52038c14904ea 0xec4273415981c2))))) (q (q (q (q (w 0x435d80248357 0x164c0ed874503c7 0x38020fac6670342 0x941d38237107e) (w 0x76c304818b0002 0x8de33381a10b26 0x164c0ed81e30eb1 0x78e11b86670342)) (q (w 0x35c00f85351359 0x7ec460899709be 0x1540d081f503c6 0x43f5401f8cce) (w 0x6ac00f41a18e8a 0x1d64000882c803f 0x75c0bd80548357 0x94333863b01be))) (q (q (w 0x76c333820f0002 0x2b2c0eb40df8b26 0x88c02a417b8cce 0x14d403c80d683af) (w 0xfcc00080550c52 0x37c0bd81ab03ae 0x942c981db003e 0x15200fc66702f6)) (q (w 0x7c0ff8207072e 0x4c433e877a803f 0x13a46c788670bca 0x4c43ad88c10ce6) (w 0x15400f89c30bca 0x6f4110891280f3 0xbdc0908055146e 0x1e428b875b004e)))) (q (q (q (w 0x270c3958cfb0ff6 0x1e600f85e50262 0x37e00f86730cdd 0x37c03c867d00a9) (w 0x179409889c30eb6 0x1794098877b003e 0x7ec2c981db003e 0x1e616381ee803f)) (q (w 0x337414e854f10dd 0x37241d6861d12ae 0xe9419a84eb0502 0x9bc01181d081bf) (w 0x5ee0ca898f0162 0x13ac42982730705 0xe6419a81fd0582 0x1fec00d85c304ce))) (q (q (w 0x2c41ac835f107a 0x20c2008ca1131e 0x161443387e50e72 0x6e417877b0b26) (w 0x2ea20ebc2231391 0x1f9439c83610806 0x17b41b741db844a 0x1fec19e85e7074a)) (q (w 0x1ed406d837f00fe 0x2dbc07680f104de 0x36e114877b0e72 0x18b42818c270ff5) (w 0xb2429084ff10a6 0x9e431286230806 0x36c14882c70bfa 0x1f9439c85930bba)))))))) (q (q (q (q (q (q (w 0x8945d08c670cf2 0x1dec0db801f10ca 0xa6c013887881b7 0x1dec06f85030ff6) (w 0x17b206fc01b0722 0x1ed403f83d90bce 0x326c0ed8b6f04de 0x36c41e80df10a6)) (q (w 0x319c33c82290036 0x89412e81b71742 0xbd206dc7cf0ef6 0x3b633880df91da) (w 0x36e00d80db10ce 0x1f3a00dc0ed0035 0x6c43380db03ae 0x12f43bd401b8ef6))) (q (q (w 0x9c46887ce81b7 0xfe42e540ed8ef6 0x20f402684210a0a 0x6c3f2873903ca) (w 0x164c3bd8585105e 0x183435841db8ff6 0x7407681db068e 0x128c4e685c10b92)) (q (w 0x2a3c0a1853b15ee 0x36c4338585105e 0x79206dc5930ef6 0x128441e826712ca) (w 0x76e2e085db0bba 0x2a641b8838103c9 0xaea0f1c3450726 0x141436283e90842)))) (q (q (q (w 0x108402641e5801e 0x12840be85c90906 0x20f42f581e511ee 0x1f9439c81db03c6) (w 0x742c2882f0286 0x14dc04687fb0ef6 0x164c2c2882f0a46 0x36c29a88670036)) (q (w 0x3b400f88650ef6 0x164c6ce85ba809b 0x134429801b0ef6 0x3b609d89b281b7) (w 0xa042f58139096d 0x3b43fd832b09d6 0x13442987390b26 0x319c18486eb0a32))) (q (q (w 0x33241718c770fca 0x171c571882f0c52 0x1dec1fd82270c4a 0x13600d80db10ce) (w 0x6045d480eb01b1 0xb8c02681bf0366 0x2a9c6338c770c52 0x6c1fd82271992)) (q (w 0x1363bd80db10ce 0x263c51383930ff5 0x69405740d9868a 0xe4c3fd80271366) (w 0x79c09c811f149a 0x107c41e80d900fe 0x2d8c086845310d6 0x161441783e900fa))))) (q (q (q (q (w 0x13400d877b0b26 0x36e24c87ce81b3 0x36600d80d910ce 0x214c00e89cd08cd) (w 0x1ce4433853d0586 0x36416687090ef6 0x3ae3f28593009a 0x3aa076c0ef0869)) (q (w 0x36e00d882f01b6 0x138a075c04d0ca5 0x4361f9816d027a 0x119c086808313c1) (w 0x2b7443383f308b2 0xac436980db0b0a 0x1dec3f2873901b2 0x1f3a06cc5930036))) (q (q (w 0xfec48c40db8002 0x20bc00d80eb10a6 0x1f7469a410d81b6 0x18dc24089f503ce) (w 0x15541618d4310a6 0x434433413b89f6 0x13406d882f0276 0x3ac22a885281b7)) (q (w 0x18842e38357105e 0xfdc22c82e305be 0x43606d80d90036 0x128c09dc1391149) (w 0x214c22c8cc705be 0x161441783f901d6 0x364162810d10ce 0x1dec00d804d01b6)))) (q (q (q (w 0x1f3a00dc7e50b26 0xcb200dc01b0226 0x35342a8404d80ba 0x1554319860b0c1a) (w 0x18c1ff876080bb 0x1554319848700ba 0x1f0420f892a81b3 0x274c2298091002a)) (q (w 0x34343dc8b250156 0x17644e28083022a 0x16fc28987b70f36 0x7c05183e30f96) (w 0x182c47685d30aa2 0x121c02e806307fe 0x1f5c06c85550c66 0x121c02e806307fe))) (q (q (w 0xc2a02ec5550c66 0xc8c5c189b30326 0xfcc1118d8080c7 0xde429f832e81b3) (w 0x7340ad851b0a52 0x48c0a985a3125e 0x176c2b68ca9054e 0x14f4166870881b7)) (q (w 0x26000800881d7 0x345a086c3310c3d 0xd144ef41238272 0x6960608cb88303) (w 0x19020c4c18911c1 0x10c1e387130af2 0x2dc51582330832 0xf62021c5f70bb2)))))) (q (q (q (q (q (w 0x71410b41bf811a 0x76e1eb80ae838b 0x190c36c83c70779 0x30320f1c93f0bee) (w 0x796140808f0692 0xbba0f7c21f11f1 0x5520fac5270802 0x2f6c29d89cd0916)) (q (w 0x556295814302d2 0x14ac0a189490b3e 0x2eac43041698382 0x154110877b003e) (w 0x1d6a0ffc8650f9e 0x7fe0ff820794f2 0x179403e867b0911 0x7fc53c875b0036))) (q (q (w 0x1f44e0886680fb 0x1d6c00d88610ef6 0x6c430816914f2 0x1f63bd8a790eb6) (w 0x81a02ec2d500b9 0x214c03e882f0002 0x2704430407d8f9e 0x1fc5ee41ff8036)) (q (w 0x26d409c81e7040f 0x1d6c00d8861042f 0x1f43fd877b14f2 0x278c161407d8f9e) (w 0x1f43e78001105e 0x29e43ad801b10c2 0x29e40ff875a8037 0x1dec00d88670f9e)))) (q (q (q (w 0x1f618c832e8037 0x1024554856f0c65 0xe120ffcb890822 0xa9400d42379a22) (w 0x1609f800484f3 0x4fe1a2839319c1 0x51c2e285050939 0x87436086230806)) (q (w 0x51e6338c770a6a 0x1ddc10ec01f0ee9 0x79c13381228577 0x31c3e441239a6a) (w 0x13cc3e040c7837a 0xb0e0d087b88583 0xb1620484111541 0x118a164c37b0ec1))) (q (q (w 0x20c05c42cd8ce2 0x1204291849e8173 0xcd4272874e85ab 0x50c59f42ef8ce2) (w 0x1f143f0882485ef 0x1d8417b805c8617 0x12b418587e10f72 0x6c338854305a6)) (q (w 0x150c2568025059a 0x68a17bc67105a6 0xb6c2a9833109ea 0xb3400f867105ee) (w 0x1a343388c1e8347 0x164c01287e11716 0xbde33882cd0036 0x19dc238820311e9))))) (q (q (q (q (w 0xbdc20783c3074a 0xb3433881a3066a 0xf8c63d80108347 0x1534338834e8023) (w 0xbbc2c841a38346 0x1374208840f0b7e 0x7c069854d091a 0x172069c1a30ce2)) (q (w 0x1ee439287b7000a 0x19c41f181a305de 0x34c01287e10616 0x18c4166801b0ce2) (w 0x18e2002c6710c16 0x1600285bf0ce2 0x3804002840f0c71 0x19c403740058ce2))) (q (q (w 0xa92002c0050c1a 0x6ac3e6406f8c26 0x68e206896881a7 0x1eaa101c3e318b1) (w 0xb6c20988e115f2 0xa9670080050616 0xa94166c34912dd 0x52c0f342a58616)) (q (w 0x23431b892d05df 0x2134152860d0816 0x2d7c42f42a58616 0x27c47342b5856a) (w 0xbde2cb832a813f 0x187c2de84f50b05 0x11400d8d0f0672 0x1bc6bb404590ba)))) (q (q (w 0x1be00d885d1a1e 0x6a062c3e50189 0xc5c51f430b8876 0x107c0488457015e) (w 0x139407982971082 0x68a191c393068a 0x255c16d81770baa 0xeb41d2828109d6)) (q (w 0xd3e335801a8347 0x78c4eb82290e35 0x143c312887f0ba2 0x89427581490962) (w 0x17dc3ea84c7092a 0x1e38bb2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(2,16980516960),(3,262472608174124453162366738452),(4,20771459314108127024225703540319133702),(6,6788964828458942955605),(7,97926090784102505085403161),(8,8154145497548413657173),(9,237708971094752496350132379657),(10,2393579374873551648483663711232004),(12,64878099054599),(13,2080894),(14,22542136057861),(15,2040049),(18,17181605972),(20,9740205143287027277828),(21,53332153114649),(22,534852968530387177594783252633),(23,140754468823269),(27,9445732883617782431840),(28,66498742336049359281422377),(30,7119417958886962507314070311993410),(31,171521921333258142670706696674483775225886),(32,572024231006421086),(33,11602063207604227009051280207688618465719287414790),(34,337599324836331229620299467995115999199276),(35,131957435752551),(36,8892253974920707538988),(38,12396716473473078755361),(39,11678236816),(41,83571407069208),(42,2039852),(45,572010484828872721),(46,140754468872236),(49,152462618913085260222508364629831865016326),(50,1062975419630534700),(52,1139541012484030508),(53,4612194978516494032937),(54,9445732885817342435424),(55,614089892989480783238155468844),(56,1139536614974324780),(60,2535571098588289134630544395599878),(62,17614238560735380040744109782501294086),(66,69827377897517),(69,120960776315033),(73,1405107578398976210923414680222523375261073433),(74,311979932621604251562217111558),(75,4686022500403057770527),(77,15168397467),(78,118208305766544),(79,14430150810),(83,680083678659026964),(86,4462655055600683461754910040096809),(89,1769625),(90,968391030222299284),(91,4686035980963893706799),(92,50033483800601),(93,4685936901221127634985),(95,9445818464106740031689),(98,69825498669141),(99,131944684036137),(101,4169419074803962847252),(102,108312969183333),(105,138552693424252),(107,125358553890916),(108,4612194978517299503149),(109,21103948884453163779499441867626586118),(110,132507057823788),(111,1153060607122980960),(112,53332488216599),(114,563005484933226573),(115,387334858533429264),(116,16980599013),(117,307042983687591156904182169644),(118,12913288357382577635351),(121,999917329072070758),(122,15168430299),(124,75566055071195379098968215),(126,122609909063777),(132,53332622876703),(133,116004986986521),(134,633898146676459623464479490092),(135,14462684238689358585862),(136,22541666254865),(140,62128917282833),(142,463903200232415267),(143,3579082704007775592465),(145,8117526740525082615909),(146,95668317397088),(147,45943793286291229067517976),(149,10805772385),(150,9445872512800631988344),(151,26391030816776),(152,8523808833),(153,66498742336049359281397801),(154,470439280223012950345276137480),(155,3726467505962992566307),(157,1744933),(159,1031442526463664276),(160,8412706206641659936864),(162,454914145603887109),(163,309515538297667637956064018477),(164,15369281580),(165,15302172717),(167,563009882509910036),(170,38085332781977117871415337),(171,7423673909982550669264804961976366),(172,19608202266204861335764006645314805764),(180,567515682234015785),(181,68726724976685),(182,2535551292152824576236997109293062),(183,68727060832301),(184,102816082649132),(185,129205167022124),(186,102266259726381),(187,72846414752968926645887181),(188,5030631864863970247971744441483360),(189,2271810633897112391027837922082822),(190,30528697701513611872092164),(191,4021719004379605180441),(192,968391031363125350),(194,572013781887344681),(195,101553901355202207348424720),(196,9335043396030868791340),(197,139098422247448),(198,17614238565688953697295518918458474502),(199,563005483120959529),(200,563012082338439233),(203,62129655382063),(207,76473450380646053376155735),(208,954873082366459969),(209,1085493418573504608),(210,139102919311547),(211,14698373165),(212,90716420538408),(213,1135023664531472449),(215,1080995317913477223),(221,8154447287659701805158),(223,120960709206112),(226,4612194961473526931462),(227,508966138030694417),(231,77078245214704723898671121),(232,277313379838514095941922979846),(234,8389353531),(235,562985690569449504),(236,4169419077002918731817),(237,25993602366300990963056648),(239,118761551708253),(240,10201563160),(241,2631799667303332225992314524755017501482950700),(242,125908377215129),(244,139103590563942),(245,1080980464439009325),(246,69827377766445),(247,8389361723),(249,7379206589574201999392),(250,37783101282028116106354694),(254,8892299027961961300064),(255,1153060599270735916),(257,121504558719041),(258,9445872513899808006240),(259,671076481015029785),(261,18611342116594985533689393480256978960),(263,16979787800),(267,508946894429691929),(270,16711024680),(282,1135035763589218428),(283,9445872513899673894952),(284,19345137664821423367127046),(285,4169292948172920094745),(293,64878568857667),(294,508962288599146537),(295,5192893616968504065860734058627220),(300,35738289045529),(305,963840147165290563),(306,3726688208735562678276),(311,34636696854548),(314,139104127590444),(315,79791760641907464358526992),(316,77380476912861037133086816),(317,32040223973972566092587012),(318,1053962173867958469),(319,84115861086244),(321,1126020867618955477),(324,77380144776890474221011040),(325,21762362033678585266511876),(328,38083487868848175575072774),(329,9261296970277437530260),(330,3763523139640452431888),(331,118210990497894),(332,14362935495),(333,13423403111),(334,14362927207),(336,2555863417152310649942924664635398),(337,97926681115946059326627910),(338,626466573336097906924211331137),(339,2576158207668988363872333965107206),(341,68726725247041),(342,1783450743219552262),(343,121504424362049),(344,1783483732595408962),(345,1751925545827958790),(346,8744788135108085153892),(347,1765436344710070278),(349,8053981224),(350,532377692803829541500300632096),(351,1783494180170465346),(352,117661972496470),(353,116561655562312),(354,1139539363417030720),(355,1841997538375368710),(356,14227406873),(357,508960090381361169),(358,139103993241702),(359,14429962393),(360,37783101169427679994691590),(362,58830650449956),(363,53332622811168),(365,15705260236),(371,32039670535600664717017113),(373,1126028565005615207),(375,15302033453),(378,1153060609606721632),(379,277323052352001761485994983430),(381,1769972933713297474),(382,69827377799213),(384,20771337607270500295418612381288480788),(386,8449599696438547783828),(387,1139548160853319900),(388,1751958535203815490),(389,122609975935072),(390,118781131196211020866011172),(391,116556755902488),(392,277331515939669833294700625964),(393,1153060609002873052),(394,1062975420436652134),(397,684600474036707352),(399,68723839205401),(401,596752086557575833826491629593),(402,35228314792858105218818853684023623721),(404,12396644407632368042000),(405,12396716465226405969936),(406,12396716473473078755344),(407,262470491963644309505084358662),(408,132505178579040),(409,1062977070777532518),(410,132505178546272),(411,14610393299268996825094),(412,132505178087520),(413,1080978823225868432),(415,19608344257929180757610945773991755782),(416,77380144857966264442232928),(417,110621361574204083337199662),(422,17614096549201299612075530763752308742),(423,141303418437728),(425,101165338452033),(426,454889953395154949),(430,125357748953229),(433,807172572726217250026364936227),(434,360328107062009881),(435,9445872513898533003448),(436,1080899647985524776),(437,139102516355168),(438,32039744327097051387052036),(442,18777394186686804703691756856387174406),(448,108308808376356),(450,128657491853352),(451,77380144776890473952575584),(453,77380144857964065217855693),(456,119311441764448),(458,32040260867454665727688710),(460,119311441666144),(462,119311441272928),(463,69827377668155),(464,153824745646596532329866161666842381303812),(465,8892402624498562048102),(466,119311307448416),(467,136903762026592),(468,119311307055200),(469,314473947251642101741538902022),(470,1031444725486919776),(471,309507981847180723676328042502),(473,119310501748832),(475,7821982499334315843609),(476,9150562459341049888865),(477,125359560679527),(480,9150562459340244189281),(481,77380144776888824685133920),(484,9408965510004294336608),(485,68727664713793),(486,128656552190107),(488,9335133481763955671136),(490,4300185310526791100065349634301958),(491,387334858734755856),(492,990910129816895584),(493,139105066057786),(494,2535524052635556007099489067450374),(499,68726725288027),(501,68725584338964),(514,9445818464105128927276),(515,121510733455456),(516,139103053766752),(518,121510330736736),(519,139103053717600),(522,50583642480660),(523,138553297895521),(524,2576128490155725788161253572739078),(526,311992929976338370547667189790),(530,563012082606833724),(532,4353868498393568370719),(535,633898146086073738915277381728),(536,14496768148),(537,129206710657126),(539,508965588677648429),(540,140202699612256),(542,122609976205408),(543,140202699120736),(545,508967236401733677),(546,1144036915529629793),(547,9335183025764078002324),(548,1157564759124410465),(550,277327586008310771481005129734),(552,14497259673),(554,563009333827960900),(557,9224389972431117967570),(558,122610379268192),(559,141302211256416),(560,122610110832736),(562,76169705891856856162017365),(563,32039854976030798694629380),(564,121510599204960),(565,141302077005920),(566,141301808504928),(567,531481387455733807),(568,9445732885817342951520),(569,3763342978062366261264),(570,9445732885817342558304),(571,9224444023324234039398),(572,1157563659344281697),(573,968391031161798752),(578,1139548160517644384),(579,140754468773932),(580,139102516748384),(582,15369789542),(584,15772442726),(585,128658163130471),(587,10201587736),(588,68725986828313),(594,38083487868844327284375558),(596,999917329072046176),(597,277330608654923735874344075280),(601,9335119974268909715500),(604,140754200338534),(605,563012082606972988),(608,139105067024588),(609,120960574849179),(611,16107864176),(612,508942496182009897),(613,9335169524311379607596),(614,131406874599526),(615,1139531116745236676),(616,1126025265262452839),(617,1071984269831225446),(618,1148550411499913318),(619,1044959371652808806),(620,9335043410322975989829),(621,1071980969417031782),(622,132506789388390),(624,128108474212454),(626,132506789159014),(630,129207985799212),(631,20771236180361458430016390423505928198),(632,4686004481607575347235),(633,963886878691082305),(634,1117020815994978407),(635,1117024664621219943),(641,132506519912492),(642,262470492258837264976979705860),(643,837739354041679897),(647,1058473471150161964),(650,4612194980717128228937),(669,58830650449961),(671,34636696854536),(674,132507057872940),(676,1053963823471042656),(677,139104127639596),(682,139104396091436),(683,132507057627180),(685,139104127393836),(686,130307497500716),(687,9298240007368015970349),(688,1556633),(689,137451504263212),(691,531486885618180166),(692,68727060521005),(693,77380144844453266335596646),(695,1139541012482883628),(699,626466576656966763134902763616),(701,1026877344453230628),(702,13503584176538450182190),(703,76473782489598326387982439),(705,140203907735654),(708,140203773485158),(710,1080995317913337959),(711,1144046262788374702),(712,71335183677961896250147016),(714,1153060609606533307),(716,9335119980310385508393),(723,77682818917565372318875732),(725,572022031446270014),(726,14227767320),(727,8707908163812567130214),(728,15369142316),(729,68725181358100),(735,139103926198368),(741,436899746557763616),(742,68725181358105),(752,68725315903513),(755,129205368479788),(756,527425930801910036836127645732),(757,202684525636165649),(760,71637267518373420261245076),(761,129205166882860),(768,563005484933161020),(770,132503030710316),(771,65894279507321682668453932),(779,563012082606768187),(783,77380144857966262831267884),(789,1085495068914647084),(790,125908377215072),(791,14429659232),(798,277327888645634573858154684436),(802,1085497816954929196),(803,69826371108926),(804,8560320691627646812204),(807,8892362058013229547564),(808,1139536614571597868),(809,15369674796),(810,125348620902437),(818,141304359002208),(820,141304358969440),(821,141304358903904),(822,589329580382334801955929825321),(828,68723839320089),(829,1157564758855909473),(831,1193490187418648580),(832,9335178517759625265236),(833,1769950939722072068),(834,508960090381426720),(835,1787965338231554052),(836,140204713017564),(837,129205166841900),(839,1139536613295833132),(840,1085496715362746412),(842,3252489),(843,900775456516120640),(844,1139548159443836972),(845,3219725),(849,216057927589922),(851,3187055),(853,563005484932898857),(854,137997098590273),(856,1126015362812125220),(857,3219739),(859,508931499656159237),(860,563012082607030308),(861,140754200207456),(862,35738154770449),(866,3219781),(867,3219821),(873,3252549),(879,97315168198681),(881,35738289135641),(883,3318097),(887,29017319088586640263872516),(894,14698373290),(896,463922444504809545),(897,1253439),(898,1080989263283986472),(904,21103969179245190470663636961108238342),(909,137453651869883),(932,53332622680085),(937,563012081197359145),(948,9335169522662314254456),(951,4362559519),(953,8892393618949313044681),(963,1053963822531330235),(984,12483231802),(1003,524312),(1006,108312969125986),(1008,116556756066369),(1017,77380144785897674012991584),(1031,136904567234713),(1041,1053963823135424608),(1048,508967238280519721),(1058,137451705688167),(1059,140200484757607),(1061,1031441426146426982),(1077,53332421566496),(1078,62128917159968),(1080,436884902009708561),(1085,53330676416557),(1089,1134990673343651864),(1092,436884902144081945),(1096,68725987065888),(1099,118761685852262),(1102,137454121869525),(1103,1135009365041324077),(1106,1745060),(1107,35738154827801),(1108,16779067605),(1109,572010485164728352),(1111,139103389237435),(1112,53332622876737),(1113,14295695513),(1114,855705371824824328),(1115,137451705688213),(1117,1745080),(1119,1148550411500175462),(1125,2039956),(1131,17181909208),(1132,9482581286284998475860),(1133,1157564200911634496),(1134,117108324352148),(1136,139104060407995),(1139,14295449750),(1144,990912329042010260),(1147,56631627382820),(1152,4686036000755170156603),(1156,1062977070777794662),(1164,68726658211932),(1165,68727060791341),(1166,1130529414847176891),(1168,1139539363417989184),(1170,1085497267937640550),(1173,8191322758109136601190),(1177,999917878961684563),(1179,1253524),(1180,9482765981148183789652),(1183,69827377856572),(1186,508966138030858257),(1188,59380540940324),(1193,8117540287063797637321),(1194,9408979020804116889702),(1195,1085496718383685828),(1198,1085496718383431782),(1202,1139531116543770772),(1203,120960574963908),(1206,563017031214735420),(1207,139103993217126),(1212,62126769537041),(1213,4169401049959085973529),(1214,67627213692964),(1217,328785314464317460),(1218,9261256435132012273865),(1223,328785314934104084),(1224,136902687793254),(1225,567044848352607458511412502548),(1226,436889298781020180),(1228,14647102121687537360904),(1230,508942496047636512),(1231,454910296172298260),(1232,508963389520060457),(1234,139100770787355),(1235,9482747966750614061140),(1236,486444290798067748),(1239,4686022498754461663263),(1240,50583374045252),(1241,328789163828871193),(1242,4169292959168036372505),(1244,2039972),(1245,130306423800013),(1248,563012080190693401),(1250,436895897998401561),(1252,292766964148150304),(1254,59380406231075),(1257,50583374045204),(1259,1053962173800874068),(1262,53330676514864),(1265,62126769414169),(1266,90162101166088),(1267,698092580080312361),(1268,855766395794038820),(1270,35737148137497),(1271,4685981958111746515017),(1272,62128917061677),(1276,120960776315090),(1281,137454323122278),(1284,572022031445876783),(1289,68727664812092),(1290,8389402683),(1291,508960090515644448),(1296,531478088451285062),(1298,328789163828887577),(1299,534855084482157975776111304724),(1301,69827377725500),(1302,508966138030923824),(1303,7248584771),(1308,138002401026172),(1310,137454725931218),(1318,14899937495),(1319,2576145827663652890332513010057222),(1323,69827377856604),(1328,1139548160853352668),(1330,1148555359905636415),(1331,563017030879158357),(1333,44532972683281),(1337,16643981336),(1340,153),(1344,6174711875),(1347,454889953663721480),(1351,486445391383207977),(1358,4169419070954866581540),(1359,1153060607592185900),(1360,128657491853376),(1363,68725987065881),(1364,139105066909760),(1366,436871705521192977),(1367,2576128492272046993798200480104454),(1372,3763460089245669244944),(1373,572024230469492798),(1376,572024229395619902),(1379,16779067607),(1381,2039911),(1385,5704802324),(1392,8389304379),(1393,53332018872345),(1394,671076479404343321),(1395,572024230268117079),(1397,69823350923289),(1398,436884902143983641),(1404,572010484829003835),(1405,1134976933005123634),(1406,1080992568060772464),(1409,12433560423672857018372),(1415,12751003671),(1417,508942496181854240),(1418,140754468692181),(1425,571992890763747369),(1426,4686004451915929427988),(1427,572019282264498224),(1428,139100973129898),(1429,53332421550100),(1432,572024230469492830),(1434,11007107220),(1436,436884902009765913),(1437,436884901942657049),(1438,119989687923291247769337860),(1442,4169401045560368373785),(1446,328801260268757017),(1447,3578997148809330630676),(1448,3136320309993406652420),(1449,463918595274473480),(1451,292756517445337105),(1452,7583834119),(1454,292768063391211537),(1457,1157564200911765568),(1458,292766965087723561),(1459,46734680629268),(1463,292766965087592473),(1465,1212453),(1467,16779067611),(1470,2147688455),(1473,328785315336847385),(1477,1139541012483276864),(1480,53330676531259),(1482,1947311891209171793384306454347780),(1483,508942495980527641),(1484,76169189383025538523013145),(1485,9482653343878499565664),(1488,292766963879583761),(1500,454910294360227845),(1503,68725181480980),(1505,572025878663045180),(1506,571992890830872617),(1512,328785314866995220),(1515,277332120402588647808542720049),(1521,486444291267928132),(1522,563005485335552041),(1525,5192893616968946859717265602453512),(1526,1022435876964696212),(1540,534855084482392165709540229145),(1541,572010483352567839),(1547,8412688192243150422164),(1554,137454121836757),(1555,4353927053985891147849),(1556,9445872493555486244908),(1557,490945691871977504),(1558,508960089911664705),(1569,972895731307806813),(1570,4169459609948582846505),(1574,572019279445483552),(1575,547234787291443061017828130841),(1578,69827377766460),(1579,69827377766465),(1582,68726725287996),(1587,8389353532),(1588,68725987041340),(1592,463926292795432998),(1595,68726657876013),(1596,53330676531245),(1604,119687235224564391571881990),(1605,25390246441303525124259844),(1606,53331683155989),(1610,69825498669088),(1612,486444290798026772),(1613,68726658211900),(1614,563009333223923732),(1621,572025879736918108),(1622,1270067325613359131),(1628,139100973129882),(1633,120960574849175),(1635,307042983687591156904517713964),(1636,68725986951193),(1641,130300651741249),(1655,631418638861041650076253601876),(1662,14765719765),(1665,436871705521209361),(1669,1126024166488317972),(1670,454910294360268805),(1671,9482743415871583944800),(1672,140754468946125),(1677,14462679743887837822992),(1680,68727664902209),(1681,69827377856577),(1684,4612140932572992053308),(1687,4353895523839958990921),(1690,120960574849172),(1691,1745049),(1692,140754468831419),(1695,1053968221517553861),(1699,139104127590618),(1707,1139539913710534820),(1723,9150670558376892497964),(1738,572010485164548127),(1742,53330676391977),(1743,9335137999113988702248),(1756,1253479),(1762,454911396825112612),(1763,35737148137504),(1769,9224444023324234522794),(1773,562985691710332969),(1774,35738289020969),(1775,35738288988177),(1785,68723839320096),(1790,999917878962077779),(1792,139104396091610),(1793,572022030372397118)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478301 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c3ea872907a9 0x6c0f18825061e 0x1441680250cd6 0xf5441241e3898e) (w 0x1fac0bd807f0b62 0x1ca433c825d03c6 0x94335801b0faa 0x44c002882d044a)) (q (w 0x7e41a9417b898e 0x5ec1a9c05303c7 0x131c012866b0036 0x5ec28c8d2082f7) (w 0x6c002882d0bee 0x5ee26380250cd6 0xc3c05180ad0ed5 0x180c10d862507c6))) (q (q (w 0x24e2056c7a5045e 0x86e12a88890396 0x9410d82190f49 0x1dac41687a5045e) (w 0x1210dc20106a6 0x39a1a9c82d1b3a 0x14405d80d51156 0x193c02781670062)) (q (w 0x8fc11e82150156 0x22445b807300a6 0x16c40a4850300fe 0x141f1811b06a6) (w 0x86c3d2860f060e 0x8a46ee4031905a 0x1ec45740519972 0x86c3d2882d00a2)))) (q (q (q (w 0x351c31b85bf091e 0xc433d860f034e 0x9409885e50c76 0x146416821b0f4a) (w 0x19442d8868b0b7d 0x20b410d87a500a2 0x179431d80310cf6 0x128a018c0250262)) (q (w 0x76a028c2df05c6 0x5744f240bb804e 0x2ec19540e78272 0xacc37580e700a2) (w 0xf8c4558d9508b2 0x24e42aa81210c6e 0x6f40db81c9098e 0x209430787290396))) (q (q (w 0x20b40128031061e 0xbda0b3c21b0f4a 0x69e4d981650042 0x1fc5a78b5705ed) (w 0x69e0d3813903ce 0x15542d48a8f0cd9 0xf8c4708a610a32 0x76e012860f08b2)) (q (w 0x50c23e809b0c0d 0xb7c1718051093a 0x8440ed81a705ba 0x8a411882331972) (w 0x48433d8aed0b26 0xc3c412860f0e52 0x18ec09885e50062 0x86c3d2882d004a))))) (q (q (q (q (w 0x269406a41db82ce 0x79c03f811304b6 0xb8417280510272 0x2a210ac5290b4a) (w 0x8cc0098163161e 0x44c12d8c4d0452 0x1a0410a81e700fe 0xc3c0b3860f03b6)) (q (w 0x86c3d28031104a 0x2c0c2504013905a 0x59401086ef0652 0x1ca400981391366) (w 0x1a0410a83550faa 0xc3c0b3860f03b6 0x86c3d28031104a 0x5cc23b4013905a))) (q (q (w 0x15942d386370b7e 0x4c2d285a30a32 0x59c0ed868103b2 0x183c0188825004a) (w 0x1dac416821b0f4a 0x11240bd80ac8027 0x18ec01286750b26 0x4c30d81310bca)) (q (w 0x188c31282ed075e 0x1f54394876b016e 0x4e00982250bee 0x4c00d84990cd5) (w 0x90400d4021804a 0x841db84c68063 0x1c5400783428043 0xc7415982c70d9e)))) (q (q (q (w 0x167c516822d0456 0x4840e58aed0b4a 0x1e94394876b128a 0x4c00d80250cca) (w 0x11642cd8b3a8153 0x1e94304863707c6 0x6c01286650242 0x20b405485190026)) (q (w 0x2b630481ce8153 0x2de0908b130ed5 0x59e078874904dd 0x2d140b389e70521) (w 0x804394876b0396 0x6c3048213015a 0x2a405b82290026 0x92054c82d098e))) (q (q (w 0x6c05480ad8cca 0x92054c82d0026 0x8441680a90cc6 0x16b441280130036) (w 0x203c5a2874a8043 0x20a4111876b0042 0x1ac3f540a9803e 0x1dac00f88290152)) (q (w 0x1ac4d3802480d7 0x92035c0550026 0x4c2f2806b11b2 0x1dac2b0832480d7) (w 0x3a441682250bea 0x19ac263864d0042 0x4c00d8615004a 0x1daa054c06b1056)))))) (q (q (q (q (q (w 0xbcc2db81b102be 0x53419989090272 0x11e426a84dd0a9e 0x944eb864b0152) (w 0x6c07486110c26 0x2a6010806b0026 0x18da05bc54f1249 0x11e42ac84b505f2)) (q (w 0x1ac0af8139016e 0x2de0548021091a 0x37426e85af0b6d 0x6c40e581bd098e) (w 0x1a9c2be417b8042 0xa8c0cd84fd0d9e 0xa341908c45145a 0x53426a84db098e))) (q (q (w 0x1234009801b092a 0x2dc01241cf8042 0x2de16e817b039e 0x15942c18c45098d) (w 0x1c20bdc0130036 0x2dc010848d050a 0x1fac0bd802508f2 0x299422741db80d6)) (q (w 0x1a240c183e304aa 0x76c29881cf02be 0x28b428c802508f2 0x6c26383210396) (w 0x5ec03580a90026 0x367406e41838fd6 0x2dc0c184dd0b22 0x1fac010848d02f6)))) (q (q (q (w 0xf2414c40b78ed6 0x1c0c264417b917e 0x5ec263876b044a 0x6c01080a9016e) (w 0x11ca0c1c74b0026 0x2e840b1812f0332 0x132407181cb004e 0x1dac0c18225133a)) (q (w 0x84054817b098e 0x1fac05b80130036 0x4bc056882c825f 0x2b6009801b016e) (w 0xcf41be844b1391 0x17f431285d70ed6 0xa3444f882d0bba 0x140c4aa866b19de))) (q (q (w 0x164c45f85830746 0x1ac41580130036 0x2b40548021091a 0x192035c7a5004a) (w 0x17f431185690a32 0x1e9401080ad044a 0x1992032c06b098e 0x4c00d802510f6)) (q (w 0x194416868f03d6 0x196056802100d6 0x904035c07b0425 0x4c00d80650bae) (w 0x860548021091a 0xb444bc876f0699 0x188c28e852d03aa 0x89426387d50e52))))) (q (q (q (q (w 0x199441687a50bfa 0x4c00d80250cd6 0x1ee120884680cb 0x19401080130036) (w 0x19459c85ac80cb 0x8643b584c70396 0x1e94009801b0cc6 0x285441640a9804a)) (q (w 0x1ec03287a50152 0x4e01080130036 0x6a010c2d302ed 0x104c34c40658cca) (w 0x1d5c00f875480f7 0x2b661288328153 0x286050843d0711 0x94a05bc4390035))) (q (q (w 0xf42097c1b70456 0x151c6e94163800a 0x5ee2e98c1682ef 0x4a0c1c0130f7d) (w 0x125415a41cf8fc2 0x76e00f8d7683ab 0x4b20bbc60b02ed 0x13742b5412d803e)) (q (w 0x8562ee8d2e83d7 0x50210dc5f70c85 0x177c27841418692 0x8fe1d9842e847b) (w 0x309a120c25f0a09 0x176c25f42538bc6 0x3961fe80e4850b 0x5e2146c60f0afd)))) (q (q (q (w 0x177c1534179874e 0xa9e00c833e8547 0x24a15ac5c90741 0x2b4c18040938bc6) (w 0xb4e304801a85a3 0x6a170c6150035 0x184c00d42e58c22 0xbe6330801a85e7)) (q (w 0x6a180c6630035 0x160400d430f8b06 0xc962c3801a863b 0x6a199c4410035) (w 0x91c00d42498492 0x916122801a848f 0x6a121c2430035 0x162400d433f8b16))) (q (q (w 0xd36334801a8687 0x6a1a9c43f0035 0x196400d43578cba 0xde632d801a86c3) (w 0x6a1bdc6570035 0x18ec2c7401b8cbe 0xe0e31d844486ff 0xc3a1cbc63b0cf5)) (q (w 0x11fc129439b89ea 0x16f21d0c565061e 0xe9423085b90736 0xe8e2a2861e8737) (w 0x24e14785670125 0x6be1bd81af06f1 0x1d42e681e90f99 0x232c56587d700aa))))))) (q (q (q (q (q (q (w 0x1d602a89b90296 0x175a1d8c23d0569 0x4041c1406b80d6 0x1d445d8182876b) (w 0xc400d407583f6 0x30943e043b785c2 0xf1e120849c877b 0xc41db80470421)) (q (w 0xf260188360808f 0x23c20d7c0b7035d 0x13941a043d1880e 0xd6414b8dfc8683) (w 0x117c00880830f82 0x236c05183e308d6 0x44459283748023 0x2e650480830172))) (q (q (w 0x9344e680511729 0x17ac686852b153a 0xc2c1c440518286 0x1f32126c3450722) (w 0xbc21bac7c9000a 0x14dc1fc803304d6 0x104c58a84c08067 0x6041da80f285e3)) (q (w 0xb5c2ff84aa8713 0x40407c43b588ae 0xbcc17282da81f3 0x142c28688a88203) (w 0xf4c6dc827887ab 0xfa61a7837a87cb 0xd3c080827905b5 0xff652b87cc87ef)))) (q (q (q (w 0x189a0d5c2ab0355 0xc43cd821f0bfa 0x6ac3e68a5706f2 0xb6c1e783d3080e) (w 0x16a417f851907c6 0x920d5c0050a12 0x2a843e28407001a 0x14641f180050f9a)) (q (w 0x37428485a905fe 0xf3c11f8464801b 0xc3c15788510c8a 0x146401281cf064a) (w 0x3740d580050b52 0x360d588b3001a 0x295c06ec1cf0f99 0xf8c20d83e506a2))) (q (q (w 0xbfc00285a90a32 0x208c01242ab86a2 0x142417f85a90556 0xaae17f8822804b) (w 0x41fe42af8a12 0x146431443e5892e 0x34c1f1800d044e 0x360028025055e)) (q (w 0x3600681f90355 0xdea012c3d50555 0xc2c25441ab8616 0xabe00287788557) (w 0x3416d83cf06f5 0x361a782ff0202 0xbfc00682d90835 0xd82006c005004a))))) (q (q (q (q (w 0x89c0a34025848e 0x1de43b887610ec6 0x4e0008012828f 0x1406e42ff80a6) (w 0xf8c52b8407001a 0x295a06ec00d0a32 0x3428c83d587c6 0x57c4e6847287fb)) (q (w 0x97408b8107178a 0x8840a181bd1292 0x191442887cd0ef2 0x3406e83fd03aa) (w 0x37600285930a32 0x45e0f18aeb0eb1 0xb742e280970899 0x99c14384a10552))) (q (q (w 0x10ca04bc29f0262 0x37416d85bd09ea 0x101c2358469081a 0x6c40db809706e6) (w 0x26d44d9883b10be 0x79c60b81390722 0xd2414f87370bca 0x214401381170f66)) (q (w 0x78c3ac8b5d039e 0x4d204bc1310ef2 0x79c04b81390452 0x78c3ac8207004e) (w 0x7241eb40978ef2 0x4e41e089b306ee 0x8cc1a481e7182e 0x73c10385e50462)))) (q (q (q (w 0x9c04b8121015e 0x4c40f187590ef2 0x10ac3a44117853e 0x305c1e083770176) (w 0x2bb444481b70692 0x4845a7811716ba 0x78c3ac8207012e 0x1de40e785e5053e)) (q (w 0xe041b840978262 0x2b0208bc3930646 0x17647018427076a 0x310c51341358262) (w 0x45c47b807f04ce 0xe4c1a2832301ce 0x2c4c42f81351076 0x1fe43f18b5d15da))) (q (q (w 0x18fc0c341178242 0x176415982a70dd6 0x4d611982310262 0x340c0e483550029) (w 0x217c191847f026a 0x1fe43f187370bb2 0x20ec11981210262 0x4d406d8896826b)) (q (w 0x1f8c39b883b0726 0x106209ac1310ff2 0xc9c5938ab91442 0x4c42ec80db0396) (w 0xbda0c3c2330462 0xb5c0c381a70392 0x8cc09a842708ae 0x1cdc09081170462)))))) (q (q (q (q (q (w 0x13fc29e41178fc6 0x4d600784a30942 0xb7451c871b0469 0x39c36986c7026a) (w 0x7242f38337056e 0x8a439b8351037a 0x8bc3d982330462 0x1dc09d89e8830f)) (q (w 0x10344a941d58426 0x8c61d285d31472 0x8c40ea8251030d 0x45c114822f0f66) (w 0x61e3fc87790eb2 0x179c67e80c10a91 0x7561d282310426 0x99c13e88f70865))) (q (q (w 0x39c04683d106e2 0x1ecc1a483a50226 0x9643ac87790dc6 0x1fe43bc8117030e) (w 0x8a40ea41878eb2 0x44c575825b0f66 0x8c61a881d90396 0x79c1b881390701)) (q (w 0x45c1188186846b 0x1de442881cf0eb2 0x73c69b80970ff2 0x45e24481ce812f) (w 0x1eaa0c3c2a51065 0x8a411783db0b2a 0x17942c98b13072e 0xc8c0c342318262)))) (q (q (q (w 0x484118884d039e 0x2bb411981a6830f 0xf8c31b8555037a 0x22ac22b82d707b6) (w 0x1cbc0e7819f15f2 0x6140908231109a 0x78c0298117030e 0xe0c52641858ee2)) (q (w 0xa341dd86fd017a 0x20cc1a287ab0bae 0xe4c57583db039e 0x45c0c381851066) (w 0x78c02981cf0ee2 0x61e2aa8396830b 0x289c1f18a9f0c6e 0x14c09081310bca))) (q (q (w 0x8cc1eb419f868a 0x21ec63c81c3036a 0x8d403f80ab033e 0x14c0908393068a) (w 0x116408f832a833f 0x238436283e30dda 0x23dc28c82e9001e 0x2340f381391292)) (q (w 0x98c3b687a701b6 0x4845be83510bb2 0x73c0cf80530262 0x3e0c281e3053e) (w 0xe4c14181bb0711 0xb6c24888a881b7 0x1ac208fc4130816 0x15547008143068e))))) (q (q (q (q (w 0x18d431b83970a32 0x3c06d876d023e 0x4c40c281cf0bca 0x3e0f1805315d6) (w 0x104c4c28aeb0f4d 0x183c305860d05b6 0x78c02981cf001e 0x47e0468446801f)) (q (w 0x16c0da823305ed 0x164c2aa887b18f2 0x47c31a8637072e 0x22ac22b82d707c6) (w 0x4845be800f084e 0x14c14f81cf0bca 0x3e098809703c6 0x44c4f18dc70ee9))) (q (q (w 0x25c007811680b7 0x9c45a8b82801f 0x4e40298113022f 0x61611481e7126e) (w 0x67e047820700a5 0x73c3cf875f030a 0x1ec1e641a7845e 0x52c3078cb90bce)) (q (w 0x8a40d381cf03ce 0x3c04b81cf011a 0x8440b983cc8297 0x25f20b9c60f1972) (w 0x92c32180ad198e 0x13d42db85650a22 0x1a443028317084e 0xe5c701845908a6)))) (q (q (q (w 0x152c58980fb0c66 0xf8c08d84fb0be6 0x34d409c857705b6 0x2340f38c1712ca) (w 0x4c40a585d90bca 0x5cc00782870692 0x25c0e7860f00f6 0xda2056c14b1bba)) (q (w 0x88463c8255000a 0x11647018cc682e7 0x4e40d487631292 0x23427d869103ce) (w 0x23841f1840b05b6 0x164c00285550236 0x5cc03d81310bb2 0x183c0e7814b015a))) (q (q (w 0x2c5403441a7812e 0x1a6307807b1a72 0x1a41cb840f0281 0x2b40b9807b034e) (w 0x73c09885e50c1e 0x1212056c14b012e 0x14a0d3c60b0a96 0x6ee0e7836b0a0e)) (q (w 0x6ec1cb8b911851 0x6ee09885e5039e 0x6ec0028b910ebd 0x13243fa417382e6) (w 0x1e7c5c88219000a 0x2bac58987ae8377 0xdbc1d480530226 0x2ea029c005081e)))))))) (q (q (q (q (q (q (q (w 0x2bc3a480ef084e 0x2ee08d8027131e 0x6dc05d8937092d 0x14c08d825704b6) (w 0x377c0dd819f0692 0x25c0e780ad02e6 0x18da007c14b001e 0x61c03440538be2)) (q (w 0xb7c120406991c2 0x18cc1788638812f 0x2ee0b88210815b 0xa620a5c027150d) (w 0xca0b8c4d30356 0xc3c1bd40338632 0x13ac140862a82e7 0x6ee1c98cfc830f))) (q (q (w 0x114a0f1c1151155 0x8a41b04207822a 0x946202804e8463 0x62202ec30100b9) (w 0x1eac2f38b290f0e 0x267458982190452 0x44c03d81e70352 0xb4c49b875101ae)) (q (w 0x2144007805d109a 0x35a0d4c08d0313 0x6260c481a90112 0x2ee17082430175) (w 0x9420d4c0310ac1 0x9e41b082db048a 0xd3c170830f0d22 0x35e53c80d68487)))) (q (q (q (w 0x263c3f842459a6e 0x82419e80c9049e 0x1a1c0ee808d0b9e 0x7427f85010a32) (w 0xfbc156832f0c46 0x21345cd83e30806 0x6dc0e4822f045a 0x1b8c4ce86250362)) (q (w 0x1f6c39785dd114e 0x44c112877101ae 0x17f402a884f0932 0x30c04f40c98312) (w 0x35c1c8808d07a2 0x20cc10081890932 0x28412287510192 0x32441983450722))) (q (q (w 0x1d440c4849901ae 0x77c312409f848a 0x134412140a18692 0x17d42fb85630422) (w 0x9c0c280948193 0x2841d287f1011a 0x213433c82290192 0x229c4ce81b70392)) (q (w 0x44c11287710e5e 0x9143a881890932 0x35c04f87ab0692 0xe9c1a688d6812b) (w 0x30e07d80c2813f 0xf72064c3a908a1 0x27243b840d78466 0x1d4408980950442))))) (q (q (q (q (w 0xc742494095848a 0xde207dc5d706c2 0x2543e2418585c2 0x5600a892a812b) (w 0x179a0c4c0fd008d 0xd4c11f41b18062 0x82617083c883bf 0x7fa108c0750f95)) (q (w 0xbd211fc7cd00ca 0x155c550424380ca 0x2dc19283a30c3e 0x93e0c58758848b) (w 0x1de4121c2d30485 0x9561d9838684a3 0x77a012c33f0049 0xa74016404b8096))) (q (q (w 0x12c30f8325061e 0x7d43e480dd066a 0x9b435587b90766 0x18bc3e089b104ce) (w 0x100404a87b70e4a 0x1b404e402d8306 0x276185839d08ea 0x12c23882450249)) (q (w 0xecc3e4833504aa 0x9b435587b903ea 0xb404e87c11362 0x100404a87b70e4a) (w 0x7d43e4402d8306 0x1c940c1802d069e 0x1e6a016c0950f6e 0x2dcc35c404b843e)))) (q (q (q (w 0x34dc016409d812a 0x3762938c9c805b 0x2ac1ac80911265 0x1ee419a8037020a) (w 0x1f043db872502da 0xe6406e87c913a6 0x1edc392816d0f72 0xd3c4e987c10616)) (q (w 0x100404180dd0f92 0x60c046809c824b 0x2540168741024a 0x60c0468122813b) (w 0x2741f18741024a 0x254016809d8f92 0xd4c22e83a28247 0xb9418e837b063a))) (q (q (w 0x77e206840705b6 0x187c0fac55705b5 0xe6c2a281f4843f 0x7d61a980b70c0a) (w 0xbcc1728249043d 0xb6a10fc3e906ae 0x87c17982e50662 0x33f40fa83a107d2)) (q (w 0x1f040ef80750f72 0x1d0409281830246 0xb6a122c095005a 0xae212ac3a3080a) (w 0xc74187827d053a 0x2dc094806704aa 0xcd41e1847101ee 0x1aac0ef8245074a)))))) (q (q (q (q (q (w 0xb43a081250306 0x6aa033c123012a 0x4a20efc2e5063a 0x3e412cc47500da) (w 0x77c16d82f3080e 0x9341a283910fe6 0x27341ca40f98616 0x50c29a853b0946)) (q (w 0xfbc39287b9048a 0x60c09180f900ce 0x2540168741024a 0x9f42ab830283bf) (w 0x18412a831d05b6 0xcd407b8129016e 0xe9423840618786 0x741328be500c2))) (q (q (w 0x77c19a83c3020a 0x19c1f1840307de 0x60c392812301f2 0x2540168741024a) (w 0x19c1a7809c80cf 0x55a016c095005a 0x1c3c014803b00b2 0x273400586830d26)) (q (w 0x2a3c0b2853b0946 0x28c29581431352 0x7fc06387b70e4a 0x2e00287c900ca) (w 0x4441868d1b0b41 0x26a44e983ed02aa 0x267c139852b151e 0x96201dc1430106)))) (q (q (q (w 0xd0c1c682c501fe 0x6ac14b839906f2 0x1ee401d87c10616 0x2c0c589a9151e) (w 0x31c0a182d30f6e 0x1f2403281ff0a56 0xbd40c1400b800a 0x1f3416980650016)) (q (w 0x12ea005c095005a 0x1024259402d844a 0x1fe416986330c6a 0xc2c01881848077) (w 0x4016824e80b3 0x8240a8830e805b 0x1a5435e802902c2 0x17e415f84670e7e))) (q (q (w 0x9cc24d85fb0bfa 0x26c43128629010e 0x1c743a184f313a6 0x8942008d290002) (w 0x8a435683788053 0xe6401b81051be6 0x68419a834f0616 0x93c11284011a52)) (q (w 0x29e404a802d0eaa 0xa400581830002 0x93c0168755069e 0x2540c1800114f2) (w 0xb606480298016 0x1d5a01bc4030c01 0x27635d80679382 0x19e04e834d00cd))))) (q (q (q (q (w 0xc3a04ec34d1a1d 0xc4104834901f6 0x7d40bd40c985c2 0xa402a836106ae) (w 0x1814022804e81ef 0x23407b8249048e 0x2174037830f0682 0x116014809d00aa)) (q (w 0xd4c0ed810d05b5 0xd841ab82f305ca 0x2dc2a4806080df 0x95405b821e80c3) (w 0x91c124804f0672 0x1fcc4118470809f 0x1be027806e81ef 0xe9419a806101ed))) (q (q (w 0x18412987f680c3 0x11fc0378565063a 0x217407c8839008a 0xb4014809500aa) (w 0x2341774045813a 0x2c0168067008a 0x185c39f40458052 0xf8c261821280cf)) (q (w 0x18a4170803104ce 0x149c4e08067084a 0x13ba033c095044a 0x1af43b78b6518ce) (w 0x1d5406480370e7e 0x25411287430e3a 0x163426681f680df 0x179c05d85d700ee)))) (q (q (q (w 0xc410483490426 0x319c197409d85c2 0x95c311822d0a42 0x2ee2fe8225006e) (w 0x1ebc18f81b70392 0x2543ef8733013a 0x101409440f78226 0xd4c0fa840d0512)) (q (w 0xa41b083570202 0x56c29f40fb805a 0x6412584bf065e 0x3ec2b2830f08fe) (w 0x95c1148c671936 0x7240db85e5006e 0x1bc08980f704ba 0x254112804500ce))) (q (q (w 0x660058029005a 0xc3c027c04f01f5 0x1bc07b80190bb6 0xb402280670bca) (w 0x2540c7800b0052 0x1f741b940198016 0x234452847d081a 0x84c06085d715fa)) (q (w 0x1ebc17083490bce 0x6dc0e482290176 0x1f7c112825d04ae 0x1d540898dc70e66) (w 0x2540338019069e 0x660058029005a 0x154022c24310c5 0x93c08980291b8e))))))) (q (q (q (q (q (q (w 0x19e005802d0032 0x37c2c9809d1731 0x217c2f2804e80df 0x37c127806700de) (w 0x64014800b005a 0xe84030803a809f 0x3e441d804f063a 0xa406f806f10be)) (q (w 0xb400c824f0016 0x85c3fc403b812a 0x217c5cc803103aa 0xa401d8065069e) (w 0xb400c824f0016 0xa44f6824e8053 0x2e005802d0032 0x1d7a00cc54b0709))) (q (q (w 0xa62c9809d0c2e 0x34d40f382650fb9 0x15c058807f0102 0x100c1f7822d03a2) (w 0x1894371819507c6 0x3243af88a70bfa 0x25438f80290eea 0x29e439d82c90226)) (q (w 0xa60058761044a 0x99c1f1808d1a69 0x1dd438284250c52 0x2541128029069e) (w 0x1d8453c873b0592 0x1cec16482510016 0x1cea014c00b14f2 0x2c164802d94f2)))) (q (q (q (w 0x1c7c3b181c48077 0xe842fa8230809f 0x1db40a3862304ae 0x34dc39d80f90226) (w 0x1d84110804f0eea 0xa429a861b0016 0x15e01d8351012a 0x15c1a7804f0ee9)) (q (w 0xa6014800b0ec2 0xb4c03282f50075 0x2e00580290ef2 0x372014c05514e5) (w 0x2c4a01dc4010106 0xcbc087845301e2 0xbec34a82770336 0xf9c165859f057e))) (q (q (w 0x2d64540891914ce 0xfcc28a852701ca 0x6a43cd404f8396 0x60c3e6874115c2) (w 0x1c74112800880af 0xfcc0278a8114f2 0x3714280818c8013 0x4f44e681dd026e)) (q (w 0x7c4341883b029a 0x97443882b7059e 0x8643b7812f0452 0x5140d487b31722) (w 0x1f8c39b83f50236 0x25400480d303f2 0xb402b81830016 0x2469b87408013))))) (q (q (q (q (w 0x49c69b8008809f 0x13e027800b012a 0x240278d370eb1 0x15e69b873a809f) (w 0x12aa004c009009e 0xec07283eb0222 0x116448c8083138a 0x11e2027c3fb022a)) (q (w 0x175c1bc8493061e 0xd241db80310362 0x107c170804f0306 0x1aac50a8aa70f36) (w 0x2c3db807507f6 0x1152027c0950012 0xf9c22c8919012e 0x13c24c800a80c3))) (q (q (w 0x60407e404f8012 0x13345c183b70ff2 0x22940fb8139029a 0x175c109849300ee) (w 0xb841a480310362 0x273434140678016 0x8645b2876f056e 0x4d41fc8c2a80df)) (q (w 0x1c2c037c06f022e 0xab416380e70da6 0x9745d08b650452 0x8645c8876f133a) (w 0x1f8c39b80670f66 0x254090801d0002 0x403740678016 0x34a037c121003a)))) (q (q (q (w 0x243e680a300ce 0x13c3e68d9d009e 0x12643bc404f8016 0x2c004804f0ec2) (w 0xbe4180885c8013 0x9dc09e867e809f 0x86407884a502be 0x2c4c16581451502)) (q (w 0xfd44ee88b1185a 0x131c0e58b590236 0x2c04a835100ba 0x83a033c7d70012) (w 0x2403381831a6e 0x19c6ce800a80cf 0xb343b440678fae 0x3340f3407780aa))) (q (q (w 0x18dc28c808d1a6a 0x40c182d300ee 0x2e5c3d840778422 0x25e02a87690362) (w 0x152c265834705d5 0x25403b80970c6e 0x40c1800905a6 0x1de033821100aa)) (q (w 0x1da04bc1891971 0x84400581211b8e 0x7ec1b3407780ce 0x276169804f11ae) (w 0x60c027812d10b9 0x1dc04e82110002 0x2410880010306 0xfc495404f80ce)))))) (q (q (q (q (q (w 0x170c04880e1083e 0x1ee43e08207067a 0xfd45718b2b0156 0x21b404189c50056) (w 0x19c0058183022a 0x4f4250403f8f6e 0x1a1427d84670482 0xd443db83e31242)) (q (w 0x79a03bc72504ca 0x4e4645809d95ca 0x14644e6849f093a 0x21ac13280770c6e) (w 0x21b400e83510e4a 0x302411a4077822a 0x107c3dc80f30726 0xd1408a82070d0a))) (q (q (w 0x3bc0e682948177 0x285c05785a5032e 0x1ee4013832112f6 0x1ee2060c7c101e6) (w 0x1fc1c980c9931e 0x4e413381e7099e 0x30423f8949093a 0x18dc28c856f0666)) (q (w 0x1dc3e080bb07c6 0x24169803f022a 0xfe033800b012a 0x6641a1847f0509) (w 0x107c148801b033a 0x102c103811905b6 0x6e11482d307c6 0x18dc28c89450541)))) (q (q (q (w 0x1ec0b382190036 0x72c12e8b590306 0xfc00081211626 0x13c04a800905a6) (w 0x1f2200dc0670016 0x1c2c037403f80ba 0xb1c11480e70daa 0x2dbc5c889dd0d7a)) (q (w 0x4845be8219025e 0xc40d28afc809f 0x1ec02787af0362 0x40c1805d0fbe) (w 0x2c04a801b007e 0x19c00482d30c36 0x2cac16a820a8037 0xfd44e281150222))) (q (q (w 0x50c041899f04e6 0x2a3c1e78172807f 0x18cc31a85191716 0x36745b187c905a6) (w 0x2c04a801b02d2 0x156c00c401b8012 0xb600d802c8033 0x2c543198d111b3d)) (q (w 0xd1c09d86b0809f 0xb2416985190032 0xa2c0c689988033 0x1c1158c890102) (w 0x8643718b6f04ba 0xe1427d81b10ebe 0xf8c20586850232 0x1dd443680190c6e))))) (q (q (q (q (w 0xb4c04a805d00f6 0x24090871f0ec6 0x1d84005802d0592 0x27c43b040078036) (w 0x1dd4180804e8033 0xb416480070032 0x2c00482d30036 0x261398be2800f)) (q (w 0x2e29a822718b9 0x107c048810b1255 0xac10380ab0f82 0x6604183f5022a) (w 0x6e04880a50579 0x1acc01a8cad01a9 0x14cc19586ed0d36 0x2ab405580e100c2))) (q (q (w 0xfec0f7801d132a 0xb666481151122 0x261f885370011 0x252426c8b730af5) (w 0xfd431e4035812a 0x782027c083022a 0x2f0c003405d94f2 0x13a02ec05d044e)) (q (w 0xfd404a8a81007e 0x34dc24b403f80ba 0x1c02ec183009f 0x15c3b54061807e) (w 0x14e046805280af 0xac41208b3d1705 0x14ec54788f70a6e 0xfe4120817c80cf)))) (q (q (q (w 0xa7c19187c103c6 0x325400e87250306 0x1be0038115012a 0x2f5c1148aaf0c8d) (w 0x52c01981170366 0x3254033806f0f72 0x1d8400e85eb0a76 0x2543db87250caa)) (q (w 0x454003800f007e 0x1c04a82fd00c2 0x1c00787c88067 0x2e04a800b0066) (w 0x2c003800f06e9 0x2c17e80068017 0x4c4108400b812a 0xdfa01fc0070067))) (q (q (w 0x10a455c4061835a 0x19e0e385c906fa 0x15c45278aaf0211 0x2429d8831038e) (w 0x254003852b018a 0x19c24f40098016 0x25f402085711582 0x50c2ec852b084e)) (q (w 0xfc00580071342 0x3c3b04067812a 0x183406d406f800e 0x1f0400481830712) (w 0x1f343db87250f72 0x2c00389a1001e 0x260378067012a 0x57c517801700a1))))))))) (q (q (q (q (q (q (q (q (w 0x70453c824f03b2 0x14ac004806f0286 0x172004c00b012a 0x1bc0a18a9d0476) (w 0x2404a800b000e 0x254113896c8013 0x1c00485f70016 0x1c0e787608013)) (q (w 0x5e15787748017 0x1462da846d0b6d 0x14202eccd3000d 0x159467e805d0dbe) (w 0x87423f84f504a6 0x1d8410181bf0eda 0x1d9404a8007002e 0x10a028c7750e76))) (q (q (w 0x89433c80af0046 0x122011c8dd0122 0x175c01180bd041a 0x1284089852108fa) (w 0x99c1ae82dd0bd2 0x79c69a81410272 0x24043af8349011a 0x1cec3b0820300a2)) (q (w 0x1c7c3b187750012 0xaec3b28007002e 0x80c0454023812a 0x5c01183a90ec2) (w 0x8940504023800e 0x5c00385f70ec2 0x12a011c023074a 0x149c6914043844a)))) (q (q (q (w 0x2540118761001e 0x103c67e4023800e 0x126003800f0f9a 0x1c0bc806109ad) (w 0x12e1d283910532 0x12c2e885d500a5 0x1f043dc84f913de 0x69c0248391074a)) (q (w 0x164c04a85e50012 0x3c3e6840f06ea 0xf5467e4049800e 0x12404a8527000e) (w 0x33c06880c88097 0x25b452b8497044a 0x8c02583a9074a 0x25429380070bee))) (q (q (w 0x13400e404b8092 0xd240398234809b 0x1f243cd86910be6 0x103410181ef1542) (w 0x2467e83e3080e 0x12c0038049012a 0xdb4216821480a3 0x544138839504d6)) (q (w 0x94c6388b530ae6 0x9c04a800708fe 0xcb437386c280a7 0xaa402f819303a6) (w 0xb7413389b31706 0x2340a08d3516e6 0x1ee4013804b0012 0x1441d48497074a))))) (q (q (q (q (w 0x2bea02ec023000e 0x106415b80030d46 0x326c6338b7d0466 0x19e45d08bc5006e) (w 0x186c1128aeb0226 0xe00385d9012a 0xb6c02986910085 0xf8c203840d0c4a)) (q (w 0x1f243e087b900ba 0xe9424b80030e4a 0x2402883910752 0x1c02485f70046) (w 0xe00380330096 0x99c36b836303f9 0x1ee413282fb08ce 0x34340b6841506be))) (q (q (w 0x131c3e085210a66 0x25401d89d314ae 0x73c39287b70bb2 0x60c20080070106) (w 0x125c0e787610006 0xb9a011c003000e 0x4f40ae8b51164e 0x282459280b10156)) (q (w 0xe43cd81050172 0x73c39287b70bb2 0x60c04a80831a1a 0xeaa01bc007092e) (w 0x293c388859f0372 0x119a01cc7250f6e 0x20c2ec826f0b56 0x32641e282730072)))) (q (q (q (w 0x238428c856f139a 0x176400480370402 0x34343e687250f6e 0x8c1ba80830222) (w 0xc0c18095039e 0x4201bc007092e 0x1c943db829f0762 0xd641af80cb0d2e)) (q (w 0x20c686803707c6 0xdd400487cd03fe 0x60c04a81cf0046 0x1d8400384970006) (w 0x460018007039e 0x42011c0871771 0x32ac04a401194f2 0x73c1084037800e))) (q (q (w 0x4400380030073 0x108c53584aa8007 0xc0038749191a 0x1c1a880388023) (w 0x10ac04880148073 0x2ac19e87c1083e 0x2b8c0f187b908a6 0x125c4e281150106)) (q (w 0x1edc1fa802314f2 0x73c01c85d90016 0xc003809506a2 0x4f403180108017) (w 0x2df464a89af08ce 0x454016801d08b2 0xdc2fb800b0012 0x1c2ec8c5507f6)))))) (q (q (q (q (q (w 0x1162008c0950006 0x240758cc705da 0xc08a8007192a 0x24641718010802b) (w 0xc1fd8cc914ae 0x125c3b08095000e 0x47c31b4011800e 0xc8c3e081e307c6)) (q (w 0x1c00181150f72 0x30a011c0090aaa 0x1a431b88e70c1a 0x25bc09c8921022e) (w 0x2bc1a481e70122 0x8c4ca802700fe 0x1d8424b81150bca 0x1f342aa80070006))) (q (q (w 0x2aa2011c0090022 0x2b9c31b87c1130a 0x13ec2ff85731242 0xf1a016c003000e) (w 0x2c004809501d6 0xfe42e5849c806f 0x1ee40168037002a 0x1f242aa8003022a)) (q (w 0x25423f80090f9a 0x45c0818382802b 0xf0401a838f0816 0x79c11a80910272) (w 0xa6c03f80af0692 0x5414f8995004e 0x742f287c90046 0x443e68761192a)))) (q (q (q (w 0x1c24b8115012a 0x2c542b740158006 0x542c98397015a 0x2400380110f9a) (w 0x2c0c185e50006 0x315c007400994f2 0x22001c003000e 0xe01f80030f6e)) (q (w 0xfec0f94007892a 0x12643e48499022a 0x2e32980028013 0x2dc203834708b5) (w 0x404454400f85e6 0xc24684dd0042 0x560f280028023 0xa011c2810005))) (q (q (w 0x123c001402d8a9a 0xde2538002806b 0xa01cc4b70005 0x12bc001403b896a) (w 0x10e2ac8002807f 0xa024c55d0005 0x13ac001404b8a9e 0x14e2a3800280a3)) (q (w 0xa02ec5410005 0x1c188405f947a 0x18e4c9800280c3 0xa033c3130005) (w 0x16c4001406997d6 0x1ce69f800280df 0xa03bcd570005 0x2fc001407b8a1e))))) (q (q (q (q (w 0x21e48e80028103 0xa045c2930005 0x13740014091924a 0x2861828002812b) (w 0xa052c84b0005 0x140c00140ad89c2 0x2e624680028163 0xa05dc7730005)) (q (w 0x255c00140bd8c5a 0x3060f58002817f 0xa061c3ad0005 0xe2c00140c5860e) (w 0x32e07480028193 0x9ea017c02f0005 0xc540014007800e 0x33e0f48002819b))) (q (q (w 0xa068cd470005 0x13b400140d58972 0x376324800281b7 0xa06fc4870005) (w 0x9d400140e18292 0x39e2cc800281cb 0xa038c0710005 0x5dc00140e9827e)) (q (w 0x3be0d1800281d7 0xa010c0210005 0x61c00140f39406 0xf7c04c88e68007) (w 0xf4c66188e68133 0xd2416d80f30136 0x2540108023017e 0x80c045409b8172)))) (q (q (q (w 0x1d84480808d0ebe 0x1ee4117879e8117 0x5342b28b830c86 0x21c14c84d709a6) (w 0x24401f83910272 0x24fc1f1851913f2 0x3cc04582271456 0x2542ec85f70692)) (q (w 0x7b401984970172 0xb6a043c0b10136 0x2d404c829912ba 0x3cc047801503f2) (w 0x2540108349010e 0x14342af40158172 0x3841a480f31376 0x24043c0cd014a))) (q (q (w 0x16c04287c88013 0x34dc24b80150016 0xb6c024803a802b 0xd2402f404980e6) (w 0x1ca02fc04905ca 0x1ce079837305ca 0x1cc045c2e50a91 0x24007834901e6)) (q (w 0x2604680110172 0x1d543a081c50015 0x5400880090e3a 0x2e4179889c8013) (w 0x2669b8008802b 0x3cc51c8b230f65 0x2c401083490ef2 0x79a010c0b9012a))))))) (q (q (q (q (q (q (w 0x1de43fc87cd033e 0x278c027407381c2 0x8442f808700e6 0x38402f40218f9a) (w 0x217c4f18758809f 0x840088015009e 0x2469b80b90f9a 0x1f445a687628013)) (q (w 0x97c13080bd002b 0x32c1a480f28043 0x1d8a02fc009009f 0x1f7c1128113133a) (w 0x1ce3f180b10f6e 0x1d0c03981ed0041 0x86027805f0fc6 0x98400880870029))) (q (q (w 0x84004874304be 0x38459a4011809e 0x9fa00ac011011e 0x15c0de8b350272) (w 0xd4400487b7011e 0x13c00a80110146 0x461a580ce8013 0x2e4187834f02e1)) (q (w 0xd3c0648100802b 0x5600a80b9061e 0xcd404080c107ed 0xc3c04a834f002a) (w 0x8603f806e802b 0x10e06580430409 0x13e0658b7701a1 0x1aa02bc2c90e75)))) (q (q (q (w 0x18a02fc03105c2 0xf94515822701c2 0x34c24b84010106 0x1ae00480b90306) (w 0x105c095805f0265 0x2402b806b0172 0x32740318bbe80bf 0x38401080638802)) (q (w 0x17c00a84c71236 0x2405c81830802 0x29e400480d300d6 0x17e1338076802b) (w 0x60c10780130031 0x6600a8a790012 0xd6a01fc04f007d 0x240c1820f0106))) (q (q (w 0x13c1d980b2809f 0x2b400c803f04ce 0x32c079833d0172 0x2b8c1074019802a) (w 0x2b1c1dc403f8306 0x6401f80b90862 0x5406580f3067a 0xcf401f80890012)) (q (w 0x5400480cb01e6 0x293c073803a807f 0xd6411d83ed0272 0x9a40388bd10222) (w 0xee041835b04ce 0xefc238806d0675 0x18c4068801101ea 0x1c9401d80650086))))) (q (q (q (q (w 0x15c16180130f6e 0x640b18005041e 0x60c06580f3067a 0xfc00a80b90012) (w 0xd0c0d582c08023 0x441f182c513a6 0x1edc392803b00ca 0x15c16180130106)) (q (w 0xcf40c180b9041e 0x240b180cb01e6 0x29e400c8015007e 0x1f2c0008a728023) (w 0x4600880091056 0x60c200891b00a9 0x24263899101a6 0x35200ac011003e))) (q (q (w 0x442f28033069a 0x34c0c882c28033 0x131c00c801514f2 0x4400f800900ea) (w 0x60c000820e802b 0x5453c80750003 0xb6a004c0090022 0x2b2c0044011806a)) (q (w 0x20c2f082d0802b 0x295c078851d0a5a 0x10042fb8abb1662 0xe4c62740198012) (w 0x7e1a281bb01d2 0x92c5be82a30b45 0x242b685db022a 0xfe5b384428077)))) (q (q (q (w 0x13e52b817f1455 0x94a02ac07f014d 0x19600487010b92 0x32c58a802f046d) (w 0x1c375804c805f 0x89c63b8c670612 0xb640d7404d85be 0x101c1f0406b8012)) (q (w 0x11ec02a83d880db 0xc04e87b880ab 0x1d840f6811501c2 0xe24b8499092e) (w 0x24840f180350779 0x32c06280cb07c6 0x1be00184970f9a 0x1162038cd9d0ef1))) (q (q (w 0x70c6058c9500fa 0x1c7c3b18765036a 0x13ec05d8d9d13ba 0x104c20582db006a) (w 0x884016812107c6 0x1bc001849700e2 0x1c406580c50016 0xe001806f0016)) (q (w 0xa3c5a9804d06c9 0x13c1f180550f82 0x1ee43b080270016 0xd442c987b70f9a) (w 0xc077829b000a 0x35a002c009092e 0x319c12e8b7d0ec6 0x14e40898dc70cf2)))))) (q (q (q (q (q (w 0x125c0058223127e 0x27b40054035800a 0xc0028035002e 0x2aa001c593092e) (w 0xfd4015801d02b2 0x1608a89c50106 0x60c24b85df00ae 0x2400182ff0f6e)) (q (w 0x3c40a98238806b 0x15cc02084bf0436 0x89c0a780610b92 0x4441f58a5706b2) (w 0x20c200839f177e 0xd41ba85f700ae 0x60c17f87b70e4a 0xcc2ef85930006))) (q (q (w 0x3322001c009092e 0x6600480190546 0xe5c1af805f0b7d 0x39431b80df07c6) (w 0x20c00c80d30196 0x1d84070800b0306 0x125c3db87250f92 0x6600180330bca)) (q (w 0x125c01ac00b0025 0x32c24240198032 0x242b680e70083 0xd641f682fa809b) (w 0x2419482b50dda 0x2d440a982e6809f 0x13c4c18bd1144a 0x168c2cf803f0a3e)))) (q (q (q (w 0x20c11e81110d6e 0x1f3401d804d0306 0x15b43b08085018e 0xcc3db87250f92) (w 0x2400c8003092e 0x125c001801900b6 0x242ed80048007 0xb0402c879a800b)) (q (w 0xdd41a785e115c2 0x1d840058183000a 0x1f2c3a087b70006 0x17aa002c7c900ea) (w 0x8c25580390272 0x2ba00cc29f00a2 0x1ee40138b5301da 0xbec00386f70032))) (q (q (w 0x17e428c8539154e 0x31a422c801d0c52 0x1edc11383fb1426 0x1d8408a83510f92) (w 0x5d407540078012 0x248418e80250412 0x1f240658b6300ce 0x1f3400387408033)) (q (w 0x1e00180050032 0xd242eb808b06e5 0x22940468037001e 0x9c3e0834f00d2) (w 0xc14d82ab0ec2 0x243a080ef0f72 0xb6c1a38966801f 0x3c006804b00ba))))) (q (q (q (q (w 0xa3c3b08b4d04ce 0xa6c3dc82ab0f82 0x1d04001800701de 0x1f32003c0090f92) (w 0x18ca006cb630b9a 0x17343e680cb005a 0x1f243a08003001a 0x160038183000a)) (q (w 0x2421b811d08cd 0x1e6c0188096800f 0x1edc3e0886b000e 0x7443685930e4a) (w 0x5bc3e680cb022a 0x6c05740078012 0xa6c3dc8995004e 0x2c0038345003e))) (q (q (w 0x1400181150ec2 0x81a003c0090e82 0x2cac055803d01da 0xac43683f50d0a) (w 0x1c0c181150106 0x176c3a087b70006 0x2403a87cb000a 0x14c03582da800f)) (q (w 0x32c00285930082 0x3600188db0086 0x36c0468bed0091 0x38401180c3074a) (w 0x101c261806c801f 0x99c1798347016e 0x3743e08b531542 0x13dc155802700f6)))) (q (q (q (w 0x1d84007829b0f72 0x142c987410006 0x24070800700ea 0x17441858046801f) (w 0x1784031879b0582 0x1c2c9800315c2 0x3c0c1808301c2 0x8fc00480050e82)) (q (w 0x1f02007c0070006 0xa6c3dc82ab0126 0x1d43e585db0f6e 0x44419440198012) (w 0x2843b0807f0ea6 0x1bb400c829f074a 0x17ec1f1840305f6 0x188c31485c70bf2))) (q (q (w 0x343e682270a5e 0x143a087b70006 0x18c2006c00f000e 0x2a8400880531a16) (w 0x32c46d804300d6 0x60c04185b30f9a 0xc003800f001a 0x1600285930e82)) (q (w 0x17142fe846f0521 0xc0401740078012 0x27c43ba80030ef2 0x1424c800b1b3a) (w 0x1418d800a801b 0xb84422400d801a 0x1e2007c0090006 0x3c3af816b16de)))))))) (q (q (q (q (w 0x2df463382290ec6 0x9740da81c30cf2 0x2c11081131392 0x272400b400f800a) (w 0x884089800d13c6 0x4600780050016 0xebc20e819d00c9 0x41c00386250806)) (q (w 0x1cec0eb8ddd0d7a 0x1d14155874d18ce 0x31dc3aa80ef0536 0x176c001800b038a) (w 0x220c127871d0e86 0x14008800d0316 0x845df400b8012 0x4c30d88830306))) (q (q (w 0x1a008c00b000a 0x376c07183cb0d7a 0x220c008873b03ae 0x60c2ed80030c36) (w 0x1400580130e3a 0x83c06940078012 0x2c0028013000e 0x1401a8028800f)) (q (w 0x3640c14009800e 0x1c00680130152 0x2004c0050012 0x34a000c005001a) (w 0x600680010012 0xc007809f0ead 0x112004c001000e 0x400480070006)))) (q (w 0x60008003013e 0x1400980150ead 0x53c8001000e 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  intro h14 h28 h44 h52 h58 h64 h73 h84 h90 h91 h94 h96 h122 h123 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478301 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4116,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1447,(R u14 Z2348 14),(R u57 Z3117 57)⟩,⟨(R u14 Z451 14),Z1752,(R u57 Z2493 57),Z3318⟩,⟨(R u71 Z749 71),(R u101 Z1941 101),(R u37 Z2710 37),Z3769⟩,⟨Z1092,(R (R Z2194 u44 44) u171 171),Z2834,Z4003⟩⟩,⟨⟨⟨Z158,Z4132,Z158,Z158⟩,(R u14 Z1514 14),Z2383,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u91 Z538 91),Z1831,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3384⟩,⟨Z777,Z2028,Z2758,Z3901⟩,⟨(R u71 Z1163 71),Z2258,(R (R Z2882 u52 52) u184 184),Z4054⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4148,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u91 Z1592 91),Z2420,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u73 Z644 73),Z1870,(R (R Z2618 u52 52) u179 179),Z3545⟩,⟨Z876,(R u57 Z2070 57),Z2780,(R Z3945 u96 96)⟩,⟨Z1195,Z2274,(R u57 Z2920 57),(R Z4071 u96 96)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4164,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u37 (R u1 Z1672 1) 37),Z2466,Z3291⟩,⟨(R u7 Z710 7),(R u37 Z1907 37),Z2676,Z3663⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2144,Z2802,(R (R Z3984 u84 84) u96 96)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z2325,(R u57 Z3011 57),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4120,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1472 u157 157),Z2358,(R u121 Z3132 121)⟩,⟨(R u90 (R u73 Z469 73) 90),(R (R Z1762 u66 66) u97 97),(R u57 Z2506 57),Z3322⟩,⟨(R u14 Z762 14),(R u37 (R u7 Z1971 7) 37),(R u101 Z2729 101),Z3816⟩,⟨Z1109,(R Z2219 u123 123),Z2843,Z4008⟩⟩,⟨⟨⟨Z163,Z4136,Z163,Z163⟩,Z1553,Z2389,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z567 u28 28) u140 140),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2573,Z3390⟩,⟨(R (R Z805 u78 78) u96 96),Z2033,Z2765,Z3921⟩,⟨(R u71 Z1171 71),Z2262,Z2887,Z4058⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4152,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u91 Z1598 91),Z2435,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u14 Z659 14),(R u37 Z1880 37),Z2630,Z3609⟩,⟨(R u90 Z908 90),(R u121 (R u73 Z2100 73) 121),Z2786,Z3950⟩,⟨Z1199,(R u37 Z2291 37),(R u57 Z2926 57),(R Z4075 u96 96)⟩⟩,⟨⟨(R u71 Z366 71),Z1723,Z2472,Z3296⟩,⟨(R u7 Z719 7),(R u37 Z1911 37),Z2684,Z3670⟩,⟨Z1028,Z2158,Z2808,(R Z3989 u84 84)⟩,⟨(R u91 Z1372 91),(R u14 Z2333 14),Z3096,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4124,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1495 u89 89) u94 94),Z2369,(R u121 Z3142 121)⟩,⟨Z493,Z1787,(R u121 Z2525 121),Z3351⟩,⟨(R u14 Z769 14),(R u101 (R u71 Z1997 71) 101),(R u101 Z2738 101),Z3823⟩,⟨(R Z1128 u94 94),Z2250,Z2858,Z4012⟩⟩,⟨⟨⟨Z247,Z4140,Z247,Z247⟩,Z1562,Z2404,(R Z3205 u122 122)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1852,(R Z2589 u122 122),Z3430⟩,⟨(R u1 Z819 1),Z2051,Z2769,Z3929⟩,⟨Z1182,Z2266,Z2899,Z4062⟩⟩,⟨⟨⟨Z334,Z4156,Z334,Z334⟩,Z1614,(R (R Z2457 u44 44) u176 176),Z3251⟩,⟨(R u14 Z671 14),(R u101 Z1891 101),Z2639,Z3633⟩,⟨Z921,Z2117,Z2792,Z3954⟩,⟨Z1205,(R u101 Z2307 101),(R u121 Z2939 121),Z4079⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),Z1728,Z2482,Z3304⟩,⟨(R u7 Z725 7),(R Z1931 u166 166),(R Z2695 u84 84),Z3694⟩,⟨Z1051,(R Z2167 u122 122),Z2815,(R Z3993 u84 84)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2340,(R (R Z3102 u122 122) u123 123),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4128,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u14 Z1503 14),(R Z2379 u78 78),(R u121 Z3150 121)⟩,⟨(R u91 (R u73 Z522 73) 91),(R (R Z1813 u67 67) u97 97),Z2551,Z3372⟩,⟨(R u14 Z773 14),Z2022,Z2753,Z3866⟩,⟨(R u7 Z1146 7),Z2254,Z2869,Z4016⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4144,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1574 u27 27),Z2411,(R (R Z3210 u94 94) u122 122)⟩,⟨(R u14 Z609 14),Z1866,Z2594,Z3501⟩,⟨Z864,Z2057,Z2773,Z3937⟩,⟨Z1189,Z2270,Z2909,(R Z4067 u96 96)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4160,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1630 u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3259 u123 123)⟩,⟨(R (R u14 Z676 14) u142 142),(R u101 Z1901 101),(R Z2645 u123 123),Z3645⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2796,Z3958⟩,⟨(R (R Z1229 u84 84) u96 96),(R u101 Z2316 101),(R u57 Z3000 57),Z4089⟩⟩,⟨⟨(R u73 (R u65 Z428 65) 73),Z1735,Z2486,(R Z3314 u96 96)⟩,⟨(R u71 Z742 71),(R u101 Z1936 101),(R Z2699 u84 84),Z3753⟩,⟨(R (R Z1075 u69 69) u81 81),Z2185,Z2829,(R Z3997 u84 84)⟩,⟨(R u91 (R u90 Z1423 90) 91),(R u14 Z2344 14),(R u57 Z3110 57),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4117,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1459,(R u14 Z2349 14),(R u57 Z3118 57)⟩,⟨(R u14 Z453 14),Z1755,(R u57 Z2497 57),Z3319⟩,⟨(R u71 Z751 71),Z1957,(R u37 Z2712 37),Z3810⟩,⟨Z1094,(R (R Z2195 u44 44) u171 171),Z2837,Z4005⟩⟩,⟨⟨⟨Z159,Z4133,Z159,Z159⟩,Z1515,Z2385,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z546,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3385⟩,⟨Z778,Z2029,Z2760,Z3907⟩,⟨(R u71 Z1165 71),Z2259,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4055⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4149,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1594,Z2430,(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R Z649 u69 69) u78 78),(R u37 Z1873 37),(R (R Z2619 u52 52) u179 179),Z3550⟩,⟨Z877,(R u57 Z2076 57),Z2781,Z3946⟩,⟨Z1196,Z2275,(R u57 Z2921 57),(R Z4072 u96 96)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4165,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u37 (R u1 Z1677 1) 37),Z2467,Z3292⟩,⟨(R u7 Z713 7),(R u37 Z1908 37),Z2678,Z3665⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2145,Z2803,(R Z3985 u84 84)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z2329,(R u57 Z3013 57),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4121,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1473 u157 157),Z2361,(R u121 Z3136 121)⟩,⟨(R u73 Z470 73),(R (R Z1763 u66 66) u97 97),Z2511,Z3324⟩,⟨Z764,(R u37 (R u7 Z1973 7) 37),(R u101 Z2732 101),Z3817⟩,⟨(R Z1124 u94 94),(R Z2220 u123 123),Z2847,Z4009⟩⟩,⟨⟨⟨Z164,Z4137,Z164,Z164⟩,Z1555,Z2392,Z3186⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1845,Z2580,Z3424⟩,⟨(R (R Z807 u78 78) u96 96),Z2034,Z2766,Z3923⟩,⟨(R u71 Z1172 71),Z2263,Z2891,Z4059⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4153,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1603 u96 96),Z2439,Z3239⟩,⟨(R u14 Z664 14),(R u37 Z1885 37),Z2632,Z3610⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),(R u121 Z2102 121),Z2788,Z3951⟩,⟨Z1200,(R u37 Z2294 37),(R u57 Z2927 57),(R Z4076 u96 96)⟩⟩,⟨⟨(R u71 Z368 71),Z1724,Z2473,Z3298⟩,⟨(R u7 Z720 7),(R u37 Z1912 37),Z2685,Z3689⟩,⟨Z1032,Z2161,Z2810,(R Z3990 u84 84)⟩,⟨(R u91 Z1375 91),Z2335,(R (R Z3099 u122 122) u123 123),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4125,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1496 u89 89) u94 94),Z2372,(R u121 Z3143 121)⟩,⟨Z500,Z1788,(R (R Z2537 u81 81) u97 97),Z3352⟩,⟨(R u14 Z770 14),(R u101 (R u71 Z1999 71) 101),(R u101 Z2742 101),Z3824⟩,⟨(R u7 Z1135 7),Z2251,Z2859,Z4013⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4141,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1563,Z2406,(R (R Z3206 u94 94) u122 122)⟩,⟨Z595,Z1855,(R Z2591 u122 122),Z3443⟩,⟨(R u1 Z821 1),Z2053,Z2770,Z3931⟩,⟨Z1183,Z2267,Z2906,Z4063⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4157,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1627 u28 28) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3253⟩,⟨(R (R u14 Z673 14) u142 142),(R u101 Z1892 101),(R Z2641 u123 123),Z3635⟩,⟨Z924,Z2126,Z2793,Z3955⟩,⟨Z1206,(R u101 Z2310 101),(R u121 Z2940 121),Z4082⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z1729,Z2483,Z3307⟩,⟨(R u71 Z736 71),(R u101 Z1932 101),(R Z2696 u84 84),Z3696⟩,⟨Z1058,(R Z2168 u122 122),Z2817,(R Z3994 u84 84)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2341,(R Z3103 u123 123),Z4109⟩⟩⟩,⟨⟨⟨⟨Z141,Z4129,Z141,Z141⟩,Z1504,(R Z2380 u78 78),Z3158⟩,⟨(R u73 Z523 73),(R (R Z1814 u67 67) u97 97),Z2560,Z3373⟩,⟨(R u14 Z774 14),Z2023,Z2754,Z3868⟩,⟨(R u7 Z1148 7),Z2255,Z2875,(R Z4050 u96 96)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4145,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1579 u27 27),Z2414,Z3211⟩,⟨(R (R Z625 u5 5) u9 9),Z1867,Z2606,Z3505⟩,⟨Z865,Z2060,Z2776,(R Z3940 u84 84)⟩,⟨Z1191,Z2271,Z2910,(R Z4068 u96 96)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4161,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2462,(R Z3260 u123 123)⟩,⟨(R (R u14 Z677 14) u142 142),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z2646 u123 123),Z3647⟩,⟨Z976,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2797,Z3959⟩,⟨(R (R Z1233 u84 84) u96 96),(R u101 Z2317 101),(R u57 Z3001 57),Z4091⟩⟩,⟨⟨(R u73 (R u65 Z431 65) 73),Z1737,Z2487,(R Z3315 u96 96)⟩,⟨(R u71 Z745 71),(R u101 Z1937 101),Z2700,Z3754⟩,⟨Z1076,Z2188,Z2830,(R Z3998 u84 84)⟩,⟨(R u91 (R u90 Z1424 90) 91),(R u14 Z2345 14),(R u57 Z3111 57),Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z4118,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R Z1469 u157 157),Z2350,(R u57 Z3123 57)⟩,⟨Z455,(R (R Z1760 u66 66) u97 97),(R u57 Z2499 57),Z3320⟩,⟨Z758,Z1958,(R u37 Z2719 37),Z3811⟩,⟨(R Z1102 u150 150),Z2198,Z2839,Z4006⟩⟩,⟨⟨⟨Z160,Z4134,Z160,Z160⟩,(R u14 Z1516 14),Z2386,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z547,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2568,Z3386⟩,⟨Z791,Z2030,Z2762,(R Z3909 u96 96)⟩,⟨(R u71 Z1167 71),Z2260,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4056⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4150,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1595,Z2432,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u14 Z653 14),(R u37 Z1875 37),Z2624,Z3555⟩,⟨Z880,(R u121 Z2093 121),Z2783,Z3948⟩,⟨Z1197,Z2276,(R u57 Z2923 57),(R Z4073 u96 96)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4166,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u37 (R u1 Z1678 1) 37),Z2469,Z3293⟩,⟨(R u7 Z714 7),(R u37 Z1909 37),Z2679,Z3666⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2154,Z2806,(R Z3987 u84 84)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z2330,Z3052,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4122,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1493,Z2366,(R u121 Z3137 121)⟩,⟨(R u90 (R u73 Z476 73) 90),Z1765,(R u121 Z2516 121),Z3327⟩,⟨Z765,(R u37 (R u7 Z1974 7) 37),(R u101 Z2734 101),Z3818⟩,⟨(R Z1126 u94 94),(R Z2221 u123 123),Z2855,Z4010⟩⟩,⟨⟨⟨Z185,Z4138,Z185,Z185⟩,Z1556,Z2394,Z3187⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1846,Z2586,Z3425⟩,⟨(R (R Z810 u78 78) u96 96),Z2035,Z2767,Z3925⟩,⟨(R u71 Z1174 71),Z2264,Z2896,Z4060⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4154,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1608,Z2444,Z3241⟩,⟨(R u14 Z667 14),(R u37 (R Z1888 u5 5) 37),Z2633,Z3613⟩,⟨Z917,(R u121 (R u73 Z2106 73) 121),Z2790,Z3952⟩,⟨Z1201,(R Z2299 u173 173),(R u57 Z2928 57),(R Z4077 u96 96)⟩⟩,⟨⟨(R u71 Z369 71),Z1726,Z2478,Z3301⟩,⟨(R u7 Z722 7),(R u37 Z1913 37),Z2687,Z3690⟩,⟨Z1041,(R Z2164 u122 122),Z2811,(R Z3991 u84 84)⟩,⟨(R u91 Z1384 91),(R u14 Z2336 14),(R (R Z3100 u122 122) u123 123),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4126,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1498 u89 89) u94 94),(R Z2377 u78 78),(R u121 Z3144 121)⟩,⟨(R (R Z514 u9 9) u27 27),Z1791,Z2541,Z3353⟩,⟨(R u14 Z771 14),(R u101 (R u71 Z2000 71) 101),(R u101 Z2745 101),Z3825⟩,⟨(R u7 Z1137 7),Z2252,Z2862,Z4014⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4142,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1568,Z2408,(R (R Z3207 u94 94) u122 122)⟩,⟨Z596,Z1858,(R Z2592 u122 122),Z3446⟩,⟨(R u1 Z825 1),Z2054,Z2771,Z3933⟩,⟨Z1184,Z2268,Z2907,Z4064⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4158,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2459 u64 64) u176 176),Z3257⟩,⟨(R (R u14 Z674 14) u142 142),(R u101 Z1895 101),(R Z2642 u123 123),Z3641⟩,⟨(R Z943 u27 27),Z2135,Z2794,Z3956⟩,⟨Z1212,(R u101 Z2311 101),(R u121 Z2942 121),Z4085⟩⟩,⟨⟨(R u73 (R u65 Z422 65) 73),Z1732,Z2484,(R Z3312 u96 96)⟩,⟨(R u71 Z739 71),(R u101 Z1933 101),(R Z2697 u84 84),Z3742⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z2169 u122 122),Z2821,(R Z3995 u84 84)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),(R u14 Z2342 14),Z3105,Z4110⟩⟩⟩,⟨⟨⟨⟨Z155,Z4130,Z155,Z155⟩,Z1509,(R Z2381 u78 78),Z3166⟩,⟨(R u91 Z529 91),(R (R Z1817 u67 67) u97 97),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3380⟩,⟨Z775,Z2025,Z2755,Z3895⟩,⟨(R u7 Z1149 7),Z2256,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4051⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4146,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u91 Z1590 91),Z2415,Z3225⟩,⟨(R u73 Z637 73),Z1868,(R (R Z2615 u52 52) u179 179),Z3506⟩,⟨Z868,Z2064,Z2777,Z3941⟩,⟨Z1193,Z2272,Z2911,(R Z4069 u96 96)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4162,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2463,(R Z3262 u123 123)⟩,⟨(R (R u14 Z678 14) u142 142),Z1905,Z2674,Z3651⟩,⟨Z982,(R (R Z2142 u58 58) u170 170),Z2798,(R Z3980 u84 84)⟩,⟨(R u57 Z1253 57),(R u101 Z2320 101),(R u57 Z3002 57),Z4093⟩⟩,⟨⟨(R (R u73 Z436 73) u89 89),Z1749,Z2488,(R Z3316 u96 96)⟩,⟨(R u71 Z746 71),(R u101 Z1938 101),(R u37 Z2703 37),Z3756⟩,⟨Z1087,(R (R Z2191 u44 44) u171 171),Z2832,Z4001⟩,⟨(R u91 Z1430 91),Z2346,(R u57 Z3112 57),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4119,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1470 u157 157),Z2356,(R u57 Z3124 57)⟩,⟨(R u14 Z458 14),(R (R Z1761 u66 66) u97 97),(R u57 Z2503 57),Z3321⟩,⟨(R u14 Z761 14),(R u37 (R u7 Z1962 7) 37),(R Z2722 u181 181),Z3813⟩,⟨Z1103,(R Z2217 u123 123),Z2841,Z4007⟩⟩,⟨⟨⟨Z161,Z4135,Z161,Z161⟩,(R u14 Z1520 14),Z2388,(R (R Z3183 u58 58) u190 190)⟩,⟨Z551,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2571,Z3388⟩,⟨Z802,Z2031,Z2764,Z3918⟩,⟨(R u71 Z1169 71),Z2261,Z2886,Z4057⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4151,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u91 Z1597 91),Z2434,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u14 Z656 14),(R u37 Z1879 37),Z2627,Z3557⟩,⟨Z883,(R u121 Z2096 121),Z2784,Z3949⟩,⟨Z1198,(R u37 Z2278 37),(R u57 Z2924 57),(R Z4074 u96 96)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4167,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1712,Z2471,Z3295⟩,⟨(R u7 Z716 7),(R u37 Z1910 37),Z2681,Z3668⟩,⟨Z1023,Z2156,Z2807,(R Z3988 u84 84)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2332,Z3095,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4123,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1494 u89 89) u94 94),Z2367,(R u121 Z3138 121)⟩,⟨(R u90 Z482 90),Z1773,(R u121 Z2519 121),Z3328⟩,⟨Z768,(R u101 (R u71 Z1988 71) 101),(R u101 Z2736 101),Z3820⟩,⟨(R Z1127 u94 94),(R Z2222 u123 123),Z2856,Z4011⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z4139,(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,Z1557,Z2401,Z3198⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1849,(R Z2588 u122 122),Z3427⟩,⟨(R u1 Z814 1),Z2049,Z2768,Z3927⟩,⟨(R u71 Z1175 71),Z2265,Z2897,Z4061⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4155,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1609,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3247⟩,⟨(R u14 Z668 14),(R u101 Z1889 101),Z2636,Z3632⟩,⟨Z918,(R u121 (R u73 Z2109 73) 121),Z2791,Z3953⟩,⟨Z1202,(R u101 Z2304 101),(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4078 u96 96)⟩⟩,⟨⟨(R u71 Z370 71),Z1727,Z2480,Z3302⟩,⟨(R u7 Z723 7),(R u37 Z1914 37),Z2690,Z3691⟩,⟨(R Z1044 u5 5),(R Z2166 u122 122),Z2813,(R Z3992 u84 84)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R u14 Z2339 14),(R (R Z3101 u122 122) u123 123),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4127,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1502,(R Z2378 u78 78),(R u121 Z3149 121)⟩,⟨(R (R Z519 u9 9) u27 27),Z1799,Z2547,Z3359⟩,⟨(R u14 Z772 14),Z2011,Z2748,Z3854⟩,⟨(R u7 Z1139 7),Z2253,Z2863,Z4015⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z4143,(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,Z1569,Z2409,(R (R Z3209 u94 94) u122 122)⟩,⟨Z599,Z1865,(R Z2593 u122 122),Z3500⟩,⟨(R Z833 u145 145),Z2056,Z2772,Z3935⟩,⟨Z1187,Z2269,Z2908,(R Z4065 u96 96)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4159,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3258 u123 123)⟩,⟨(R (R u14 Z675 14) u142 142),(R u101 Z1896 101),(R Z2644 u123 123),Z3644⟩,⟨(R u91 Z961 91),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2795,Z3957⟩,⟨Z1224,(R u101 Z2313 101),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z4087⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),Z1734,Z2485,(R Z3313 u96 96)⟩,⟨(R u71 Z740 71),(R u101 Z1934 101),(R Z2698 u84 84),Z3752⟩,⟨(R (R Z1072 u69 69) u81 81),Z2170,Z2824,(R Z3996 u84 84)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2343,(R u57 Z3106 57),Z4111⟩⟩⟩,⟨⟨⟨⟨Z156,Z4131,Z156,Z156⟩,(R u14 Z1510 14),Z2382,Z3178⟩,⟨(R u91 (R u73 Z535 73) 91),Z1818,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3382⟩,⟨Z776,Z2027,Z2757,(R Z3899 u84 84)⟩,⟨(R Z1151 u151 151),Z2257,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4053⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4147,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u91 Z1591 91),Z2418,Z3231⟩,⟨Z641,Z1869,(R (R Z2616 u52 52) u179 179),Z3524⟩,⟨Z871,(R u57 Z2067 57),Z2778,Z3944⟩,⟨Z1194,Z2273,(R u57 Z2919 57),(R Z4070 u96 96)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4163,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u37 (R u1 Z1666 1) 37),Z2464,(R Z3263 u123 123)⟩,⟨Z705,(R u37 Z1906 37),Z2675,Z3661⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2799,(R Z3983 u84 84)⟩,⟨(R (R (R Z1256 u9 9) u26 26) u27 27),(R u101 Z2322 101),(R u57 Z3010 57),Z4095⟩⟩,⟨⟨Z440,Z1750,(R u57 Z2490 57),Z3317⟩,⟨(R u71 Z748 71),(R u101 Z1939 101),(R u37 Z2706 37),Z3757⟩,⟨Z1091,(R (R Z2193 u44 44) u171 171),Z2833,(R Z4002 u96 96)⟩,⟨(R u90 Z1436 90),(R u14 Z2347 14),(R u57 Z3116 57),Z4115⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
