import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2196008 : Store4 := (node (node (node (node (node (lf 286727) (lf 106114751783081) (lf 4353927054535982366758) (lf 14227767363)) (node (lf 927837191354318982) (lf 140200686117047) (lf 17114783927) (lf 927837191354318982)) (node (lf 972865490711134356) (lf 909391) (lf 12483354682) (lf 972865490711134356)) (node (lf 55528357437477) (lf 14967070875) (lf 139649252048936) (lf 55528357437477))) (node (node (lf 2483200005) (lf 12550856883) (lf 7047258153) (lf 13422592072)) (node (lf 46731190509587) (lf 12953452704) (lf 1148555360443547838) (lf 46731190509587)) (node (lf 6375612447) (lf 14295916691) (lf 15435874311) (lf 6375612447)) (node (lf 127004935774371) (lf 1008927827197329564) (lf 12215287862) (lf 127004935774371))) (node (node (lf 1122439) (lf 531458844581478422) (lf 1958065) (lf 123159530176596)) (node (lf 117110136348821) (lf 117111478853765) (lf 3162383) (lf 117110136348821)) (node (lf 35736342732825) (lf 990909030104334484) (lf 10201366552) (lf 35736342732825)) (node (lf 128104447402149) (lf 8265145767599913156766) (lf 12214460470) (lf 128104447402149))) (node (node (lf 110512261177481) (lf 35738221912093) (lf 2056403) (lf 110512261177481)) (node (lf 118209782145171) (lf 8560226109437932765320) (lf 3277151) (lf 118209782145171)) (node (lf 123705863905425) (lf 119311441666201) (lf 10469802012) (lf 123705863905425)) (node (lf 7449468967) (lf 6913040483) (lf 139650460008506) (lf 7449468967)))) (node (node (node (lf 1204357) (lf 12953460905) (lf 8781695141208057757862) (lf 15033983072)) (node (lf 5435957257) (lf 140200551866551) (lf 8255266875) (lf 5435957257)) (node (lf 87421711769747) (lf 1958095) (lf 1105987) (lf 87421711769747)) (node (lf 99517145063587) (lf 1810525) (lf 12885426220) (lf 99517145063587))) (node (node (lf 11074084997) (lf 99517816152213) (lf 15638257833) (lf 14228774996)) (node (lf 46731190509573) (lf 811075) (lf 1040449) (lf 46731190509573)) (node (lf 10805829787) (lf 1744981) (lf 85772107743256) (lf 10805829787)) (node (lf 127005875298467) (lf 69825498701911) (lf 1597620) (lf 127005875298467))) (node (node (lf 1122313) (lf 855784546461073558) (lf 974947) (lf 123159664394326)) (node (lf 30238247673875) (lf 56630687899719) (lf 3326223) (lf 30238247673875)) (node (lf 53330676293657) (lf 531472590289027094) (lf 10469343260) (lf 53330676293657)) (node (lf 1044931881915957412) (lf 436900847076114464) (lf 123157516910646) (lf 1044931881915957412))) (node (node (lf 24740957888517) (lf 69823350956087) (lf 1126035161941164210) (lf 24740957888517)) (node (lf 7896026205551422750854) (lf 647245) (lf 3187075) (lf 7896026205551422750854)) (node (lf 8265006124671624773776) (lf 123709622395033) (lf 12080971816) (lf 8265006124671624773776)) (node (lf 16040468655) (lf 6913024035) (lf 12885549120) (lf 16040468655)))) (node (node (node (lf 1335431) (lf 3959873587) (lf 1908841) (lf 15436636262)) (node (lf 14027202705) (lf 140200551833759) (lf 17114816731) (lf 14027202705)) (node (lf 981871590655615122) (lf 15101206673) (lf 1105999) (lf 981871590655615122)) (node (lf 1368103) (lf 51132995575837) (lf 647212) (lf 1368103))) (node (node (lf 11074183301) (lf 99517749035156) (lf 1957999) (lf 15034081376)) (node (lf 99516339626131) (lf 1859779) (lf 3227907) (lf 99516339626131)) (node (lf 12819095707) (lf 46734747664404) (lf 100065759117336) (lf 12819095707)) (node (lf 8486322024707295297670) (lf 105785658223678075989245982) (lf 14228553812) (lf 8486322024707295297670))) (node (node (lf 40134926082057) (lf 1107989974220062870) (lf 811059) (lf 15033204832)) (node (lf 47832447000599) (lf 7896134315035445444742) (lf 3211591) (lf 47832447000599)) (node (lf 123705863954585) (lf 9076770979996205891734) (lf 105563585773596) (lf 123705863954585)) (node (lf 32438613270563) (lf 123709622460577) (lf 105565599039546) (lf 32438613270563))) (node (node (lf 647215) (lf 69823216672799) (lf 974935) (lf 647215)) (node (lf 17593863946248) (lf 1794255) (lf 10470088732) (lf 17593863946248)) (node (lf 11476967587) (lf 1794139) (lf 13087604776) (lf 11476967587)) (node (lf 16040452263) (lf 57181383442468) (lf 123158187999296) (lf 16040452263)))) (node (node (node (lf 873787397950718084) (lf 12282405043) (lf 7047274569) (lf 13893173320)) (node (lf 14161191059) (lf 292768064666468384) (lf 69826438225983) (lf 14161191059)) (node (lf 121506572230805) (lf 5704933395) (lf 15033171975) (lf 121506572230805)) (node (lf 56628540153895) (lf 14832853149) (lf 15033172012) (lf 56628540153895))) (node (node (lf 73735) (lf 279253416822489110) (lf 140203773452463) (lf 15436734566)) (node (lf 99516071190661) (lf 46734143692805) (lf 3350935) (lf 99516071190661)) (node (lf 1318945) (lf 121510599237781) (lf 13892780056) (lf 1318945)) (node (lf 468400752277372936) (lf 123710025162911) (lf 15436513382) (lf 468400752277372936))) (node (node (lf 92919001325701) (lf 1126004372998078618) (lf 2023651) (lf 17046683748)) (node (lf 100615985504407) (lf 40136939708425) (lf 3244363) (lf 100615985504407)) (node (lf 106113677893777) (lf 119311441764553) (lf 13892812828) (lf 106113677893777)) (node (lf 3288719399) (lf 1013431976714698912) (lf 117660227125306) (lf 3288719399))) (node (node (lf 1302663) (lf 106115691405471) (lf 7986798647) (lf 1302663)) (node (lf 119307280507029) (lf 1695823) (lf 1105964) (lf 119307280507029)) (node (lf 24741763391523) (lf 16846135515) (lf 116559507521576) (lf 24741763391523)) (node (lf 35737416622125) (lf 1892455) (lf 13423370312) (lf 35737416622125))))) (node (node (node (node (lf 286739) (lf 11879702697) (lf 131407143526567) (lf 14228676692)) (node (lf 1187857) (lf 140200686117039) (lf 16577781975) (lf 1187857)) (node (lf 972861642219094152) (lf 1712335) (lf 12885426183) (lf 972861642219094152)) (node (lf 55528088969221) (lf 14698569883) (lf 1474604) (lf 55528088969221))) (node (node (lf 4630814725) (lf 12282388643) (lf 57731139051561) (lf 126457259802696)) (node (lf 15944596496389) (lf 1597507) (lf 1148555359906676926) (lf 15944596496389)) (node (lf 2080595991) (lf 14698602707) (lf 15436144742) (lf 2080595991)) (node (lf 100617059377319) (lf 1826911) (lf 12483723322) (lf 100617059377319))) (node (node (lf 1237127) (lf 105015642841255) (lf 1908913) (lf 14227898452)) (node (lf 117110136283269) (lf 109964384813188) (lf 3211535) (lf 117110136283269)) (node (lf 53328528777241) (lf 1761367) (lf 126454038577176) (lf 53328528777241)) (node (lf 97318121808009) (lf 9371954918371161129118) (lf 13893025846) (lf 97318121808009))) (node (node (lf 110512261243017) (lf 1564735) (lf 2056371) (lf 110512261243017)) (node (lf 118209782210711) (lf 8560262138234951729288) (lf 3318163) (lf 118209782210711)) (node (lf 123708011454617) (lf 123709622493385) (lf 126454307012636) (lf 123708011454617)) (node (lf 7449600047) (lf 7181475939) (lf 12885450816) (lf 7449600047)))) (node (node (node (lf 1335429) (lf 11879653521) (lf 9076843046387410583718) (lf 819267)) (node (lf 10805715081) (lf 140200551866543) (lf 2089211) (lf 10805715081)) (node (lf 102815008792731) (lf 15101206729) (lf 1597575) (lf 102815008792731)) (node (lf 99517145063557) (lf 53332555817045) (lf 548908) (lf 99517145063557))) (node (node (lf 13221568645) (lf 12148162724) (lf 128108608430249) (lf 14362001487)) (node (lf 86321931657363) (lf 1614019) (lf 8523620417) (lf 86321931657363)) (node (lf 10805829783) (lf 46734814781461) (lf 92369177608216) (lf 10805829783)) (node (lf 127005875364007) (lf 69825498701855) (lf 13423247432) (lf 127005875364007))) (node (node (lf 22541666164741) (lf 1107989974220161190) (lf 974931) (lf 14362116182)) (node (lf 47830433718291) (lf 98530627489893313900199942) (lf 3309861) (lf 47830433718291)) (node (lf 106113677910173) (lf 9076798002144061571270) (lf 12080873500) (lf 106113677910173)) (node (lf 1044928033423917192) (lf 123710025212065) (lf 12214632502) (lf 1044928033423917192))) (node (node (lf 10470137988) (lf 34638576148511) (lf 2023543) (lf 10470137988)) (node (lf 1253401) (lf 745551) (lf 3219847) (lf 1253401)) (node (lf 1335331) (lf 1008925627905638600) (lf 100066832859176) (lf 1335331)) (node (lf 12819226795) (lf 15504007331) (lf 13893107776) (lf 12819226795)))) (node (node (node (lf 1335443) (lf 3691405347) (lf 7047274597) (lf 17046683715)) (node (lf 7674638256168252833928) (lf 7084410014100092207262) (lf 16846119099) (lf 7674638256168252833928)) (node (lf 981886983952629915) (lf 1728595) (lf 1695879) (lf 981886983952629915)) (node (lf 30239321546787) (lf 15101305051) (lf 1695788) (lf 30239321546787))) (node (node (lf 13221666949) (lf 12148048020) (lf 17114718439) (lf 819279)) (node (lf 117110136283283) (lf 1613893) (lf 3252619) (lf 117110136283283)) (node (lf 12819095703) (lf 414377900465750036) (lf 102264782405656) (lf 12819095703)) (node (lf 1384489) (lf 123710025195735) (lf 14362771542) (lf 1384489))) (node (node (lf 79791760533807327459983364) (lf 9076653868811560468630) (lf 679987) (lf 126458870415456)) (node (lf 47832446984211) (lf 8486430125394151096454) (lf 3227975) (lf 47832446984211)) (node (lf 123708011454623) (lf 9076798002144061472918) (lf 10469531676) (lf 123708011454623)) (node (lf 11678343330) (lf 1013431976714764496) (lf 13087752250) (lf 11678343330))) (node (node (lf 9961593105864873607174) (lf 96114251527134608856825886) (lf 974903) (lf 9961593105864873607174)) (node (lf 17593863929864) (lf 1794243) (lf 11274616839) (lf 17593863929864)) (node (lf 12013838499) (lf 6376104027) (lf 109962437656616) (lf 12013838499)) (node (lf 16040583343) (lf 468429893160960036) (lf 12885721152) (lf 16040583343)))) (node (node (node (lf 1089541) (lf 12550840499) (lf 7047274537) (lf 116561655005256)) (node (lf 7748434236364146507923) (lf 12953567408) (lf 140204310388927) (lf 7748434236364146507923)) (node (lf 121506840682645) (lf 5839151123) (lf 15033491552) (lf 121506840682645)) (node (lf 56628540137507) (lf 15101305045) (lf 819244) (lf 56628540137507))) (node (node (lf 188423) (lf 531458844581576742) (lf 1144045712428351662) (lf 17046683727)) (node (lf 117108257235077) (lf 55530236715013) (lf 3178761) (lf 117108257235077)) (node (lf 18144022470681) (lf 990910679573217476) (lf 116558433779736) (lf 18144022470681)) (node (lf 468400752277356552) (lf 140202833862815) (lf 17047126142) (lf 468400752277356552))) (node (node (lf 110511187370117) (lf 1126002723126591642) (lf 2023635) (lf 139653412798566)) (node (lf 118208171548823) (lf 468418346611163204) (lf 3342667) (lf 118208171548823)) (node (lf 123705863938193) (lf 119311441764505) (lf 116558702215196) (lf 123705863938193)) (node (lf 4228259887) (lf 1013431976446263456) (lf 123157785346106) (lf 4228259887))) (node (node (lf 1433759) (lf 140200686117051) (lf 7986667575) (lf 1433759)) (node (lf 88520954929289) (lf 663631) (lf 1474567) (lf 88520954929289)) (node (lf 55528088969251) (lf 14832853147) (lf 123156577386536) (lf 55528088969251)) (node (lf 35737416605737) (lf 4353927054535982596166) (lf 1695811) (lf 35737416605737))))) (node (node (node (node (lf 9518817198302440767492) (lf 12953460911) (lf 9076870068535266394310) (lf 14362894422)) (node (lf 2214731785) (lf 140200686117023) (lf 16577781943) (lf 2214731785)) (node (lf 972865490711134344) (lf 1695943) (lf 12886007872) (lf 972865490711134344)) (node (lf 55528357404677) (lf 16846119067) (lf 12214255660) (lf 55528357404677))) (node (node (lf 2508919334607006007301) (lf 12282388627) (lf 7047028777) (lf 139651399532616)) (node (lf 46731190542357) (lf 581699) (lf 1148553160883421374) (lf 46731190542357)) (node (lf 4228112407) (lf 14430134419) (lf 17046683655) (lf 4228112407)) (node (lf 127005338443943) (lf 53332690034775) (lf 12886376512) (lf 127005338443943))) (node (node (lf 1368199) (lf 105015642742935) (lf 1712305) (lf 126458065109076)) (node (lf 7822122132367603810436) (lf 116561454579844) (lf 3244303) (lf 7822122132367603810436)) (node (lf 35736342732817) (lf 531476438915366982) (lf 139648178307096) (lf 35736342732817)) (node (lf 128104984289445) (lf 9371950412022486253726) (lf 116560447045686) (lf 128104984289445))) (node (node (lf 7379382255801213173892) (lf 35738356244535) (lf 1859763) (lf 7379382255801213173892)) (node (lf 6715326495144419672198) (lf 8560262142083443769480) (lf 3285391) (lf 6715326495144419672198)) (node (lf 123708011454609) (lf 123709622493337) (lf 139648446742556) (lf 123708011454609)) (node (lf 11879702695) (lf 6778806307) (lf 13087801408) (lf 11879702695)))) (node (node (node (lf 1597573) (lf 12953460881) (lf 9076870068535266164902) (lf 1597540)) (node (lf 11879587985) (lf 140200551866527) (lf 2056411) (lf 11879587985)) (node (lf 120409073868947) (lf 123709085524113) (lf 13422878792) (lf 120409073868947)) (node (lf 92370051022980) (lf 51133398294557) (lf 1597484) (lf 92370051022980))) (node (node (lf 10000375941) (lf 12148162708) (lf 15638012073) (lf 14362992726)) (node (lf 99516071190675) (lf 1630403) (lf 794689) (lf 99516071190675)) (node (lf 12819112095) (lf 50583239802948) (lf 10200907800) (lf 12819112095)) (node (lf 6715398561535624495238) (lf 69825364451415) (lf 1474639) (lf 6715398561535624495238))) (node (node (lf 40133852209157) (lf 1107989974220161174) (lf 974899) (lf 126458199326806)) (node (lf 30238650343447) (lf 98531217785703672605851654) (lf 3211583) (lf 30238650343447)) (node (lf 123705863954589) (lf 8191327264458147414166) (lf 100066027552796) (lf 123705863954589)) (node (lf 1044931881915957384) (lf 123709890961617) (lf 126456051843126) (lf 1044931881915957384))) (node (node (lf 647185) (lf 69823216705591) (lf 1040503) (lf 647185)) (node (lf 17593863946260) (lf 876623) (lf 10201653272) (lf 17593863946260)) (node (lf 3615787041520735256611) (lf 977398781112287384) (lf 105564391079976) (lf 3615787041520735256611)) (node (lf 16040452267) (lf 126459072495778) (lf 116561118134336) (lf 16040452267)))) (node (node (node (lf 1597587) (lf 3691405331) (lf 57731273498697) (lf 17047249022)) (node (lf 10134659219) (lf 9371806279240076607646) (lf 2048220) (lf 10134659219)) (node (lf 1286173) (lf 5839167571) (lf 14228185172) (lf 1286173)) (node (lf 30239724216359) (lf 123709890977949) (lf 14227767340) (lf 30239724216359))) (node (node (lf 13221798021) (lf 1499191) (lf 16040911023) (lf 1695844)) (node (lf 99516339658901) (lf 55530505183301) (lf 3293443) (lf 99516339658901)) (node (lf 14966579351) (lf 50583239688212) (lf 105563317338136) (lf 14966579351)) (node (lf 468400752277372964) (lf 140202833862875) (lf 15033860192) (lf 468400752277372964))) (node (node (lf 79791760605864921497911300) (lf 1531963) (lf 549504032302579762) (lf 139653010145376)) (node (lf 47832447049751) (lf 8486466157489704943750) (lf 3342663) (lf 47832447049751)) (node (lf 88521223381137) (lf 9076798001593970114710) (lf 13087506460) (lf 88521223381137)) (node (lf 26941055082509) (lf 8302034753247350751392) (lf 13893058618) (lf 26941055082509))) (node (node (lf 1302673) (lf 106115691405495) (lf 8523800631) (lf 1302673)) (node (lf 88520954929301) (lf 14631420098) (lf 11275395112) (lf 88520954929301)) (node (lf 15235063971) (lf 14967087323) (lf 11274936360) (lf 15235063971)) (node (lf 1450033) (lf 55531914428452) (lf 126456722931776) (lf 1450033)))) (node (node (node (lf 1409359877) (lf 12148170915) (lf 57731273269289) (lf 117661166649416)) (node (lf 1220629) (lf 12953567392) (lf 1148555360443678942) (lf 1220629)) (node (lf 1302559) (lf 14430150867) (lf 819207) (lf 1302559)) (node (lf 56628540203047) (lf 15101304989) (lf 15435874348) (lf 56628540203047))) (node (node (lf 319495) (lf 531458844581576726) (lf 1958121) (lf 17047347326)) (node (lf 117110136316053) (lf 55531042086981) (lf 3211529) (lf 117110136316053)) (node (lf 35736342749213) (lf 990910679573217428) (lf 117657945423896) (lf 35736342749213)) (node (lf 97318121824421) (lf 140202699612375) (lf 105565330604086) (lf 97318121824421))) (node (node (lf 92919001391241) (lf 35738222026797) (lf 2023603) (lf 92919001391241)) (node (lf 118209782161559) (lf 8560262142083443769540) (lf 3211615) (lf 118209782161559)) (node (lf 123708011454621) (lf 123709622509769) (lf 117658213859356) (lf 123708011454621)) (node (lf 7449485359) (lf 1013430876934635680) (lf 12483067962) (lf 7449485359))) (node (node (lf 1695903) (lf 106115691372719) (lf 17114783975) (lf 1695903)) (node (lf 119307280507017) (lf 647239) (lf 1474695) (lf 119307280507017)) (node (lf 55528357404707) (lf 14967070931) (lf 11275108392) (lf 55528357404707)) (node (lf 26941055115281) (lf 4353927054535982596134) (lf 1597519) (lf 26941055115281))))) (node (node (node (node (lf 1106053) (lf 106114751733905) (lf 9076870068535266394278) (lf 15033172035)) (node (lf 3288473609) (lf 105015911309471) (lf 16577650871) (lf 3288473609)) (node (lf 972865490711117960) (lf 1827023) (lf 1597447) (lf 972865490711117960)) (node (lf 10773096719422698307588) (lf 9224371956933029675162) (lf 12482723884) (lf 10773096719422698307588))) (node (node (lf 10000343173) (lf 12550824083) (lf 15638257865) (lf 14227767375)) (node (lf 46730922074117) (lf 680003) (lf 1040481) (lf 46730922074117)) (node (lf 6375858207) (lf 8043744303020015894674) (lf 17046757502) (lf 6375858207)) (node (lf 127005875314855) (lf 69825498701915) (lf 1474627) (lf 127005875314855))) (node (node (lf 1630343) (lf 135802505322663) (lf 130857454665904) (lf 139652204838996)) (node (lf 1237015) (lf 1630279) (lf 3260687) (lf 1237015)) (node (lf 53328528744465) (lf 531476438915366934) (lf 92369446043676) (lf 53328528744465)) (node (lf 792726454291169416) (lf 1843297) (lf 117659958689846) (lf 792726454291169416))) (node (node (lf 7379454313395251101828) (lf 35738356211743) (lf 1728691) (lf 7379454313395251101828)) (node (lf 7895918115861830975622) (lf 8560262142083443753096) (lf 3252619) (lf 7895918115861830975622)) (node (lf 8264866511433774596240) (lf 119311307448473) (lf 11274649640) (lf 8264866511433774596240)) (node (lf 12819243183) (lf 7181492323) (lf 109964048269376) (lf 12819243183)))) (node (node (node (lf 1204359) (lf 1466419) (lf 9076870067985174806694) (lf 15435874371)) (node (lf 14027071633) (lf 140200551833775) (lf 2056379) (lf 14027071633)) (node (lf 837756402579759250) (lf 14027399313) (lf 1695751) (lf 837756402579759250)) (node (lf 98967120789636) (lf 53332555767837) (lf 13422362668) (lf 98967120789636))) (node (node (lf 11074117765) (lf 99517749035156) (lf 7449960491) (lf 15033172047)) (node (lf 117108257235091) (lf 1728707) (lf 3195139) (lf 117108257235091)) (node (lf 14966595743) (lf 50583239802900) (lf 12080840728) (lf 14966595743)) (node (lf 8486285992611741450374) (lf 105785658228184424664121374) (lf 1695924) (lf 8486285992611741450374))) (node (node (lf 22541666230281) (lf 1107986125593821334) (lf 811091) (lf 139652339056726)) (node (lf 47830836387863) (lf 127008023060679) (lf 3350935) (lf 47830836387863)) (node (lf 106113677910169) (lf 9076798002144061571222) (lf 102265050841116) (lf 106113677910169)) (node (lf 1044931881915941000) (lf 123709890961569) (lf 139650191573046) (lf 1044931881915941000))) (node (node (lf 647199) (lf 69823216672815) (lf 974951) (lf 647199)) (node (lf 13745371906056) (lf 12175328519692063703106) (lf 10469212167) (lf 13745371906056)) (node (lf 11208532131) (lf 1008925627905540248) (lf 11274838056) (lf 11208532131)) (node (lf 12819226791) (lf 57181383442500) (lf 117660629778496) (lf 12819226791)))) (node (node (node (lf 1597603) (lf 3959840787) (lf 57731273498665) (lf 13422420040)) (node (lf 10403094675) (lf 1581121) (lf 2089087) (lf 10403094675)) (node (lf 2213753419977885646860) (lf 6107603027) (lf 14362402902) (lf 2213753419977885646860)) (node (lf 56628003282983) (lf 14832853205) (lf 14362001452) (lf 56628003282983))) (node (node (lf 1105927) (lf 30239992635415) (lf 17114718383) (lf 15435874383)) (node (lf 117108525703317) (lf 55531042054213) (lf 3326211) (lf 117108525703317)) (node (lf 14966841503) (lf 119311307530389) (lf 13087473688) (lf 14966841503)) (node (lf 468396903785332744) (lf 140202833862871) (lf 1474660) (lf 468396903785332744))) (node (node (lf 92918464454789) (lf 1126004372998078634) (lf 2056439) (lf 15435874404)) (node (lf 100615582834835) (lf 1646665) (lf 3195211) (lf 100615582834835)) (node (lf 123705863938201) (lf 123709622509781) (lf 109961632350236) (lf 123705863938201)) (node (lf 1433647) (lf 1013431976714764448) (lf 116560715481146) (lf 1433647))) (node (node (lf 1433745) (lf 106115691405487) (lf 7986798679) (lf 1433745)) (node (lf 84122774184073) (lf 6241755205) (lf 360455) (lf 84122774184073)) (node (lf 1351717) (lf 14832853203) (lf 13892911144) (lf 1351717)) (node (lf 26941189365801) (lf 57181383196708) (lf 139650862661696) (lf 26941189365801)))) (node (node (node (lf 2483101701) (lf 12148170899) (lf 7047258185) (lf 123158724870216)) (node (lf 46730922074131) (lf 106115624206496) (lf 1148555360443678910) (lf 46730922074131)) (node (lf 4228128799) (lf 14698586323) (lf 1106020) (lf 4228128799)) (node (lf 100616656707747) (lf 14832803997) (lf 17046683692) (lf 100616656707747))) (node (node (lf 581639) (lf 531454995955236886) (lf 1958097) (lf 117661971955796)) (node (lf 99516339626117) (lf 55531042021381) (lf 3227913) (lf 99516339626117)) (node (lf 18143888220177) (lf 972894631594852500) (lf 123155503644696) (lf 18143888220177)) (node (lf 92919941079177) (lf 140202699579551) (lf 13087719478) (lf 92919941079177))) (node (node (lf 110511187435657) (lf 35738222026781) (lf 2056419) (lf 110511187435657)) (node (lf 100615985488019) (lf 7969930299079227113608) (lf 3244383) (lf 100615985488019)) (node (lf 106113677861009) (lf 123709622509721) (lf 123155772080156) (lf 106113677861009)) (node (lf 4228243495) (lf 1859683) (lf 126456320278586) (lf 4228243495))) (node (node (lf 1695919) (lf 106115691372703) (lf 17114783959) (lf 1695919)) (node (lf 720660063086346376) (lf 778319) (lf 12214919222) (lf 720660063086346376)) (node (lf 24741763391493) (lf 16846151899) (lf 126455112319016) (lf 24741763391493)) (node (lf 35737416605713) (lf 4353900032388126785574) (lf 1695939) (lf 35737416605713))))))
set_option maxRecDepth 524288 in
private def p2196008 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13c42aa44f98a3e15c227ac5270a0d13ae27a84ea89cf13e427344e38a1a138a17ac51305e9134e28884d2899f00dc26742ad808e0ab2151c50905450b5618282d485a30c1416842d3860a0b4a26bc51309ad0b3617e82cc85970bf416542cd854a0b32165c2a505950bd628582f4802f005c17a400d801a0bd200ac01505e9006630480188a6f14dc00c45bf8b7e00622f2c5e5003116a62d480188bf3181400c458d8c2200622aac555003115c630680188a0f185400c44eb8ae20062273c58d0031138e2fc801889af17fc00c44d38bfa0062267c50700310bce1798018855b0ab400c42a385460062157c2af00310aae155801885630ac400c44b7899e12da002c4e30009131627384d2896b13ac26b44af89d612ba039c4c500e5001625a8004896f12dc002472180761c8235bc2a90e451aa603e86b68cfb097433e46958d521a52397c4170d0112ee01c84ba8ddf10b4397405b86ce016a36bc4130dad1b3e10886ce87630bfc1d843af85fe0eba02ac03900a9014e01c8052859b00fc16642cb807e0b2a0f4c30903d11ba618386e880cf0104033406580820192073c04301cd03a602180e881cb010c07241af808a06ba0d6c045035906c602281b087870c1c1e14327855e0c9a161c2ab058519de158867687db0ac41f643c5860e0f121e0c30707810b5615682d485a30ab4168443b861210ea169c2ad05a507b60f681d282330464377475d85020a7a3adc3e107f91d6624182cf08091d5e18a875581a20d1a263c4c700e512be25780048ea7015c0e34751833206da3a7c2b705b51a8e04686a28e9b11441f8402d80ba024c083802d00d5038e24380e304991d2e23184a086f30de41ba84a084a7010c02285270902094a3a4c0dd0699139613d84a286570cac196435380ee01d414a434d869a116c1a944c789ca131a389c46d0e251d1e1bc837b04b11d1623884730b8d0b1615582c48e87109c21984468657113c19583f28d77093412580d90d751d0606b80fe8e7f0ddc1ba834a8e0311b4380473d84fe09f4040473b86120c1c2e185770c72128c13186f48d33081c34c4739851e0a4404044a581ba0412049c05d0125128e252845709451cde1848303088d1cd61638733862a0d22398c0c7069d1cbe105806103991cb603181cc897f139c25f472b88fa10cc202472988c20abc24a837705e91c9e15b865889b71594130859e85df136c177466d8c2a18f4336472583f6167a350c24f049a07bc350472387ce0fa43344721819a03242594711856e1c4238fc0d108f608f2261c4c300e51c7605e822c8e3703041164719865e113c1f84717862a0cba382c0a50e091c56070824e8e2711cc2e744d989b20bba388c3e107dd1c3e06e83508e1b06440da470b871e0cd2384c3f3089e0cc2383c2b70d250cd615b83348e0b050c381c05101e51c06237865a8dff037412646fd81f6071a344c48b0c2a18f434446fb82fe06ea37cc0c701d91bde06e824e8deb11e40cc823a8de7034432746f1882e06640da46e7872e1b9a377c09706f60442376c15f040e0a7a375c21b04551ba6097808d01011b9e18f83408dcb0c7c19d46e381760cfa02dc05b05820b8a359c48b0d651b8621986df8916127236ec30b07a515662ac855505e91b6e106820501011b66187808083d302340f480808daf0f841f846d5862a0d1a369c4370406111a368c1f103d20732367c47504da08f2366c48704991b2e167835489af135c17746c989020932363c28b051a0202362c3b708fe1282353c2770d4d1ade094825904b604b435b46c385120932360c48b09291afe141828501011af60e6816f039d1aee0d180808d73080c0e646b783d6020235ac48105220932359c433093d1ac6167848306a11abe0cf8223049d1ab61408481093d1aae00c86a985560ab417146a784f2020234ec1a30d3a09f4352c45d04a11a8e0f386a1825a020234fc20301011a7613e82488d3708040d181cc8d330804040418f839e07340b7818e8d2f06241154695858a0b8a349c31506611a461c783348d1f087c056822c8c070d9c057810287eb0f841fa45d38c060062190c321013514062e9850100311a362f981630ca11a2e10484468cfb099433e4689891a0bd2343c07305de130c27584d68d0b0e7c24a4683863a0d42338c21f016608b2337c48f08d113a60cc83fc89830c741a544bb80e6015426084e90975132623c83fd08a208fa25cc07309721322333c15302ca02022b9c31107b10dbe1b785730936110414d85e70c3217e424a8671095a187a2b9c66f06de128424a85f90c3219c430f84330c4610dc286843d0882163c31084ad0bce0a1414080810d0215cc150808b0ccd1a061f0867f83020fc233ec1fb053119ee00486798026063233bc17507d912ce0028073095e13ac26144b1800a12cc258467586460d52339c0c7047919be1b784330cde188a338c39305e90dbe24e847d0c460dbc337c4130c410dbe24e847d0c4611fc22e845b0cde0dba2d5c07500ee0a4a1b7c61d0c3217e431082f507c20fc41f78177056616ac1b7861b062a12541c4832f013a08c21b7c39706760d0405e836e8cdf18642fc866d85ea19ae1c984948cd3001417784b109ce1362333c1cd039e05bc0d8466582b6053404046638852069c0e6466182e2074a32fc0d1069119761a384530479) (ReplayFast.packedGroup 6 0x1f41838309046a0a4c25184a90c791f7e406863906060c243458209082220442318457091616bc34b829b045608b43ef818b049e135e04a84d690230f842d7829b1022117410c87e90fbd204e1f084130b5e086c408c8070455203e36b8638901b10a4259480b845616ba272c3070612139210ac215019208fa404c399002d11360ae839d07b1090609280ec84730904226823888931144224823a900f05dc1f8445f81a2117a23ac26d08e9201610d822c814f029c3c9409f813e18323e8c39d04e11f3623187ea8f17107c388c2b70f291a8610e878a8cbb0a8414e820d0d7d16a61cc876488bf0144078443988fa1024202845f07d61ab421c81ac8847108c2d4410d801e0432261c045008e1022259c3050612102201cc0390985112e23d865c807b00f425942a7854e112a1d3c4790f99032e01d80ca85ff0bfc1d344938ff21a82086c4930219105620a87108e1f11fc3e846a5890e1c3a2b8c5710e2501e603a8078842f121c35240e1890e0382060c0c1042d1dde05a877685ab011c16a42d3808e0b4a113c63d001a089a261c04f0096130a401c37507891d7e1f084150ebd1ece05c8537831608ba13bc0d10f65089e31e8017002a13d20f5c2770cc2096a086c10d044e004c004853703d6096a3a9c2070ea5200613a822104951ede40087b70e790b4602382d080af081c02b81ce90030a6c14e820102951c2e052870a83430fac0d0840686830b0c1a040e1864a03841aa47ff849e04cc12547fd8876111a073c22501cd1fee161833e8ff3010c022824e8fef072401481cc8f2f1e5c1a447f5834e093a3f9c189031613d234bc21d0d2d1fc6247821b04b11fbe16282e089770afc25d47ed867a0cec05982aa83d707ac0e947eb850610dc24f47e986120c1c24e47e780c6073a3f2c061039d1f8e1da8491094106a611181a9049d1f8603381048f8304040138104805700ac162471584460ab2352c2250e290926352824888570c741ab87c0881b120c21582cf08191f7e03e807f05291e1e248847f0f0d19d61798509055a010c23f867481cb0bd400a8017055e0ab428483b708fe0d541a5835f01c91e56198844f07dd0f8e1f1879484a3081c100873d0102036412847dd81ae180a3edc0dd090e0d6c341443988fa10e2359c48b0f9e11f435986db05061b6221cc4390506127a3ecc0d902091f5e0d3848504951f5623e86b2829705640a547d3841207220a5c14b01011b663a187cf0db11d2e1408481053a0a6c3a581e88fa30edc24e47cf886611f424e8137093d1f3637a819908a20ff23e5c4dd075d12ce0ca819309651f2609a80e4869b0edc1a5834d08c20c9407281330941130e10984c28f8f03bc04f80a7095d1e7e1d1879e8e9704ac097874a8f8b0e2419747c3804e00c40e5474b8e9609323e0c39b0f511efe1a8834b026a025407247bd862a0d123ddc31d06751eb61f980490f591ee61cb833c8dc70b04371444b88a6112c3c247b782b2081c15047b5856e0fda1d5c5d507320eaa3d9c14301d914060c581890a011e7e3cf849c83e307bc0f8849e8f6312bc26882ca8d3f082c34f47af806203123d6c2b305bd1eae09580e48f530cec3d3c33d00660b0a3d2c04b014603ca3d1c219049d032e06780cb0965084e1098215095d1e86230834a8f3f10c41fd479d83e206b2343c62f0d0d1e6e30f82cf0c9111561f1867e842f02fc058850a83c3085c18c845483bb07840ee81b48f330f8c1f7426b842203341354797889e0ffa3cac4d907ca12c23c9c2bf03061c223c8c2110de91a1e28c86070d0d1b2614086c88f1f157c05880bf00311e36367859e8f17087c289477987ca1de23c4c6330c1614743434787864611a2365c4830d951db6150876d05391bee3c384b100961bea3c3c179032606d23c2c23b0ba608f2135c26b04791e0e2938781891a1252293c6290a4d1dfe24a85f9891a14e400685f88efb1234302477b83fa06ea09fc04f027e03ca308c635002e003430846d588e21b52138c689092909be138826f09851de60bd83f08bf314e424685f8803f06d400f81b88eef02c405f84ec8eeb01440db477387d20ffa3b8c21904591dbe15782b108d10bde19782f706610dce18b8373065d13ae2bb800d002e0054275476d84fe1b6a1c5c31707160cba293c00d0a4d1dae3b4864c8c0b17ac3024769862a1d8a3b3c5d5075514362d7850c829305240a0855e8ecb170c00b800d002a144a3b1c0a5071e0cba3b0c21904551d7e15b83f28e4701cc26282cc8e0311e40cc841707c20ffa354c423056e1c222f2c17508d10eae00685e4874f0e9c1d58686828f013c0a380f28c2b03cc076804f0e4117f62c9800d0bf9184600a84f88c1b0c6419746098b5e1254246850d802e0054006850c8c0b005c00a800d0a0917fe10f80b1045917f600a801709cd17e600b801509d9179600b80150a01149e00b85268ba706540c987208b7f064c0bc81b684bf097c2a4825d0a9d097e12f82610b0d16a60c081ba88eb11d411d458d8ca210842bd457188da1c040d484f48a6f124c29b82588aab041c07f835b01d1116623383408813102422c840c8a6f04341794527802a142a03cc0790d51145623d87568033146c00c44ed89da14da289c4ff0b7d141628285e48a1b13f42d4450b8a2a174a284c5170bf1141e291858c89e3)) (q (ReplayFast.packedGroup 6 0x1fe440d42a985520f8a3bbc1330fbd1bfe00386fe882f105c41f4251890a0942361c45d0d85037e11280de866b11dc42e403f807e0cd2371c3670dc51cee1cd883a8d4311fc39d465d89021972330c2190d410cce3bb8804844301740e34111889e0cca022c07f0442123c3f8877104ae1a3c02286eb017205c4179811100f61982434c2130479219e0a080a501d91bde24386f68c7b0054006863c90cb12342ac47af8f5e1252431c39d10a100ae01582e480d301440dc402580d206140268024821310b42ea87e50346072206fc0df0212026a3f2c42d0baa1f940404861833e072242fc4150c950a9615282a907f5217618a830286130c241f7485b8a8e062c27848598ace06240c584e68cf300c433c80c490371ffc40d4857843e139a42ac495091e161a429c48d0bf91ed621287b48eef1a5c3bb4851891e1252427c4950e8e0e823fdc0bd0d1e08cc1168467043a1fec37184f4909b1a5c34787f3060a13d2425c0ad017213d2424c81f0465211e10f80ad045d1eee30287b9863e1ee23d3c7a70f750cae20f832a908b1a5c347850b102a0c12420c5a50d2e1a3c0c3850484b7095c420825a9087210c00987e89087123c10d87e9045605d40b8846904ae096c19188418262044241fc1990eb51a560cc82b487e7117441f42e38d2a00d4171418383060fca41fc20f08ce1cc411e483d82ee1b5a41dc3970d451fa610d848f0fd208b241cc181065520de12c86e688bf117c24a4835883e1ed2419c0b510090c1e18382cc90630af41fb479d881610140b7879c8cdf086c33743f3857e0fca417c59b056e163a3fdc7fb006a0cfa412c75f0cb120464088824905b02b406b81028c07180c05d82ac9057005c3b74829872e1812340c6810ca1209e24380dd0206040404584928d671cbc2db46a588ce1acc3524825904217da411c42d0baa1af2410c4ad0ca9207e0c4818b0031207605680b90031206e2ea81c6903306240c58504902f06240c584f8902b06240c5850a902706240c5850882ab01740aa80fe8d7f011435f8248902312a425385f0901f02f43b8480d892a1ca61cc86a280830104394480b815a02e428243a987521b52404c7df045d1fa605680b90edd1c8e06386d4828b12b42da413d827a0514039433585fa1c8a0d4c48503510cae15b832b06691f7e03a812d01fe00a4033472582ee1c940dd47c98166030c3b743bf877e128239cc00d002e1ce23dbc491002d1ebe1c987648edb0ef43514743861e1d0a3a5c0d90d6909460d38250877f0efc040473d82be053c040473b89220ef424e4739802a13b2072c00d01c91cde2ea866289cb1fe42bb84e48e53017c04047158732089a37fc0590f82040c2c98031038d1b761ae83b70db91b6e214843308111b6624586348d8f11bc238864c8d8711940d3840b0fee1aca35fc1a301011aee19284688d67089438a46ad86ba0f6a353c00d002a005c28446a3802a003400b80188d3f0bd400a801705551a6600a8017001a141a333c397044d10e61678433084e10e2332c4330e1d197611086c28c7b005c2714639886e020231ac74b0d5901160218045049118c61ba849c824b049407844078866101a1a5c7c9069501f603e88088c5b01f434c462980fa1972128c07d04a1039603e80e48c3301f43db45fb80fa1b620a5c07d029517ae03e86b28bab01f434f45c380fa1db2006c07d0019005603e8014802f01f400b45af80fa1cf22c9c07d0d4515de03e87388a7301f4363450f80fa1afa272c07d0d75124e03e849289af01f439444cb80fa1b6a25fc07d0ccd12ce03e86a6810301f4040447580fa199222fc3990c0911361cc85fc88570e4c2ac433d867600cc19e4423873e0e5c2ac430985660b82183c4b709a9061e0c58304800b0014265818684b30acc1fb41eb83d60962029c4bf00a50c1605c823286070b241a242ff88c20d5217cc219045d0bc606b824e85b3121c37f42a7833208e2137c4af04de0a9a15ac21108e906f63b087af0ee101fe05a877080fb06f403e863500fe17ac2c981810c6a1044182830903f61b5c31c81b50cfe06441ef840f08fa121426b407f8c6a06f4208807d0bf60be41788303060e17f40c0845f00fe18f43408639084e18643da8629056a1134215839b0ab218b41e983d906ca04e429c8051084603c43d2877903ee07f406542b58302186423687b50c5212142fd850f060a0c2431884550cfe0fdc1ef844f056a103c0c881b5036e07dc0fe805105b20bfc29c83450fb618b222fc635030210440d985c30966117c31e44d78c7a170c0c0841108bf135c213861907ee0adc314845f094e18c222fc39b08bd135e340863889671fa423e84b2869b11fc1a6445f86060c1c1e983d906ae0d9409c862d08be14e2259c5c309ca1cec10885d480ff0c1c184807e837b01f431a83030612111c0fa85930302203c31a84210e1a12ca03fc281094501f62bb84d706060c2403e85eb0412111c31a84110852070431c88130b5e08ac231881080fb135c31a85af00fe0a5c21481c10c72204c03e87610b8501fe39b81bd0fbe08ac182807f0612119410c821d080a06c23efc1bd08ba08aa26bc80d0c720bc430888130fbe135c03e85c289af203431c880b09ae16ba3f4c48b0fd1135e10c822d0d2e08ac127803109ad202e22e86d702ee202a03ec5eb00fe) (q (ReplayFast.packedGroup 6 0x108405281b50d2206540c982bf0c29074614e852303a21cf22e0c47f093d0746102829a82db0f940c981d102d9136e1a684da8b4719c434b850703160e6e0618232821f043c29186d90cb6129c329839b0b8609f425f459385420a7413f862c8a6f035c05680630d3a1cf407f439b85360a7410284be869b123434c410f8bea0e6c322807d0a8614dc28d86530a46122c0878161069a1a622b9c0ad0e810e6e29b851b0ca60e6c36045378bea12a432d451b895a17d226dc495072e1a6226cc67b108d12ee14480448443088c0cf82210575124606b822502aa0aea21dc1f308750d6e031835b090e03743ed86af0c06040a23ac4290d861f5a22fc2a10536057c259443f8e5e1652217c7c10fc1108e0af82a081eb03d404a87aa880f15b42fa872f0be50eee432842309290eb606883150692145411f871f032606640ca8127007e0b3402787c709a10eae22f855080d31074034403983320a9c20b823f03c600e21cfc30f088d0e56240824b0dde15da1bfc0a504ed0de623e8406868b20a43be849481a70c5418383ad09b219a426280d3059a0d22183c3150daa0d140698306869b0ed41c98572868f10a4395425f8be616240c0856c84bb0e7c3604253843214da0fcc507082613e20ecc7b70bc90756248838682e705bc0b9824a824b058439e8810824711c4164841907fd047e10c824a822f047c09240bf834e1b6a03ec11700fa12a426d81170952208425487d0816302fc05884f4822f01f408b825f00fa045c36083990bfa09741d541178246045c03e84ad04a5048e254868900fa12541c985fd04c220ca08bc4a90d121f4421740eb872a0bd2002c19b0009033e19183bd069d01f603e84a9095a0de432a40cb86fe0f1203ec0eb019e12a434480a5028201f414c81f5095a181c317851b0246120408b87d508660a3c2bb849d0bf6020c1d1861f0ca21a8c15b841f0b321a8438481f90c9206140be831508e2032c1a34123895a033c254868903b2172423e843308e612741d186a30d421d5c324411781d602940a0807d053212b431786530b32194439781f90826219c07986d70f2a075425d8123022d076607580cf028201f414c84ad0ca607642e4428d86ea0e820ecc62f014a05042cc86510e5e07e4209886701e61e5406684ba828b164c04581cc819f033c25486890cd6120428082190a19043e240857707750396070810e819f03942548689051a05142e380cf0b9a11f4219866d0939033e2e080eb014a050403e85cb0b0a1cbc14c886701e61a4c0fc80cf097505163a2814501d6076410885d901a2219a0ecc0eb014a050403e823d019a034431585d90c9a192c20985970cfa08ec14c80f30f2a076425d428d89521a2414687ae828b11f421986df076a051418a86a6851b12a4344849507261a9c06887ee828b0e8c1da87550d4d039625482970d121b141db847f0dbe07cc33280e508560a4c356813305a60d5423383230a0103963628343051a19ac07240eb869a05141a6854b01d612041ce84fd0a1a0ed436f8437087e11d41ec434d869a168c256855e8b470d342548689085f12541cc84ad0d4510ae0968292869b03ac25487d1069a02742408219045e15840bb86d70ab2158c1da86e0869b12a43e886890ac21e2c2ab834d0b4615721a6c42b0db903ae25487d10a9a11cc1e3868901d610bc2ae883f0e1e10c42b083e108260fec163834d06ba10542ab442f89521f4403e80d10e3e1fbc108854e85c31adc1fe842f02d9018603082e08d5b0c2c1db86ac89c313841d7466d876a1d9231cc859045516a605287168b4712541c4871689ff1a2438a849480fb12a403e882100fa12a41bcc6890cd9094e2af82610b3107b6437849480fb094c03e814504a601f40f685a10902098c3f1850c83db094c03e826501a2168c0a2886310ce152a03ec07d090212a4344826309420e8c39182190499042e24a83790a0101f625486890686098c27f863908ba16a4132807d09521a2418a8329109e176c3b1854e80fb12541d5849507321fc412b810b00fa0f040f684a28b5312a434483150b921d8c2d4854c8c7312a4344826309420e8c28a886a89ff18e425487d10d12098c27f866b01a209943b387ef90ce20ca27fc34308fa0b5422d845d065203ac27f85cd10ba1d941c983b5070e172c2518585087e10f421b872f07b20f4c2b5812906da043c040806100121fba42ec6c10e8e1d9231cc4a90d12098c25087e3074614543b2450185ea14022d4c5a90929094e42e826504c618e42d985c7043212a412984810d1221b218bc317065d21be362847f06f20e82436c6c106f2140600a85008edb1b143b6486b895a172242ec2630c7216cc2ec821b0d821d1c353463984c618e42458263095a1db623f876d094118e624586c50d820e4c3534241823e09021ddc4a1093e0eec31c483f8aca157c2b186650ab912ee0438415097520ce247849510c610aa051c68f0d2e20ac41980b5014520ae2a7885b0dd51a7e41e822a833b08ec11e819d03361c820f0c1e109610cf639d849486770cf434f833a903712342934809872e1432060c23304560874060413d806a0aaa029c05302791fe604d845b09251fd624287f48a03003441544e582de093a051c501046500960518024882f11e420b42bb89021392012c2bb00491f7e099880887c7) (ReplayFast.packedGroup 6 0x18bc30f812b0ca216341b081810a7e02941978709027e043c04f831708aa065415e81f70d0d04ae20783ed0e7e0e82086c0190af6023c32a868904e2194439785ae811f04ac19e40538b32194400c857b0b6a023c2e4810d091604ec2af814903b2060421081fb036a190429f82610902060421081fb0a3218bc0c887a301ba192412e83a30376120421084a1093a03ac131851b07c21d7c0cb82990106060c029425d836a064439187a283b3023c2e485b5029214fc08684810432006405e822f0cf61a8c18f86e703b204f20a4c08f0b92043409d855f04c200642bd81fb02920a64131872f086504ee2da807f04ba14fc03e8640811f023c086c4a90ca9023e09d810d0bb600642bd818103f61bc424b848f10a2023c2d7c40307420dd4146c0eb093904ee08685db091e2032086c0190af6084413286f5052e2044245840301d6127424584970d82023c406828c803300642da86970d1e17ec424408f8caa20ec36040198b6a1a5c04785f10a7e01f432080190b69023e2da8697003219042fa878f022a17ec10482a1053604ec09680810116023c3288603043e08ac0bb810d0b5e11f40c384150c3d04360408209053618341df868b0d4603ac08682948c1b06c43af86ef0c3d180e2da86970bea17ec3c78115003206f4062881f00ae1d4c0d883be8bf720742da45f58b6a08b4119821f103d00663388019103e0e6a19dc73b067517ae2d1810486b70d6c00887da8bcb148c14d827d0b45177e23a805d0a3d176628f829e82970a040a5459381b209220f2c49502571234351408d853a0794095808d0101081e1038092800f001c2c945d5800e186213cc00704f109be003826e840b001c102414b800e052a29bc0070a6d04960038124872b001c1ca413d800e04f222fc00708bd051600381448b9b001c41145c7800e1f92084c0070211170e00388428b73001c3f445af800e1b62128c00704a1168e003873c88fb001c23e459d800e18d22bfc0070f9115de003862c8ac7001c3144555800e1fb2213c007084d150e00385d48a73001c3b74523800e170a155c00705550ac600382b085e7001c1794521800e1aaa157c007055d147e00385ae8a37001c2bb4517800e14e2287c0070a1d07a600381e88997001c2654513800e1ba2259c0070965020600380808a23060441a45078d4a03743e044fd85961dca26dc0070a261984240876e887701f4285835189520d44256873a86a31b0427a4061885a0c3c03042a9877e0d340d382a886970d2c1a843f9886e0a0c251434787f210ea0c3c3f9030d006e1a3801a880f0fe4203447588ea006a1bcc379003502fe05f801a8343068400d44c38fea006a25fc7d7003512963ce801a835306a400d425184a2006a242c3f90d8d120e3a1801a88fb1cdc00d44398872006a225c6cb00351036206801a886b1d6400d44338faa006a214c7cf0035109e2f5801a881f1e6c00d440b8e56006a204c6b1003506ae0d5801a834b069400d42cf859e006a202c43500350fae1f5801a834f069c00d440388fa006a1f6c48300350efe214801a869b121400d42f5884e006a0d7c3f9035d06c61fc81b085ab103c00d42d38812006a154c40b003507e6202801a81d710cc00d40478806006a021c3f907d900de1fc82d480230fe4169400f8cc6006a003c011001e001c023844b0a160e2417a837107260dd400c84a709ea19d4021851f09fa00dc0088007001e07e201bc007001e004407584f10a2200dc38b809d014202a419682bd04660aa440340eb8022001c00780eb0032129c344834d092907e620881f90866130a075c0eb008f1e0417a4043808e010c1898315077e145a043c1b5010e06da225c39705e90efe23f835483bf01443a8403f81a211cc38f823f03be066401f434d87320bd213cc06301ba09e434e873c84f30d84252426f853a0a8410684b284830e5c2fe420588fe143c1df4187861e01dc21687fc829708243ae84810dda1cf43e682ba803716e400d85f50296194c254865b097e1b020a5c01b0a3504ee03b807b02cd048606680ed04820484225410f819a04ec076401b8cae09bc1a6814b0232177c0c384db021e173413186370c1e148c34c8399072e158c32280a50f16188c102821f043a0bcc00d84a70cb60a0c28781b1010609e4377857e84f308442398784840b158c322876b045619dc3c382048233086c40286eb04f204640f544db8ca609bc25fc3930d3109be1a68494830f150c32b859d0d1e061c2bf81810296098c08785cd0a461084137865302c6136c25f85070c8a0874116809d0e120adc3118369054207d40dd8049020a04cc26544db88e6136a137c68f030e15fc2ce86570296098c13784bf0a4219120c3c697030e141a290c10f0b9a11cc31b860f0a4210840c0845509b6141c0b5821d045a027405a838b0e121e4c2b182bd071e183433444db817208cc1168029041e19cc07f44bf821e168c05e8233045a119c10e850700521b8c3bb855484df052c291815f0a1e0816253865a8297195c0a581d184120a6a0a5c14b0b39065605381bb036a013c0c9826e829715fc26d8645053a04e408785cd0c6e183c29181d10a86052c32984bf02ba075c2b180a50302108438482bf0ef218520a5c57f03a2150c0c084db0c8a043c2e6829d027218dc3078523053607d4102814b0ac6)))) (q (q (ReplayFast.packedGroup 6 0xe443b4864f090e010c2344391896a11ea196c32d071b191c1a3c6710d2e1fcc1cd84f4865b21342a2807d0bee1a2424a80b1109a082411382a105360e4c096811906a6059a058c5ff0d2e1fcc058823285df03fc0928492834b069435c41558432069c3ff847c81bf107c15b83ef0e220fdc3cc844f07ca0084050832d096e0e341c882ee8157035c055815501be0202187c0250b610bc620c82c907f50b7e18582de82b7056c04041c9832e10a41e0402589560094293848d092a0dd40cb84448183054c1dc8018804b10fc1a385ed08d615e417880250c36072418780c106150d1e2568346839315e4321846f082611ac012861b085a0f8422384310dae0ff40bb819103910d1e1a3849708e911ae1a384970af208242f686890a310d1e2bc8647068e082426943478af2191c253834681830a84060829b025a059a1a3c0250c36191c216830b08d6111c2f683470905061e105818688d70a5c2358782888b129c32342f1898e009430d82f10c86111441e81e485e3009430d82f10c8e12a42f6843f0af210b40318209040e1f9c35e8447102a1b4429b81b085e30bc4263c43f0af10bc617884c7004a186c29d8209095a17b229fc2190e9514ee031842d00f6079435e81cd102a06c410f80d70d690bc6012861b0c8610fc2bc842d00c6150c29d81cf010205dc17844c7898e17b425484758d1211d229dc42d0da5141e3d681ba898f009430d830b06d2058c1ee801906ea149a012c43f0af2211401284ab903611d2012c5070b8a14ec32184ab0bda10fc2bc82090b2a180415080c10536156c13184c7025a00942eb81670422020c0ce44ab8f0612ac28cc4ad08e912ae14b8689095611aa283c2190d3e190a269c4a90bd9131e2478119092912e6142850f0aee059415044b58a3e059400340c1818217fc40a448385360a740a9857688f71d8414d829d02ba054c0de85770cf50a361f886d707be0a3223cc15302ca020223ac44b09290b9618582e4887f10fc3214457862200621e8c19900a2077c03485bf02fe07dc0fe82fa84df0c441e885d880f3115c22e826f053601e4265446b87260ba2225c3930a4d01c6235847100e216ec327816104320374249408f80ea023a038c4710b76193c1af807080bf03740b181050a0e017c28f82d888670e041e140718e26086437b80dd104e1f04056857080570c2c17a835d059e00ac03843db82ca054c1ed433b87660cea20ec59f0d1212541c48659044e1cbc1bb837507320e4c2b281430e0a029431287170c9e1be4225428d84320d34234419788060a32036c06d032d034e03680d2800701b4001440f80da19a20cec06d033900f6036803c879701b425a42ef80da0bba1c2c06d09710e0e03684c6860301b42e9407380da01ca17dc06d0e410bb60b781ae85d7058c1eb42e98952181209dc13b0a450b8638b8693071e0acc1b4830d05bd00e603680d1024200e407742dd87060e1423442db8a5a01f42c44205861a059400c4071859e0d7416e406f863a1e9a036c40f05c201b416d85ad00e212b42f48697094e18ec344847f00de1fac1048563040a06c414d84d3028a10f435040718aea0b6c2c8872f0c6501be2ce85e880db18ac16d82fb05b60bb417582e900e201bc03684130f11014e17e8495019604bc02942fd87260f2c02983c485f711dc18082db85b618ec24582fb0a32125217dc41d0c2e0bb417582e900e201bc03686270f120bf417d843285b7107430b82fd05f611d420f84a705b60adc313873b081e125223ac2ed05d60ba4038806f00da1e2220ec48305c2103e24684d285c30b8424a4405876e12721e3c3c706790f6e04084cb080a111a170c39309a5000e00182e0807311e401c430788f60c1a0cec4790339077e20e81de82db05f40b6433b86c60cea181c4770605028e0d980a2840f10b4207415f82be081a1e3c36308e9049603b812486d70f1c1b54167878e059a0b4c3c702d10e861e383a087870f1c1e143c1878e0f0200cc3db00310f561ea801887b30f6400c43d787ae00621e9c3d300310f761ee801882c3058400c416582ca00620a6c14d003105460a8801882a7054c00c43b3876600621c9c39300310f3e1e7801882c7058c00c435786ae00621afc35f00310d761ae801886d30da400c43cd879a00621e8c3d100310c461888018861b0c3400c430b861600621e5c3cb00310ee61dc8018876b0ed400c43b7876e00620abc1570031056e0ad8018873b0e7400c436586ca00620aec15d00310d8e1b180188a330e5c269c017002a00342694483895a17a425384270c7511d6230848d067510ce20f874e86030c041f08632881f0824396430185fa0c041fd43178b46068c37e869c801f177c00742f18dae120a138c3ed059e1efa12ec0d70cb9079621687e683b3089417841b9869a20020cbc6fb0372013c0394195843a08aa05fc0bf08fa018c168410d834e0824377851f08e9023e06c842e80a704dc14e401983ca1ca402985f1011e16d400c8599021a17240a4c7610a4604ec09fc67b037904ee2f2812b829e132a086c0190af6043420d8680821b043400c857b08e6157c0f28389011e19042da85190c0e18bc328858d030204ec16b812b0c920c5438b809d01520cb422a822d100a0af410785db02da034a09dc8390c3d04ae1a1857b0abe0e2432085190c0e) (q (ReplayFast.packedGroup 6 0x16040048177006600d436b862506c2193c1b48219069a002c02c804101fa06ac1274059869a08641778177084220c42388613018e1b5439983a5059a13441e584550b3d00d62c080330c4a05dc210832900b201c402d80c701ba193c3998725058e0124171803507ea0acc16f405b8b02108402d805d0205016e42581a90e5e167a02cc0590b021084004829700b60176024872480b7040c08280b5024a05a202cc581084200cc31281770652031c06e87250c9e01242388733058e0b8c36b803585ea1892019c1771069002e10c80f909ca212a004c4a90a7e036403d82190012191c05e822f001604b43ef80590201002e124824d05da0d32004c53f0b02036410c8009049209340c8834d0836167c0fd81b503021962004c4ad0a7e0a1c2f08137025a036410c807100121bdc3d1864f069a002c1b48101013a1c5c1c483d680170c543098525023a18943ef8303013a212c1b98033075e0cc40b5848907ce137c15c81e0801314fc09680350012036410c800b035213d442587c106d21f7a005c247032201c409b812d0c26036408e807500f606bc005805b0c4a023c033835f01fe193c04e812305920c543de83e70065016e1b4834f0202193c04e831500b500d629f80d900ea0864189845b0926093409b84a9006a0164080809d017a191c256805b865e0e2418583d4806b14fc06c821908b6093403a84930626189404787df013a0cdc32387270661002606c807504320024056803501fe04040338059895a0da201ac07502521fe2019c2f706e60f2c3e5402d80c60da41724013907a071a007c061006a171a003c0070026003c24380dd06be00b435286f70346069c019849301020e6c09b80110e9100ce02e8161020900b6007835f0026121c06e87c10dfe058412184928027003c24380dd05b2119c003835f0d4a0d3c3e083b902c21afa003c4ad001e001c2d2848701ba1abc003821909861e8c366880b0346209c1b0801100261ecc2824013904e0d7c06e83250156026c0708131070210cc32e8112801f0164240800f0026088c0cf802d017e0f8a007c00f00b60aac01980b680b7003c02c82250576017400482c30fba0b12007c05b085a18741df864b001e105431f400f80b21204325805b077e10b405781d9001e142405d80b6801f016424081d9017e003a05bc2530b6502be30e819f0382105431f80bb05f216ca02dc0af00b602dc02c82bb0296057c00480fa82bf016415d80750a8601742408509031e035c12e882d015a124407f816106d60c8402182dd0225052e02c82bb00ba082c35e40fb80ba01d42a181cf017f204c2d940b780b20aec03a80be815f016402d82bb072a018401b81a680b708642d94059800e17bc254864e805f0174040402d80b2017428482230575003e111822104160aea003c007037e0c5c0e180fb00ba1762003c317001e001c02d802d04f2037424386f7042e0044227846b04921abc233835500620d7c14082f3078500b6017815f005a02bc23580d7018e001c007831702ee081c0a583c1031602da0afc00700b615dc0e6842d062e003c0a58189005a02bc017846b018e05dc05bc5b3016e129c41240b787521892057c02f000e016c2bb81630296115c1c883c506ea147c18883dc805f001c0168329040e0dac1c640078346168c003402d805a02bc017815f016e142a0afc02d0d36057c18b402f815e1a6c18b802f02bf00c422780d90aee02040e682450dd902be18b816f0d7a15dc02dc27f0b2500be104802f00b60d940e68191015e003c1ad850909c61114063844f029610fa02dc02f015e003c1ad869b0b4611ac3ec80c70aee1af40e684e30a120644222402f801e0d6c01b80af0d36168c1b3805b0fb214842bb86bc805b0c5c0e2802d02be00c4017814b0c8e129c0b18391020e147c137809282bf0c5c0e2814b0c8e129c1c8851f0baa0c44035815e816f089406b86c90c8e129c1c6402d815e11ec01680b7029613d205bc3170312052c2dd402d894e0d9423a80b70059115e0b1839108ae147a016c163062e07141c8851f062200b223dc317031600c40a58475094e16ea23ac16306ca041a057c0d7015e113a235c69d0bd5113e34e85a301fd06fe18b81bf00ba147c12440bb815e02ec2844447816216ea18bc317000d0e6e031836902090c5e1cd8316888b0b2420c846f0f2d10fe05783c1894e13d2128c3750781003e128800e885305840a8808087f712a434441f3893a128428d851703e610aa1f2c161061a006214ac36306160f72069c0d30a520344367854f094e123c1f2849481a7034c254855081a7152c2538497046a058c347829d054207d40f3830503660a5404e80b9017a13c42ad821d062a08ac2a4856105ee05dc21086f108aa034a14ac80504660a54099877706d20402182c68f0a8e1a5c278885b0609034e2a584ef0aa611cc04e80b9015a1a4c278816b0ac21c1c15f80d287cb0e4c2ac439b8402168a199c8510e8e1842051c0a30a520ccc299439182c60a7a1c6c209096a0a6a0dcc1a70371064e10f86ba83070344066807305f6131427e4111842621a411d80c9032612ba054c0a9057e04440c1434b857a103a1a3c467043e0d2a196c1fb03021c32058c0b1109a151403e838c816302c42b285f7065a08644268545068e1a5c32381bd0ee21a2404c80950986) (ReplayFast.packedGroup 6 0xc2c17a83da816702cc3bf40b78d8202ce1c98738815b0edc0cb409b85ea10d204cc3630e760d02042c5b700f3086c199407186ea1252037c017001a0054156406787d60ac202ec53d00fa18fa02dc6bd036101661ce855880af0c2c1e940538e760c74185833b07a5011e23b82c90f3e0cd2014c72f0009009e34b80290806009c119822d0316119410f82ad081500a6014848b0b3a1a5c0e8850f050606c40a24027804e08ac0c580290d82046c245859d0d2e042c2bf85390a1e0a0c04c8165028a06c423483a1008e18c2013c0290916167407a86c102361174114805300ae1f0c013850f03e2073c28984a080a708a410f845d00a61b0434b848b05e60314156873b06721a0c0e487eb03621f4a029c0290b460a0c100829a807f058c14e4029853a0a841428576804705340ad4021891e1772002c0230a9200a401085950b0602e429680a500e20012014c0290b0500e61d28306805301bc2c48039046608b40bb859b016600a401f852d0186129c2cf86d7084d00fe01c803f045a159c10788050b0e016c2c280670b2e0b5c239858b09ee0eb42ca824100b100fe0d98233045a087c42c403980ce165c02d8585013a00e40d9869701d201742968005004609dc2a4403980a60274033859705ae016c2c2858b09ee159c03c852d0b36034401c8121059a03b407784d1010a012c109803e80f3027405e809b016a16540bb85490196166a029c09d00ce165c037858900b616142c580790ace02b429680bd016a16542a4871707120e3c360805306d20baa056c47301a204841a480ed01de114c18d8085009600f411f407980ce165c02d858508e606cc34b805d0b2a0c54074865f0a59019e011806706ba02b403383590b2a0d842968549014a016c2c2835d00de16242c5848b03da166c131850f04f6020c2c3869104220afc0ce842680cf019c2ca80230a9201e429680a5016e0c4c23087c5092902de4298067004601e4296859b016e0f8420983f102ee160c2ca8549014a001424a822b02860e8422e80ed06ea1cc205bc0b700f2016c2c182cf07da0d1c115822d10b20c9413840b780ce1654011854900f214b42cd80a505ae03642c1800502861d8c076831301c101e602d8585016e01e42c382110b06026c347885903661bd4033805b07da0b3c17a84a505c605d401484e680f3123c011806f0b12160c24a85c3023201e205bc5fd091a098c011806700b616143c0837b03da167c13685870fe2160a033c06710a61a12033c0670176160a033c549063a0d0c16b806f0b12016c2c2858b09ee160c38e83c7016e14b405f806681d31a3c42c809a81c3031c20440dd86ba0edc3b682050a1d01c64178690804711344298494800b16542c584f70b3600142c7883502ee1e2c06f809d0a9208c41ce8463092900162cd805b0b0a165416b800500460344070402380e2016c2c286c10f1a2152002c05b0b0a01bc2c484730b1613dc20983e101b2159c24182630dae0fbc0bb80230456083c11e823b0192001206cc05b0b0a106c2c584f7014e105c06e843101a2145415383a304c61264251859e8197032c2ca805b0b0a11cc03785890d1e026c42c859b084205dc05c8163053a0a840fa81e701b10386015859681b3098c1b481bb0de2012408280c7026608f404080e908a20c341678506819710841c7871881870da40b181068173026c2cd8177106a163a04dc233045602e405940218042030c06c80e10e760c2c0378589052a0f4c0a9809b01961252070c0c30616036412083d3076617f2033c56700ce166c0a187a501b9019e18e843900cd037621084730332105c38082150596134408884af0426078c0bd823f010e060a06cc3630187129c04d859e817f1a5c33884e680cf09c43dc80668177119c05980b78582030c19f407b80f60a0c2e082510945019e1f680668043090401040af84ce08f2010c0210b1d01be254859f095a01c4360402190aa008429682d700b2165c057806e80b3016c2c280d10d9e0162037c35700dd02ce10e885680430b5c01080af894e0166360859e80430d9402c401d803a00840db40ab88e6106c2744091884a1dd202dc58300b602ac05782190122167c24080b30d9102462538090816705cc3b88031012a139a056c4a70b3d024602d809104fa09fc23c80b28123016c14e80ad0535017e0b1836900be0a74150828104fe147c04883e510060f72059c4cb054102be3b08582811b023414d40ad82a6132a055c05b0502167c13e84a708f2148a033c31d06b2019a047c3f908f20f6203fc1910eb6069a02dc5890b06016c2ca807f011d026e12086c0811f08641158595011e0864296871b0a92050404d859b02ee02ac116809d01da031c36b81a8815704f427380c30dce17f204dc0b30cf608ba047c69700ba1dc203fc80f0b05016e2c1805b05b616243b0808f036612a42cf8481043201fc3b88549013a02e40c6816f02e61bdc3d1851b0b2e031c07b82e108e21cd2047c2db0432023a02dc58305b608642c7822b0432026c2cb86f702de1a3c02d877081371dc404e87070b35023e347863880e30e4c2fe4067859e102426081350785017633880c309cd016e05c84e680b317f4020c397063e1ea201ac3970dc900b6216802c80670ed41c983d880170de407582f505a20b52004c009101e191a004c6590ec2))) (q (ReplayFast.packedGroup 6 0x5840118057003a02dc24581970be6104c1f0846f0bc6020c1318329014a0044144806d01da03cc068803d0bde10c41ae83fd0bce08dc026819c80230ca42458197008a01d42d580050c0a01741ae8323002203940ea405d80ee00dc1b6800f080d011e02580770916065c02b807d01660da41af816106de0f64019839d0076106402e85ab0902011c308405d802a005c245850d0436074c12d40578916015a025c48b0096015e19e830e8097122c0cb804900fa02cc1b4836f00960e4c029c4150c21012e2458197009201f4059835f090a0da41b7851b0a2e098c24b83d9027207cc21581570936075c00e803d000a098418a84150b9614742ee8211060601ec14c81ff0c220e0c1b884e080931b04022c3930c0900f6245804b00921874022803c80930ca4185848b009600ec022808f00ae17bc1b4805c808b0ed4245804b0d4d00f6245804b10be065a01dc3930d4d00d604e80b50e2e0e3c00e4031895a15b2004c5bb000a02c42c08659030200c400487b50c4900c632380350a8a1a3c38e80bd043a08cc09e866708b1002601e80090076191a004c4ff003a196400480050bee00c42e780350a8a02c42c081810842184c292868900f212542f083890422089c1b8816d00e61154054834b07ed00c619484ff003a00242fb80b104321d843b8805f006219ec04e838f031a03140b786f70e2e193a01dc3670ff5002600286590076191c03e8545095a0da4058858103f6060400485cf08420c2c37881bb05ea012412c82e6807700ec01ec0350a8900ee1b384ad00a6030a00ec01d0776156a00fc42d073d00762a5801d0076153400f8329008a15440dc803c808b00ec2a6801f00fa12a429484bb0ac900f613a804500c100ee00f801d00761584210803d09ae152c337800507be19fa01ec40307da1594069855c807300e4207403b807601f42a3801f04aa024201dc551003e152c2a3848f04aa086c40286eb0d2e20ac04b81ea803f007405085510a9e021c2b28005012a15342b080d30aba11b42a986cf056a031c0c8801f0842060401d8529007a0a840fa81bb009203fc082809d06c21aa42ab403d894e058a01dc181084209ac064803b014e00f200fc547003e0efc10487f7039a0a8414d808b00ca04b40b380b8812b152c05085510276007419482190ee206f40a480950985017e3b0805f027d021e00e848b010d028600e83fb09521594043c19701421b0200ec01d0aa212b404340918146152a043c01d0aa212a42b2807d0a5215842ac841507260ed42ab836900ad00762a5801d091e214410d855902321d1a00ec8650a9600742a38087041215843b084950b3a0a6c0bb83890a3e0cac05f8556810f00742b0854704121b5c20a81770aae152c0ca842d0fa60a6c0f781b0803f0c142a5401d8a9e11bc19480910aca1a24043854d0332006410884310dea08fc13185c1003a007c01f40a186ea1562048c54f06521a542a68087836605242a54035806a191c20e84470b0100d601a84ff0aca050c344833c806b001432c85bb0162160420e864709fe15940c0842107ee0acc3d280870c4a089c18f848d0dce00d4146809d06b2173c37980ec810f02c42c08181084200ec30980510e060244078809d06021dc42e7407b81aa02ba03cc07908be08342594079853a04ac22f40618dd619e4402405b80b60732007c07500c2003c1624069802e01a2039c31901420cba036c5bd0b8a01f42984069802a003421d84ec808f0f84023404f81a203ba025c47f080900ee027877a805311cc0cc841b042a00640148069036e021c0ee804b03060a9c11f8213007501a60cc821502fe05e425784d100d2112411c83ff01a20b2a034c179033208540bf84af03c600ec11f80cd05f607f4036403b83c61334268807d08a208441ff82cb0a2a126409382728053066402881df07a201a42df817f054e07f40fb84b1022e01ca010c403076e0d7416787a101b9007629480d10ab900660108019005200741af847309161db413183b708fe0a9c1f980c7019e1402014c029015600ec20b82690be500a600c8021003a00a40b1835f036601e403d820d0996036c217407b82c606cc11a839108be098c1a982a7018e10ba03cc35f06160304265839108be098c3c885dc803301e40148021003a066420d8473092e192c03d862106d20c2c254868d0be60f7417e801881870c2c1b4873b017a0a541e987b902a20f1203cc079015700a432c407980f20014010801d0332106c239807b0e5e18843088369010b0e4c1da805680f70b2420040798052192a01dc41b074d008620b85b708360e9c1318417003a00ec32c86950bba008410d868f0dd6201412b8171006213e201dc41b074e098c20b801d003e17cc13280790bb9007e24586c1053a0a6c2d1814f03d201ea00ec0c3003a105c0cc841b074e098c05580cb056a02142ee401d8332106c2398215074e132415280ab080200ec06880cd07d2007c0ed801d01b20b2a00ec4d109aa12bc1c2801d028d03660cc84c907a20012065c199083611cc22883e10cb2112411f840104c6031c06882c70c961db423f83b705fd007e034801f0f61030e20b8540804f1ce42fc849506ea17e401380c3032e1512013c5410bf212541ba80050186151424e843d0e5e009c29540c3894e02ca05fc187021902ee25c84828173) (q (ReplayFast.packedGroup 6 0x1a240198495071200240088143002615bc279856b09d60dc41cb86d7004a05f40c280a50ed21c2c08780f3013e003a009c0330d2e0824150829b002e013c04581b100250046013845d0d3d00263448495004213ac10482a10536007400b40038d66000401480070ad20824344846f08260024001804700b2005414f8431025e01fc02b80490a190026014800b000e00242d0852f0286169c27d86d702fa0614030830f00360e3c385837f00e60e2c079810f001f12bc00740098c12008428640078002014414d812b053900060168029004600042f38039001614d43858018800300b400880070a6a0004020803f0d12019400f800904c604dc040804d00a607bc2de85d1081a084438f85ee800300b40008019868a0c3a000c011005a00a4002802305ae001c29a800b0b4a06cc1c780a50002006438b85ee8033004410c80030d1210b401680450a86042403388190086064a000c535014a0e3c23784130286178c28187690d2216f415e82bf01e6043c039832f0716114c00784af079605f40cd8000801f12f426e8055076202241e44007802210b401680630062001c01f8041005e00ec0d0880b007e1a242dc806500d20a4a003c02d002200c40318689003200ac001800f000d00ae011800b002200b40188019061e00a401585ef00c610b436b817703ca072c10181b1043a00d4117402b8d12018c216803d005600dc096812f00b900de2a1805f00ee016a015c06306c2041c082880b01b6173200cc0bd06ce1eea007c21900320d0c3d9802b006e14e400780d7092615ca017c03f0432055425f802b009600ba034c133025a03fa011c0390d1212540108022807300440168840806300b42d24019833e088c3ff85cc80230044018800a8023002c0148019000a12b401c85a5061e060421086890c0a1cbc3a6831f007e0104032800904c601242f7871f002100e601c87690bde00f434484950c0a1cbc1ba806a8033002c256801880cb00fc03440198a6a169400c830f017a097c0148421106e181200cc029001614d401c858904be169426c80190b7a000c19485a508421a243978041001219fc1fb828d07be0adc1be83270136179a00cc38f0842178c28180df015201cc210872f00320fda01cc6890755006615e842108aa179c2f185030cfe1de41ef80390bde006404d40578496039c12440458096038a015c003034601b2014c5b7000a01942f9800d008a00ac34484950c220e241cb83770c8600a42be8697045a010c04e84690e2e00f4325402980ca17cc34484950c220e5c32183750066172c006860b0a3a006401480570a82014602880170996108a022c02b00ca17cc23184950c220dd410c85cb043a087c22e800d0012011421e8019036215f440b87d2803310c400c80408067011c001803280db01341254065852e019202cc04700060162035c041001101a6020805880cf06244304065805a17ca00bc051009e020200ac003008e0172006c02b008200fc344800900e200ac020803f0d1201640278047001a01bc00a801700ce07e416a83bf03590186404860880bf04540b4401d82b20072004c49d00110176250800880b3127c004405789460022029c28b001101461428008809f0a0c004404d851e0022025c291001101261de8008808f0a040044045886e0022020c0eb001100fe2018008807b11fc004400389020022000c0010005007e105801e80770efc0d240338432047c046824c805b12b4005402b894e002a010c3990039006e05285b080230a342de400b80160e4c3c0400b8016002417486110036004421084ea8037004400d8611002e003400a82ad083e138c016802a80230034008801b004213ac015c3bf04120a8405c847902ca01940d240218016002423680110166003400b8015003600843b28611099e0a8c00281810e9a14340198527106a0eb431e802b0d4d00ce00a8017001a0abc39d855506c60d5c04c863d0d4e0274028804e8043003400b8015055a0ac4154818d0ec2143200dc00d002a004430880050dae1cbc0bb84eb0a1a082411582330542118c0ae833d018900460b1800d002e0054156800b001200fc29182a100f21d94220844303ce08243b384eb035a1a54169400b89161254002800b0726184400d80b70726005c0068015099e0a8c39d844b00b20e24245850d0176004427585a90a2200a401d80210c79006e00581630ac5002e00580488023005c006801509b5002e005801b000a00443978033007a005c00680150c7a0d4420a850a807b122c1da8041061e10541b74033810a005c006801500d213ac156802c803718441c986c0801700142458403032e02b41da86050c22005c006801505620ab4205800b00361044019401180220edc1da80050c0a184400b800d002a01a415882ad06d20d9431e8527083e014c201801b001600ce19684ea802300441e686c0804701a43024011891600443b684a10946116c2188437004600f40408033079e10a4094838700d100ce2458197090a0f64019803b00d20da41b782f107c2184201ec48b00221db425084a3004610c42408197007a0f64019839d001a1d94034801909d6082c0358092807b0f3c3604023886e10c422d848b032e00dc24280450be617bc1ec83e10826181421e81d502520bc404085e701160c22008c04b00ee011c02283d90272) (ReplayFast.packedGroup 0 0x16129c0028003001a0002001c003000e000400580290e5e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2196008 : (runProg 6 (evenMask 217) (s2196008,get4 s2196008 0) p2196008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h26 h28 h44 h58 h60 h64 h92 h94 h118 h120 h122 h126 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2196008 := ⟨⟨⟨⟨⟨(R u1 Z10 1),Z1213,(R Z2619 u179 179),Z4085⟩,⟨(R u71 (R Z333 u69 69) 71),Z1586,(R u121 Z3038 121),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z595 u92 92),(R u37 (R u7 Z1974 7) 37),Z3908,(R Z595 u92 92)⟩,⟨Z877,(R u101 Z2317 101),Z3998,Z877⟩⟩,⟨⟨(R u1 Z43 1),(R u121 Z1274 121),(R u60 Z2662 60),(R Z4108 u114 114)⟩,⟨Z447,(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z3260 u128 128),Z447⟩,⟨(R u7 Z714 7),(R u121 Z2100 121),Z3929,(R u7 Z714 7)⟩,⟨Z947,(R Z2377 u102 102),(R Z4017 u26 26),Z947⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1366 u28 28) u155 155),(R u120 (R u118 Z2889 118) 120),Z4133⟩,⟨Z485,Z1753,Z3382,Z485⟩,⟨Z770,(R Z2168 u122 122),(R Z3954 u114 114),Z770⟩,⟨Z1000,Z2430,Z4039,Z1000⟩⟩,⟨⟨Z186,Z1514,(R u121 Z2940 121),Z186⟩,⟨Z535,Z1867,Z3754,Z535⟩,⟨Z802,Z2258,(R Z3974 u114 114),Z802⟩,⟨(R u7 Z1148 7),(R u57 Z2490 57),Z4064,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u120 Z1226 120),Z2643,Z4090⟩,⟨(R u7 Z341 7),Z1592,(R u57 Z3123 57),(R u7 Z341 7)⟩,⟨Z626,(R u101 (R u71 Z2000 71) 101),Z3913,Z626⟩,⟨Z892,Z2329,(R Z4002 u86 86),Z892⟩⟩,⟨⟨(R u65 Z64 65),Z1322,(R u120 Z2680 120),Z4115⟩,⟨Z458,(R u37 (R u1 Z1678 1) 37),(R u64 (R u60 Z3271 60) 64),Z458⟩,⟨(R u71 Z733 71),Z2117,Z3939,(R u71 Z733 71)⟩,⟨Z958,Z2388,(R Z4021 u26 26),Z958⟩⟩,⟨⟨Z141,(R Z1388 u92 92),(R u57 Z2920 57),Z4140⟩,⟨Z496,Z1773,Z3390,Z496⟩,⟨Z777,(R (R Z2194 u44 44) u171 171),(R Z3961 u86 86),Z777⟩,⟨(R Z1018 u92 92),(R (R Z2457 u44 44) u176 176),Z4043,(R Z1018 u92 92)⟩⟩,⟨⟨Z264,Z1560,(R (R u121 Z2945 121) u122 122),Z264⟩,⟨Z545,(R u37 Z1873 37),Z3866,Z545⟩,⟨Z808,Z2267,(R Z3981 u26 26),Z808⟩,⟨(R u71 Z1165 71),(R u57 Z2503 57),Z4068,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1248 57),Z2647,Z4094⟩,⟨(R u71 Z370 71),Z1598,(R u121 Z3143 121),(R u71 Z370 71)⟩,⟨(R Z647 u69 69),(R u120 Z2057 120),Z3919,(R Z647 u69 69)⟩,⟨Z917,Z2347,(R Z4006 u86 86),Z917⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1339 u94 94) u122 122),Z2806,Z4119⟩,⟨Z472,(R u101 (R u65 Z1704 65) 101),Z3321,Z472⟩,⟨(R u71 Z745 71),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3943,(R u71 Z745 71)⟩,⟨Z969,Z2408,(R Z4025 u26 26),Z969⟩⟩,⟨⟨Z161,(R Z1392 u92 92),(R u57 Z2927 57),(R Z4147 u114 114)⟩,⟨Z503,Z1813,Z3644,Z503⟩,⟨Z791,Z2220,Z3965,Z791⟩,⟨Z1028,Z2479,Z4050,Z1028⟩⟩,⟨⟨(R u7 Z316 7),Z1572,(R u60 (R u57 Z3002 57) 60),(R u7 Z316 7)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u101 Z1895 101),Z3898,(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R u65 Z843 65),Z2276,Z3986,(R u65 Z843 65)⟩,⟨(R u71 Z1174 71),(R (R (R Z2563 u54 54) u58 58) u178 178),Z4072,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1265 121),(R u60 Z2655 60),Z4104⟩,⟨(R u65 Z422 65),(R (R Z1627 u28 28) u160 160),Z3231,(R u65 Z422 65)⟩,⟨Z685,(R u57 Z2074 57),Z3925,Z685⟩,⟨Z926,(R u126 Z2365 126),(R Z4010 u86 86),Z926⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1362 u28 28) u155 155),Z2850,Z4123⟩,⟨Z480,Z1727,Z3328,Z480⟩,⟨Z758,Z2156,Z3950,Z758⟩,⟨(R (R Z995 u28 28) u148 148),Z2415,(R Z4029 u26 26),(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨Z181,(R Z1496 u94 94),(R u121 Z2936 121),(R Z4157 u114 114)⟩,⟨Z525,Z1822,Z3665,Z525⟩,⟨Z798,Z2251,Z3970,Z798⟩,⟨(R u7 Z1135 7),(R Z2485 u128 128),Z4057,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z327 71),Z1582,(R u57 Z3014 57),(R u71 Z327 71)⟩,⟨Z576,Z1958,(R Z3902 u86 86),Z576⟩,⟨Z865,(R u101 Z2310 101),Z3990,Z865⟩,⟨Z1184,Z2594,Z4080,Z1184⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z1215 120),Z2633,Z4086⟩,⟨Z334,Z1588,(R u121 Z3039 121),Z334⟩,⟨(R Z596 u92 92),(R u101 (R u71 Z1988 71) 101),Z3909,(R Z596 u92 92)⟩,⟨Z880,(R u101 Z2320 101),(R (R Z3999 u26 26) u86 86),Z880⟩⟩,⟨⟨(R u1 Z45 1),(R u121 Z1276 121),Z2663,Z4109⟩,⟨Z451,Z1659,(R Z3261 u128 128),Z451⟩,⟨(R u7 Z716 7),(R u121 Z2102 121),Z3930,(R u7 Z716 7)⟩,⟨Z948,Z2382,(R Z4018 u26 26),Z948⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1378,(R u120 (R u118 Z2898 118) 120),(R Z4134 u114 114)⟩,⟨Z486,(R (R Z1761 u102 102) u114 114),Z3384,Z486⟩,⟨Z771,Z2170,Z3955,Z771⟩,⟨Z1008,Z2432,Z4040,Z1008⟩⟩,⟨⟨Z187,Z1553,(R u121 Z2941 121),Z187⟩,⟨Z538,Z1868,Z3756,Z538⟩,⟨Z803,Z2260,Z3975,Z803⟩,⟨(R u7 Z1149 7),(R u57 Z2493 57),Z4065,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u120 Z1227 120),Z2644,(R Z4091 u114 114)⟩,⟨(R u71 Z365 71),Z1594,(R u126 (R u121 Z3132 121) 126),(R u71 Z365 71)⟩,⟨Z628,(R u120 Z2054 120),Z3914,Z628⟩,⟨Z904,Z2330,(R Z4003 u86 86),Z904⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1336 u92 92) u94 94) u122 122),Z2683,Z4116⟩,⟨Z467,(R u101 (R u65 Z1692 65) 101),(R u64 Z3274 64),Z467⟩,⟨(R u71 Z736 71),Z2126,Z3940,(R u71 Z736 71)⟩,⟨Z961,Z2392,(R Z4022 u26 26),Z961⟩⟩,⟨⟨Z155,(R Z1389 u92 92),(R u57 Z2921 57),(R Z4141 u114 114)⟩,⟨Z497,Z1787,Z3495,Z497⟩,⟨Z787,Z2217,(R Z3962 u26 26),Z787⟩,⟨(R Z1020 u92 92),Z2465,(R Z4044 u114 114),(R Z1020 u92 92)⟩⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),Z1565,Z2999,(R (R (R Z298 u69 69) u86 86) u102 102)⟩,⟨Z546,(R u37 Z1879 37),Z3868,Z546⟩,⟨Z811,(R Z2270 u124 124),Z3982,Z811⟩,⟨(R u71 Z1169 71),(R u121 Z2529 121),Z4069,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1250 57),(R u60 Z2649 60),Z4101⟩,⟨Z386,Z1600,(R u121 Z3150 121),Z386⟩,⟨(R Z649 u69 69),Z2064,Z3920,(R Z649 u69 69)⟩,⟨Z919,(R u126 Z2358 126),(R Z4007 u86 86),Z919⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u120 Z2837 120),(R Z4120 u114 114)⟩,⟨Z476,Z1712,Z3322,Z476⟩,⟨(R u71 Z748 71),(R (R Z2142 u58 58) u170 170),Z3944,(R u71 Z748 71)⟩,⟨Z970,Z2409,(R Z4026 u26 26),Z970⟩⟩,⟨⟨Z163,Z1393,(R u57 Z2928 57),Z4148⟩,⟨Z509,Z1814,Z3645,Z509⟩,⟨Z794,Z2221,Z3966,Z794⟩,⟨(R (R (R Z1072 u69 69) u86 86) u117 117),(R Z2482 u128 128),Z4052,(R (R (R Z1072 u69 69) u86 86) u117 117)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1577,(R u60 (R u57 Z3003 57) 60),(R u7 (R Z317 u5 5) 7)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u101 Z1898 101),Z3899,(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u65 Z845 65),(R u37 Z2278 37),Z3987,(R u65 Z845 65)⟩,⟨(R u71 Z1175 71),(R (R Z2565 u58 58) u178 178),(R Z4073 u114 114),(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1268 121),(R u60 Z2656 60),Z4105⟩,⟨Z436,(R (R (R Z1654 u92 92) u94 94) u128 128),Z3255,Z436⟩,⟨Z691,(R u57 Z2080 57),Z3926,Z691⟩,⟨Z932,(R u126 Z2367 126),(R (R Z4011 u86 86) u114 114),Z932⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1363 u28 28) u155 155),(R Z2858 u117 117),Z4130⟩,⟨Z481,Z1728,Z3351,Z481⟩,⟨Z759,(R Z2164 u122 122),Z3951,Z759⟩,⟨(R (R Z996 u28 28) u148 148),Z2418,(R Z4033 u26 26),(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨Z182,(R Z1498 u94 94),(R u121 Z2937 121),Z4161⟩,⟨Z526,(R (R Z1839 u44 44) u164 164),Z3670,Z526⟩,⟨Z799,Z2253,Z3971,Z799⟩,⟨(R u7 Z1137 7),(R Z2486 u128 128),Z4058,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z330 71),Z1583,(R u57 Z3015 57),(R u71 Z330 71)⟩,⟨Z577,(R u37 (R u7 Z1962 7) 37),(R Z3903 u26 26),Z577⟩,⟨Z868,(R u101 Z2311 101),Z3992,Z868⟩,⟨Z1193,(R Z2615 u179 179),Z4082,Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z1217 120),Z2641,Z4088⟩,⟨(R u7 Z339 7),Z1589,(R u121 Z3040 121),(R u7 Z339 7)⟩,⟨(R Z597 u92 92),(R u101 (R u71 Z1997 71) 101),Z3910,(R Z597 u92 92)⟩,⟨Z883,(R u101 Z2322 101),(R Z4000 u86 86),Z883⟩⟩,⟨⟨(R Z61 u130 130),(R u121 Z1277 121),(R u60 Z2667 60),Z4113⟩,⟨Z453,(R u37 (R u1 Z1672 1) 37),(R Z3262 u128 128),Z453⟩,⟨(R u7 Z722 7),(R u121 Z2106 121),Z3937,(R u7 Z722 7)⟩,⟨Z950,Z2383,(R Z4019 u26 26),Z950⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1384,(R u120 (R u118 Z2901 118) 120),Z4135⟩,⟨Z488,(R (R Z1763 u102 102) u114 114),Z3385,Z488⟩,⟨Z772,(R (R Z2191 u44 44) u171 171),Z3959,Z772⟩,⟨Z1009,Z2434,Z4041,Z1009⟩⟩,⟨⟨Z189,Z1554,(R u121 Z2943 121),Z189⟩,⟨Z540,Z1869,Z3823,Z540⟩,⟨Z804,Z2262,Z3979,Z804⟩,⟨(R u71 Z1161 71),(R u57 Z2497 57),Z4066,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u120 Z1228 120),Z2645,(R Z4092 u114 114)⟩,⟨(R u71 Z368 71),Z1595,(R u126 (R u121 Z3137 121) 126),(R u71 Z368 71)⟩,⟨Z644,Z2055,Z3916,Z644⟩,⟨(R (R Z913 u86 86) u114 114),Z2336,(R Z4004 u86 86),(R (R Z913 u86 86) u114 114)⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z1337 u92 92) u94 94) u122 122),(R u120 Z2692 120),Z4117⟩,⟨Z469,(R u101 (R u65 Z1698 65) 101),(R u64 (R u60 Z3283 60) 64),Z469⟩,⟨(R u71 Z739 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3941 u86 86),(R u71 Z739 71)⟩,⟨Z964,Z2394,(R Z4023 u26 26),Z964⟩⟩,⟨⟨Z156,(R Z1390 u92 92),(R u57 Z2922 57),Z4142⟩,⟨Z499,Z1788,Z3608,Z499⟩,⟨Z788,Z2218,Z3963,Z788⟩,⟨(R Z1021 u92 92),Z2472,Z4045,(R Z1021 u92 92)⟩⟩,⟨⟨(R u7 Z306 7),Z1566,(R u60 (R u57 Z3000 57) 60),(R u7 Z306 7)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u37 Z1880 37),Z3896,(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R Z833 u145 145),(R Z2273 u124 124),Z3984,(R Z833 u145 145)⟩,⟨(R u71 Z1171 71),(R (R Z2537 u114 114) u117 117),Z4070,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1251 57),Z2650,Z4102⟩,⟨(R u65 Z415 65),Z1605,(R (R u126 (R (R Z3207 u94 94) u122 122) 126) u128 128),(R u65 Z415 65)⟩,⟨Z652,(R u57 Z2067 57),Z3922,Z652⟩,⟨Z922,Z2359,(R Z4008 u86 86),Z922⟩⟩,⟨⟨(R u65 Z71 65),Z1341,(R u120 Z2839 120),(R Z4121 u114 114)⟩,⟨Z478,Z1724,Z3325,Z478⟩,⟨(R u71 Z749 71),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3945,(R u71 Z749 71)⟩,⟨(R (R Z992 u28 28) u148 148),Z2411,(R Z4027 u26 26),(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨Z164,Z1447,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4152⟩,⟨Z512,Z1817,Z3651,Z512⟩,⟨Z795,Z2222,Z3967,Z795⟩,⟨Z1088,Z2483,Z4055,Z1088⟩⟩,⟨⟨(R u71 Z320 71),Z1580,(R u57 Z3012 57),(R u71 Z320 71)⟩,⟨Z573,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),Z3900,Z573⟩,⟨(R u65 Z847 65),(R u101 Z2304 101),Z3988,(R u65 Z847 65)⟩,⟨Z1182,(R (R (R Z2566 u54 54) u58 58) u178 178),Z4074,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1270 121),Z2657,Z4106⟩,⟨Z440,(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z3258 u128 128),Z440⟩,⟨Z705,(R u121 Z2093 121),(R Z3927 u114 114),Z705⟩,⟨Z935,(R u126 Z2371 126),(R Z4012 u86 86),Z935⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1364 u28 28) u155 155),(R u120 (R u118 Z2886 118) 120),Z4131⟩,⟨Z482,Z1729,Z3352,Z482⟩,⟨Z761,(R Z2166 u122 122),Z3952,Z761⟩,⟨Z997,Z2420,Z4035,Z997⟩⟩,⟨⟨Z184,Z1502,(R u121 Z2938 121),Z184⟩,⟨Z529,Z1865,Z3752,Z529⟩,⟨Z800,Z2254,Z3972,Z800⟩,⟨(R u7 Z1139 7),(R Z2487 u128 128),(R Z4059 u114 114),(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z331 71),Z1584,(R u121 Z3036 121),(R u71 Z331 71)⟩,⟨Z581,(R u37 (R u7 Z1971 7) 37),(R Z3904 u26 26),Z581⟩,⟨Z871,(R u101 Z2313 101),(R Z3993 u114 114),Z871⟩,⟨Z1194,(R Z2616 u179 179),Z4083,Z1194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1225,Z2642,Z4089⟩,⟨(R u7 Z340 7),Z1591,(R u121 Z3041 121),(R u7 Z340 7)⟩,⟨(R Z598 u92 92),(R u101 (R u71 Z1999 71) 101),Z3912,(R Z598 u92 92)⟩,⟨(R Z885 u26 26),Z2325,(R Z4001 u86 86),(R Z885 u26 26)⟩⟩,⟨⟨(R u65 Z63 65),(R u121 Z1280 121),(R u120 Z2679 120),Z4114⟩,⟨Z455,(R u37 (R u1 Z1677 1) 37),(R u64 (R u60 Z3270 60) 64),Z455⟩,⟨(R u7 Z725 7),Z2112,Z3938,(R u7 Z725 7)⟩,⟨Z952,Z2385,(R Z4020 u26 26),Z952⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1385,(R (R u120 Z2910 120) u128 128),Z4139⟩,⟨Z493,Z1765,Z3386,Z493⟩,⟨Z776,(R (R Z2193 u44 44) u171 171),Z3960,Z776⟩,⟨(R Z1017 u92 92),Z2435,Z4042,(R Z1017 u92 92)⟩⟩,⟨⟨Z190,Z1559,(R u121 Z2944 121),Z190⟩,⟨Z541,Z1870,Z3854,Z541⟩,⟨Z806,Z2264,(R Z3980 u86 86),Z806⟩,⟨(R u71 Z1163 71),(R u57 Z2499 57),Z4067,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1235,Z2646,Z4093⟩,⟨(R u71 Z369 71),Z1597,(R u126 (R u121 Z3138 121) 126),(R u71 Z369 71)⟩,⟨(R Z646 u69 69),(R u120 Z2056 120),Z3918,(R Z646 u69 69)⟩,⟨(R (R Z915 u86 86) u114 114),Z2342,(R Z4005 u86 86),(R (R Z915 u86 86) u114 114)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1338 u92 92) u122 122),(R u37 Z2716 37),Z4118⟩,⟨Z470,(R u101 (R u65 Z1703 65) 101),Z3319,Z470⟩,⟨(R u71 Z740 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3942 u26 26),(R u71 Z740 71)⟩,⟨Z966,Z2406,(R Z4024 u26 26),Z966⟩⟩,⟨⟨Z158,(R Z1391 u92 92),(R u57 Z2926 57),Z4146⟩,⟨Z500,Z1799,Z3613,Z500⟩,⟨Z790,Z2219,Z3964,Z790⟩,⟨(R Z1022 u92 92),Z2474,Z4049,(R Z1022 u92 92)⟩⟩,⟨⟨(R u7 Z315 7),Z1571,(R u60 (R u57 Z3001 57) 60),(R u7 Z315 7)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u37 (R Z1888 u5 5) 37),Z3897,(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨(R u65 Z840 65),(R Z2274 u124 124),Z3985,(R u65 Z840 65)⟩,⟨(R u71 Z1172 71),(R (R (R Z2562 u54 54) u58 58) u178 178),Z4071,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z1254 57),Z2651,Z4103⟩,⟨(R u65 Z418 65),Z1606,Z3211,(R u65 Z418 65)⟩,⟨(R Z673 u142 142),(R u57 Z2070 57),Z3924,(R Z673 u142 142)⟩,⟨Z924,(R u126 Z2361 126),(R Z4009 u86 86),Z924⟩⟩,⟨⟨Z88,Z1355,(R u120 Z2841 120),Z4122⟩,⟨Z479,Z1726,Z3327,Z479⟩,⟨(R u71 Z751 71),Z2147,Z3947,(R u71 Z751 71)⟩,⟨(R (R Z994 u28 28) u148 148),Z2414,(R (R Z4028 u26 26) u114 114),(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨Z179,(R Z1495 u94 94),(R u121 Z2935 121),(R Z4153 u114 114)⟩,⟨Z522,Z1818,Z3663,Z522⟩,⟨Z797,Z2250,Z3968,Z797⟩,⟨Z1129,(R Z2484 u128 128),Z4056,Z1129⟩⟩,⟨⟨(R u71 Z321 71),Z1581,(R u57 Z3013 57),(R u71 Z321 71)⟩,⟨Z574,(R u37 Z1910 37),(R Z3901 u86 86),Z574⟩,⟨Z864,(R u101 Z2307 101),Z3989,Z864⟩,⟨Z1183,(R (R (R Z2567 u54 54) u58 58) u178 178),Z4078,Z1183⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1271 121),(R u60 Z2661 60),Z4107⟩,⟨Z444,(R (R Z1657 u92 92) u128 128),(R Z3259 u128 128),Z444⟩,⟨(R u7 Z713 7),(R u121 Z2096 121),(R Z3928 u114 114),(R u7 Z713 7)⟩,⟨Z945,(R u126 Z2374 126),(R Z4016 u86 86),Z945⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1365 u28 28) u155 155),(R u120 (R u118 Z2888 118) 120),Z4132⟩,⟨Z483,Z1732,Z3353,Z483⟩,⟨Z769,(R Z2167 u122 122),Z3953,Z769⟩,⟨Z999,Z2427,Z4037,Z999⟩⟩,⟨⟨Z185,Z1503,(R u121 Z2939 121),Z185⟩,⟨Z531,Z1866,Z3753,Z531⟩,⟨Z801,Z2256,Z3973,Z801⟩,⟨(R u7 Z1146 7),Z2488,Z4060,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z332 71),Z1585,(R u121 Z3037 121),(R u71 Z332 71)⟩,⟨(R Z593 u92 92),(R u37 (R u7 Z1973 7) 37),Z3906,(R Z593 u92 92)⟩,⟨Z876,(R u101 Z2316 101),Z3994,Z876⟩,⟨Z1196,(R Z2618 u179 179),Z4084,Z1196⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2196008 ok2196008)
