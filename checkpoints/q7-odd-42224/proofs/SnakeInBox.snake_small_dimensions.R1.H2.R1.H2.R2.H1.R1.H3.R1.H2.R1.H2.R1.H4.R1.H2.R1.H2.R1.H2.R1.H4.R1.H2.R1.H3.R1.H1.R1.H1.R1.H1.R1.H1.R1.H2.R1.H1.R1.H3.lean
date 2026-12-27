import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362402902) (lf 57349) (lf 57349)) (lf 129754184654988) (lf 186923151433796) (lf 140203773452463)) (node (node (lf 1433735) (lf 123156577386536) (lf 1433735) (lf 1433735)) (lf 1581225) (lf 139103322218715) (lf 140204578824383)) (node (node (lf 102814874558611) (lf 131954281152576) (lf 102814874558611) (lf 102814874558611)) (lf 1597507) (lf 1603338648727093284) (lf 3506473)) (node (node (lf 55528357437477) (lf 136353804124246) (lf 55528357437477) (lf 55528357437477)) (lf 876635) (lf 9150666052578913616040) (lf 3391845))) (node (node (node (lf 4630585349) (lf 94568200896536) (lf 4630585349) (lf 4630585349)) (lf 16040452263) (lf 118211661586583) (lf 1085498367919390896)) (node (node (lf 11879587985) (lf 123156845821996) (lf 11879587985) (lf 11879587985)) (lf 137451705688234) (lf 9298167940976811344028) (lf 3416479)) (node (node (lf 2080595991) (lf 16107044931) (lf 2080595991) (lf 2080595991)) (lf 117111747322053) (lf 127008828350631) (lf 3375425)) (node (node (lf 127005875298467) (lf 138553901154406) (lf 127005875298467) (lf 127005875298467)) (lf 14027432133) (lf 68727060930667) (lf 3441009))) (node (node (node (lf 1368199) (lf 138548666662936) (lf 1368199) (lf 1368199)) (lf 62126769446929) (lf 136904298930389) (lf 712759)) (node (node (lf 1745053) (lf 123157516910646) (lf 1745053) (lf 1745053)) (lf 69823350956079) (lf 140202699612319) (lf 3260687)) (node (node (lf 35736342749209) (lf 136352864600136) (lf 35736342749209) (lf 35736342749209)) (lf 127008023060679) (lf 57731273269289) (lf 3457353)) (node (lf 15637815465) (lf 1695943) (lf 132507057873069) (lf 3416479))) (node (node (node (lf 95118293082253) (lf 15436316774) (lf 95118293082253) (lf 95118293082253)) (lf 7084346957107568115856) (lf 16846135515) (lf 208915598770268)) (node (node (lf 7895918115861830975622) (lf 125356808634426) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 140200551833759) (lf 1013431976714764448) (lf 3326235)) (node (node (lf 123705863905425) (lf 16912449615) (lf 123705863905425) (lf 123705863905425)) (lf 128107132035271) (lf 136905372803303) (lf 3473749)) (node (lf 1417261) (lf 123709085556881) (lf 9298240007368015970476) (lf 12214919222)))) (node (node (node (node (lf 9518817198302440767492) (lf 15301927012) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449485359) (lf 186923151433796) (lf 62129722695729)) (node (node (lf 927837191354318982) (lf 136350717116456) (lf 927837191354318982) (lf 927837191354318982)) (lf 2039977) (lf 139103053766813) (lf 140204511707326)) (node (node (lf 981886983952621714) (lf 13422362691) (lf 981886983952621714) (lf 981886983952621714)) (lf 1630403) (lf 1062977070778040516) (lf 3522861)) (node (node (lf 25841275035683) (lf 126458870415456) (lf 25841275035683) (lf 25841275035683)) (lf 1794243) (lf 7449960491) (lf 3539301))) (node (node (node (lf 1122437) (lf 10201096216) (lf 1122437) (lf 1122437)) (lf 35737416622125) (lf 972895731106496662) (lf 2056403)) (node (node (lf 1204243) (lf 136350985551916) (lf 1204243) (lf 1204243)) (lf 35738222026797) (lf 69825498701915) (lf 3514795)) (node (node (lf 6375858207) (lf 16912449603) (lf 6375858207) (lf 6375858207)) (lf 125907571875973) (lf 1044962122311188646) (lf 3506497)) (node (node (lf 8486322024707362447494) (lf 139654083887216) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 14832738501) (lf 68727060930661) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 12215091254) (lf 22541666230281) (lf 22541666230281)) (lf 106114751783081) (lf 136904298930329) (lf 16712007896)) (node (node (lf 17044108140563) (lf 136351656640566) (lf 17044108140563) (lf 17044108140563)) (lf 106115691405487) (lf 1843297) (lf 3391763)) (node (node (lf 53328528744465) (lf 14228774996) (lf 53328528744465) (lf 53328528744465)) (lf 1646665) (lf 66527500738633) (lf 3195211)) (node (lf 32438613270563) (lf 62128917192781) (lf 139104396091621) (lf 3539325))) (node (node (node (lf 918820095555379332) (lf 17046929534) (lf 918820095555379332) (lf 918820095555379332)) (lf 4228309015) (lf 14967070875) (lf 1711436585126035516)) (node (node (lf 153933775577110) (lf 138550948364346) (lf 153933775577110) (lf 153933775577110)) (lf 35738356260913) (lf 15504023779) (lf 3326241)) (node (node (lf 8265006124671490523280) (lf 117661971955796) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 8560262142083443769540) (lf 136904835915945) (lf 3490139)) (node (lf 90673421238059478307651620) (lf 132505178546321) (lf 69826572574827) (lf 12886007872)))) (node (node (node (node (lf 1204359) (lf 16643981319) (lf 1204359) (lf 1204359)) (lf 7449468967) (lf 14832804037) (lf 13577312605488510795824)) (node (node (lf 3288473609) (lf 102266124582956) (lf 3288473609) (lf 3288473609)) (lf 16711491737) (lf 123709890863261) (lf 3162371)) (node (node (lf 10805813389) (lf 14228676692) (lf 10805813389) (lf 10805813389)) (lf 55530505183301) (lf 129757943210180) (lf 3506487)) (node (node (lf 56628540153895) (lf 139653010145376) (lf 56628540153895) (lf 56628540153895)) (lf 1679437) (lf 16846266603) (lf 3457387))) (node (node (node (lf 1613957) (lf 13892780056) (lf 1613957) (lf 1613957)) (lf 35737416605737) (lf 119311441764553) (lf 991335)) (node (node (lf 1269907) (lf 105565330604086) (lf 1269907) (lf 1269907)) (lf 1564735) (lf 105785658223678075989245982) (lf 3227913)) (node (node (lf 14966595743) (lf 13422420040) (lf 14966595743) (lf 14966595743)) (lf 8412670172896167502018) (lf 62129454243941) (lf 3195205)) (node (lf 26940786647049) (lf 14832738445) (lf 68727060930605) (lf 3449251))) (node (node (node (lf 79791760533807327459983364) (lf 1597596) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 132503030833321) (lf 9150562459341049888920) (lf 16980598971)) (node (node (lf 47830836387863) (lf 12482797626) (lf 47830836387863) (lf 47830836387863)) (lf 140200686117039) (lf 1585320401457348640) (lf 3277079)) (node (node (lf 10625756967207516225552) (lf 15034081376) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 12101532530700077023300) (lf 66528037642281) (lf 3342667)) (node (lf 102816082665643) (lf 62128917192721) (lf 139104396091565) (lf 10201653272))) (node (node (node (lf 253959) (lf 105564391079976) (lf 253959) (lf 253959)) (lf 105015642742935) (lf 1810525) (lf 139105000063196)) (node (node (lf 10805780631) (lf 109964048269376) (lf 10805780631) (lf 10805780631)) (lf 1441187619047702576) (lf 15504007331) (lf 3211559)) (node (node (lf 1306066984232058915) (lf 131955623329876) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 8560262142083443769480) (lf 136904835899593) (lf 3277151)) (node (lf 97318390292621) (lf 8855378520966094717072) (lf 69826572574767) (lf 1597575)))) (node (node (node (node (lf 1597603) (lf 17046683655) (lf 1597603) (lf 1597603)) (lf 11745452199) (lf 122610110881991) (lf 132507192107185)) (node (node (lf 11879456909) (lf 109962706092076) (lf 11879456909) (lf 11879456909)) (lf 1414164371881811994) (lf 139103053717661) (lf 3252619)) (node (node (lf 1302559) (lf 15033983072) (lf 1302559) (lf 1302559)) (lf 55531042086981) (lf 131407277777095) (lf 3244351)) (node (node (lf 127005338443943) (lf 138553766936676) (lf 127005338443943) (lf 127005338443943)) (lf 6241755205) (lf 15772442795) (lf 3309935))) (node (node (node (lf 319495) (lf 125354526933016) (lf 319495) (lf 319495)) (lf 62126769446957) (lf 123709622509721) (lf 1040471)) (node (node (lf 1745043) (lf 12214460470) (lf 1745043) (lf 1745043)) (lf 69823350956091) (lf 123710025162911) (lf 3326221)) (node (node (lf 12819095703) (lf 123158724870216) (lf 12819095703) (lf 12819095703)) (lf 8412670172895966150788) (lf 66528037642343) (lf 3342663)) (node (lf 10920940892388331929608) (lf 647239) (lf 68726792233005) (lf 3187075))) (node (node (node (lf 7379454317793297612932) (lf 14228357204) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 106114751733905) (lf 6241869851) (lf 16846250171)) (node (node (lf 118209782161559) (lf 13893058618) (lf 118209782161559) (lf 118209782161559)) (lf 140200551866551) (lf 123710025212113) (lf 3473689)) (node (node (lf 123708011454623) (lf 16107044943) (lf 123708011454623) (lf 123708011454623)) (lf 114912455614661) (lf 132506789404901) (lf 3342673)) (node (lf 102816082649251) (lf 123709085556937) (lf 130307497500845) (lf 11275395112))) (node (node (node (lf 1187975) (lf 11274936360) (lf 1187975) (lf 1187975)) (lf 1499289) (lf 53332555767885) (lf 8523604031)) (node (node (lf 1270064574955216914) (lf 117660629778496) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 1441187618913386528) (lf 59930430971973) (lf 3375401)) (node (node (lf 124256223805603) (lf 123159664394326) (lf 124256223805603) (lf 124256223805603)) (lf 876621) (lf 132506789159081) (lf 3490145)) (node (lf 96768634470540) (lf 14430134419) (lf 140203907735787) (lf 1695879))))) (node (node (node (node (node (lf 155653) (lf 15033171975) (lf 155653) (lf 155653)) (lf 1433647) (lf 22817767509) (lf 8855513644349823500462)) (node (node (lf 1433759) (lf 125355600674856) (lf 1433759) (lf 1433759)) (lf 1581209) (lf 123709890977949) (lf 140204578693311)) (node (node (lf 120407060603027) (lf 136352327729216) (lf 120407060603027) (lf 120407060603027)) (lf 565315) (lf 13134568226422339960868) (lf 3522857)) (node (node (lf 55528088969221) (lf 138552827412566) (lf 55528088969221) (lf 55528088969221)) (lf 12175328519692063703106) (lf 1925227) (lf 3424613))) (node (node (node (lf 2483134469) (lf 100065759117336) (lf 2483134469) (lf 2483134469)) (lf 16040583343) (lf 122609976533143) (lf 1085498367650955440)) (node (node (lf 14027071633) (lf 125355869110316) (lf 14027071633) (lf 14027071633)) (lf 137451705688218) (lf 9298154428528259072156) (lf 3449251)) (node (node (lf 4228112411) (lf 16107724912) (lf 4228112411) (lf 4228112411)) (lf 125907840344261) (lf 131407143297191) (lf 3408193)) (node (node (lf 127005875364007) (lf 139653412798566) (lf 127005875364007) (lf 127005875364007)) (lf 14832771277) (lf 68726792478821) (lf 3457393))) (node (node (node (lf 1630343) (lf 139648178307096) (lf 1630343) (lf 1630343)) (lf 97318524526761) (lf 136903762026697) (lf 2039929)) (node (node (lf 1745029) (lf 125356540198966) (lf 1745029) (lf 1745029)) (lf 69823350956063) (lf 140202699579551) (lf 3293455)) (node (node (lf 53328528793625) (lf 138551887888456) (lf 53328528793625) (lf 53328528793625)) (lf 7896134315035445444742) (lf 66528037642341) (lf 3490121)) (node (lf 1044931881915957384) (lf 1827023) (lf 139104127639781) (lf 3441021))) (node (node (node (lf 112710479126669) (lf 16107405424) (lf 112710479126669) (lf 112710479126669)) (lf 8855301943827497287824) (lf 14832853147) (lf 208915598770236)) (node (node (lf 1253401) (lf 126456320278586) (lf 1253401) (lf 1253401)) (lf 7084410014100092207262) (lf 1013431976714698912) (lf 3178785)) (node (node (lf 123708011454609) (lf 16913129596) (lf 123708011454609) (lf 123708011454609)) (lf 128107668906183) (lf 132506789404873) (lf 3490133)) (node (lf 59926403964965) (lf 132505178579089) (lf 9298226494919463764140) (lf 12482723847)))) (node (node (node (node (lf 1106053) (lf 15436144742) (lf 1106053) (lf 1106053)) (lf 3154468903) (lf 119311307530437) (lf 13577312605488510992464)) (node (node (lf 1187857) (lf 138549740404776) (lf 1187857) (lf 1187857)) (lf 2039961) (lf 139103322218709) (lf 140204511576254)) (node (node (lf 10805813403) (lf 13423370312) (lf 10805813403) (lf 10805813403)) (lf 1728707) (lf 129757943210210) (lf 3359031)) (node (node (lf 30239321546787) (lf 131956428636256) (lf 30239321546787) (lf 30239321546787)) (lf 1925315) (lf 1630363545496281130) (lf 3228009))) (node (node (node (lf 13221568645) (lf 13087473688) (lf 13221568645) (lf 13221568645)) (lf 35737416622121) (lf 999917878962077846) (lf 1859795)) (node (node (lf 1812127763) (lf 138550008840236) (lf 1812127763) (lf 1812127763)) (lf 68723839311931) (lf 69825498701911) (lf 3547567)) (node (node (lf 10805829787) (lf 16913031292) (lf 10805829787) (lf 10805829787)) (lf 125908377247941) (lf 1071984270166769830) (lf 3522881)) (node (node (lf 1384489) (lf 138555109113976) (lf 1384489) (lf 1384489)) (lf 15906480325) (lf 62129722662989) (lf 3375481))) (node (node (node (lf 40133852274697) (lf 12483526714) (lf 40133852274697) (lf 40133852274697)) (lf 132503030849705) (lf 136903761928345) (lf 17114833147)) (node (node (lf 30238247673875) (lf 138550679928886) (lf 30238247673875) (lf 30238247673875)) (lf 106115691405471) (lf 53332689952801) (lf 3424531)) (node (node (lf 53330676293657) (lf 14362001487) (lf 53330676293657) (lf 53330676293657)) (lf 57729796874309) (lf 66527500738601) (lf 3244363)) (node (lf 58827831877675) (lf 62128917192777) (lf 132507057823949) (lf 3359103))) (node (node (node (lf 253969) (lf 94569274638376) (lf 253969) (lf 253969)) (lf 1396149973036613654) (lf 14698569883) (lf 139105000063196)) (node (node (lf 153933305790472) (lf 139650460008506) (lf 153933305790472) (lf 153933305790472)) (lf 35738356260897) (lf 15772459235) (lf 3359011)) (node (node (lf 1335331) (lf 123159530176596) (lf 1335331) (lf 1335331)) (lf 7969930299079227113608) (lf 128108608430249) (lf 3277149)) (node (lf 90673421238059478307651596) (lf 132506252353681) (lf 62129856929839) (lf 548871)))) (node (node (node (node (lf 1335431) (lf 16644104312) (lf 1335431) (lf 1335431)) (lf 11879702695) (lf 990910679573217476) (lf 13577312605488242360368)) (node (node (lf 5436088337) (lf 105564659515436) (lf 5436088337) (lf 5436088337)) (lf 1116998272919339160) (lf 139103322218653) (lf 3187075)) (node (node (lf 14832378013) (lf 14362001475) (lf 14832378013) (lf 14832378013)) (lf 55531042054213) (lf 1892455) (lf 3522871)) (node (node (lf 88859811120685952419553286) (lf 126459138850916) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 5436448837) (lf 15906726059) (lf 3309933))) (node (node (node (lf 1105927) (lf 116558433779736) (lf 1105927) (lf 1105927)) (lf 26941055115281) (lf 136903762043093) (lf 991319)) (node (node (lf 10403111059) (lf 12214362166) (lf 10403111059) (lf 10403111059)) (lf 35738356244535) (lf 123710025195735) (lf 3178765)) (node (node (lf 10671579287) (lf 13893173320) (lf 10671579287) (lf 10671579287)) (lf 7822338331541218279556) (lf 66527500755045) (lf 3227973)) (node (lf 57727649128457) (lf 15906480269) (lf 68726792429645) (lf 3473785))) (node (node (node (lf 79791760605864921497911300) (lf 13423050824) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 106114751766673) (lf 9150593986187708924056) (lf 17114816747)) (node (node (lf 47832447000599) (lf 13087752250) (lf 47832447000599) (lf 47832447000599)) (lf 140200686117023) (lf 1585320401457250336) (lf 3375385)) (node (node (lf 106113677910173) (lf 15301640271) (lf 106113677910173) (lf 106113677910173)) (lf 12101532526851584983048) (lf 62129453998121) (lf 3178833)) (node (lf 102815948431523) (lf 101553310987325458780586000) (lf 132507057627309) (lf 1277959))) (node (node (node (lf 647199) (lf 11274838056) (lf 647199) (lf 647199)) (lf 104465886920854) (lf 53332555817045) (lf 16980476124)) (node (node (lf 1269787) (lf 12885549120) (lf 1269787) (lf 1269787)) (lf 1441187619047702560) (lf 15772442787) (lf 3227943)) (node (node (lf 11476983971) (lf 136353669906516) (lf 11476983971) (lf 11476983971)) (lf 8560262142083443753096) (lf 128108474212521) (lf 3318163)) (node (lf 130304007577771) (lf 14430150867) (lf 110621361578709332299202606) (lf 13422362631)))) (node (node (node (node (lf 873787397950718084) (lf 17046757502) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226795) (lf 122610110881943) (lf 132507192074417)) (node (node (lf 14026940557) (lf 13892943916) (lf 14026940557) (lf 14026940557)) (lf 1414163272302936090) (lf 139103053652125) (lf 3285391)) (node (node (lf 2214846491) (lf 15301640259) (lf 2214846491) (lf 2214846491)) (lf 55531042021381) (lf 131407277777063) (lf 3277119)) (node (node (lf 127005875314855) (lf 139653278580836) (lf 127005875314855) (lf 127005875314855)) (lf 5167947789) (lf 9224444023324234498218) (lf 3342703))) (node (node (node (lf 581639) (lf 126454038577176) (lf 581639) (lf 581639)) (lf 35737416572945) (lf 136903762043081) (lf 1040439)) (node (node (lf 1286297) (lf 13893025846) (lf 1286297) (lf 1286297)) (lf 35738356211759) (lf 140202833862815) (lf 3162383)) (node (node (lf 14966579351) (lf 125357748158536) (lf 14966579351) (lf 14966579351)) (lf 1630279) (lf 62129454243881) (lf 3375433)) (node (lf 10920940892388331913224) (lf 778319) (lf 110016382146554406048989228) (lf 3219847))) (node (node (node (lf 1155085) (lf 14362574934) (lf 1155085) (lf 1155085)) (lf 132504104607913) (lf 1558297154291458074) (lf 16846119099)) (node (node (lf 118209782145171) (lf 116560715481146) (lf 118209782145171) (lf 118209782145171)) (lf 140200551866543) (lf 123709890896033) (lf 3490073)) (node (node (lf 106113677893777) (lf 16107823216) (lf 106113677893777) (lf 106113677893777)) (lf 119310502125765) (lf 136904835916005) (lf 3375445)) (node (lf 129205167022243) (lf 132505178579145) (lf 139104127393965) (lf 11543085063))) (node (node (node (lf 1302673) (lf 13892911144) (lf 1302673) (lf 1302673)) (lf 2039991) (lf 68725987057749) (lf 69826438225983)) (node (node (lf 1270064576834289691) (lf 123158187999296) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 12953575601) (lf 59930162274341) (lf 3408169)) (node (node (lf 24741763391523) (lf 125358687682646) (lf 24741763391523) (lf 24741763391523)) (lf 745551) (lf 136904835670185) (lf 3514795)) (node (lf 129754184655018) (lf 14698569875) (lf 140203907735783) (lf 14227767303))))) (node (node (node (node (node (lf 155655) (lf 15033491552) (lf 155655) (lf 155655)) (lf 3288719403) (lf 22817710148) (lf 9372026984762365821102)) (node (node (lf 1695903) (lf 126455112319016) (lf 1695903) (lf 1695903)) (lf 2040001) (lf 139103053766869) (lf 140203773386943)) (node (node (lf 120409073885339) (lf 138551351017536) (lf 120409073885339) (lf 120409073885339)) (lf 581699) (lf 130307766132963) (lf 3375405)) (node (node (lf 10773348923200854310916) (lf 139652339056726) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1794253) (lf 7449976939) (lf 3457381))) (node (node (node (lf 4630814725) (lf 102264782405656) (lf 4630814725) (lf 4630814725)) (lf 8781505959783715651750) (lf 999917878962176198) (lf 1085497268139327664)) (node (node (lf 14027202705) (lf 126455380754476) (lf 14027202705) (lf 14027202705)) (lf 137451504222362) (lf 9298167940976408625308) (lf 3482023)) (node (node (lf 4228112407) (lf 16643981379) (lf 4228112407) (lf 4228112407)) (lf 112713432342661) (lf 1071984270166999238) (lf 3440961)) (node (node (lf 6715398561535624495238) (lf 136355548954736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 15906513101) (lf 59930565189677) (lf 3482023))) (node (node (node (lf 1122313) (lf 11275567144) (lf 1122313) (lf 1122313)) (lf 106114751783085) (lf 136904298930377) (lf 25233924200)) (node (node (lf 954848893111255172) (lf 126456051843126) (lf 954848893111255172) (lf 954848893111255172)) (lf 69823216672815) (lf 8265145767599913156766) (lf 3326223)) (node (node (lf 53330676293663) (lf 139651399532616) (lf 53330676293663) (lf 53330676293663)) (lf 8486430125394151096454) (lf 62129454227529) (lf 3539273)) (node (lf 1400875) (lf 1958095) (lf 130307900350637) (lf 3473789))) (node (node (node (lf 95118293049477) (lf 16644276344) (lf 95118293049477) (lf 95118293049477)) (lf 1499191) (lf 14967070931) (lf 208915598639164)) (node (node (lf 18143619768329) (lf 131953878499386) (lf 18143619768329) (lf 18143619768329)) (lf 9371810785588483047582) (lf 1013431976446263456) (lf 3211553)) (node (node (lf 8265006124671624773784) (lf 17046683727) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 119310502125705) (lf 132506789404841) (lf 3539285)) (node (lf 59926672416805) (lf 132506252353737) (lf 1957999) (lf 12483354682)))) (node (node (node (node (lf 1335429) (lf 16107044871) (lf 1335429) (lf 1335429)) (lf 4228243499) (lf 14832804051) (lf 13577312605488510992432)) (node (node (lf 1140957193) (lf 139649252048936) (lf 1140957193) (lf 1140957193)) (lf 16711688361) (lf 123709890928797) (lf 140203706269886)) (node (node (lf 10537361549) (lf 1597519) (lf 10537361549) (lf 10537361549)) (lf 1859779) (lf 127558718603460) (lf 3408183)) (node (node (lf 30239724216359) (lf 136354475212896) (lf 30239724216359) (lf 30239724216359)) (lf 1925339) (lf 16040960235) (lf 3309929))) (node (node (node (lf 1155205) (lf 109961363914776) (lf 1155205) (lf 1155205)) (lf 62125695688745) (lf 999917328870719638) (lf 16779067602)) (node (node (lf 150634838016019) (lf 139649520484396) (lf 150634838016019) (lf 150634838016019)) (lf 68723570860077) (lf 69825498701855) (lf 3178761)) (node (node (lf 10805829783) (lf 17046683715) (lf 10805829783) (lf 10805829783)) (lf 125907840311429) (lf 1071983720075411622) (lf 3547567)) (node (node (lf 22542605918217) (lf 139654620758136) (lf 22542605918217) (lf 22542605918217)) (lf 13758931085) (lf 62129722662957) (lf 3408249))) (node (node (node (lf 40134926016521) (lf 12886179904) (lf 40134926016521) (lf 40134926016521)) (lf 132504104607919) (lf 8265118743802991411352) (lf 16980599019)) (node (node (lf 47830433718291) (lf 139650191573046) (lf 47830433718291) (lf 47830433718291)) (lf 140200686117051) (lf 53332555735073) (lf 3490067)) (node (node (lf 53330676293649) (lf 14362992726) (lf 53330676293649) (lf 53330676293649)) (lf 44535120437257) (lf 57731139051561) (lf 3260747)) (node (lf 58827831861283) (lf 53331750363153) (lf 132507057823917) (lf 3383707))) (node (node (node (lf 385041) (lf 100066832859176) (lf 385041) (lf 385041)) (lf 12819292327) (lf 16846119067) (lf 16980590828)) (node (node (lf 1261025489527685128) (lf 12885450816) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 35738356162593) (lf 15369789603) (lf 3178789)) (node (node (lf 2617548835) (lf 125358553464916) (lf 2617548835) (lf 2617548835)) (lf 8560226109437932765320) (lf 136905372803301) (lf 3211615)) (node (lf 90673421238057828838834188) (lf 8855446076609906966728) (lf 69826572574823) (lf 1597447)))) (node (node (node (node (lf 1335443) (lf 16912449543) (lf 1335443) (lf 1335443)) (lf 12819243183) (lf 1761367) (lf 13577312604388730732592)) (node (node (lf 5436219409) (lf 11543273516) (lf 5436219409) (lf 5436219409)) (lf 1531963) (lf 139103053717709) (lf 3195139)) (node (node (lf 14832345229) (lf 14362894422) (lf 14832345229) (lf 14832345229)) (lf 46734143692805) (lf 131407277777123) (lf 3359035)) (node (node (lf 88859811120685952352403462) (lf 131956697071716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6241787981) (lf 16040943843) (lf 3211631))) (node (node (node (lf 73735) (lf 117657945423896) (lf 73735) (lf 73735)) (lf 62125695672361) (lf 123709622509769) (lf 991287)) (node (node (lf 14161240211) (lf 13087719478) (lf 14161240211) (lf 14161240211)) (lf 35738356244527) (lf 140202833862875) (lf 3195149)) (node (node (lf 12819095707) (lf 116561655005256) (lf 12819095707) (lf 12819095707)) (lf 8412634141899923931268) (lf 57731273498697) (lf 3342661)) (node (lf 10920940892388331929636) (lf 8707854109071898083468) (lf 68726792429613) (lf 3506553))) (node (node (node (lf 110510650499205) (lf 1278031) (lf 110510650499205) (lf 110510650499205)) (lf 132504104607917) (lf 1794139) (lf 17114816731)) (node (node (lf 84023517438318590189256710) (lf 109963645616186) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105015911309487) (lf 1585320401323032608) (lf 3408153)) (node (node (lf 123705863954589) (lf 15302516836) (lf 123705863954589) (lf 123705863954589)) (lf 12101532530700077023240) (lf 66527500509225) (lf 3211601)) (node (lf 129204227498147) (lf 101553901283135817486237712) (lf 139104127590605) (lf 1278087))) (node (node (node (lf 647215) (lf 13087604776) (lf 647215) (lf 647215)) (lf 1581239) (lf 68725987057755) (lf 2089087)) (node (node (lf 50029859659795) (lf 13893107776) (lf 50029859659795) (lf 50029859659795)) (lf 11806208975238779502624) (lf 8634112179769926238370) (lf 3309863)) (node (node (lf 15235080355) (lf 138552693194836) (lf 15235080355) (lf 15235080355)) (lf 647245) (lf 136905372803273) (lf 3408225)) (node (lf 130303739125901) (lf 14698586323) (lf 110621361574202983892762670) (lf 13422878792)))) (node (node (node (node (lf 872488965) (lf 10470227992) (lf 872488965) (lf 872488965)) (lf 16040452267) (lf 119311441649815) (lf 1085498367919587536)) (node (node (lf 10805715081) (lf 116559775957036) (lf 10805715081) (lf 10805715081)) (lf 1414164371814563866) (lf 9298167940976811344076) (lf 3326211)) (node (node (lf 2214846487) (lf 15302418532) (lf 2214846487) (lf 2214846487)) (lf 97926090784102505085681668) (lf 131407143526599) (lf 3326271)) (node (node (lf 100617059360931) (lf 131956831289446) (lf 100617059360931) (lf 100617059360931)) (lf 7315628109) (lf 1941613) (lf 3375473))) (node (node (node (lf 1122439) (lf 131951596797976) (lf 1122439) (lf 1122439)) (lf 62126769446953) (lf 119311441666201) (lf 843863)) (node (node (lf 1745049) (lf 116560447045686) (lf 1745049) (lf 1745049)) (lf 35738356211743) (lf 140202699612375) (lf 3211535)) (node (node (lf 14966841503) (lf 126457259802696) (lf 14966841503) (lf 14966841503)) (lf 56630687899719) (lf 66527500755017) (lf 3408201)) (node (lf 11879653543) (lf 909391) (lf 132507057873125) (lf 3375485))) (node (node (node (lf 1207006482650996740) (lf 15033663584) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 132503030800529) (lf 14967087323) (lf 2072701)) (node (node (lf 118209782210711) (lf 117660227125306) (lf 118209782210711) (lf 118209782210711)) (lf 140200551866527) (lf 1013431976714764496) (lf 3522841)) (node (node (lf 123705863938193) (lf 16643981391) (lf 123705863938193) (lf 123705863938193)) (lf 128106595147973) (lf 128108608659657) (lf 3391829)) (node (lf 1053937981860438178) (lf 114912724066449) (lf 9298240007368016167116) (lf 11543830572))) (node (node (node (lf 1433745) (lf 116559507521576) (lf 1433745) (lf 1433745)) (lf 16711606441) (lf 68725718556749) (lf 1720444884026638398)) (node (node (lf 102815008792731) (lf 125357211287616) (lf 102815008792731) (lf 102815008792731)) (lf 12953575585) (lf 1603340847951945796) (lf 3424553)) (node (node (lf 55528088969251) (lf 126458199326806) (lf 55528088969251) (lf 55528088969251)) (lf 876623) (lf 8855486620552901755048) (lf 3539297)) (node (lf 1062946280693907596) (lf 8043744303020015894674) (lf 140203907735727) (lf 14228185172))))) (node (node (node (node (node (lf 286727) (lf 15301640199) (lf 286727) (lf 286727)) (lf 4228259887) (lf 186923151433796) (lf 1974385)) (node (node (lf 1695919) (lf 131952670539816) (lf 1695919) (lf 1695919)) (lf 1384601) (lf 121510733455517) (lf 140204511707358)) (node (node (lf 981871590655615122) (lf 139650862661696) (lf 981871590655615122) (lf 981871590655615122)) (lf 1614019) (lf 130307497681093) (lf 3391789)) (node (node (lf 1368103) (lf 125359358771296) (lf 1368103) (lf 1368103)) (lf 1925325) (lf 7315742763) (lf 3506533))) (node (node (node (lf 9592613182895642705925) (lf 105563317338136) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 1450033) (lf 999917878962176150) (lf 2056419)) (node (node (lf 7674638256168252833928) (lf 131952938975276) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1126004372998013082) (lf 1826911) (lf 3490053)) (node (node (lf 6375596055) (lf 16644595832) (lf 6375596055) (lf 6375596055)) (lf 125908377215173) (lf 1071984270166999206) (lf 3473729)) (node (node (lf 8486285992611741450374) (lf 138554572243056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14027432077) (lf 68726792478765) (lf 3539313))) (node (node (node (lf 22541666164741) (lf 11544002604) (lf 22541666164741) (lf 22541666164741)) (lf 132503030849709) (lf 123709622395033) (lf 16712016089)) (node (node (lf 1237015) (lf 131953610063926) (lf 1237015) (lf 1237015)) (lf 96114251522628260181950494) (lf 9371954918371161129118) (lf 3358995)) (node (node (lf 35736342700049) (lf 14227767375) (lf 35736342700049) (lf 35736342700049)) (lf 8486466157489704943750) (lf 62129454227497) (lf 3162443)) (node (lf 32438747504683) (lf 1712209) (lf 139104127639725) (lf 3506557))) (node (node (node (lf 112711552966797) (lf 16912711804) (lf 112711552966797) (lf 112711552966797)) (lf 34638307581975) (lf 16846151899) (lf 1711436585126035516)) (node (node (lf 1261025489527685128) (lf 136351925076026) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1581121) (lf 1013430876934635680) (lf 3244321)) (node (node (lf 8265006124671624741008) (lf 17047347326) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 128107668906181) (lf 136904835915977) (lf 3359063)) (node (lf 90671650296583557193433100) (lf 123709085524113) (lf 62129856929895) (lf 12885426183)))) (node (node (node (node (lf 1597573) (lf 16107233392) (lf 1597573) (lf 1597573)) (lf 4228243495) (lf 121510599237829) (lf 111225344864161882050265136)) (node (node (lf 2214731785) (lf 100067101294636) (lf 2214731785) (lf 2214731785)) (lf 16711688345) (lf 139103322218701) (lf 1148555359906676926)) (node (node (lf 14832345243) (lf 14227767363) (lf 14832345243) (lf 14832345243)) (lf 1613893) (lf 129757741859012) (lf 3473719)) (node (node (lf 56628003282983) (lf 138553498501216) (lf 56628003282983) (lf 56628003282983)) (lf 1053962173398220994) (lf 15906726115) (lf 3359083))) (node (node (node (lf 13221601413) (lf 10201194520) (lf 13221601413) (lf 13221601413)) (lf 62126769446959) (lf 123709622509781) (lf 1040505)) (node (node (lf 1237139) (lf 102266795671606) (lf 1237139) (lf 1237139)) (lf 68723839311917) (lf 105785658228184424395685918) (lf 3211529)) (node (node (lf 12819112095) (lf 17047249022) (lf 12819112095) (lf 12819112095)) (lf 125908377182341) (lf 1908841) (lf 3178821)) (node (node (lf 26940786663433) (lf 139654889193596) (lf 26940786663433) (lf 26940786663433)) (lf 15906611405) (lf 68727060930637) (lf 3424633))) (node (node (node (lf 40134926082057) (lf 1278019) (lf 40134926082057) (lf 40134926082057)) (lf 97318390276241) (lf 9150593986187843240088) (lf 16980599003)) (node (node (lf 30238650343447) (lf 105565599039546) (lf 30238650343447) (lf 30238650343447)) (lf 140200686117047) (lf 1585320401457348688) (lf 3211543)) (node (node (lf 10625756950164884619280) (lf 15033172047) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 57729259970569) (lf 66528037642313) (lf 3293515)) (node (lf 96218878664867) (lf 62127843385361) (lf 139104396091597) (lf 10200743943))) (node (node (node (lf 647185) (lf 102265856147496) (lf 647185) (lf 647185)) (lf 12282290327) (lf 9224371956933029675162) (lf 16980590812)) (node (node (lf 153933775577096) (lf 13087801408) (lf 153933775577096) (lf 153933775577096)) (lf 11806208975238779502624) (lf 15772475619) (lf 3227941)) (node (node (lf 2885984291) (lf 126458065109076) (lf 2885984291) (lf 2885984291)) (lf 8560262138234951729288) (lf 132506789388489) (lf 3244383)) (node (lf 90673421238059478307602444) (lf 8265082710607389065360) (lf 62129856897071) (lf 1105987)))) (node (node (node (node (lf 1597587) (lf 16912539772) (lf 1597587) (lf 1597587)) (lf 16040468655) (lf 1540282755446259734) (lf 132507192107241)) (node (node (lf 10805715085) (lf 13087637548) (lf 10805715085) (lf 10805715085)) (lf 1414164371881812010) (lf 121510330736797) (lf 3227907)) (node (node (lf 990879889489084556) (lf 15033172035) (lf 990879889489084556) (lf 990879889489084556)) (lf 55530236715013) (lf 128108608643239) (lf 3211583)) (node (node (lf 127004935774371) (lf 136354743648356) (lf 127004935774371) (lf 127004935774371)) (lf 7315529805) (lf 16040943787) (lf 3285391))) (node (node (node (lf 188423) (lf 123155503644696) (lf 188423) (lf 188423)) (lf 35737416605713) (lf 136904298930391) (lf 1040487)) (node (node (lf 1286291) (lf 109963377180726) (lf 1286291) (lf 1286291)) (lf 35738356244511) (lf 140202833862871) (lf 3244301)) (node (node (lf 14966579355) (lf 117661166649416) (lf 14966579355) (lf 14966579355)) (lf 8412670170696942895236) (lf 57731273498665) (lf 3227975)) (node (lf 10920940888539839889416) (lf 663631) (lf 59930162339885) (lf 3539321))) (node (node (node (lf 6198790635083801870468) (lf 1695900) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 132503030833297) (lf 6376104027) (lf 17114816699)) (node (node (lf 84023517546408279781031942) (lf 12482895930) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 105015911309471) (lf 123710025212121) (lf 3424537)) (node (node (lf 123705863954585) (lf 15436734566) (lf 123705863954585) (lf 123705863954585)) (lf 12101532530700077006856) (lf 108807456308923179341512744) (lf 3244369)) (node (lf 129205167038635) (lf 101553901350691461298487312) (lf 139104127590573) (lf 11274616839))) (node (node (node (lf 9961593105864873607174) (lf 109962437656616) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1499305) (lf 68725718605909) (lf 8523735103)) (node (node (lf 50031738707987) (lf 116561118134336) (lf 50031738707987) (lf 50031738707987)) (lf 1441187619047604256) (lf 1876069) (lf 3326247)) (node (node (lf 15235113123) (lf 139652204838996) (lf 15235113123) (lf 15235113123)) (lf 745549) (lf 136905372803241) (lf 3440993)) (node (lf 130304007577741) (lf 14698602707) (lf 132507192090855) (lf 1105999)))) (node (node (node (node (lf 2483101701) (lf 92369177608216) (lf 2483101701) (lf 2483101701)) (lf 12819226791) (lf 122609976631447) (lf 1085498367919587504)) (node (node (lf 11879456905) (lf 117659287601196) (lf 11879456905) (lf 11879456905)) (lf 104466155389082) (lf 8265136760400524181660) (lf 3350935)) (node (node (lf 4228128799) (lf 15436636262) (lf 4228128799) (lf 4228128799)) (lf 97926681079912863791333380) (lf 131407143526567) (lf 3350935)) (node (node (lf 127005338427555) (lf 136354877866086) (lf 127005338427555) (lf 127005338427555)) (lf 7315496973) (lf 62129722712165) (lf 3408241))) (node (node (node (lf 1237127) (lf 136349643374616) (lf 1237127) (lf 1237127)) (lf 62125695639569) (lf 136903762043033) (lf 843831)) (node (node (lf 1286277) (lf 117659958689846) (lf 1286277) (lf 1286277)) (lf 69823350956087) (lf 122610245099679) (lf 3244303)) (node (node (lf 1318945) (lf 131954818023496) (lf 1318945) (lf 1318945)) (lf 98531217821735768159698950) (lf 66527500754985) (lf 3424585)) (node (lf 15637749927) (lf 1712335) (lf 139104396091627) (lf 3391869))) (node (node (node (lf 1207006484530069517) (lf 15302099044) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 132504104607889) (lf 14832853203) (lf 68726792364093)) (node (node (lf 6715326495144419672198) (lf 123157785346106) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 140200551833775) (lf 8302034753247350751392) (lf 3195163)) (node (node (lf 123708011454621) (lf 16644694136) (lf 123708011454621) (lf 123708011454621)) (lf 119311039013063) (lf 128108608659625) (lf 3424597)) (node (lf 1053944579064422562) (lf 132506252353741) (lf 8855504637150434525356) (lf 12214255623))) (node (node (node (lf 1302663) (lf 117659019165736) (lf 1302663) (lf 1302663)) (lf 16711606425) (lf 12839366271999406669900) (lf 140204578824415)) (node (node (lf 120407194837147) (lf 126456722931776) (lf 120407194837147) (lf 120407194837147)) (lf 106115624206496) (lf 1603340847951945764) (lf 3457321)) (node (node (lf 24741763391493) (lf 131955757547606) (lf 24741763391493) (lf 24741763391493)) (lf 876611) (lf 9150634525732254580904) (lf 3375461)) (node (lf 129753983303820) (lf 1744981) (lf 140203773485287) (lf 14362001415))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x291c37f4b258b5a151c55fc7230d431a8455f4ae58d4a1bfa4f8c64b161222344f88945125e259c53286270a5e152c4cd85d515c92c8e1ea8b2180ee1d4c3dc86ba9613192c5848b1f851226b258ec3db0c49290e521864495c7192c1428ae296372b744d64b1993ae06ea37ec7b10df92c5e1d6850e962b27ac2874b138ab2142a57dca43151127c6325892f12ce29944f8899b0baa193457d49f18c9627c42a4854d15f32be44d64b1183762a3617b89d793ae1bf24f8c64b151a26b44f88af9851222324f8caf90c962a344d6892f12ce29940c088ad0bb60a2c14289f0961f0f2c0a5835705ee2c364eb873e95f3192c54689ad05122234145828515f227c642189f1120d2c2e1e584d4951b192c18984f7151a29cc3d647818d421e02584c64b04ee2b823a5c74b07052c1e3d68644960b14bc32247818f021402581c843160302ec4344aff8c7a2612564c6ff0f4a1b624f8c04f12ce24bc5648673132211c40a589b901de1d764f8875c95fb28bc37d4afb8ce626dc4344af98626167428187850d4a1d842024af7862615142814af5829603a256ac0b315a92bce189840495e30c3c2044aef888a2bb62b8864895d7013c0774ae981e604fc08b4ae78abe142a572c3230a112b8e13a89ad15c318d44664adf82fe06ea3a6c2a905e11a6e1c1869b0e992b7631889a295b7019c1004ad98c520c84218841295af08640b981de95ab04cc0844ad1809e191456880ea95a719140748ad18f6a1b6e3bd86da9397189c27589cb0cd52b3e194850c959b275c36b4acb8aa60f2c1aa4ac98ce619b432689ca958f13a41a0855d0a5105a62b38168958b08e42d88ac38566198c560c9e105e12afe3c084fe957b14dc0c881b49577298c33683a914c92ae60a58a0f0cc51d9e3e68766956f0ebc2c9838e956b02c423181068d27024c0da81bb041e01dc35d86930dc61d4c0a7804f07a52ace03b82c70d821e5c38d4ab19382198a557c13101420222193c4e9064e15742864aad8bf626f42928687096e0d0a555c5fb0c462a7416984bb0d192aa62fc85bf0c392a9e25983f708492a9615f82f093df27bc38a424b84960222551caa51546218a552c6450a5e150c2a885390a9e217c422886110a613a4319863510b621241a0819b0a512a8e3228aa310a614bc31786310c6618d4434886110b621242fd83410a4a14ac274819b10be152c4224aa38c8a14bc2aa85490a7a211442f886109d218bc31a886910922a862fd819b0a4d2a7e31386889493192c5244a9d84be09340444a9b87d2022254cc0a1042e02223a3c6930e8e0e0a54bc0d914892a5612083d10c292a4e15184690d1d2a462c68605044608741504a638ce619bc2df85cf14c505a61a08a450c5614a20b2c16500f605a2547c13708d2131a546c6450a922a2e317899a951315543224a878f861d7e3d8875e950b29ec04480fd05ae0a8a53dc1d114f52a0e1a0842c950320cc53fc0c1103929f6276850a8e931d241c14a7b85aa0a8253cc2a911d129de4c782af114129d617c872314e71a843ae840494e30b6c16e808894df12dc3454a6d8c52109a535c1d305490b2e3288657135d0b2616482ca8487090c0444a69908a02ec40f4a678aea1922532c64d14c7193c1c749d190ce21a44e8884694c311ec26a4a5f83a607ea52ec4e90a11296e2eb850a94b318c43198885068221fa52bc4e90a1929562ce8a5388e219aa528c3ab075219aa527c6310c6620ec1a08834949b17f40444a4b8c9619aa524c5fb0d11291e35287b2854f195c1534a45868210a2521c9d905f129062da866293a3192c4e84a3f8f4a1f1251ec2cf0d1128ee183830906dd0b2e165808894731e143d28760946f1e7c30a4a35842a04bc0444a338c2a1d743e0879e937f26fc3c0424984920222518c6150a061e7c517c7c10f0128b62e8866c94570dc41b783a106711dde26a86a30eed28a64ec82f68dbf1eec36f47078f821c1a503ca070eb9289e2eb866c944b0c8c28749119222006a511c7fd129202223c1c7b10f05288646987e50035287e12d8622943b156c3244a1b826e041a50cc5ef0bce285e03b83830d7a1eec3a44a158ada19224e8c66d0cde171c4e84a13893219ba508c64b0cd9283e4f082f8941b1344505c7290ef31dec3bc4a0989a21efe3df8a078f821dd2502c3f30851280e4ef879e8e271aac38947cb8f9a1f2a500c6510c5927fe3d887ae93fb13a42af852693f704cc05980de93f317b430643f587ea18b24fbc14b05ed27d62488483071d27ce1f9842493e31f0436a49ef8f9a1ef24f6c07700a61aec3dc86ac8e7311c433046c58e721a7e03b869f0d8927ae187840493d3173428549e7939e100a3b1c14b05e51aa6354876293c7052c4f149e593c20bca4f1c2f30cca278639189df8f821efa4eec3eb09c51c2e3e6870a93b70bcc4ecc7af13af1ec43924699801201dc34a87bb0d791a5e00486990d2d27563d2878493a70fdc216472b8d561caa4e8c485092a0e3a4e7c723139b1f043ae49cb8902123c1c749c980f601f417149c788e2100a4e2c6a10eba100a251c38d0945270e1f5825d0c451a76004869f0d3927063df89bf8f821eb24dec6530caa0e3a4ddc15d02aa02224dcc31308010e2e1c5801a936f122424d838e936b231429c88c69367230c2a188c693630aa4159823905e1) (q (ReplayFast.packedGroup 6 0x17fc2924851930e152c440482b845e168450b430186021c7c34c480b83a62e2400c47f98cb611ba3fbc4eb0c590a9e16c82a68fe318bc56e81a10ed11fbe16c86570541094e12282530592022407e829e8fdb005c3c847d58b9a170400c87728d27047c34947cd90ae27423e0c55515a1006e407801a8f7720143dd47b9902e1ee23d8c7d10f611ea640987a88f4b1f843d247a38fd21e8a3c8c7fd12211e3e40087908f17202c3c7477b8faa1e2a3b9c8090ef51da640d87728e9f1f643b447498fba1d3a3a1c7f50e910e3e3fc838e8e3f1fdc3a1434780661c7a184c04306110c063f78300868b0f041a3434387820d0a19fc3c106890c161dc8305067d0e3e3f8838e803300641c7400f801e0e3a00bc017071d006e491801a8f77246400d47b99256006a3d8c82b00351ea6493801a8f4b22d400d47a391de006a3c8c91500351e3e48f801a8f17214400d477b923a006a3b9c92f00351da643a801a8e9f225c00d47499216006a3a1c90d00351c7e3f6801a87130e2400d43098612006a180c30100350c2e185801a860f0c1c00d430d861a006a38ec71f0e391bde38f86f68dd31c7c37446e18e3e1b8235cc71f0d710e0e3b9838280ef1dcc03b47418f521e2a379c7a90de51bbe3d486ee8e6f1ea439b47318f761d22004c7bb00111cb63dd87308d6b1eec35a46bb8f721aea381c72d0e051c2639687088d931ec4364473f8f621cfa35fc7c10d7d116e3bd845a8d871dec36140278ef6009a375c77b0e851b1e3d286c68d9b1e943d146cb8f4a1d022c5c7cd0b1505c63e68170815b1f34056458b8f1e162a363c7910b15116e3b4845a87071d3c1c141718dd605c2056c6c701591b2636580ac8d871b3405646bf8d9202b203bc6c300ed1aee35d80768d4f1afc03b40278d4e009a349c3b70d252cae5ac8b5c958b00dc59549d190a227423bbc54f0eed2aee1838aba95230f145484a938cb62a4a51dc2af158928ae51d8a2a93db00d44f649cb861a272a557c87b16bd234e46c88d282d310ec0b445f3877a17ca0cac0390329064e01c819287ab0edc1ea431f86060c7a2fac3bd0be912c61dd84b0863b0c0c18e4053806a014a028c03500a10cfe01d833e87a70edc1e943d7876e0f5a257c3bb095d035e01b80d681ab00dc06a469585b21a5254cc3c515310fc61e18aae86670c1c1994057807a015a1dfc3bf07e10fbe1df83ee87db0efc1f640e1807e038206fc03f01bd06a602081a8834f01040d34603878a180a0d2c0410349131e1e184c687fb0c2c1fe4331860e0cc219ac30706690cde18383368c0b0f1430244f5861a13d2262c3c309890d1e184834686870c241a1434586120d1202cc03d00b12d2e10e8b4a956b043c55a4a8f87862a3a4fdc03f13f52e7645b854f118d2e6e25b84e097330d042924b978da21b0636080768d2b195c34740098d2a00225cac31306a506de0c881b69727152c2a88994972307540fd4b8f894e1a3a38ac7cd0e2928d60508a34971b095c12380889717074c1504b898cb20a825c3c1d502f12e16230845d0d152e0e01f804104e52e065848664969f23645a74b7f8cb2075c1504b7d8bf21a224e0c9c10cc10e8e1d183af0c412dee2e6851093eb27d432b82cd153a03f41514b798bf6187a5bbc0770d761ee43714b758bfe1a225b9c5e50c252dc62a8887e8f2f0d0421546c18f2e1b0254fc5fb153e2d0a5b7c62f15c12db6230846305452dae3198635117d2d8e2e9862096bb2d745b14339860e0ce24fac2cd05fd234e46989f510952da62b185fb0c452d9e2fc85c10c4129b625b843514da1a2a5b2c3c5078214aa5b1c6230c4a0ebc2c6838e95bb18bc56e4aad8082010c2954aab8bf6156427485271686010418483c115560f7c5564b618c521a1a5afc87513ea211212cc2590aaa14f44424b5d860e0c241b4425990ee14fc49e424984b209225adc2df05c20222251c38709452d661e283bf0c452d4e41d8b5310591ebe3d787b10f8619925abc3cb0c292d560cc86010a4d12962b78508894312941c284a096a7066c5634b5189d22d0a5a7c7e5011126f632b88d313792d3606384a7084d2d2e2cb81dc9693074c0fc4b4783a605e2348c7b90d220022399c7a90e652d163d787b10f411ac63d486b0968717ec2924b4189e218b255bc629061619bc336845f156d2cfe4d1863f11992cf64c2864111992cee21b84268ea31d441c14abd8a6e2af457e84fe967316743384b378a8616a459acab10c892a1e5968a870cc92cce1558662966308c45214777879619143bb87ae965f0c4c2028a3909f92cb623d84029657033c065869895870aac5614b27862613f2592c3cb06ad2c26543840295c7198c5018614947f094c12280888f0b28fc3c246dd8b52198a36bc7b10dad1aae35586dc94cb08e452146bd8d7a01da531c23115f527c632586a312ee26de06088688d47192c497896714ca1944475864d15c6241c584888d0d4626b413d88cd056621a44db867314c617542ed89a9133622b411e82a903022c9417846ff826e0422352c5670c911a8e4f8864b161222345718907125e259c53283910ca223ac40c89650c9a21a44db80bb0ce6298c421859d0baa176c4d48b27133622b411e87af0f66060415486a30d4a290c59287a10dfe052c0a082f10d261852594c06703fd2c9e4f88644948f) (ReplayFast.packedGroup 6 0x62417b869701ca03dc35f4cc3842201dc3cc86310be93306306861504222c8659083d2997f258c00c800f002e1ee265ec7ed1292019c08b80b7017e04243c8808300f6098c6494cbb8c5e25da65ccc790e491fb64a487ec975f193c3268831001e2eba65bca570cde32d631789f0996708cc0dd4cb197ba173c4804caf87be138a656c5d10bb632a2655c5c90baa32a64ad8019001e005c00d4ca7886a2e6a63fc5d118fd32961f284e2994718bc5ef4ca18aa208f464fc14b1485327611a823d1125326e31788ea82fb05f427f4a21816e02fc5104c99828604945694c978092051c0774c9582da06525d7c8310c9a193c5d74c9395b60062648c1b5003e06e2647c0b7017e1ec2646c0090d2e1af42f5874a99170ae43a64c8988e61342643c037006a03b2642c3b7077a184a641c2b7028231ea640c3950726102263fc5d7132931f6399831e98f7154411e8a290c8931e64ff864498df1edc3da872b0ef231bc63bc6bb0d821d4c3b883d50962134a63ac30b061a18b2639c22d0c26185410884fb036931c60e6829c98df08ac636c2b505ed31ae1db83bb09a50096023802503750e66201839908091b3e05580d70d9e1b7c07c4c69860610125fac55d17e9319e0a082b705e5000e61386bb0d821cbc368831f0006011c06b80ea98cb08ac15a82f098c7175c3384c618476051c17b4c5f8282049c0744c5d88ae100a62dc6bb0e5e100c2028399063d31665bb815098af0c6c0044319988a140c18c873094af295c43e888b111209ec5ef863b10d92afe43d8abe98ab18ec4464c53817e1d3a628c63711092afe0078019002e1d3a52bca57157e313e4658c4d84f626aa539c14b0626013c0778a730da92eee0a58bbb05e5312e1ea84d2989309ec4654bfb847a052c5fd82f8982b1bcc0ca4abf94ae305455f4c4785720bc2622c59f09fd310e06380e8988311cc2014c3f8bd2167c3064abf957e2f0c4d244a58646129255fc8e70cde19344af864f16be27c44648673176216742ea88a9132e2afc13a8902957f06042a382b9157e1d3261ec3230aba142261dc637133d30e621a8424986f18e44c04c35810601ec1314c33808a03ba618c64d0b8619c2617cbdb10c9305652b8c15185b09ec45e47ed801e1fb2615c5e50d1127e6339866f0b3a27e44f84c29830e031c1394bdd91ea2f725d3c00f174d309e01b803501d52ffe5ff8428983f0b0416186a6982b295c60a8c1e8f031e041a94c25945e1cf260fc27b183d308e36a8c21939a26e260fc8c70ce619bc2df85cf0c9e304a60aca57182a09ec14288b0982b305460ec27b115d305613d8c14983718e44be4c19815e038260bc14b10b9305660a88bf0cde18e44f84c158ce619bc2ce864d0c9e27c415c8c130bb6175444788c30e9a060431b8723118a28bc5e98af7116d304e45d8019001e005c3d24c11847a303e0a58bfb05ed303631c897e981718e446e4c09939a1022603c723030216b43504c058796184c3d38c038d562baa600c63711fd2ffe06e84c708491e063c0873c97fb13a42ad850a97f71c9436b8bbe97f318e445f4bf78a4a14a4110860497eb0d042748ac70a4a0884302858d0a152fc63668bf0946308d42d683cb14612fce2ce8bf18bca18325f7c27b10452fb61e384e297d30c4c3548404974713a436586cd0c2a184c2ce85e50a121494187833b06a1295e52b8ba317d226aa5f5c43b15d92fa614289049753003c5d44be793e219ba5e1c95f0ce616fc2e78b5f0c9e19ba5afc00f16bd2ec64af8bc317612f96024814901dd2f8e027855303752f8629785530a4a0d044a040ad819602b25dec89b114e173c0078bbc97bf1a8c3374bdd8032005c00787a294af295c5d189aa97b702fc05b87a897b3190446e4a57974623a452b88ab10820acc3a6864113061c9436b8bd9087610dc4a18bbf131d2f66159874d0c7e26843918a2f12ea287432489990ac2159c0c089a712862f5e2d68af697ab18ec4d74a5794ae219a5e9c567174b10ec3244a57817e25d41598841174a190431f8983134210ec21b8943131e013c0a5863b135e295c58789a70ac202dc57587b90db213c436589e91686266419d854d06a50fbe030806707de188c0fb861c961f013c11e8553161d295e18783131332156c52b4bd192160bda5e7c6270d0d2e9615988410c8218fc4c18ba51342013c3248a1d0ac214bc4cc89a7062608f4587898f09c218ec25b89ae979b19044c14bcb97760bda5e4c6cb0db12eae46c8bc317552f1e05b8742978b02dc3c84b958a9a2e525e1c66f0ce6193432785db001d2f0608b80b702112efe0a58aea977b005c00c874897771c9436b8aea977318ec4754bb7868214945dac62b08492ece0278553047a2bdc57e81ba8e9b08c43a64bb18cde19cc326864f0bb62d7a5d7c019002e1ec25d6c34106d52eae33786730c9a193c2ed8ba98032005c5104ba78032005c3bd4ba58c922e8c4d0856712852e8e3378ba18c7627c2565c04f15951fb600c87ec96bb06345ae4b9f8c82216a5afc019002e1ea25aec18b15892b460c084fe93a3060455e492f846a1852495c6fd0f411b161dc86c50609249e11c86149247211c48fc2a91095247631d88689233156c27489158a1a142c488c3ab0665243602782f912172b3407748ef8ac2192245ac1810375225e0e3829690eb))) (q (q (ReplayFast.packedGroup 6 0x295c6418cdb19fe19143d58d1f0f6e1aac3d689cd0f6a1bac668865f0e5631940018ce49a3f18bc4b24ce58c8a1edc3958c6718ca33e423e84770f5a27343558ccc99b7295c23d8c8319a2336c480884d11f6091c4494cdb8c8a1eac3d689cd0cbe1edc3958cf918ca319c672847d08ee33443da86eb0d56000c66d4d1d8fa6213c50b4cdb8b3a19143d689cd0f6e1aac666895910aa336c65180b7017e338c38f4cdb8c8a336c3d64cfb8bf6330a66dc9cd080a0c4c498863307ca336c4a5400388fa11ec32f837d0b0e168c38a800299cb11f423b847b0b3a253c67d85a3130e338c6784cd199a216a447e859d0c8a1eb44e68ce51099320e32287ad13be295c331866105560ab423d8893109a23ec641890119fe091e3f488f50c8a1ed43758d1d0b82091c1e383e511e2013c1ab830f062623f4275850e848f138c5b3824719a9347632287b50dd6190c68e84e309c20f1c1f283df08a223c45ee804f0f820d541fb80c7067610b268ec4b509762f740338bc0990719143d689df0cc60aac330847d08ee11ec47d884d0fce23b447987b30d9a06bc39a80b7017e1e8c0b58c83045a3164317811d120e1f0431988f1194e23e268dc267037134661188d1782960be268acd13142e050416182f29a2708ac16082f098b7212c62d8a209a2305046634d0f809e0c7a686c635115d342e5178d098636060c2804d0789da323a682c62f1085316e2768c5a9a0719143b6c9c50f59050e32287b50ef21eb44e687b70d5631043198be513721cc43aa876d07aa135426781430961340605b80bf18b613b43d14cff8c5e241a67ec80d1242285a67dc803122e285a67cc23b19ef051c17c4003992e309c31986350c620a5c20282b70d76000c3628753009e0f5c1aa40cf8286033c0764cf58c6a22f20d8c04718d206c2679c1210531247648e884899e3217405b80bf0f75339605b80bf0f46338e2768b14835f19143d689df0cc211dc3d986cd19ce27346348ce519c606ba672c47d0b5e198239ac23f012618522c4c6450f661b3467387b70d56309c3d587150c1a33942c4811f02360a72363c3b70776133a2f5c3030801073631a8b6b16de230465388b6835f19143db86ab01de011c57587ad139a06bc0d8c74719e106be32287b70d5603bc0248ad315d6321c3d986cd0f561c5439a81cd0d8e17ac67986bb0ea60f4c30a81b1035e05c2679c12502420a7239ac6450f6e1aac0778049008e2b4c5758c870f661b343d689cd0e6933c63978ce899df1024676c025063d32f632287ad145e05f44e687b70d56309c6348cbc99d71d4c1e94ce38c8a1ecc36687ad13be16a4330847b08ee11f46718ce7876e0ef43054ce38c8a1eb4517817d0f6e1aac64389cd18d2338a641c6450f661b343db86ab0f5a1854306809319ca047408d87c101d60f4c0238ce698b7167432f8af10a1d1cd6641822d18b6331c34e873519d30c7c2024cbd99d208b411f8c59023a32f40754ce98c8a1ecc36687b70e061eb463686150c1a024c672811d02361f041e98ce78eae1afc34b4ce582a2316437285eb0e61338e32287b30d9a1eb451787b70d562bac56980ef008e01246418cbd836213fa641c6150c1a0f4c3ab87550ea61a5c39880c90bd61aea377c4e90aba142a07bccd1128e1ff448787fb055608f417386070c8a2cdc6418a430f6e1eb43d9896d10b2051c395870313be1b3463286630d4e1af42ce85b10b5e16843778731113a115407b8cbd016e02fc275838b02d607540c28179030e3242668c2ab047a19146418a430f6e1eb43d981470e561aac4e689df0d9a319433186650b5e168423b8c85199b309c6348a169947254c48d8807142d295e52b80a910fa328c4454cb787ee18b2054ca57196e334452b8cb701523332670ccdf0d2e2b7e0238ade99bf05ec0c581b4999b241431a8275119531be0a386a6844b16ac07640a994ae32dc05488410c8a1edc47486ab0e561eac38a8c6f02320adc0a08ccd0c5e2bac5698227135e250c090822499bb13b41864cdb896e138a112c81712c618c44d08b6907d208940444c6f94ae32dc4ba80a91082191463788e899b30ccc66bc4ed0a1d0e7e2b7833283cf05ec0e481e903ce0e7c02e4cd5897612d40448061178131be3d689cd0f6e1aac40b89630c5e18cc31a8631073226bc4c188cb134217ec6378aeb0296263c661c4b713ba2d6c3464c6f935e17ec4c187b70d56325c30387ad139a258440a89430ac60d0429286270d0e12dc4c7814b188231ba054c62f108223a405489a698db011c0c181ba815326bc32287b70d56325c11e8c830f661b343818961102a18cc4c180a9131e12dc27184e1078e10d43098615128616140278cc3037102a640a89610c6a232c32287b70c62268431986ab192e08f44338c830e56052c6368af518f61b0406382b10da209cc06b81a10152334e05f87b899a3152c4cc853f134213a42a889a70aaa250c2978cc916860d04667c633130505b60dd816d0371089640b89630c5e18d4318829d135e232c4d081c516b617f40d18224999b0adc0a082f698db052c6364c45832a06e2614c5eb0c1916ae61481b88633311418c85ab0e61332e07580ab0535332631789ae998f03245694cc58c6a232a0c4c4fb080903de1c08377047a2f8c0da81bb008e0124661861307a61d5c3a986bb056a) (ReplayFast.packedGroup 6 0x1002049c0030aa214fc2aa854b0a5e024c41c882d107620f42748d05149e2d0a049ca570006152c2aa853f0aa2024c0a18b810a5e152c2aa853f0aa2162c23d847708fa1bb42ce862f0c661b9439a83810ed61e4c12c47d18c5e22b23b5c4e90bf6149c30e861f07d6084c13046ed8a96155429f85510126198c3e487c30e561c244ff8aa30c5e18cc31a86e50e6a1bb447888fb0ed623e2376ccf918ce1bb239ac991128a26141f2843509cd1bb6632853f0aaa14bc37682310e9a0ac439a825913121e4e4be876b896e329239ac4e90bf62d0c344868d0caa1cd425b84bb1226252c3ff8bc1142e016c0e581ea8e6b24e41a089788ddb1f7444d88a1114a227c67d888e8dcb18d4319862f12aa20244c98851133625ec67d88c28b17024c48088a7132a24fc5c0899d08ee11f42c585f38b3a1bba2c5c62f12b2203433187bd0f921cac67c8c6518ce01dc67e8799039617cc2c545eb88f62a1a2ddc7c30ebe2cb223fc23115710e064bc893913120a6e1a08b508287152c2aa853f0aa2024c29781430cca198c23d859d033a0e0414d8a8a870327a45bd84e909da00c41bfc861016e1e2a14dc52f1276264c42883e50bf61872108c4e913d106764ca893f0dde26720a1c54b0aaa14fc2a880930a5e1f243e187c70e561d7c3bc862f0c6618d40a188fd12a626544aa8809100e264c4cd897b118633e46328c670bf61aec3a9819d198621420cec14b08f61354200839307a9050e202830f16f61434274899c81270aac15688fd11e223fc48088930b9a1bba001c00303ce000c46d8a57104a19143d689df0286199423e84770cc61edc39588cf19f2273438188d711a21f8c04988910462169c2da8a4305e21d1c0a0872f142e083c0dc804f19da1012049c00314ae236c41286450f5a277c0a1866508f6237c425847d08ee198c3db872b119e33e44e6870311ae23443f181e104221d1c3a886ed053623ac0ce88e5047a2cdc52182f10282285c510820f02d63244049429b99f23452108c5a10b46239410888e08287000c0f38142848f2f64457423f91c22b1c46a41e784ea34320a1c0030286239452b88cf055e236c0f188df0006079c4254211842228820cec6e10006212c467882511b619143d689cd11a21f8c0ce88af144208fc0b582110d3a342c470423f8c8a1eac68880fb015906760ce8a2083cf000c448864303ce326a108c8db0b9a338a0f3ca210526067646c87e5033a27742718b5b07be26f4345419d802a23643f284b70976335407082df033a09ca0f1c6450f5a073623d89c48287000c52b88db0c8a1eb44e681430006236c32287b30d9a233c11e8615078e1eb44ef8a570cc211ec46f84e30c5e237c47584b7030b18cc46e41438b52316c4704093830a06d2001ca570006024c13a81278c6a208a08dc11d024e1342049c833104e0aac32287ad13be199423e847708f6207433189cd0f6e1c0c39587ab0e2a050c41e8093023620bc414883718ca1f3c50b808b04760be4178808f05620ae40dc8843030e07341598822839b20c43e882730c6620d466180dd1499046e15b811b05e5024e2ce88330b46024a0a1c59d103a209c1558b37012720e46838b148007000c04980f784ea33d2049c00314ae23dc04988f7055625c432287b70e56319c3fd894719f2319435d86b30f5a277c3318665073a1af438187090f561c5448780f70286169c1188a1705f2116456f81cd03ce00220e6c6bf053603940f181ba82a302fc5e2414391ee19143db872b18ce1fec4a38cf918ca01dc3c9839d0b760e0431787fb128e19143db872b19f2319c63286c10ed61ed43bc86ab08fe251c3fd814b01de013c3198c7681ef1fec4a3839d121e168c50b847512d61ff44a4862f0c6618d4318897712d222f467d896e812708f4155864519421edc07b872b188d000e52b80030286024c32287ad139a100c0a8847b039906c610882090369054632287ad139a100c23d837e812719143d689cd080616bc2d485a108f611dc32287ad139a31a43db86ab05ce1ecc366862f0c6a18c420285890e6206c43ca8151012601b411f85f50c25054663487310dca06c4123804702a20474075458984ea22e2123cc690e621d1c0d886e50e5e0544123831e828719143d689df0cc211ec0a181cd06ff19143d689cd15e606ba0e6c2750399091e3e0811d15d5073631a8631039a2dbc46188c7118223141a48aaa835f09d40e6414385ce050c32287b30d9a339c3d689df0cc211f423b847b139a1edc3558c69035e1cc43a38cbd0e6a1b943978151023a1f04075804719d108b61168c2882870dfc32287b30d9a339c3d689df0cc211f423b847b05ce1edc3558c27035e1cd42c4822d18b209d408e87c10399000e32287ad13be273452b8c8319a2000c33282ab055a213468088fd0b4616cc0a142338bf2194c34341439126240447986450f5a27342f5862f120e050c12388fa8007295c6418cd10b3a19143d689cd0f6e1aac38187ab0e2a197c23d847708fa000c2da85a719b623cc47687e70ea2348467f8049046605b40dd81e302fe332c34e4d218362047c08dc11b053133fe3a886e902a206c60778aeb0361336e32287b50dd61eb44e687b70d561cac67c8c6518ce328c666895910aa336c672c0b7017e1c7a66dc3b9076e13b4287850b061e15bc1a889308007)) (q (ReplayFast.packedGroup 6 0x2384472804f0b5208f45dc884b0182236c5308d018d561c0c0dc826701d529863c48a6098db1aac3818d1b01d92ee65cd88e30ac2156c470856711aa2ee43918a2f1a02088447488e50b5229825dccbab1736238c2b388d5009e14bc2b088e504f622bc11e8bb90372156c4708c6d11a2235c6308b5d109634cc0608a8711b52ee65cd88e30ac2239411e822111d2156c47085a90a5e2eac13d88af0dfa1c943d082f713ee185409f88df078e191c5dc84e4973709ec5cd41438cd20c3c0a14c2589fa30941a84d4b88ea1992552c63f11c5278633189e11549053611d814d05f135263b2840497d32fa43c34d478886299a6a2c2c10586285a415c5a10cc517c641586628bd317c42f48a16941328243324d43959a03b2032c065040207e42c981de9a8315a42954d3f88f61f7433cc6650f8e1de433c84d091db23b41ab4d3d8b520c4c12c4d3b93be198a3dfc6610f7e133a69cc23d05f134de15782f09a6b06841394d338626030446d4d2f89da143428585d5066534b62148425027602bc06f4d27868a10ec19f4d258d761acc02e4d238796134a503ca07080134461f9841299f713bc3164221851209ec1104ba18aea2e92110c86f19f623844578285119e088447288d9174216742df85cf0ba22ea4448864f0462060455e88e30c7623ac2fd8687097a2f625d0cba10cd933ee11088e511b215b455d4221844234c266ac6870d12129c15884d319a3282c17b4c1d894e1a1a605c3cb0aa6184a224c5ad0c19088613d88af050a233c11088df0892236c6688d110b3a302c4708cd50c9e12143374c0b912208f42a3818118b2238c4fc88d5079618543d3870319b62eae145882493f3110c35244498892212a3aec75d15e9112667d88d5183a27e44708d23181623645d585db0891302e60e8cfb11aa2384691827b115e181c44885df18b20ebc471866f17a6302c3514d2384f622bc2e3889118b2238c5e98bd899f730742ce8285119e08f411088df0796154c30a884b0f3e27e45178a6111c1307642588d90ce619b4244849b1a4527e64fc866f0ce6193c66a49f991b2122424d8cd517521816326866c889312245d44221850a349411088db0882122c6964221983a27e4324844511aa11244128a8b11ba034c11088e10626192422288d508922094144886f009e2a1a110c9f9151633ec471864904ca1f94222834307fe34942e485c309d2149429482210c0a0a244884cfb9a4e111446a8d250b3a34bc67d88e09a5f14d45974d2793f219225e2c23113a128e627e8a39080127e667d8d271a5e236c47086470a5e34942ce88cf11b22eac33788910c9e1a8c3268ba90b9e0e9447284e7047204fc69a87230e4e28bc3668d3313f20c4c5e24d3585ee0afc60e4d33912214bc28181811a630a244374d2f891634943238d2d8cde2364314864f0c9a104c1d58ba89a571e243818be29a53100c3ae80e89a4f124c4254d2591b219b4339864f0c9a123c5d44d238c9a2ea2690ca2110953456661860c99a334445d585c719a1344633686730c9a3342683c4450c91334646c848519a13416325862c9a03236c67fc0c110952aee2e4866d1576189c2844cfd8e4a0bba67dc8d919f6193c3268cd51752123c3394cfb8cde19b42408cd499db122c3374cdb847a2f8a66ac8d90b8617545d449d793ae06e258ccb1905f1334624a8ba89997051417942f585ea1854661c6cd0e4d32f621989f29937086464d4ca599422e2c3dc4ca182020a8a64dc17303b9092e12e824a990719242b08575067d09f621b84b7084a10ac31483f914de09f409c80de969b1b6c3bc80e9169a134263bc2210c0504b609680de866b104c018833498b70f7c27345a58b4a2b4234cc0d1019a1a6262cc181046a16b455e4b6384ae0f8c5b14c47941e19a2614c63d11c5026604c8bc0984f198c501860c9773190446e84b7177128ce1e58a32978b23542b388e2973718fc4574b1595be16d44ea87c50cc5024e2d4809295e711ec33287c30ebe26e256fc5b515a12aae294852504420692545c4370c912a1e202875d01d5278e2fd89e308321a32530c3130a9a13f2527c4ed13d129361f286e1888a139a07cc29901560a5c14c858701f21b843a84a1988ee050c33249e38ab624424e2c437173526f62d8823515c5244627485290a4a18040d2800d17fa2444286437f90c202fc1bf4955909202fc3d2494981b60fe452247f3876e1fcc59048ed8d961d8244dc3d102922982404c6150c1a0f441e48a188fa311ec3e847fd8b52151c027831308f60f2c33083570e7e1f0a3f3c78309f91f7623d89e28fa30aac0a5823d141e1992049c2ab047a2ae2001c0030a5e152c2aa853f0aa2024c47088e311ca235464d84e916860d040c243fb87f618b23b5c9df0cc90a6e317863315ba2dbc40d8967128a261427483e5086a2b1c1a081a10a4a0dc455383690bee00ac1838323002d06be319897e8127000c2a8853f0aaa152c297809312da25c44b784e9126a18bc4bb8b430c660d044b4409394ae000c04985510a7e15542a5852f0dca1dac14d81ae8ddb02dc3b4429b8dda09d414d87348f270d6430e429b8c6a2dac462829b116d1dae297825505fe09d439a89e90b9a07ec27684eb0436077a39ac63511851bb623d8a87055a1f42372c2750b1718d4463425988f619840a1c7c30ebe) (ReplayFast.packedGroup 6 0x232c14a863f1342219c324827b11960a14145881712c602dc3208983096e02fc3dc8dc50c52109c21280df0a3204e43464dc589e212dc53786871392086c28c8089027210aa6e1c63f1341370615882b30d16195c4734dbf8c7e1e544d04b4789e22d1a45ac54d11692a3654681b89b7b09ec6ddc63f119536e62e985c1197d1fe608287f89b4b18ac2844cc180723302211c07d084528c60c08a309b17195c329865511b117c612085f09983321466044238086108a404cc85101130162a98c04991b0ef46464c738a8e31ca518c553146114d629a8d8a8bd30ef42f44699806e1a62180c347060134be3158da49a030c0c6804d1d801a34ba032c00d00c932b642a8d1c815306ac05447d58ba61f525f0c55117c12a5e21e8a969757174c5d542478aea091a641c04319052e462e28b90987b14d45934b1389d22c4a362c4e9187912962e584a4807700ec3624bbd99562ef23f8c7f116dd2f662b18bd882a303040a84c8f8176323a655c5c719592ea62e18caa90eb13bc43a48d991b22ea25afc95f16bd354632c8d509a4f010c693434580860d1219fc043067d239e01288e69b57259c0078daa9b6f05cc0d34db58e0606d218ac3150d3936ce604873c97932f240764db183ae0a926d7c5c70cd936b656680e89b57259c00c80170ed134a60698d28894702fc3b444238c060cfc1f384e509ba0574251441b8b8e19ca1b5c42308360daa263c13d08ca131a6d4c5c30cd9369e274852517ee16345fe434380860d0a6d2c413006202bc18648ed91da10026d1c4f1032e149a6d0c3f901b610b26cfc0310665367642f80bf1ae9366e32b82d90d113666325868b1b2f1a1c11186030b1a19b26cac3fd0c590bd60a583cb05e9364e20c86869b23120c2374d8f8172030c3d84d8d827a13126c5c47b1b132c9c3c286689b0f030442f4d858182218a070c5b10cc502ce05980e09b0716a423d860d1b03280c3304d7f875618926bec0bf109935ee060877a9af302fc3d14d7793d614326bac773016e217a6b9c651054535c6647881c9adf11c43374a41855e29026b6c3ab067135ae47b8239113935a63d18d67816e21326b2c5a91071358e1688d618bfa1a226afc3c507861a1a6aec8f71ab703044264d5988f616ee2dd86609aaf22f4099c0c11091038609980e0974f12d432a868a805700ac19c485790ae2e9a267ca07099d0cd61f9842f09160cd26aac95f0b8617545af4d5392be173c2df8b5e9aa3194432d8cbe8437086c10f81789a9f195465b4b6187820f0c1e28b6108592c5e1d98b169a9b0e243c78309007e274a699c38f002e006418583090f1e12dc21684250872037a698c5c11721346e2d186629a031a44397831c99ff180416886889853009432288e6842315641084c218936173c3384b9b82b62e6a5ecc5f709de2e625dcc5f709de149a11fc02511ce14bc31886330c6a18bc47188dd115e23ac11f88e50bf62ee427488e10a92152c46a886f0682066c2954bb98a5e00944738b990a4e23540cd855510dd08fe01288e70aa208fc0cd886e889f0d042274b5d91b212245ae4bab84a22b6a11fc02511ce153c2a1823e9737054c0444a9b96d22a9454d4b5d89362ea25a8c55916a12cae25b8686954b17ec343813d0d1103fe07f846e94c3094430f4a4d8b4e198a510c34d09f909f621b827d0c9215a42bd833e93cf052c17c872313c7277c488c47b0cc9242e0e686d4804b34c40128285119d1f961898a868f2b15841104745896e1094215862907f2037c09c868a804b009446a8a6104f622bc324843b17b11b7e23d89e713ed1b660a58266879b0fcc696426788f61342123c44507ca0da41b8802b00ae027404f8a4d09ca1174595402584f622bc0128bd8844317ec54f8b430a5613c410f81a4804b33fc01240fb87e610cc6964025804a08c4448823d11ca29845d58a8b11be052c425822101f6293c5104221809e1b5407740fb844223a446d847b18422382012cbab009e0d2453081ab004a154c2a0854d11ca238c47080fb1516237c0a586df04ce09ec45782b1057e23ac4f1864881f709ec12340258692298413d88af0fca009447280fb05620afc4758649079a10cc46e8343153e30a21e6c1ab04f622bc07d82bf11d629845d5802511ca1924158804f06921f9446d8d010e8a0f344708aa51222278c1a143cd84f622bc15f88eb14c22eac158804f17360c4c471835306762a7a07dc27b115e2f645d5804f14c209ec457822111d2234446b86d911b62a2c46f814b08f627dc39187250e52273436b86fd0ef203ec07681b909aa0f345ae46d994c21b62012c02511b61b7e530827b115e190446e86d988661922133c90b13ed00965d58a61004a304413388de88b328bc27e426784f622bc324843717b100965d5804f04f622bc11088e90fc6235c15882bb057e0af44758d010e8a1df43d380250f2a1af41e7889b0c2a184c1aa88df0b4217942fa833d0d1a12dc46e40259756013c530802503721c0436d8bab009e09ec45780eb15d6034c0a588dd1516237a07dc3150809009636f88d10fc609ec4578bab009e34043b28745057e23ac15e83ff069206ac0c8818b04ce238c07586d30db22b9466d80fb0012060c01288e106a60cec48840fb815a100c22c80fa94c32eac13d88af044223a42978b9b11c6159c2ad856111aa)))) (q (q (q (ReplayFast.packedGroup 6 0x11f423b847b0d220c4c06586a9802a02ec5a083fd138a352441b411d8d521c02065c313047a151c4928811017620fc0278a21171e1f9c0dc811d01961e8437d860d1a163232348c47b011605ac0c381f9013e02943488925122e37f4484469188f611f42d4823d0a8e1a443bf87890f061c2c38187a10372324430a8ac907a51a4623d847708fa16a411e85470d5a1a4454681b90df21bf438587a104d618543068037023a0f4c6468759015a1ba40a746ad8a8e060c18d8ddc8d2300d434887a70c2a0f4c3ab8ac90d621a5c388805101961b0a348c0350e561c4c17b8ac907a618543ce87a10d921a44356805101ca09aa364c0ad0d92014408e86b10dce053a564c0350eae1ac434b8051019609aa4e0c01303a6195c1508a710116003453582c91bd603046b680570faa16a42a38df709e222f40fc81790142027c05281871bf6232445987df117202ec4118ac90c8a11f44e04dfb917a074c32b82a105ba0a9400a8b4107fa0a2c55a8bad138a208c45b87fd11812b2611e864518f61edc3d687b3029605043818dc90d9a06e423b8615009e0f4c3aa87530e6208b435d42e59be2093c27882c903a60b94387c1f902f2084c13142e5801a29ac0e982c91bd603046b680570faa37dc6f8824f00fa01ec172880b053e0e441d280f303f2022c2d4823d0a8e13c40b5809f02f2061c38788bd119a02ec4118293159222dc572c04f062606e422cc4590df52b265d68bf89443013c0dc8ac901d51c3e2d4823d0a8e37ec386870f0e221c2c51789df15ca1b3439086610372324430a860d05ee133401a8a210c7624b44bb80bb08ee210c0a086c319192886072811d029e1b9c3588a2100a137ee6fd863b12ed37ee11e85470c7609ac05d88430526034c4c28bad128a0c4c6a4c04f1a921c0c0dc47d59bee37c412784f10182003453581d3059237ac00a88c303f207fc0bc87d5042630d413180a1013e02946fd863b133537ee53581d30cae0a8415882a5132a00340ff8d6d049e005431a899716820a2c55a83fd138a2eb46fd4dfd888a159c1b94df783a613c40d081789aa319642c6862d0a5a0d041fe4cc990fa25b42a5897280af0b240e98a6b1bee074c16481f9002629ac0e982c91bd603046f98cc91bce26ac12980571116090c07e829f054a28d46a8877d875e045a02bc905001a06ac13d88cb017621043be8dfd013e015a6fec6410c7e260c4d0843b0682159c5154dfb907224ec4c38c1111052eb621d8bac9bf31a443564df783fe379c6dc4df383a60b240ff4cc99992074c16487ef14d637cc6624df589e205e260acc15183d33ae3a38cea999329ac0e982c903fe379c6644df39bce07fa6f8c01303a60b245a3c25303f10b2653580670592202a127c197168d090e0098b49049e090a6f7c997134a16a44d54ded98a222326f5ca8503fd37a6440823d131537963038ddf0a8a220a542c5c51bc90b260e9801314d6019c0308019059229c42798dcb0cb204d4542821b05c9379e2ed85c7003137962ec80189bc308546f045318a6237944c9853b1329379629b8547133914c644188870a6222126f1c1d30026086c0fc8de184a60b926efcddf0a8e154c49d4ddf932a153449f4ddd8b52140a6ebc43f08960d0a6e6c64b19ff19b41d7866e8baf175c5efc64f0ce129ae082865b14d52e6e4e0864481a303440668c8c95b315443c184fe9463124c5ef49f5862628c217ec9f505fa2b620fec06703f92b664fa87e111762e6c0a98a9d19fe232c56c888f022237440e781f899ff33fc6e64ad993ea057c14288c91bae22bc46087e111762e6c09f82ad1bba23342fe868d094e282423d8ad89bbb19d45b74dd78fc222ec4fa8b9b1bae0a7c0ec8dd09bb7188c1d2861e9bb30cfc2164dd7821627d202cc10d040100a6053802900b137560ed8dca9b9b19cc6e685cf1826193c60149f593ea33fc06080bb050a0a04464800310d9374e2e78c129ba302dc4aa4dcf88f610224fac8bb0fc227d41428b6f119137362df86729b1316d46c44b7d8ca62df26e4c9df0cc10e7e287850b07520e7a67fcdc9111e044c23887e11176030445e8cff11960a144648dcf115e27d46e64dcf855a2e026e6c62f119933fe244849b19fd372e32c82a49b9337241d785c11826120c4608487117a1744465859d08e216ea6e4c255022a08026abc65b020a0a8a5c4c593171133fe609864d180531b6244866e980719bc5eac66d18421224368c5bf182519e62df866c89570afc15c88af0ca2232c36882bf0cf212ac0a584d10eea2734424840315b3030445e46d188f6355a33cc2bf0cea2f5433c862f119119e615f82b9115e194446586590cb6304c368814b0c5210ec33c82af1092223c05f80b7169a1e943e381d30cc216745944679857e0ae445786511196196432d8c130da2052c33c46d188e211ec56c88bc81af1b0436880d697ab261415f88be9797266c15f88c296ef14ac292862709e228f467f81a492c72ddc0a7477d92861df44c788cb12c62f525c7c23d17951df64d38553047a013c0a58c11180a0ac42f28c030c8a372446582bf056631b44d788e70efa195c5c78d229b93154c0a58c030c8a3132601cc030f6d33f637e8cfc92c7038c6e48a8b096e10dc13d88cb1b861d1428c86870cae23a44b184371b9309ec6e3c9831b8b1904465496384f6) (ReplayFast.packedGroup 6 0x21e11c80868e0316bc33446f9817e215a042c085037d1b2611e82f0887f0e5450b43c58b620abc33143c399720bc21e0c0b710ad021e2d88c26810b1c044a880850df22532042c087050a23d41e183c5010a10ec21f893310623044158868d12ce0afc364408587820f0c212827b05160212380c3c1078609ec14586f9129a10dc04284248df309ec32088ba823b047420146e782e60692042c3c1010a0f0c37346e99986184a373c42b07f2037a364c27b11751b0e1578b1489572ed429642c9827e138a138c47b0f5d021e04381bf92be0f041e183c50c5e18c431a863312ce255c45d894d0d1a357c5b0862704e214b2043c1bf0356256c1e08087078a0b244ab85610a4a2d9427884aa859318dc36182c912ad1b0e4b38d5f0c4e0f041e285610a4906fe0df887a880f08dc50b41bf92b6101c0df81bd16b1101e4ad86c312ae0a2420346c38aca2d92255c27b0349101e318895e859309ec31f88ba849f126c24480188307124c33740cb888a10dc1a140578ace2e62013c00d14d6074c1648deb0182015c065818f09e2093c6f88df7004e21b40fc81ff044e16746b683af0ba60e94443870f186a027c050811718aa13c432b86c2804f032c0c786c90dce37cc1d285d3001a29ac0e982c91bd603046b6859d049e37c46fb84f103f205e43878227030e027c145802711ee22c448088270a8e2b944788bad00bf190447c40278d920a2c0e982c903f2063c278824f1be2032c3738df30ba61c3c050809f02f2061c11383a5001a29ac6f580c11ada16746fb8057004e22f446388230a8e101c6fd8ae50562233445b8b8b1bfa12ac46040278d920a2c0e982c903f2063c278824f1be2032c3738df30ba61c3c04f8179030e089c1d2800d14d637ac0608d6d0b3a015c0138971107a017c6ef8ae5127d017e41e8971175a37f44bf898b01a611ec57a8dc90da9009e16480cb031e1b243738df3075e074c0fc84f1049e37c42e9870f0142045c079828b013e022c0bc8187044e0e940068a6b1bd603046b6839100ae07840b58547080e0ac415f82bb057a2e2c32b8843125a20644b289770d7a1ad402f8027158a002451080ad128a1d6c5968dfd1321009e0c18c910636011c01387008dcf063c6f88a6b03a60b246f587d511f91b260c78df71be2093c36445ef910e2e4c4d24243824a03a20c7c1d3031e1fbc13d8b1b0c6e2b744cf418f8026074c1648b470196004c0e982c90bde2d2451a818f048607fc07e877c831f063c370c8850c7e21b2354c47b0cc117be0c781d305922e2c14f865701fa090c6f6418f831e032c0e982c903fe174c4ce85318c7e231a0c7c1ab01960e4402b80c1002629ac0e982c91bd605ac30381f903fe089c61a859d075e0e940d481790c4e0a84152810b0176378453882930116063c47f82538c7e22c20c7c2b10356181c2988253031e13fc3c487830e561c0c3d082f7036a1aa44fb85ee8d5320ec34ecabd104517be66d81411981094e461863f1325063e0c7883b118a25bc1298a2f09fa0c4c49e86e113120b9623d8dc884a70ac439189f7131227140d6c64112f9063e0c182b10c7e208c45c87df117a22cc17281ad031e17bc3ac82530e461e7c4fb8615165e0f4a2f7c69d0d3e03240a08d4305ed0b9612982b10e461bec3cf82f713ee06e430686150282230402785ef0dc21fca129ca2f13be30f433088b708f61b8446041a9842606a2065c1d30592032c0ff421b8b52230a065c2c903a629ac00c8dcb01fa090c065821b1be221c210dc2c903a6004c0fc825303a6004c0068a6b003213cc0bc880b059207e451a821b1b9603f412185c101960b9432c8deb01820ce402b88fd0e1e027c05286a91bc606a436488f7002a0a2c5a08827156a0ff44e28bad11f61ff447846c981760a4a354c7ef0342300448342e58196004c53580190b820b240e98b471201032e53581d30032170406582e50fde09ec4d4862f13490b960e982c900260034535801909e6372c07e824305ce17043878179030e202c0fc8a35014a027c113821b1bd6032c443858d056219640608339002a231c6f181a9156a02ec41e82e50a5e1aa46ef42e58c6a269431683fd138a2eb44c5893f0296013c54640cb85ce004c0068a6b003217042ce82c903a6372c07e8243101619642798deb01820ce402b80cb05ca37dc43681f90e1e378c113809f014a28d4361c87d002a2ad431a88890c5a0ff44e28bad110221dc23d8de50796372451b46ad8c8221fa354cb9907fa2d02172c1d302f2086c0d487ef1bd9032e53580190592074c6e580fd0486202c27980cb05ca05e410d827b03510b960658a6b00320b240e98dcb01fa090c40581d309e605e410d81a90fde0b9461d89ac85cb003400a87f0819729ac00c85c110160ac420380570faa16a411e85470c0e37c412784f10182003453581d3059237ac0fc81ff02f21c3c0508d6d05ca061c32b89c1054a18d40798973019602ec41f8dc90e461c3437d82f704d603940dc440780260b940e98657054229c416487d5001a29ac6f5805709e2270431a81f9014a027c0508179054a03cc16e80c11ada08f400a8b4107fa2ad405d8bad138a1ab4203896b181e20ca203c1870b5208f42a380cb06261aa451984068d5b08f449a882d0dbe24e2348c9cf1659032e0c3808b0b5208f42a3816b08e2)) (q (ReplayFast.packedGroup 6 0x8024f4c02713d202fc05b830c9ce70fe406d84269cdf39bc4544e71804e334e05b8cd29cdf39b44324d8390ca22a473688e68cf711ec2d485470cc2360c3e3867b0ef21b62736c02717b539ae40e8825055e20840138c8e9cab126c72a4dad9b5a0bda733c85d1cc7009c6784e5f8ca235cc731866e9ba7399c463864f0c9a374c72f4e69851221b2733c8c718062122732cb8b12a9398e087827b10913986013801b816e02fc00d4c53908a21ac01380b718a50d1e05b80bf068d397e4248dcb0ce5007600e8d2497632ec43fec7fd1b7539762758dba9cb708c445a4e598d562efa505ca0b05e51fe624487f899bb207466e8baf0936173c3394e578bb62f7272ac5d50ce1394e24d848917b93946328866e880f29342034e4f808e03ba726c66f19fe2db424f4e4b88f20f2426a4e49893612246fd4cdd984219bc336848919b937e6275850a99bb16fc6fd45718936176c338451193da014c0648df8865315c4288850b065233726afc4eb1abd391e4328e4593b62a8a721c22705e1390605d8846924f15142d683cb124d2e5e2748b9881ab2e5c06a49e1847a16a44f04cdf8542337c1524e3f91560aac4484db38a8a0c4c6d9835099bf04d40834c578b7e1fb2547c547030216b466f8c570a051e5e1a18918820304046d883c0898f1e5c5228a8f098d386e2748e1b17e9334611e8cd11a4528d62b68a349c7b157471dc4e914b524662ad89189c7308c469b491989d22aac00689189c6f228c189889894a7294c2684e35857e0ae44574e338d961eca718c10f054938be337866d171236ea716c4eb0b3538ae23583fc8cfb179433e44c7898e0a8a714c53715bd12162428858991312a46444e2781762132712c0bb10b9388e05d88589c4319b43378cff131616fc24487ba9c3f17344e082009b6f16fc5fc4963843236da047c08f12c5387623981a69c3717242b7850a88e709cc0b982a0834f09cc1508219034d0e56268839508e61cc270cc5c91625385e05d88649c2b03044b947858f0a140a6d3c55b1b4d33ce39582f081f333cc07c4d3f829634fa6f6c4f11bd9384e4bb863912d1384605c80c318e910f661b89ac802f10f400b47af8f5e1912707c0310a1937ee37c80191bf53836329865500312a5e30082df0d1d0366018850e802f03641a08a9712921574563879710ea0fdc02081a30342130c1858089002e1be25bac65316e9382e32a84bd0d1d38264d7863b1195303660689a89c0f1a1c20c852494c315945304e059152174c2e08b5e9c07172c2de8b5e9c03195425e86869bff36ec4324dfd8bb217145af4dfb87821ec23b9c6f9078200643b94a3f8df228fa58dc845163621aa6fbc8a10b8e1eea356c6ad10d937ce32586889be31874052861e9bdb06842944deb898a1a3a6f3c23d18152cfe59f8c1b8c6e18ec4624bf9891236aa59ecb3d0c762fe22b4c5690af60cfa1eec66f19fe19b443483dd11592bfe57f8637183532e621a8cb89bc7192c3434de18aca17ec2954ddd82522aca6e5c4890936304a367c1210d9d36ee244849b16bd357e2e1850e9a933524318863312f935264c08d438c7a267a697cd2f132a152449f4d3385b209ca697c54f0a8624ea3bfc3ff090a1dfa68ac65506561432685c3f90c5932463298c9099870f0400d4cc1885e0cac6884cb986821d1228dc3e1074a0e840448a5d01ba146c1394cb18df20f0400c878e8f770f0437c80190f750cbe2aa854b12750cae197832b19270e3c1e08019060d32462ff8a3c96ef0d042fd856316ed32362fd8b2a987318cc43f8a591871303e607896e98ab2d9c5af4c3d8bf6158c30e4c3b8aa20e044c54c0f92d225c4600c34116a12e3611e8b8c976b195c3164bad80321d0a5c9c9010b7e32c25c7c5550aa224fa5c6c55114852d964cd829b135110a601f804308512d864e7868b0d12130c5adc5fd01112d6619f84248847108c0444a1393e2284a5a4c96b092621625a3c66f0b8e12243f64b2f85621a2a58dc4890b8e2afa57fcaff13452c564c4863f11812bd611c8d16959317ec2934abb9b76268255bc8bd0c7e25ba54dc653197d06b60d6863f153506b60d688c4953b2a7c2fd826d0a552a6e31e88be951b192c5094457868221d2127c4d508ae12c2042c085049d009e0428026831f02140c74249810a0922542c0851bcd29c60428a8494d702146f54a3f810a34ca51bc085153528d60428aba849702141254a33810a324a510c085147d0066042801893e7021451a49cf810a2d6a4e5c08514e127060428b8c9377021455b4967810a2a724afc08513950226042808892b702144dd49578c7e23fa4a8c8490c7e218202fc05f11610f7624485c71b55005e02a832507ba0dca007c08516da005c007838f18e925360188412927b15a42ad88828efb119c316426f8efa0d0413749338c9a193c5af426f940a09bc294490989061fe61fb87f891eb00bc58b83329177151c27f487b8b5a20c62a38ad090172ec4247848116be1ff63268dae8fe715b454547f18bca34523f3cafd19b51f564cf898112822b1c4cb479d92e6219424c89aa872b13441ca84d28eff25d44338497090e32fa242c499090a125442b477d89e218ac1a08431148a27cc5ff803f08ba34ba374c6e905ed1c4e15982f08e23052c53241bf821a07fa042c085051206fa042c08510f5) (ReplayFast.packedGroup 6 0x2eba080c497090e04021a6c5ad03021c8c3928727145e1bf4366850303760d3430a43c58a7a14cc49d436f855639aa0c4c63b1c5e354441f40d98dee1e6a06bc1210156035a02ac62f00a9021e2cc817709e901560438055011b18ec464405580aa18ec734408784f619ec02ac62f00aa379411e80870cea023431b863b167e2cf445988b9119223040a580d9182227dc45b87230e4a1c9c39485671c3610ec1a089cd145e1bf436687791186392c6448547187e1cc4378836f09fa0624280436f8a8e0c3c1b78369008a0f1c6398c4481b3021c02a863b11920ac472f8e34811b01546f281ab010e181c33a863b167e2cf44648a8b0ace156c20d88b680ab08f40438de504f618dc31c862f133e023402a898d182227dc3918a2f10ca2ec4454887b17961f5202ac08d04f618bc4098637133e19d421e86391bca08f4043865d01c60ffc02a80d9092602a409f895b05ee068c3918725145e1b5c40588a910f62bac3ea40d98c5e09ec43240559026181c1ff865100a90236317827b0c6e267c33a843d010e37941ff82b10572239c32880d9011a393216bc341086a12aa16ac04f0789015606c82d705aa0224432849312b619c4737859d15222f2c02a8941064a1b0c4cb432583022eca02ac81307ce0d0421a894909be2a9c2968b210c5613c41868b5f148a0c9402a836a979706845ed46c39aaa12cc3fc43c584ca089462286f318dd036607183ff0d8613a41e28a0107f20fdc0628d5501b11b0e32882a10c0e265c43284931aae19c42ce8b8915222d7c2b888a9193606045d98941068214b42788bda816b02d471546778df2006463a43c58ca2124c6ab8e5518622d7a0b6ce0f1229021e317863b02da2324734816d0c7618bc4648675167e232c11e80871c6a239c15582f10e46277c33186dd0b3a2ff446140878c7605b44658087078a3a02043c63b109218bc4648675167a2cfc30383ff056219dc6ab86c31796156c2748bf5116e154c0438ebd111d1b0e31d85470d863a020b6c62f04f605b433dc277111105b6303862f0c6e09ec4cf89ab07fe08f4432816d11ce0ae415583c505e222a439087230e2a277c14b8663038a16746f784e9017e1bbc2878b29066505b613d862f13560a540b683c51cdd05b66f2862f135608f431b867b1b0605b42d882af157119ee6f2823d0c5e26ac31b89970cf630526f2cde50c5e18ec6a88e2f8516379631d88230c5e36e613d883e9aa309e44644cf391120a1c41f4407847a33ca114c229080d2a3e11a8a8e964313bc6a84ad9876e2c8201ac5a915b1007601a801c880f0abc2034d51871a35421cacc6b07292b962a68ae484df10c41374b21806a2c82046c6511c5d0076046801c800706ac0014b1b875e2c6a641c64b0cdd175e24485d698bb0d246f246e78ba236e2065c0cb1905086610c86e6983f20fc2a8881e807300d401c87d7047a0f4e2a881b8872f1834309839707a52b0601f80dd011126f662f8c5d19991d660a3824105ed0f1615782c384722b041e242c19d7e218a0b6c99f09d221944ae8811047a0ac415c82bf05820b0c4738d83055e0f142d88d570f921f1439586cd19f2307c34f86f30eb205b429789bd07222d7c5c4850a937b154c1e986110bca2f8461b416d8f861d7c3e487030b6226f473c8c8102da065260ac95d0572305474e88e691c7063c471408f806a023a760c47117d93afe15782ab114e398447241a7834e02cc1514ebd8a1624542ec85c50df13aee22286a49d73163c27a4eb78b3a1872746c1411d193a862ef8593054a02c466f495f92be19d47508eb50926060c61886730c9e17541e086f9003218dc3c54eb58c6e21825d6c3c10df22eb2758c9231d623ad4757c66f1d5e19b275ac64d0c9e215a758c48f0bb619ca20dc41b04f6230a20dcddf04f6231c7588eb5004a0aa4424888f0926060c20d86730c9e176c6094eb59d562122759c2b11c6a19446b982a10cde19b467f84630b26304a758c23d009e038c32e83ff1092124c728818314ae19cc326864f027e304c58c85db0302223a4afc56d0b92257c2854ea19d422872757c5c70902215a756c797086e2872755c4931ca13aa6113861e848f111464182469a271f8442489e9111d1cee31f88c2831f21840c788a4887f013c390873b0f7a33e46338d1306ae199468d843e9d4f02dc0138ea5817e1e3a637c14118dd31160b68c4499a7334c4334e719ce222aa603c547180d2fce5fe8bf30a4d39e63e487c30f8a1c0c3af86cd0372320430a48a390be39e44514ea39cfa223a750c0cb1b4d30562d4823d0cc61f243958cf90f861e0c3af870305860b0415f854702fa2b8c64081b900723052640c03519022c8274fc04f03712c86024804f16410406080865907813a5674a883c831f063c1bf4087855e021a302c60513493a761578e6e9d37123c3354e179c2e20fa302cbc3091e12045af8d530c093a6611c8448948319445008cdf08d60a923c2ca410b6a06043c24e9788fa1cc274ac0bb10c53a4e23b866495a314dc5684e9188ee2e02747c313130d3a360a386bc9d17043c6ea4c0998121b52744c1150912021454281d503fd3a1e4658e8584ee222a741c02f06653a064478e7f909239f605b802712a939ee15782ab1b05035e01b80d69aeb217c45180271ae939e60138d9c9cef15b44614e758222))) (q (q (ReplayFast.packedGroup 6 0x27344ef876b0f6a31a4749847d15461a6c3318d57016e160c31b859d146609dc4aa46f79032200c37b87fe8e0322b4450889f0def195c537469988fa1c0231bc277111d0c4632c83108bd319646d844fb8a9631a420186990cbe05f227ac4a9149e334c1558d20895338fc24bc2af14f110fe1d68e82887b1fac398436f86de210220dca7d191d104e05d8832873f106c33943218af2188a160c01100161ec2137c62f00a9091e7118832831f09dc4374189847a19ea099c6510ce101560c48b0d031225cc0c48637133e18ec464813300aa26942b18675087a0d046f68c2e83130a240c48247026613ec0c780e30cea13d20c7c24709f604cc0c7867504de3034123c27b026612a427d418f831e04cc0c480e3088a091c35282c104f6125a160c445091633b4314864d0c9e253420983211925063e502813309f60624071827b031e03ec1a089510182063e33a813309f610ec0c7827b0312038c16082ab11ce0e7c2b38341079a18ac31483f90a52131c06f821902720a821e6c3411a590e7e33a827b167d0b060c4818f04f610fc522418f826613ec0c480e3073e0aac15788e7058209ec31b818f06820f32160c18901c604cc15f839f05820154367439f826613ec0c480e3073e17a41a0827b079917a60c480e302660afc27d839f17d609ec62885e91b090e7e1cf86cf84f6291231cc63f1859181667c8a168bd318dc46289e1132513ee33a827b167913d607d8341167d12a65d08bd3092f202c3fb426f8ace09ba21fc63b17950e7e0c480e3026613d415fc289048d04ce09982bf0d9d04ce1cf82bf087e04cc4a0818912e601544d28637133e125c70c8996892f2224539898c890f013c254443f873e04cc15f897300aa18121cfcb0d057f0a2415f43118b260a9215fc497087e0c4409984fb086628540c482bf01c619d40608487073e09ec07d833f0ab613a452d86f712461d8c39287270c761bf436688b717e6231a1cfc3f3073e280407d84e9067d121e219848b090e19ba27dc311026628d40c481330622257c15f8675143213d44b8896b047a154c1e5863902961ba419d85ed1b4e25ba188c311092d0bd611c82f4892f18ec13d886c86230c4424b8132895b118432687ed09362162254c2a90f09125e303863b04f6374a19ac27b11810c460c482bf066a0c44060849710a50c466ef8a19062226544c58a7312e10c460278055047a25b43fd890f12d627dc0a583cb161e1c9c5888cd10dd20c4427d86cd095a12a454a85e8866b10fc099843704f62a441f983350916104c1d58672943324d402a893e895712ac43e44878c5219343278486912f110450a47f78c6e25ba2ccc63f133910fe0c48599087d125e060804f182e2f4411e8862887f038c21f844d0cea125c4778afe8f0b08c467e88b4887f19d4299849688530cfc07d439f87e610cc3288a0109d20cfc214848b0fed0afe09982bf04f63aca099c133011a09dc50c813313561e1447382ab05720624444843f12822574408892512e601543ee89a510ca263460a8897115217344098bdb017e13b41cf850f06660eb41d08e1f09720554271489785720aac64587210e461c9438a89df0dae198c3328a4d073a11dc3988aeb112e3a323c2ca190f09169e2dc85a70ea11e163c28133111210fc4d5897300aa269414a8d83055e38e439189df0cc6167431b8b13133d1e163c28a1982662c323c2c133128206244b989ab05620a54444804f087e257440889251d3a21946c182310f0a051c5ed84ed02da14bc74885ab0f92293433185b91a8916ae35587030b5603aa3c2c90d111110fe21f81330d9f09dc046443f82662224046826502662ffc099878511ce0ae44cb89ab03122504027854d0556257440889250626286421f8715182a105414c86cf150d1e16099808d04ee1e1260ac133186d1f9e0c087e68f0b04cc44481331282265c3c28bff92e62c360608864954f1aec3a983d68f0b15344d583130f0a39ba099c133140b19d413d8e08826704cc553827b143a306a214c3f308520cfc5028cbd17fe02bc22e865b1a22253431684ed060d2a9e5538b0c931318fc4c44aa7886616621e6c44107991fde1f98aa70fee3302606c0c11d692fce11e84e90ab6013c2a981b9030e2fca5ddc63f031d2ece0608846961b0a24586813303122ecc47382b90556303449a896b177621f2606c63b04f62f2e69f88c097672ecc5e5893512d621f413d8a910ada2eec157889d10b2293c0a84bcb8c6e18ec13d88c1118a202c3ee855b055e344a5d9c2bf185a0afc31b827b1182231440582111a7e2c86157888e963311ec5044b0d826609ec33a8a910fe62cf2548c80b148b18ec45e480b80aa18ec46347e784622c623eac0c110cd1e6e157828918a518e611e8acb161a27da2ccc6390b311bde31d88c0895703044224133895609ec31d81328de318fc45c46c3818221722ccc0c110b512ae14484ab0c7630b431d8c490c76062413d88c310da230469f847f0556223c4248e7d11cd11fe15785b508fd12ae14481890cea12ac299c27b167e2cf421b88ee895712ac29984f580aa18ec27a453392ea25b443e8971030216a411e889d04f622f456188db0a0321640138150895718ec25584f584f6231a255c055126a25d44b6887d0b521f9c45d44978cea384c02a8c0c890f0cac209441b8b9e) (ReplayFast.packedGroup 6 0x9bc15d8641003d04ae3e988190123195c6ab8ca10d120a841fe8b4b008b05dc316401f8dee1b0435d86a70d3e1af43b886b3095e007c32b86590cb624b44c88869135a26146d584370722124462d89a90b62198c3de87c90f861c2438187830046071414f80f3015a3384547853b0aa6266c4d18bf51289007e37b809105460a8407981c5008a007c0bd818b03d205c4382404b83c200040a582b104de038c1bf804b025501c605f8c74804707ac0f4802300b9012e00082ed05620aec320826f0296051c0a086f718de3a3437b869f0d821dc4257804a80d711f41cd840880971bdc0f0837f063e2be415182a1069e03cc0e2816b003e01162d38e9300961f1a00fc01f1d26293474b8668803f1ef43e480ad0e121a5c0f5802303d10006000804505f21c8c4ef80e1046e007c0008045058e0be439189df149a3a4c39286d7139a1c1c038826f0c8201ac1dac65702450b1e23e85b9188d01ae14a82b10542071420b8751076a1c74036806b058d105e492827b11650ed63a883b50e9508de02282f90e46278c02282f90e46277c0388001056209bc20b8237066b0cd4091843d04f629bc4c0443d94de22fa1dac7330d72393c02e81eb0b6a2bac6744237856209bc0008071008a0be439189df082e024437b801f149a3a4c15d82bd076a311c2dc8236876b09bc0008071008a0be439189df082e0ac437b801f149a3a4c23e83b4882f195c3318985132226a44d685b50fe6266a1dac2bd05760ac41378091046f001450b401f800201c40f0801f082a0ac413780e30c8208da00fc04505f21c8c038800103c20ac413780e3003e07944f1812b82460cd45378236803f011417c872313c60af415d826f00e2000402282f90e46277c38387250cca0ac41bf82a103c22be41a781d900260a8c36b8471003e022c04480fd0256217442d89c510c90d3e1bf843d05410116038800103c20ac413780e30462105c0228415046f0dfc15182a10166048c21e81731a6639a44644123919a039e13d89ac808b105c0008231040e08dc113807103c20a541378123008a039c1a781290601039e3e487c70d561de46438ddd04cd011614a82b107fe038c1bf86f715f20cd415182a11566046409280b1087a003400981d903b603140448105021a042c00c83e1014e0114073876b0da9048e1038295056211c423d837f0dee2be45598119024a048c19a82a301620a840f083ff01c603a436a89cd0cc616743448b4b043a165c0068013011203146ab810d00320f844f583b4866b0cd44c6412382461f2220bc00100e20af420b8b09069f3a4c1a7845b8b7219a221ecb4b0d11105e15e80010462081c11b807104de11dc23e834f0f921aac3848641003f11ec1bf82b10dee007a1bfc65715f1007e34f847d08ee11ec15880910542169c00f41ed8512220200fc1c503c203a4077801d03da007c562816b16961a2457c434f84620c7c114881105121f5a18fc925051221ca18ac98104870a2443f407180020ac41378071040e0aec17c8a430e461c9431989cd13be1b5c33189110b7216d41218315125a195c048431585f21c9436b8e4f14c61c8c4ef86630b6a16e45268e930e961ccc18f8a748487293474981e5012203bc202874b00420d3c63e407180020a54137807105f218d439187250c66277c36b86631222321c12180050325090e74982950562079404885a70e3a090c163407180020a541378239046e08c431a80710f921aac643819384862aca038c0710cc9048e35580e880e307945268e93052a0ac423e837f00e2048c09286330325079632b888d04ee23320c9c47d08f62934749809105420e0c3a881c50dea1e340748ad30da61b544e686310cc61afc20281930b6a07940b883150aad024648b809112590dfe1638ab3087a1c5a1bbc8a114de227a1a3c00718a50006000820705760d1c737827b0606223a1a3c2f90e4a27fc39189df14862a8c31886630a5e167405f8a75061e13e46ba803394ba29f41bf4001856200040038c5300660af40928129060239bc13780e90da61b5c3b3872505f208f41a384170c7a09ec19d88c5119a1e5446343478e020c0e13d8e7e860307343ba826684d33a4c68d8a1708fa16cc334409194de244a025c47708b500ce1378001000e314c14a800500662acc3ed87d3004e0d1a019c26f056200cc64386d5039a190437b403380661f24355804a806f3a441cc8a1680670004137800718a6006c00286c10ee21aec3a98033006e0be439286d7009709a407440379d2639bc158822704d203a436a89cd0c8231a438080371a36198c2ce8a5f1b3a2ff431f837e806f285c23e866480670014137847b039a1b543ba80e915d61b6426a80d309620ddc1ea401b800a08f417c87230e4a27344ef86d71d2620ac34c8ccc800f0a247374001856209bc000812501d22b4c36a86d70db614bc4e689df039a1c943da863305f22a8c33184050c120c3c27c8701004e006c5bd8d9c80030a541378001171a001400386351565001e01b80330fb61f4c4068ad30a5e152c4f48806800b325c5668cf880030a54158826f0c6a0b1c38c871b0e3a1d0402586c10002001400387db0fa602dc05f80270601012e629809105f229d452186310e461c941818e911702277c36b847d0cc603bc3a884f9009620ac2ab4091844e024407786d50db6)) (q (ReplayFast.packedGroup 6 0x1cac4ef8e930cca198c238847b08fa16744a7891710060aec1a382f9027e000c1c9c27711010d1e450885d07fe089c13b8881066b39d4001431f8c8a062c488814b08f6279c3e487c30f8e2824355875f0ef20eec643840109aa0e4c1a5809516450c0615583ff01c60c0419a813f028e0d1c0d7831f06ff191413b863316e10d1e19a8147027e0c041558b8307fe038c25b834706ee0c7e3db87ad0d5627344ef8e930cca20ac34c847100060c7a1bbcb830c8a2a8c318852f0aa2153c13b888510ee0d0461c80bf016e37b4185434787fe218c318868f133a0d1c2ff8483092232a21a3c99d04ee2a5c443895b00050cd618082ab14de0c0a18fc27710f23332181c63312fe09dc5c6887e8603190c53786890bf6352215ec00105620af446f823f18521ed43bc805980b21b6215ec2b100d600045378184853f1a2c34484bb16b5041e158829f057a0aac1598106857b048c035429f80d60a7c5b542bb949a08a467b8a16853f0ac4537420d8f6e1eb439589df1d2620ac34c8a170be233da056c2ab0159048e0008d0c80d7000447382b300d6048a0edc5eb1321048e137812280d7000447382b3056e0ad415881db04f60ac415a82b7056601ac15581079182052c23d8059141101ae537868b0d122e9c25d827b0bca0aac45c88b30fbe22fc424828910da01ac447820d118e08f411b8107184d08de436852f0aa6341c45b420d8fc217f42fc89c10112304c03085d3040101ae155828910da1f7c45988b90462083446385b100d508362fd81eb8c7a23120edc86511ce0aac0ed81e58bd626320edc8c912ba239c15584c900ba19ec0eb86630f861d7c0ec852f0a76151c4cf899709d235da0ecc23d0cc61f243e1875f15c632042d541d792ba204449281078b5e1684079c0051d22285a02ec9a50d161a245d384bb00b902b62d8823900d7198c50780238556198c3e1875f0f921c240a38e8d0d6a00dc0f5806b004500de0e5803680c70684617405d902617f42fc895b01122d7c01ec49100c62f02000c2b1000200f44a7814b07760c0201ec26f12ca195c1ff8a6f10aa195c0488b8b19c9001e2348a1a800309bc00082af000e195c4568869003f009c05f86ec800f000415782b104de01741588001003e0abc1758007108e00f418180ad10c900f61588001000e007c15180b105620bac01e80ad95461ed43bc826700b3129c345403d85620a8c01e810708d2370201ec1371b81001e15880ad041a18d415880010546099415080ad03a2075c5c58ca11aae007c15782eb000e08641a3800701c609944fd847b017e39b463a803d00f20e3c34480591a521e3a02cc0bf06120ffc02c8d7501e61d0c6118bbe81e710ec0b48a2b0aea180a02cc0bf05ce176402c82630c362e845bd8743061e30245df40ad8562000415182a1055e0bac07180ad111e03cc0bb847304f602cc454817b84ee21ac0638ad3176a14bc29f84211bda2292079cca1063d03364ff8b04815b0ac400082a301fa3284079801f055e0bac15d82bd019a0c7c3ed801302d6022404586bd0c6a22543ed8347165a1d6c3b280ad0d56393c00440cd99420a8415781d9063d007e00082af056209bc00f8657019a206c4c888ad10d2256c0e8810b053d007e00082af056209bc02e82b100020a8415183ff01c6007c0bd884910ba29bc05980b51a6609dc4b1837701620d3a0bdcca1055e09bc07181e505461c0420a80b30669012e31a8864803f0ac40008641055e09bc0254001856209bc000813f0296076c066805d056200040ed801f02f618cc11b43778a3e2ed21a7c6951526286a19acca1111e11cc18fc0bf0e9108de09f814b04de033411b8701019a083665081e5971625545c1807083b7007c00082ed0296051c0a0829504de076c31386570cb2196c40c89911b5618d455988cd041e0b1c3db87ad0e06277c0f286630b6216d44d4899b094a25142aa8e9e83b7007c319817b003e0004176814b028e0ac413782a1038a08344968991119a21a46ab8ca1058e1edc3d6870913be3a4c526812b0ea21ae401185b10b6a26a44cd8277111a02fc3b481db02ee11cc00c80c7094a1f044a242c78c8a14bc13b888d0aa22a242a58b64841b0ac40bd801f00020bb40a58147041a08de60b8a6f10b5083615882a301c6328410688bf016611cc752420d8562355c15081c514de245c460818b0f6e1eb438489df1d26293409587510d72008c2d885b51316261c13b888119e2076c0bb801908e6129406387c11271062e32286310a5e09dc4408851151230ea0bfc52f122a34ba0bdc635003d05c648987ff142d04ae23e845a803f00040a5813f056209bc00f80cd054603ac095888f01623992095c26f000204fc0a5801f019a0ac4320804a81d709ec73740cd8cae196432d8991115a21a46d580270922019c08b80b10945012e025805d915a21a45c58ca10945012e1bb8b8b0096216c6508ea480972e2c5378cf0803f0004176814b028e0504137804b003e038c0b8841505620ed40d581e107fe0a8c059812300ba16742d885b5019a09ec0488848819b23244d289971626387202ec2b1082a105c14a83ff03c204ac559820d0cc61f243e186ab0e121d7c0f581e9030205fc0bd806b00ba1adc3998697019a101468780ea82e30ed41588334803f012c00082ed0296051c0a0813f0562) (ReplayFast.packedGroup 6 0x192c32b88e880d7194c32a89a5130221940798b5e807315845a1401b929605c2000c26f0002006c47582ab056a0adc15988cd04f6076c4d6401b80d6000432a86530036041c091812905560ad415b8b3704ee00e432286310aa2153c442887910e61f5c55f888310ee02b436285d910d504a60918265020e181c00d818500d6194c00082b104de1f8c46b8d8b11be06bc0a5847b0eee30a446a87ad0f6a277c3bc866104ce226c2ce85a9094e04a4470868d15661b141018602830b041c00d80010562048c0c282ab056a0adc13b803906fe12dc1bb403987fe038c3d689df0cca11c401c8003032704fc5c640398f6e1c0c01c887910e608320c2c06b056209bc0918b8304ca041c00d865300020ffc07187e311ae06bc61487b70d561c0c42588d3030a0ba4175827710de0894001804912b6080c0c941858002006c08381af07fe038c0c28207148604fc001818e835f15440c7418580d6362c00088d111ae1f8c083801b18521edc3d6820d0e56277c08f82f90cc62994113884b0b3a2b6c4484123820e006c03586530caa189c09182ab056a0adc1598b37182622e445987df118602b4106888f0c8a1764297850a8247048c00d410780360004083818511ca262c15582b5056e0acc138831f118d0616083801b000206140d782b5056e0d1a0d7c1070002237c23d823f0eda30a20c2c01b00d6189c0008d0d05560acc460814b08f609c431889110c8a23143e187c70a5e17ec3af8779080213541a58b6b173222da083c01b00d6000415881d7020e06cc0c281ae8367194c32a86f91c1a330a0c2c86304ee221c25b8b8307fe038c248800312b61a3430086311339041e03582b10036194c32a8001030a0ad415b8107036618cc65841b3830a0aac08382771706190c31383ff01c60e441ef80ed108a2a8c3db87ad0e56277c67c8e930cca198c656884f0fa6215415d84710b3a346c423885f0346129422884dc834712ec33f81d881db0f7c0c282ab04ee2e0c1ff80e30922025433f81a304e6031c319887f000604fc07686630b3a1874310852f044e290a076c7c90f861cac35589ff05f203b40d986448347124432181fd0006256c0d18d4883fb18cc43f41078ca6195425b868d0bf6041c06d81fd0df238340f241fd896e1a342fd80f30c6221820f2c6310f1506160c28d8b01e6212a0ebc00103ae239415988c683af006c03580010562343415981d716d507664e0862083af194c32a8c13109203ce25b868d012a17ec01f8106812b0f7c248823680c710dc3a240238a6e38a40c08db50f11006e00d827b0046000447382ab03c9008e00d827b0562000403588e7056a0adc00d809500c607f426482ab0ca61954492881112ba2d7c4448391047a075c33181d901e61f242a38553133e1cac4cb894105f21b140118dfd115107f613d8b830ca619540718b5f111226941ef8865092208dc25d81fd183209ca10dc227046218842e988a883fb12ec47388650caa194c5af82ab15ae07f41638e930436198a163c6550ca62d7c432849107be2574408892505560ffc07187c90e560be409f84e708a235245b48c3d1382167401188a8846f1a3427185fd12b5086e2ce86550ca62d7c1ef895d1022249425d867f0c42270410988a90112169c045869e83fb089c11888a90ba607f2031c4c9012a006c00088e7056e0ad4155806b0ca61954158827b124a20444ae8b5f1112086c1c881d7046e03cc031899e846f000447382ab056a0adc035801b04f62494408895d012a2224158821b0caa194c5af8391046e2194248823d096e13240eb86630f921f1439586ab0d9a0be409f80f3058e17945f68610858f267c11e895d1022189c16b8be105aa2502079c2b5055608f433187c90e560be463786f305660adc29d80f2857b12dc3148273084e061c21a89410aa63a7a11bc6fb0dfa277c3928e931056181210dc4b71706194c32a8b5f134a1a342fd85fd020e2b0443281eb92b612444ee4107896e18a45368dd8812b09dc00dc00111ce0acc15b82b5055601ac32986551192304c45c87df0722006c460814b08f619943e487c70e561de417c84d5044e0f1c04a86bb0ea60a2443687d11a32231c1ea888f15e6174c461856d0c49006e03586530566195460983910fbe22cc45c82b7056a0aac15880e309920a244368107117e006c0a381eb046e086c749882b142d086e15a8c6f0de60bb415982b7055603ce07987c90e0616846138ae31cf2179c64a869283d7231c065879503d5006e43688b9003621b426483910fbe22e407188c7057e032c1ef88b70f2a23142a0833d0436198c2ce890d0fbe22cc45c8227047618941348e768437013c3e487c30e561cfc67c8aa706a9041e21b84b715161d14346852f019614642f288c7067e08f4577821b184d01ae000826f00d6041c47582ab056a0adc15988cd03b70af416381da857b09bc47582ab125a259440c80e30f6e1eb439589df1d26199423e82bb115a23ac155866508e20ffc15e82f9027e000c180c27711190af647588690556198c2ce866508e20ffc1138277066a2232083c06b00020ac408382bd05560ad415b8301068e1a2c25383b5129e245c401898b041a18cc0c543b582962c621a3c2ab0c0e0d1c18f87ad13be199423d863312f10c7e319831e868f181c15583ff01c6105418f87b70f5a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6162fd8206825300044d58129015a09ec15988ca825300044d589830562061400082b104f6232c3448005056623a4150821d0b2e179417582e90512222c11b89a70c0630145e98942800b00140c4812886c7173c24d8a4a831318cc0c4434784ee211219ec6890cde2e14181ccff060619b2072c0e50b550c0e2c6818a85af35cc1508d57016a165c10e8a0102ee07742b8818a8577165c10e8602848333fc368866c83130624158826f0d4609ec34481af10c9085e3d0860e835f19bc336858d1b75062613786a305621a2c34481af11ce0acc0c441af9ae60a842348cff0b2e062e1c782ba83132124337866d0b1a372a094c0050c6604a20bac175002a3652094c00502520004626412980023712083c001056623a4056841505620ffc4338091010b02fc6524005800a0acc1588085020e22fc42d812904de09ec4c08a3112f2052c181412984de2e0c35182d710b5041e0428005056209bc3518a6f05660adc15a829500020ffc0718107025206240d7813f0296062c3d68277139a271c52b41af856206241378b830c861a8c5378001171a09dc0d78845171a21e413786a3042e11c424d84890eee0aec43b8583067a21ac1a3864514861edc3d687b504821aac4e687791c9626f426843478a72150c4428e3d11050cf65c68a650a5e14e452c88751109085e5c6826f0d460ffc0718a570ce2085c532886b0ae2171c15d82ed897a0fdc17642178a72150c44288831caa170c2748d4f0575062613786a307fe212453788c102961f84303818908e2372c3bb88b703862994521888f044e02fc2e381fb016e07541c541c38a5e115c4da418994de23040a58b8d10da181c32180e30ce20cf40c48c13097a382c1fb8d4f08de040c4fd8427085a114c28e836306ca25543018175042e070a0c4c6071862171c0c4433d8c0e39542ed8189936629944474129856209bc3518189029604a20c4c2b1056a0adc1598107031209dc1378b830d4629bc14a800107fe0b9c071833d02ca0d1c52b434b93fe2a8a1a3c26f0d460ffc5378cff170a127a19ec2d7024a122425e83f714ae0bb6085846e824b190c092888705760cd41768a42866b221c321852f0a7e17bc5c7899d09d60c7e2ff8b9885db08c44538cab017e19c405b88a71d120e2a16bcc2119061a245c285f905770f0433b412994de04a44c54189918e292431888c4820f041c15d827b10ca09bc351827b14de26340c48d170e4a1b5c13b888917f625040a587290ef21bf439189cd188629bc13d898d0c0e09cc0c382d7071a12f470583f7150631da16bc8891c96257416b89970a8e0b540dc88a9009215c45af85831882333216bce551aaa2d7c338847115e2357a16ac547030206d215dc26f0d4637cc34584bd1b9a19b42c68c12820f09bc351810704f6269434584bd1aa619b2083c26f0d46231c6f9868b0bf212f46e68c12810b0014159829500020ffc07189831196041c32a8653197e09ec4d5808504ee222c15d8b8c858f12944cc408580020a5415988cb0caa194c65f83ff01c609dc04282bb827e052c52b820d90ce075e248898e810b000444589a704f626ac32a865305620ffc17380e3010a089c11888ab0dce075c15d8a3319a5076e56b827283af269c32a8653197e03cc43341078002001415981d7020e052c0ed82950566041c0a584c90002232c4c183ff05ce038c4d382771116021410682bb82ca128452b420d8002222c4d382b31196260c1588227046222ac05b888b017e1ee410680c715a614bc2a58a4f133108361398d3512c605d40fd8d4f0dcd081e31889a0820f00044c182b1020d076e5c68e8683b311c468141d7800200141598c4e830b260c083ca6f131d003e25e87f8800b001400080ad0562003c46e88e714de237c0a58b8d10de076c13b88ae801f00140078107030a25e40a5827704f621fc5c68980830b003c00080ad056207640c241af931a2e3444041858002263c0a5827b13562e347424107800202b4158810713060a846f98dcd0cde165c5b68cb0820f001400080ad056207640834171918205a631a898c824718d44604107801e00040568001131e232c15880e305420a8c4fd8185051208644458bfb128605a455d400f800202b41588a6f130633fc336866f0542164c08340058562000409180ad001e00144d3897f03b22392092c9a5110e15c472a88a70bde2cc2002c00105620834092827b0009049605688e90d161a2425e85f919fe2362002c001015a0ac41ff817103ae09bc132800113563a1c4b08815029600140928ab3040e02165218afb010904960928c990f82021629f854b128626846008998801f0ac40008123015a0ffc0d789a7118e25fc47282a10576190c6f98dcd1b8219bc2cb800f097a021215dc8c70c6a26920d7c2b1000202b410681af004a08de34485f90bf61a2c25e8abb1b9a19bc00c800e835f0ac400081af0419075e34586890cde33fc0eb420d815a260c46e8c8319fe19b45b685bf196106be1588001024602b40d781fd915e076e31a88e6835f000415883ff035e232c3458689190633fc25e85f91b96127a0d7c2b1035e07666b9868b0cde130c55a41d7897a17e40078085810a127a0d7c001030b18d44d54171931e04a6345868919fe12f42fc87ba824702b4537898312fe33fc3368c830b7e041e2408cb0815b) (ReplayFast.packedGroup 6 0x17417082df139e256c0b483eb096a1a140d1872313be198c332859d08e2026431041a385e238e4113821b18aa22a20b8c8650002269411e82f10e4627344ef86630b3a37bc6718bda80bb2e9c409860700ba194c5af809507be19fc10d82f10e46277c331859d0346187445485b5132e15646a140b38cf606ac32b87ef05b239b415180b3016a09cc70e8bb509de326a052c001131a052c17982d70e4501ae01b8001130212dc432867b102601ac16f89cf12b605a44d2823d05e21c8c4ef86630cca16742d884711152138c03080a5040105a6409895b13ba07ac2418b5f01f3194c1bb406b90ca260425b80f9102629bc035868d174e19ec329823d16be0bc424887230e4a277c37e8663057a16742d880dd15aa22a40338adb1532045a07cc2d901f100de01b8633006e190446440f98cae1a2a01bc037072103ce5378ba701e62a6a01bc0010fba05c40b4800107fe0b9c07180370c4e195432982050d021a0c11188c90fc2212460980f90cc6167410588c7166e0b0c461888f017e07f2111c00101c618d41ff82e7102621945af80f90cc6167410589a51bde28ec05f81fd1151082e1b583df13e6188207cc4910f9203e439583a705920bca102c0370ca61954313800107fe0b9c0718205117e23243f08849182612dc04a88c7166e0b0c461888f017e17640fe420582d2000407186350ca6195431383ff05ce21940358b5f0c0e28ec24888a9017e019c07c86630b3a37bc0feca2515b624540e0829281f31ef43e487150e560a6457482f2806f05a414a800105ce038c0fe8037117e232445987df11721f8442484b70d0e088c171895b023204e407c87b70f5a1cac4ef82f10cca08a423888c7194e32342fc836b067e274c60940f98c8a18c44628c8d19722e72032c3f71b2100de31a829505ce260425b868704460b8c08c813910ca204c4ad84b70d0e2044492895d052a00041cc814701f2089c1d8859d0b1a198c3de87c30e2a1d7c14b81c5040a00dc454820b0c06269411e888900ca02dc3d481971be9082e646863f133d03e61788ac30e421c8c385871513be0a5c74986650b0e11f450b80f9041609aa1d8c4b70d0e2194408892512ba00041d88665045211c44d28ca7191a17e41b5833f13a62d7a1d8c227102224944ae87bd0f861c543af8297038a081401b81fb11510e6600082f30e421c8c392871513be1b5c74986630cca0e7407c80e883fb29bc5b5898082d305a432b81fc82d305a40fe426792b612dc34389090b1a062c1d283af09c505a61338168872333144d542ed80021f72133c2db05ba000417688cb0fc2272c13382eb8fba2302133c8bf10921f844ad84b70d0e099c2f288c705d63a8a1bfc3df09c60ec410042ed8c6a0bb21bbc6870bf2062c1b5c491195d0bb616d82dd1356204c4e5800105da1f744c642ed9302219440984b712b61a1c2f28267134a39bc175c2390b620bc4391872713be1b343348ec10c21099e4ad89dd090607ac2fc8a3e82d305a446588bf000229bc34588c1094e052c505826684531a6474985f082d30004175814b02d218d44c0412b82563a4c114416994de05a2175c2f30e521de431a89ab130229bc345898d094e099a16bc9ab039a2632163c0bf0619039e13d88cc800b152c681400184de001400089af0d460ffc15882eb058e23ac18082d705da039a180c2a907b90bb6137800505d6264400089af02960b5c176830106cb2e344d485c90ba2266c456854b16610bb61378005000226bc351866c85d70014137800105d326bc518886885af09bc00288cd056623ac00089af0d460ac41ff82d7058f35cc726810519fe0b1c33642d784de001446682b311d600044d78eab10d10b1e5c48daa856b29442ea8a5c815b35cc07e8d57015908de5e1866d0912354a002c2b1000a09bc351833c844b14ec2a3899f1c7a265a103c5390aa2153c2a1888510ee220c71e886a833b12c41cc8c4a8313155429f854b18fe0672094cbdb1d1219c452b82ed1509041e29789b51c7626ca056c2d71bd502763d08e98810b0f4454a8a5509a900160028085000218cc4d54085800a00040838c48800b000400282eb05d20ac41ff82e701c6260c09480850cae195432980ad095232fc15a82b70566219c46580671d0e09dc0c4820701390876297854b09ea2662103c2eb000202b415986570952219c74386270ca6195465f81db0f6e1aac3d986cd0f6a1de43d689cd07fe0ac417482b5056e232c0c4898f072224a44b088150bca06144d38c0b0aa2184c306894307a2167435e8a251332167c4de839483b7191454485510a96250c16389a6813b263c1ff868d012e129c26187b50ef213442698471078e295c0b3809d01422d8c10089a70756348c4a1836b03b607e20c4c277017e194c32a8cbf0722195c40b80e3099212dc0798491134e295c2a8895b0c8a1edc3d986ab0e061b34112804f15b2250c30a84350b3a39cc3dc81cf16510216000808510cd025e3228a890c6214bc2a5894313422e5c4cc408582520014158800113061a242f2868b0986129c537898f102e0bac17483ff05ce038c0c4820704ee222c6028551128619143da87b30ef21b34268860d08e2167404284a914ae2a640b380970401021630385e5054202142cb821d1156180c74c86ef1331081e0008cc483130ac40008689134e)) (q (ReplayFast.packedGroup 6 0x1a8c3378471000226340d7814b03cb0bcc0d9c7290ef206b660e84d0834708dc6018363190619b414484890b7e1be41e080190c7e1e2c184879482d309bc0168a3102d2219413d807d84de1a8c518818500fa218c1ff8849051221140b8885f016631644298ebb10c106164238dcd1d5d05c65778ead12a101f61378a3104f60a2403e416984de00b45188aa30f5a273413786a31ade100a081c5611539010e47785610bf614ac2938419179d00e606587950aee17ec01c8aad153e35044e186270332272c55282e2805b00b413d804281e700046d640b38b5a0c92021c04310ce00b400088cb0166263c0798103134e30444a1863f1342159c3208ba51305040e0798043005a219c05988cb020604ae0958ba1179904ae0d583ff05ce038c55d88ef0ac217ec3ca844d1c02106407c868d0c4e194c4e4852715ae32fc10f8ddb04c20fbc37381fe820700b402181031742371a081c26f00860b2c01680f30356219c059898f029600041ff80e31286040c47780f90899040e0278867119626840c88541020608c4738410393ae0bba079c043005a0a2444540b3919602cc5e680db9116232c1ff80e3151612dc031852f0676036c4cc863f13422f4c28c89431c021a1c02783130c52194c59d8cbf018e1244079813f1389033646580cb1b7d02ce40b80e304fa2f32021c02d04f6010a052c641109101f6065879512a1010e021807d00021904175407d808601f40d5802d00020ffc0528641118e1b2439189df01661b7406688c2816710540d640a5882a06ac0658795035901a632b86870d1617f44e5895b00d1010e03e802d07fe038c021885b014a21240d5864300c6032c06d8863012e217c11e88e70b522b0a021c07d005a010c08180b3000204ac46388c1047a1a44178412b835600041768917129e262c6f4898905e2144c39187250e4e277c37e873f0d9a20ac34c8e930e961cdc182812b17a624e2095c04f0aa62fcc747835282070bb44bc40b38356000417381030fba02cc47785610bf6088407c8e010832189c329868d0a4e2b5c3dd89c9043e376c13085d31651040e0d5865701f202ce00080b305d503e647785610bf6364c11040b385da2622021c07d035600b400083ff0166010c45f897f047a0bc439189df0dba18fc4bd897d019b2bbc7564043805a01f41ff81ab01c6018c06d8043151614bc25b8437000209bc066823d05e21c8c39389df0d9a20ac34c8e930cca1b7464284711186246c4e284dd070604fc4ad83c70c7e1e6410185f50dd103361ff81ab01c6018c06d833b151614bc25b84370002231c4ca859917a6146449f8687009e0c4c31480cd084e2714063813f01e72f241a940db95de3ab419f40b38356038c06580630f2a22fc31f897c814b0bb442e407d805a09ec016807d082a0a24356407d805a01f41218001014a1f740f640a5805a2a2c1448887014a1c8c4ef86dd127a1b82052c00105e604fc4e2809988e22e0204bc65714de2a2c21b84b700c60b7416d868700861464211407d8c86038c18a82ed03da032c03140718e2a0a5a035c5cb0ade187202ec635109100de4f28662805b00dc132802d10ce26ac743805d199d01a61bb848313b901962418b67197d017600083ff01c601744c7814b012a0bcc4d3872513fe061404b405d896e205c04a89a701e60b7c16c89cf12b6000c0f5848301f232fa016c03700ba18cc1768001005a09dc4bc8393012a262c0328645151218c4297838110a10196402885d1006253c48b80010f6e1eb439589df05e60bc467c8e390282089c11588a104d2261c2e6820115b633c40308e0d16c100b600083ff01c6019442d884f0fa6215455184b70f6e1eb439589df05e60bc409f8141028e089c0958229108e218c13b8845045609a442f85cd04220dfc0fd8201005a258c034809b018a01f45b3801501b634cc0ef406580020ffc071806b013202cc16f82d900ca0254407895b00e20334001407183560b6416f82e1139e256c001803d08e2120c0c583350f5d019616c82df05c202944e7895b00ca00f432a865304ee2afa032c4b70d0e0b6416f82e1139e256c01e80710316180c1fb80651a9e2d0408182c680e3165c2ca862d07f209b40bc8070807b0e1401e40ed84ee221a059c4b700020ffc0718b8314de1a3432b80b3019a000c09f8c7b0c62256c300899c819b11c424886650366101c3e440b394de194c25b868d174e2e0c059860312b609dc55f8aaf110e138c59b851b110502ce30082770c62221204cc27712fe21fc04ac23d0aa20f0a035c00107fe038c03582df012a02640598801139e256c0f589dd09060ddc3298cb0816702cc008803f0016004c0218d4d085610b421a86290fea0ddc544813f13b502ce16f89cf12b60fac0f589dd09ca11c4241843506ee194c706866507821be43e1874313fe2a2204cc099014b09dc3ec409985be273c4ad89dd08e2120c1bb86530d02199455787c3019a270a04ac2d905be12dc3428801139e256c1f5827710fe000c23886650f921f0c39589ff05e21914113852f0c4501ae5c18ba700d61a3404a868b0bf617e437c8e0d07820792035cba717060ffc25b84bb00d60264344829f0bf2057401e8cb08133194c0768cb080d7195c3f78ca10122074c038405d806e219433d800107fe038c052806b082a02cc0b8867b1026) (ReplayFast.packedGroup 6 0x26344d2823902960f2c17b87270e521b343bc89271616265c2388b390c2a2f6c2978d1c8073025c4d5827b012e26ac01c88670512371c4d3888b1196000406d898f182218fc4a18bd31341025e0168e7b04f600b415588e7055e00e404b80cd01f23a04073885d0256216a073c00103d6039c730817083d7398c0b8c02d055e29dc44f812b88f608a207cc02d0556239c3cd8e7a819b025c01c802d0556239c73d8289055e314c06680f917a6254207cc0f90002398c0738e6081f300b4157800114ee229c073c23d0dbd025e01c802d0556239c0718e7b055e0ffc7408097173e00b415588e701ce190475340eb88e23722073c02d055e090a066c0eb0256039c06680f910b9033601682af03d60332095c02d05120aac15783ff1d02314c095885b10a605c4069804f044504ae7408c5302560ffc01380bf016e3a9c3a180d30c7e013c471879704471f94451412b87fe227c44c863f01a6013c47187971c6e2a1a075c02d055e0ffc071809701ce033473380eb01f300044318c1110a503ae01380bf01d5039e3cd802c819b00b40008a77114e304444c4039819a26ac13d8039019a26ac01680e71116232c07c812b10cd03e644580f91196219c73889830482263a07cc657119603e46e140cd805a39ec13d802d0556239c01c80cd044611ec01682ab11ce0abc7408243173e08a475342438c82227a111ce6714ed033601680e71cf60aac47382af00722e8462980cd044607ae01380bf1cc603ae0f58bc6819b00b41578a7703d6226201cc02d01ce00e44d5827b019900e601682e7055e0aac4738e7b01d600e2120c23101e7034c0a580f28453034c3ae84028447217442981eb8296242c575403980722eec74040e7851239ec4d5402d84de00b40f5888d044626bc35180e7000202544d4863315ba2614114899102960d94179872513fe21a45448945184219c45ec8bf8845309bc01682e9044709bc01681eb111a08a4111899a8453039c137802d125a259440c80010a9619143db87ad0e56277c17982f119f2050411582688447088c1a4802d04de000407381eb111a02544d482ed132215bc14d4223805a09bc00080e703d6223404a89a910d224b44b2881907fe251454487b70f5a1cac4ef82f305e233e471c8141044e08ac4568269017e266c2e680b715b633643b441eb84ee00b41378ae101cd007e00f88ac81cf00b413789ad04f609bc0168229135e1a8c073899103d626a4111888d17f625140a5800105e626b407188cd0c7e19044d189851c36159c1a0843b1336301c4568869079a18ac5fb8aab0b8e3a243384229805a09bc00080e70fba2642111c26f005a2c7a073c02d04de088c4c289ad0c82039a111c02d04de26b413d802d04de26b4545852f05122234137802d119a07ac4d68223128a3aec59f4223805a09bc4d4823d125a259440c8001009e21a451889af0d921c8c39289df0dae1bf434c882b1d2606e4398818d1d1a2baa0f5c26f005a26b413d826f005a233400082231322052c17689af0d460a24516888d115a08c417787250dfa19044c28ba1128a013c45a886903d6266a111c02d0a65087e2298b58843735fc015420b8112272c6b04103820623bc02185fb083209b434642058b52311a0dec56111de010c2fd80f9037a38047038ddb09de062a031c4b700c62a2c28c8de2840712dc6cb8a6e8367273c14f416982d212dc1198a6f082a0b7451f84810cdd05a62e78e9a824b141c6b6800d1d7102ce008800b002635341c7402d82d202cc0008c171c8a219413d8001182e3914432802d1092049417987290ef2181c137885d182e1a8c1ff866f19fe11c424f8b0b08ba214c6cc8bd3173d049660b80011c8e2124431826f005a1a8c144863f0c82218407c885a816705a40598203005a09bc35180010cde19b467f8489024a025413b81b2824b19bc244833d05c20c0c34384c50cda33fc0c585bf01da081440781ab02960492101c02d04de1a8c000866f0cda33fc24482030416150c32287b70e560bc41798239029637da105c26f0d4618d412088c6840b1eec2df898a84071cd42e186351b9502ce0168169040602ca068c5710a8e06ac40889250cba038c338859d0b8e18340be818b08aa39b4074812901a22602101c26f0d4619bc3368cff08e212240c583030b7e171c34384a704f626344d288a90296283457a40b382d202ca0fec3ff01c6078431f899f0ad607f42ef858f0c8216345cc898083fb0e941d58373089e0db20f6cdbb0c82260431f899f09de15ac18f41e5829609bc3518b0b0a8a11c459c8b26835f19044c041ad8ce2397428540b3805a09bc35181a30cde19b467f8471091216740d781e5051202cc0f681b3047a151c0fe8df70296345c39387290d9a1de430685e5035907f611e84f704de1a8c0f085df0b1a37cc343813d094e13141018bd303fa2c52101c93903fb052c5068d16836711c413786a311022afc58d814b0b1a06cc57a41ed89ee231c655893f0bbe18fc2c6858f133a37cc34380571b1902ce27b800103da31740fe8bfb016637da0fec59d11020bd458d41ed9316221c655814b009e1e1445341e584de1a8c337848908e233fc3368001051207ac4c38773029616340f241eb84de1a8c337848919fe19b45d485c31b961eec00c86f907822afc5fd86410e862fac65841af84de))) (q (q (ReplayFast.packedGroup 6 0x8fc17b89d9185100f613780390d4600f4014407d990619b424485bf019a0aa45ae406991ca0aa4453400f84de00e4351800f05b20cf2031c635020e1912007c02900ba09bc01c8029001e052c02cca310245003e014800f004e18d46e8400f807209bc3518029007a09bc01c86a300520004303805905ee1c944ff86350c8a2dac4d9854f001e395445b81c31825016611c80418c6a223a01ec635118e2f546414039805200b400083ff01c600e432b86550ca612a401e8cbf10ce33141328e87008204fc0a581d7015101061328e870caa194c65f862718f6269c2e98adb044e28a40ed403d805a00e432b802907fe038c155803f1b16018c13b886f007a04fc0a580030922237a01ec02d055600e432b84a90052362c031827710de08fc61487b70e5600fc00082f718f6089c47285d315b500e60168039007a219c01fc2ab109500f601c886700522a8c3da8779007a0b6401f805910b900fe01682af108e0b64151827714f6038c264803f005200b455187b705b20abc4238277108a00044318c7b0aa208f4072872b18c21ecc36687ad139a1c0c42a87d3109e16ac3e08853008201a442f85a91b9208b430a847d08ee33aa034c2d916fe02c41a785e50c0617cc3064041828208f40168e8d19021cb430a865f0b5216bc677403f85b22e2c53786890bf6069a01ec03f109100e601c806911d220544948961005a01041328029000200f44c7814b04ee222c63d89a7043a0196319814b15a619143db86ab15d6000439582f70456393c63087b50ef21eac38a8c7b04de035c0328cc70236317c23c84d307aa1d5c3aa869718e20e52032c6450f5a273462087b70d562bac3da87790d821aec3b88753033900f601c8069005a0104254802900020ffc071807d111600f463d813f015211c401485511a0500f640b89a7036601ec0ae825707d602a401e806480fb09dc0204069805a00e401482ab00d2237c01682ab047e078a034c02d055600e40148041047e191413b886f0f5a27341ff80e300d204fc4e3800280d300a401680390556010400083ff01c609dc4378c7b11ca01a446e802d0556000463d88e5047e19143db872b05ee08ac3558e4f18c21eb451789cd11ae2bac56988d509f623842b784f480d312dc5958a6f046617f417088d3169e05740014041807200a40208cc480c700b41558d0c808300b41558d0d005100fe31a8028807300e40148063017e009c05b8c75007e010469986350fc1018e03e802d14ee052c014806305b201a2031c02d016e02fc03180290c8600041ff82e701c60a8404b81770526099423980c702f636b415782311d0d01f6016802904ee01a631a8b21119500e601c8069004e02fc05b8c75005200b401f80411a6601f2034c02d00d200a432183ff05ce038c05f80b718ea021404b82d90525025e1508d5702ee3652042c02d005229bc16c807d8c6a02b2031c06319a500e601c84910906062c03e810f0bd101f6016803900fa00a4319809680fb120c248818b096e1a1c2cb8e30807300a401c802d010a01f2056ce81055e232a04bc983055e227a042ca6f05b202140f086351d01021653782db096e1a1c48483ff00d2256c4e5826709c6329c1f0818b0b2a02fc199850f02fe19143d689cd080a38dc15789430626266201cc02d007200a403ec27716d501a6008800b0026205c031c2af0e9100e625b890900d208cc008800b0026205c1c782af17561d22014c029015a09bc01c86a3005a19b42ce866f1b9a025c00088e712460aa45168a270b8e0614422886310be215c60b823d0a8e117417b87f10d0d00a6056826f00721a8c042866f1b9a0ffc071833d05b60b64014806300fa127c1c6845f08c62804152817703ba28b442e80ad012e2114424886310b608f4079407d8cda19bc6e682bf15de120475085c70315018e5e980631742127c22e8d98805309bc01c86a3010a0cf4056866d0cde373404b83ff05ce038c014807d093e113422e845f0c921a1c50085050c2e14542be407d807209bc3518085067a0b6403e402985b20b6c336866f1b9a10540318165093e0e3422e84631a9e0a9405981771396077451681f503e60fb4014406382d2018c10140ad807209bc351802d0cde12240c1866d08e2373404b8001015a239c1548b1b1bee052c066823d05ee1ca43bc84d1094e0c0c34340cd99562ef42df88a6815b00e413786a30cde12243368dcd0316043c188408590ca025c444826f00721a8c016800107fe28c411b898d134a052c11e8c1105ee250439187250e4e1ca451786d70d9a1de47278e4b019a260432088c9015a239c15488a9044a02143fe8237134a318c0688996815b0b6405640cd84de00e4016865d0d46025c1ff80e3019a239c1548129115103367378039001e09bc518898d0296025c44486a3046e2694000823d05ee1c8c51789cd019a062c4e38c3110f6265a066c49b1caa2ce44188996812f0a2443281ab0cf623240d78039012e2ec4454409784de00e40168a31131a1a8c11b89a5029606ac33d88c9012e0004154823911ce0bdc00787250dae30cc06681fd03da04ca066c5731aaa06b204bc26f00721a8c01683ff01c6025c47382a91152219413b8a31119206bc05b8813017e31d47448671150a0fdc25e8b41043d025e13b88650072250413786a300020ffc51881a31cde) (ReplayFast.packedGroup 6 0x63a16bcb79031d0b565fe818e85972f4c0c742c990ea063a163cba3031d0b165aa818e85872da40c742c1864e063a15fcac7031d0af650e818e833f067c0c741998332063a15dc523031d065e0cb818e834306840c742a78682063a14fc601031d0a762ff818e853717dc0c7429589e2063a0cdc19b031d09f628c818e84d3156c0c742678aca063a12bc55f031d090e2b5818e8483144c2bf423f8ace063a11bc55d031d08be2b1818e845b144c30142298a5a063a112c527031d088e294818e843f14940c7421d8bf6063a103c521031d080e28b818e83fb13bc0c741f389d2063a0f6c513068907ae289833e83cb15640c741e38ac2063a03cc0130022002c3c880010fd201e41428812836706040d9407f800201fa0eec5bd0c39076e647877a83b30e9c1df41d78ef6004c64740798c6a01e20dbc04f036d02062a1861280ff05443bd40798fc2020403f80790026002c0088279058209d43d180011af6288a0d6c0c10026002c008877a833b00640ef40b1816204b206cc0d90be9001e32b86890d16001c5a582a0800f005400382a2831f21840c7819d118a0a140d641c38b6224ba070c2ad01c106ce5f48bd6835b18d44cf41a78f861e0c45d419d84ea06720d1c54b03062c1a0cec8ff10c2030405d896f000220ea0c7c18f017620ea0c7c8ff000203044b7418b853227bc33141898b7a172c37c418594e2335a047c7030e560bc40da81bb023e083c0474183945e2b7a0bfc9df0ccd00160028905018223dc23d862f120e198431886330f8623fc47c89ff15121914478854b0aa20d0447e8b511201001648280c111ee11ec00285551a0500162ce890511e200142d488fd0dde18c447f4005920223c42ce80c111ee241400288fd0ade02dc53e8d78800b11ec002417b89d22b9a096c4690dfd00be01783ad067103c632088bc815f03c4057812c82e305a4449416f8b6e07bc1cd850282d717ec6cd41698b8e395a094c4e9143a102c316412388320d0a06bc6351161034e04f836c819721342df8e528073240401c88f10aea192401c88f1087609ec02f40399ab6240401c88fd0ada0d246be8d67025100e613d803911f2034c6ae40399c4e0d24480803911ee048c4838901051221c420a8e27104e22c406588fb1afa213405b87a302d226e4238847b01ae24120b4c313009e15343ad87650ec218fc3e586ab0d9623fc5758be5019e0d5c1a9856109e2132c19d803b0a4a0b1433e41239c4e209c480828910e2013c2a680cb11f622c402988f70626048c4dc87610c7e1b2c47f83530ac20cec110412388e211ec64189048197240406588f9086e09ec09140cb82d223dc06588fd04f6034a0b4c27b12021104091c1231161032e48080cb112e23da065c28907fe2404065834904f622c448c8956826709ec45840d39c4e209c458831301a62a1c027828910e104ae187825882531e8c276816c824723bc4ab411b8cae0a8415d868880b3052c02c410f87d2188a083c2a712c634ca07fce27104d03ee02a89770002210a07cc565159103ce339866f0c9e2a12077c433068503b61c2838d0bbd039e3c1887a81cb10cc68840db870a0e342f140d78ce619bc3278b9281a308d416a40cd8aca2a82064c5b509fd02ce47e8893030221c2056c65319f502a611c85b11571025e13b8009000233d2042c8590ae22d1c336407d8e4a1cfc1aa40698b8a37e2032c0d310b5018e2d4896c805319044b44009805209ec004402d83363782004c009005a211202cc3cb16e63352029cd47007310cc4778428805b00a4004800101c621644248b9f086619242b480fa80530024432401f8c4e3452004c00100120a24060887c801f03044b840099c2a00061378009005a000447582ab135e1a8c1804001801209bc434800904de007c1378009001e26bc01c8277111a0b2c01480010462014c4c8814b13ee31ec39289a913fe30843198a8915ba26144a28bd917f219ba029c26f0012003c51889ae807300241378ae10051003e1378009001e00b2014c26f001226b401486a30512060c01c827b04de00244c8888d13520004608894501c6233431f8641134626142b3834108760f34263862b13f62aac6ea8bf6807330843378db70cd900a6004826f005a26bc007c2af003d0026016800f0012248c13780390d4600a45168eb1182e00044318c7b00830d1c02e403d840201840444021898203fa004c03d001e09bc01c86a30cba00a41ff80e31462002409f814b072638842a881d9015100261378039005a28c401e800f005200040208c7b010a0e4c0c7805904ee081c32287ab0f6e1eb43da87150e561aac4e68a2f0ef20bdc3ac822f1c961f5c439887904de1a8c2b8800101d203bc62080970316175c24488830ce207942ce84fd0042014c4f686af02420324004831902de0a7202cc27710d501061378039005a28c401e8265001e1a8c0148e2100fa23944908959101a03b4034818900c900f61378039005228c401e814b024500f6014800f007a00e402c86070082018c3da877918d6392c00087b70e560bdc11786ab190e1d643d68a2f139a09bc351857118f602fc05b80e901de025c31a81070f4a05ac6098c690bae1224338859d11862c9c27e831b0a21025e635826f0d46160c2e389bd14a50166137803900b200a2020c001005a0104042c2a90472)) (q (ReplayFast.packedGroup 6 0x5e121895d0c62005a00dc3e702c60fba00bc24312ba005c4a9801b12b212d42a184b88037090c4ae8d1f002e254c00d89310942251c1898075005601bc1ef821d00e501d6121844312b901ce23b8e010466113a00dc02b07ca01bc187801a805701cc015801712a6090c4ae84a1128e0ee41db862f00362594498821d0a920c4c75b8c2480e7005c4a9824312ba12844a383b9076e14bc117893106260d44037873d139a18bc13f8c25080225942ce8471043a12a431083b10d1900ae00b84a1061e01bc015822f00620cda037c08112c212844a3847b140e1112015c01704862574250806f066200ac0398435088501ce121895d06e20a9c221406f848625741d584ba803708bc121895d06fa0dec1ba807500e601bc31786330c6a259400d88b9043a0a9c1928e01064e113c1d683db01a6376a00bc1f3002e24c41a48879096e25640f2816c8977187410e8d1e82db12840b644b7848625742aa83b9076e2a243da87b30dd61b341a88ce707870c3c1dec59d0a1d0d2600b84a103e6095c0b64017869221e42508947002e20bc00083c28693090c4ae8d1f06fa01bc03a807306ea0dec121895d002e20bc25b801b054e06ac2508947000223cc11b808112c20ef41db8349059225642a886450f6a1ecc3bc86cd088a182c21a84770b3a10946d283f70646113a25bc2430c66257200bc24312ba110c121895d0c5e18d44b280171171090e2508947050a0a2c121432b87e602b40f9832a896b02044b083bd076e16a42a1860a8943030442a427f86fa0dec1ba807500e601bc317863304fe2592051c4a301461282215c4630ce50f0e14088f281030204318808112ba09ec378427f88ee006a040c37d06f60dd403a807300de02044ae863504fe251c0608cac84ff22e413a8279048723cc000882e810312dc4b2808112620df41bd837500ea01cc0378c8308e2090c4a381bd12b20f0c651828511e6000413f882e87870ee41db8db2837b0a2432581bd03c609ec1a1822084870df41bd837500ea01cc03784991959020625a88f308560ef41db83c30a5e08bc121823712b221e44a98081097331e43d043c3878612de25a826f11e50f0e25a88f30786251c000882f06fa0dec1ba807500e601bc05d8cac87872594215864b06fa0dec1ba807500e601bc3198635003622e415383410785110e319894a885712d4479895d047e0a2c324882f088610aa25ac4b5050a257225ac6350b110246229866e800f024400341bd820606f2054c2af01510d362a2834c836f15040db406b87b601aa259c4531691059e2648166893b132424e444d899211320b2c4c902c912c626484c487df13941f744af89be0fba254c4e307dd128e27083ee894313741f7449f89ce0fba0b0c16107dd058e0b183ee82ab05541f7415782ae0fba0acc15907dd124e25983ee8907120c1f7448189020fba217c42f07dd10e621c83ee886b10d41f74447888e0fba248c4db07dd0f861f083ee87d70fac1f743e787ce0fba1f2c3e507dd123e26c83ee891b12e41f7448b89760fba23cc4b507dd11de25b83ee87bf0f7c1f7446989220fba231c48f07dd0f661ec83ee88b712341f7415d82ba0fba22bc49307dd115626b83ee88a7122c1f74437886e0fba220c44107dd057e0af83ee810308f4040444f80320f0437c871e888b11ec363443d888a0fba215c001128d10a66b5897081df0c640778648868b0d14110442387b60d3a210c2ab0e2510661538d2c882f291c0dc40f9852a065c07c43ef9c4a20dc1f7898d10ba18d446080c112d6000413a88fa881706840bc43399ac60c440eb8338881307cc28544078df628bc714432b9a9e0caa202c1e503e60e521fec21d0d110fbe1f786c312d6000414288fa87eb0a541fa83cc87f306ac00443f19a562bda062ce8901890fbe712883687db087434343dd852a18b21eac21d04ce0f4634486870c3e37c409e839b042a0eb417143cf879e00ea13fc1f3057a09a46eb844b04fe0a4468e82ec879b00540e9802719bd082e1f9862c8017002c105403d801600f21e1c00b1c210ca600583288493002c124433980160ce2125c00b04950eee0058c74876b002c510430780160c1a186c00b06190e2600583888717002c1c5430b80160c2a1d8c00b13e50eb600589ce8737002c4e543998016270217ec00b1531075e0058966835b002c1f84089801602220c7c213034901e60f982690a19018e0318970802722c442482fd118d00463bd87b1000203043c8400b835a004c008800b00f2075a043c513010d05ae0b5818e82f705ec0c741078a26041a094c129031d046e289811a819b03340c740f981f2063a056c0ad031d0e56564818e824b144c09240438086063a016c02d031d0ad615a818e8207040c0c741bd837a063a1c9c51312a10e3e5db818e8703368c0c7437f8d4a063a1bbce19031d0dce48c818e802f005c0c7436b93fa063a1b2c513156d0d8e530818e86ab2dd40c743539922063a1a7cc3d031d0d265bb818e868b2a740c743419bda063a0d4c5130351015e02b818e842308440c7433f8a26349a19cca37031d0cd65cc818e844308840c74327953e063a192cbd9031d0c7e5dc818e86372c4c0c7431993f2063a18aca49031d0c46552818e86031e540c742f591de063a177cb51031d0bb6555818e85d725240c742e98dde) (ReplayFast.packedGroup 6 0x22f43198a8912d224d415f81a102a104be022849b091236a43f641218fda3a2c0a841158f5a1bec11e8be310662a24089c28b12e5023e13789f0802f005c047410d802e3a32085c01718dd007600b801c81bb005c69240ab802e285a050c0170705022e00b874680ef005c03b4087802e1aea03ac19b06d501ce2a78876808b011465a864f0c4e01cc1428d551266143c1d4867280e732d44f880550c9e19344818bdd1162175431f82d4808b27c465a805504ea09ec4814027817600ac0108073016e02fc3d180bb07fe022c03a8121120a356405b80bf0f4602ec413802710e2022c03a83ff02422414022808712020284481827b0156037408680d503aa034c0fd40d5804e0064519806701a9037601380dd021600641d983a5022e04b4254410b870e075427985910b1a05e40ba843703f20184129819f00ae02241df848d095d03760fb80d5986a042408b40ab90e20ffc08a846917ba07542798a6b03fe07e40bc88fd0b221634113818703522b94478805702e902861ff85510c8a000c07587ac810f02ec05b80bf0f46048443886070072240c00280870ba617045ee40878c0e00e448180b7017e1e8c01380bb01420e640b68086814334c451940878106181c01c8903004e07fc0ea819d03e202aa03ac045011621c405b80bf0f4602ec1ff811100ea021c30380391206001454280dd03fd021e0408169025d01d60888045011621c405b80bf0f4605540ae8089039e29ac0fc88fd044e0e641d882fd120203542a38627052a1a2448089070c7e17b4458860d04f61e8463c8902808b022c05b80bf0f4602ec03a88f907ee021c089811102160114249815502ba11bc0448627039e03541cc81f8808b042c088811307ee0e341c28827026a193c237813102ce028402281f8826b04fc4388905000a11ec48180390c0e020412c86610bba0c3c3e384ed0a1a191c5a6408780ea022c05b80bf0f4602ec1ff8087024204be6ac89048243009c744812e810f21c405b80bf0f46009c05d8483025e021c30380390006240a043c8f90926120c1fb838d070a02dc05f87a30242189c2768295010e11bc2ee81be825f197452b412191f202dc05f87a30926120c1fb8385004e02ec0018903013209ec21b8117116212bc030863f08320efa06ac11102aa057404481cf0e1d01d603a827b01a903ce232877c81ab1904458409988d611b431640818222080404081fe811702dc05f87a307fe167404c88f901160e1406a80f311fa04845ef8904824316a401c807481e71e8c1ff8cd706660ca417486311205035608a846108be01140ff408b8b3a02dc05f87a3021a03cc480808b120a16a447e8cd70242035406983a9003103ce05b80bf0f4616741ff8871004e02ec30380391206062c06ec6070072240c01381cf03aa0674519839903e202ac07980048157055400140998b3a21c405b80bf0f46009c05d8099120200e44818293015607040b981cf03aa06745198067073203741398135025e045c0f8c49b000a11a20e0c59d004e062e0ff811102db0454001410d89da0a5404384f316520062055c0b7017e1e8c01380bb07ee02ac0b68627052a021c0fd81ff0732043408a84bf08dd05b61fb862d0c9e11840028003022205541cc820081570fdc2768a7d19ae02ac31640998b3a21c405b80bf0f46181c04589050b5223f42768cd7013204541d482010666034c194801912060014241409989da026465b80d589da009c0908c3501a6042406a409999ae29f4055809902432e44519409989da009c61a809901a6035600c8b171652020408b40d3970e075410981ff00c2098a055c629070a119c199835d06ce109204cc46d0211022e05b80bf0f463a240794081986a028404040758c66240a039c02100e30a24481827701ad014631880f8804302ec01580b7017e000413787b1108601d400b80210b3a02ec00080bf016e1ec4013882504de210c3e782ab00de207c039826504f620fc3188663052a06843e487c3170e05e439587030f0607140e78c6500e20ac415b82730c6620d46a78ac114e2067404588390ba61a9c2a5883d0d621bcc5938d09047a014462240718556198c03887bc80e7207c155859d1086208c1498073013234ec386409990460acc3e7863f052a05e40c3826b0c82005c15982ab03162b0c09080ab047608ac06a406f80020a2441f8277024d008605d8001017e02dc3d88027104a09bc421802101a621040378251107a089c13b81c1104629f46b28ac280df000405d80bf016e1ec4137884301a6210403780990525034e7448a4a8133000405d83ff107e207c0108227017e02dc3d88027104a0aac06982f9027e026400140d38002009c41282ab07fe1c8c4ef8665122218c423882950342000c0bc80a102aa02060e7808880df008405f80b7017600043d8826f108609ec03780759082192c744866e80df000401388251046207c137884300e601bc0ff407385560acc0e2817302ee01ca037c82303e2019c0308e0d00de05e431f829480df06a40cf826306220222010c0bb000202fc05b87b1004e20941ff826f108607ec1008adb038a05cc0e781d502ee044408a819d1c1a00f401083f70ce22104155806f103e000c41f827b10460acc039c2970e2a1c8431f86c9107a078c1ca406f80020a2413b8b6b107d00ae41080011125)))) (q (q (q (ReplayFast.packedGroup 6 0x32ec177821d00660d0c70081a9063500ce00381f3094a00cc2de87ed0caa0ce2019c21d05de07943c98032807b32ec01b889d0462001c2028187007a24d42aa804f082e191201ec0070c0e18cc6074007806e22744b6803d12e6021400388f71c4620cc06a80978356025a069c3ed062212c2003c03d000e32ec4b9407d8c5e25ca003c08500fa00f44b9800712da00dc44e80d304b603560d1887c81a708744b6889d0cba068c43e826705ae376c2f1863506a622f2042c03d12e6001c4ba807d1976192c64183ed0cda11740fb4081855a198a03ec297007b388c4198639000e09ec45e803d174200a201ec00705ea190c14288f700aa25dc14481e3068a067c43e896d006e22740de847f12e9001e01e8973048600f44b9896d006e22744b885ad0472001c46d807d10660fe443e81810a8e02044ba80930306021408a8934810301f4419803d00aa25dc4b983f910fa25b44b88547006e22740c0800711b60aa411c85ad0ff6243c0408085126a336c37d8707145e07a40f7816f0a06071c18b80d3090e051c0a080dc81a725b401e8973000e236c1598c2c810b00dc44e843d04f60dfc4e888bc8103151c0c082a9047216b40a58d170fce1c843918727069a012402387150e0e28bc36681e902de140c74c81c90396071c680831d0bca1cbc6f9808b010e0ac407a829880fb00f4089400780aa25dc32b897312e200dc44e82390b5a01f443e8e231066216413d88bd000e0abc4ba8c83033a0cf4244814b05620b7418182f7069a27443438935059612c2003c03712e2195c44e823901020ac4003811b0596070468b834d1269020660386c880fb0fe41438832807b33d413a803d11b625c44b68543006e22742d6842904ee21f407387a10c1a17946cd8cba807b25b44b8803d00fa02043178977059e33d2040c037113a0a0443e81810102038401a87c2810325d4317897713e228440cd80810b1a28f445e4081806e22740cd835518b20a0443e407d807a25b44b88037113a23dc711883304de02044d888bd010a1f0c070807d12e90216073827710f9020601b889d0e4a039c04b887c80fb27c40ce403d9c4625c44b68543006e2274419803d04a5018e13a88bc807b0aa43884037806e167401e808512e900f612c827500fa25cc01b859d0a02236c47b829b10b200f410881f304d602fc174817b016e143c100815110fa0ccc0698081025e0e1406a403d90b20a6c12c807d12e600dc2ce8063197604c418883fd07320b7c01e4131806e167447b829b04b2018c28088db00fa25cc13b8cbb05aa24d410e81dd199221f44b685a30b66216415586550ca602ec3f68b6315121edc3d7872b08e204fc00183df0262059a16ac21d045e108c1e886550ca61fb20c9c19309510a6e03e82978c6225ca09fc47111b60aac63287fb121e20cc0018c6719f204fc05582f305f211d415c822702ba05544bb86210bfa022213fc2b71995096612c88bc84d707cc17488f50a1d096613f807d806e167428088db0c86096414288f700aa25dc508828912ea21f4155827b117a0acc31f821103c60bd410e8301051625b430e833b033e0d7c41983c7126a1d8c2a6804f00f90946128864884b300dc2ce86cf12ee28444ba80630c720b52128c63f03c5019e23b8424806f019c4b9803712ee0154121403780ce25cc01b8243850a23da01bc03700ce28444ba8251117a09ac4b882430a02096446d426b8a02236c12888bd056600dc0338973142225d415586630f921cac31f82f103c6087475442518426019e01b850111b609ac4ba806701ee23dc15586630f921cac14b897104a218d445e86310c5e09dc4bb887d0d920a6c15883550fd90a5e14b887d006e18bc4bb8631043a0d8a14bc50111b609ac4ba80f711ee0aac33187c313fe190c0d5863104223324322406799ea00dc033825104d625d428088db04ea0a5a128c5510a8614e443e817b12d9019e13589750a02236c128852f05fa00dc100806710b109464b8826b12ea00dc28088db04a20bf431283a704010bf64b88255052f23dc1558b3484a309444b6831b16f614f4191893484a3190c27b8549199224d41288b1c84d700dc042c66d095a19ca01bc03712ea176c2e380850fd900de28088db006e17342ec85c512e21fb41358973052e22f413a88f704ee21f42a8829b8556198c3e4872b04de08f43648977184e0ac432a8c2a852f09ac13fc63512e509ae01b85cd12e209ec45e826b051221f2135c50111b60a1447b8259847a2b0a01bc03711ee0964131c28512e5096601b825381ee23da115c2a70b0100de28088db055600dc4b886630f921cac4b6822b042622f415986c904870024123422b966e25c20f8c385071a177201bc037117a07c4109c27b12e507c60f8862f12ee18c410e86331c0225a201bc1f10a02236c31a8973050a23dc02a89770caa00dc23c863f07d900de4b9828511ee0acc155803702960a2c41940858c9e02120fdc3990c4105660ac8163011107de2e78c568337192c3378cff033507c62e985c10fd9077634683ad0d0e08cc5b186550fd9070623b868a837f092c31141a98b7a172c3f6419f887a10dc1a1419d896619ba0cdc4810fd9062e4b485e5066905ce14d81dc82db2dbc5b5816988ee08ca09ac2af0b622ac2097c135025e25d209ac471055619943e189ff0c6a) (ReplayFast.packedGroup 6 0x27344ea87ad09fa2a242ce8155103d014612c8a7f106618c43198835004220f43178843043a055c066881f005a19143db87ad0e56277c03a816900a2366c70082b1075a20946fd874d16c600aa03ac65d06de2442028c4770d19008631988350c5e210c03a882d02ae0084253847700a2210454083cb08f634f426787bf078620e2028c62f108618cc41a802108ee055c318864b013a18b420f8253034207343d840218c5e210c016805105620b3c41380951082192c322881d0042054204ac0510c5e210c16c8825059e209c15582b1012a09dc40f40518c5e210c3468277103e01d441685e500a209645448b451bcd014631788430c620a7c3198835005a064c15d827504e6209c560841d0d16014434580a30cae11c441282ab0f5d064e31788430c620a7414f8277103e18cc41a802d0d1618a432b864b0caa10b441288411bf62b041f0819304b309d441341938556064c23887ae84ab054440e41578c62055a129c275104e00b413982b100421912124c237159d01d603a81cd801a35c203ac6310c6620d4153862f108601d441c82bf03e608dc0d083350f62368433f8d0a80eb18c403a8157852a35c2062c47b0b5216ea03ac633106a031421a8431106618bc421802d00ea1ec404e884108f616a45cd409d8c96342a03ac633106a18c4317884304ee207c153802d002a09d40d08827045208f432285e50f6601d4366802b013a1832062c6310c5e210c319883504ee207c153802d05d61ec40e48275068206841148827046e179411e883900ea00ac04e84b90c1902763d881c90b3a16a4420864b0ce2082c062407581ce0272028c64b108100b631988350c62190c016883d0a86307c2a78b53107100b631988350c5e210c318821d005a0a9c41685490aaa20e403a881e805b18bc421863105de00b441c854b103d008640e87b70f5a1ecc39586cd00a220944e680c1106600840e68840804303044198c4105ce0084647826f1086195c32187cf1052092441e823905ee05141298b3902ae100c26686150c2214bc2f28381183d094e7458e488493320c33c8e4880a31edc395881d04de210c1738a7f1066008464782a90e9a0bc440f823900a220f2123c5cd0055082630a82090c1503de1f280f684871254525422b83fa16fc2c6822904560892108c2110055025e04b82bc842f03ec02a89b6842b193433c42138002385a106c0190df20f0418441cb872a0c0410e81cb1742299c313812f0d121a1c1af831101a6044c31182fb0732085406d8e5105c507de0d58319027e377a0eec0011071072e1ca862702b9072614a830c838f20d40008968838716c40e18a030cd10706461893b05662c3a0dbc009103d06a60d48463041906a665f845710ad066e2d8860c81ef03dc1f7418b85de0d6c03c416f84aa00aa06ec4071cb5016606e805882cf013c2a28b95079e0d5a011c231004505862fe8623042a1a22098c5f9026208ca0aec311043a187c0eb83d082ab0c4410e826707aa092430f411582aa04520abc5391011054622b866e82631a2409e84b0805700ac4478635026100ae13a802a828f011433741418cae0ff209fc1e301de0d12098c8a9050a00ae09880e300562ecc44e402987e600a2098ce41104104be21e837e82430f1c10b411b80aa2c02089c45d0961019e21783f300cd03de0b0815701110016002884c81eb18bc43440dd9cb21e9a06ac1811c522bf40db40a98c860a2c4db80fa810b16d4334403788a619aa014c477086e1092003c0850c6202140198007006e02a442c80d501ee0374014815f01760a0443e80030cae044a014c037000e00cc04280a901aa00a44ba8971113a16c407a40f792ea25c444e85b108d2120c09088db055a038401487c90e5603dc47b8429084204bc61388bd10fa179403a40dd81ba044e4bb862f010900a64b881f30a5e15442a7887d126a05ec28683ab0bc2163403a83350051037600380a910b203540f98085006625c401b8113126a08dc06e855110fa0b140bd850d075617842c682c90d0e0d6c1ac848b093e04560ae808881bb001c0898935046e021405480d512ea00cc4b88037113a16c40f980dd11ee10a415786330316309a089c085006625c42a78007015203544ba8037113a16c406e80f591ee0abc59a40d5808a0672054c859006e22740198971010a035443e80a912ea154411a80dd11ee0abc64f841281bb03dc04240a98152001c0228cff01b902a600380a912ea03c60228da881530214019897101aa21f401b889d000e02a4078828311ed03c6042803312e200dc44e80d510fa0abc317897706aa0ac404a40a98b62154411a81f31066191405487b311ee1b3430a860d0796179449a8237066a25a413a80f0805300a445e40d581aa021206ec7ed18da216206ac27719e902164b9808501aa0b2c4b4821301e10356019897104c623dc0038973042601541448085057a025c134828b106621f44bb8037085222f449a83730aa60f2c09182c71b821c9c4fb4097833e10f41b9408584260d9203ec50907421872019c07d117a09ec4b98631006501f631f8032807b11e41f64033848e001c01e817b035201f44bb82ef043a025c70088f700660d0a03ec03d051201f201ec0e3000e00f44b9828504f623dc45e80fb043a02140d48e010051021618d8006807b21f4003803d11ee)) (q (ReplayFast.packedGroup 6 0x2c3e187831c52010e40e80530ada106a019c2af0011002e2ce82890c0e0a1401c8001103e00cc012802901a6008c23d802f001600dc02185350cd208c402987c90b9616f4395801105e2195425e8b2e80871674123853500a500ce014802f0c0e0a1401c863d038d00be144802f0cae0fb40b581e300160c040918648805f087430382850072008c012802901a6002c32188e705ea113408180431c020a241808123040e002411980a700ea0042014c27b0182181c14280390c8629fc1fc8393027d009613d8675004a002c0de8a13072500963038285007200cc0008cdc801700946a3828b050a002c303803907b600bc325802317420294008803318da019a012c28b00160f6c1f48607050a00e40128d8b073600a2017c607050a00e46a3828b01a615d4144800904f6192405380930c7e062a014cb7d0d121a2c00885fd09820222005c28b0512181c14280390046351c01780d30012002c24b864311ce06dc014872313be244400340a78c8606dc02985b501021f2439580299c720acc13d8092801700a46a382850cae0e6c00583fd0d1604ec09b80a70512041c05440a78cae00a41cd83fd00161a2c26181ed0aea05840048d47050a0a4422581f9142a0dc410d8368805f002401485750c960584044864908960a145548d47005e189414481f8805f192c1888607050a00e4321859d0b92173c029801109821a2c1708093178a0a240db40298aea351c0118607050a00e4533844b0876029406e80e50052192c06d85cf00220404161833f06da00bc0538c6d02c9040630382850072008c533843b014a112c01480db0b9e00442ba864b1a8e039406e825d0c321a1c2328101068a3414103827b0395040619f836d024a341206dca11005300a400440d3908200044ba40299a8e299c225828501ca014c21d80230c0e00e4144803304f600040498841103e16d401482310302009455e8657069e036c06940e594ce112c6a3828501ca0d3c13d80a881cb17242ce80dd14ce181c1428039089615d46a380230066062c000833f10820dbc1b6847b02850376533809f0586112c6a3827b050a02a631f8092804702a40114037905a000449a4023804600dc145800905120a1413d80dd01260944323819f0c7e088206ec607050a00e432181b7046204fc2208a150e76060406e85b5009e1a7201bc03705160a2430382850072210400080071b7a04fa01bc28b0c0e0a1401c864b005a00040ce4023851600241448607050a00e443b882d04620004003813f088209ec50a88b7127606440c08abd004616744a1864b006d02a621e8a66814b0e343298130801f003c443401180320042013c4f303aa166a004c2850012001c013884d0012001c0138009000e0004145881c812722c445e800110450166321811a80a707744b64029800206ac13282b30556244431f87c915e60c0417a821d03c61cac416835f1c86188a004c2851ab6002432180a8801309ec004401187821be4008400981820e4c13d8053001201e420782bc8013361c052802900a6190c1458a7f0012039411e81f70632024c47380c30cae09cc1dd810100b2214a072c289027e3612057c23d0409014e01480a50c8601fc0608849017a2074004827311ce190442d805307e610cc072886308320c3c1958093038101fe03f80bd1b1d01fe06180b900fd02963ea83ff14222a34641824f0909019e000881c805300a414b8007018209ec052402984b60a5c00380c104fa09ec01481eb00ce216a014c4410c92216c014847707e60d841f780af084d09f612d8297000e110432480c1051609ec42d802904fa11dc1f9868d084e04e405c80de84e7195c1394297852e0a14000884d050a009a14cc31308b10a5e1458285004e20720eec1dd11f90986326826084b7190c1458217050a096c47b8285025d096e1428d5a82cf0c4c0b341fb85562132054c0550151078612d850a81db0784076402b83f600aa139c3f50055098e1e6802a84c336bc01540db83c2036a0abc157005502ce0f080b282030404015406980d200aa12dca71005509660f08c9c84ab0ed4015406180c200aa0fac1f50055073e0e7802a848b091401541d583aa00aa129c1e10bc1093e2e3802a84871714015420183c2178a0ffc1e10bbd074e0e9802a83f3078413041d183fe00aa0e6c5d9005506ce100802a8327170401541858ba600aa0b4c15d134a25c4142890100020a2c41e415d82ba3a52024c049196505764b880010dca2402007c00f10c5055e2798b86801f0a0448080bb107a0004007415583a200aa0a8c1f9005504be013884c80cb019440e40cd830a00aa056c24f09a5028e04e8285107d02760938095804236e203ec235089100b601689f104a900b6016862f107d00b603e802b050a209c13788431422320c2e3802c80fb0a14413826f13e201f4048883280fb01f441e8095105a10f40978aed0c9220e42bd881f18b22fba04ac0950139025e13d8096813b01f441e8839051206cc40f4095828e03c4016407d80fa0e7c337407d88c600b45d78678805b1204016407583ca01462e5807c805b118c6fd40218c5e18c4319802d108620d4010883d043a01444208e01012a20b403a883307e602b46fd85cf0485025610e8e010c9608bc192815d0b9e37ea03ac62f1086192c3188d6f06ee20e418989b90ec2) (ReplayFast.packedGroup 6 0x4ce22e849d02d9029e05389f1028606540cf816b02ca05340eb8089026619bc336845d0b7e1be410683c10032072410f822904ce0692099c5cf07c61882053c0a7042a002c099862f16bd04ce2e781a10ce5043e117810e820b000405c40b580c20052013c671017e06845ee8185004e06c2059c1d304c604141524023826a050401140318062357203cc62d016a0a8a02fc1fd030a067c01cc22901820d0a018c27b0512002401888fd016604cc01c80ff10e2002400580850b5a0fc4478823f00be01e414a81b080f3088c10f81870bca0344495807c80bf00e407f8009001602142d683f111e204cc02f403182660ffc1348409006201e202fc2a700bd00c601883ab066607cc134800900160dfc1ad821f0b1a051c12941b180ea35a2099c63f0265051e022814719fe03c405f8bdc822f092c1904015822e00520d4c4690029018603080148223044400a415b82b600520d3c4990029068624d8014820b041400a40fd81fa0052011c68f0045067e3438022833b1a2c01141958d12008a0c8c68d0045062e2458022830b0a74011417d85b6008a0b9c2dd004505ae169802282cb0b440114161897a008a0afc4c30045055e14f802282a70b34011414d859e008a0a5c5fd0045050e10e802282830b64011413f8caa008a09dc653004504d632b80228263170c11540e9801603a2094c54f164901f62a3807c81ef111c07b40978512025a092c1f30491048e0f28172820f1934083411b8016381208ac00b1c0504360058d52818f0cbc063410b81360762083c5c31c59040e23c8022820320fc005883c81f70eac12940c188ee008a05dc2e7002a030405d81dc818303044b640f988f60ab427b8941018e362207ac23103061c8c69b407b934a01ec01183eb00561894120821c81df0aac48840e988f600544d582151b762f0a072c8390a8e20f206ec1530029036e10c859a81b30ab447340c79bbe002c4a0854d132d00ce019850c8187120c00a40bf8912005205cc04d000d02de0698904811f023c053c64f00a5023e10a800b011e354c2158b5e811f023c3178022811f192c337808f0902029a055c871000221f2053c65d0351029608a8014812300dc478408f8b7e292c043c45700290216118825912010016481800510e1017602e887080ff09d403240678516019a03bc74f00eb02fc00a406d816e0052033c643050a06dc43840658c6a21b202ec0010955014e6368014807b00f4011404b88b60052023c2350b62011a011c04b00a6008c483405982be0052029c04d12ee0004581404b9606038c0258217120d0136060801480970a144d640478aa62d5a021c0bb0029007e2d681810f6e1eb43818a2f01a206c42d2817d01b2065200ac01f10ca017400a4041855e021200ac01f10ca18c400a403f80da01346224015803e21940208065002a211413b80f916dd005601f8065052a0054020801f10ca2a8c3d689df109a010c02388670ca218b44dd8a40808f007c4328aa30f6e1cac71c82b1028203d2021c84b123e011c03a886700960ae4599884910d216d40d0840510bd00fe03282950082007c0298859109a019c4228043052606840ab817903a600fc433877f19060162033c27701f2247201fc84b007e019a032c05310b201fc42640479096247c03a82b105720c54434404180a62164426807f109a218c0208047003e219409a8aa2808f219c42688630082011c425865100a6216405e881d003e219403b823915461edc355872b010e052c17b80e90562031c03284731091021e32880530339011e00f886515461edc39582a91362011c1a3884880ef0a540298859011e082a020c01f10ca0104426801f10c6014c42c81ab00ee030c05e80b900fe0a4c0e481d3081501de00f88650c5e2134425804703f6014c3e68858808f08f400f88650aa22a8c3d986cd0f5a28bc3db87030e56014c42c87d31a721c4c1788c6510920ae415b8279103a345c67c810d021601dc043872d0de61e643a98c45009e011c4298397058217d442f83790b0a0c7427e4067803e2194551826f10d218d442487ad13be2ccc2ce87b70e563194108821d10be346c04882f10476029403382e1075a0fac01540a5803e219455187ad13be1994599839d0f6e1cac13f8d4b19590246427801f10ca2a8c13788690f5a277c3328b33073a1edc3958c650fa60ac415b80671a9605340554075846201d439282f080eb007c1a5886480a7014c00f886500bb09d402e405380a62132033c21d07fa0d54346865510ae122c0c283df0055012e00f804a80b3007c07a886480a7000440e8043803e219413c805c803f0a2c13d8043108a002c431801f10be151c1c98059103a014c42c831910a600241428235030221345f186fb0dfa1e8449380670306219a033c64b0121014e029881c803f0e4c02c881d003e2164029c00100a5007e13480ef059201e400f812880b3190c434805500a70a1442640438c860a44146881d07f22132019c30f1b9d00be2d481a70db900a6729884c804709d45b7400b8c0e190c0058285007201544348607050a00e400580230c86030407d4025850a00e2011c00b0c0e0a3c02c803880170a2c0148007050a181c01c8023004a00a4069803308f60004004800b005e19a42da8042805f0a143038039004a00a406980330512000440f802f0012))) (q (q (ReplayFast.packedGroup 6 0x33fc2c681fe802f021c00b4019816202d200bc0170502005c13a804b198a012c00b807f009600640158275002d00ae05d8017010200d40c881e3002e02ec015858a810300ac0a6816b03a6058c04086310b160fac0a181d7027102060a6803581822daa015c1810b6a00d43e187a1010201f42f2802b032a04d40f3402b8b6a060401a87c30102054c0a68d0c8033012c00c807f002d00660258017018e09d400b801900560644071815905fe05bc2c540e3829614c40ab402b8316095407e4019802e054c0b581d3002e0b9c0268061002605740ec83eb0056006409440c7817616a402580c70176152c00b80fd044e09540c5864503222fc43d940c78096031c05d854b01c62c1c05d85a9002e074c0b18153009a03ac00140c7818e005c0218275104503f602c82fe81ab04ec0c28194818f18d4025408f82a6023c0ac82ff02fa04ca025c04d002e012c03dc27500df0a14464404b8096005c02c8007050a2224021883f00de006e00d81ae80df02ec4d585b503022504063804f0626035414c850303761e1c11382350dd626941ab8143078e04e432080c11301012e02680170096002413a88c88097005c02c8009035e030400d806f134a05bc17f81d307d601ec02584a88037030402c843500360fbc25181d307b2030c0ce80d782762d7a037c009111202ec2a389ab0b52181c0248017000e06bc060841500b22504027829900de0bfc0ce8191044e0954122813f0276179411681b902322d7c0c681a902ce12a439f812080df181c00b806f00b202ec0b581d304aa018406b80b500da04240f881b281af151c2d481ca80df054c07e40498012385a00bc04d0092001c00b804300dd034e31988f88093012413b80168093035c064402d80ce222200bc043002e017440f40178092010c05d8193002e068c082802c8093012404389048093010c05d80170326209c069804d0c0e001c3188143009223c4117863311f210d4060838e81cb1a843d640498b6a18c42a58181009e0c4c281863302fe1e243c3878108fa1c0c375830500920d5c39b875707ad034e04289010a96060401a87a1033618c4322801f8c6a007a00bc0430192021c00b804d01a5005e021801703aa02e200bc0430192064c05c80bb0002039400b402d805a21020c9c043032604bc05c800107fe18d40108092825f04bc05c4193808602e40648001001220fa02fc13b00bd03260188902802f0abc0c08231002e1e2406440178e56005c17c410f845e043c6ed809e8313054c150417d831609520b9c153032905560e982fe828f074c0ce408793e2021c33741398952012c3104133826a067207ec08f01fa0954044815b05fd04b60ad8088817702ec461812d0c6a265a05dc0bb04ea23f2096c0bb050a23f2094c05900da12a4096801481fb04d40b980fc811f04d40be808e81fb03f4151409f8286074c0d0809e822f03040ce40f7809e04a47198a8881bf087c0af8342813f050c0ca408f82aa0a82041c4111b3d012e00c862f028d00f60008006803307241d7801902be18a409f813b01bd0066061813907ca0ebc2ce8471011e00640df8983196225ec0c9813311f20abc33487c30f06012c08b887f15a200f2025c083031603dc02581c6803304e41f283af0b7a15bc0c4820d00320f04311830706d20db422a8447013e06440e981bc82730ebc0db85bd0392030c0c4801907820c2c06f81bf1961037e1e0820d018210942168439032204e40de814d01bd06fe3198146836f07241d781bf036e051c0af863312f506fe0a383af03ba14bc1e28549065e050c0d081bf10ed07760a381dd075e07ac0e4815f0c6624da0f5c13f02762eb20eec04b0b3a072e238817f800e0c4c51c415f8182067a01ec08f075e08042c685910b3a11c40cf819501820ac40bf8723007a38e447c41478266012c005897300860752099c275007a0b9c0058607026618d400941338c7e232201ec14703d6099c0e483af02be09d409981cb08c200f20e5c6f9041a00641e0830d0451057e0af81eb04ce07242c8805f032a09b4099415f83920ebc04783e5039608bc311816f03ba080413a814702be0c7a0eec22f03b907ae0e483af03d616f40f98147031d07ae0e481eb0c4612441f582ff028e074a0f5c1c9075e023c0b782fb040216440a3819483bb0ebc0e481f30b7a063c061862f022907260e482750b1a0ebc00580c316be077460941c9808607220f1c631028507262c683af0391077631f862f0285076631f814283ab002c30381010002240a0e9c16b02ca02220e5c57907ca287a0dfc267033e0654247813d037d063e0d0803d031d072606181bc838301d41c541bd80222f720dbc13f02761dca0a3c2750c0e0b9c31d80128267029c0a1813302be0e8c31181a1032a067c0b2845d091e06940a3849c8343189c09f813b031f083410f415f8286075c0c7816b052a06540c8821f027e04ec0af820d06860f6c1d7861c8267050c0c380a7001614bc0f28133074605bc0eb816b032a064409a815f03422dac06c41a1844e11c45b589ab132e22242da818102fe1bec0da4133801604cc09f813b16be05b631a8c128267080c11781e50a5e050c10c80a7001606540cf815302ca11740d280190b36064c0a3849d026605b406cc0d9135504ce003800b08e204cc4d589971b1225020a3c40d07b9) (ReplayFast.packedGroup 6 0x2d40a3404180f60104038807f00aa018405680bb060e083409f83fa803f0a1c009862f0502020404e807f00aa0eac013804704a606141c0801e808f02240528081013a01fc02a83ab00c206f409f80c307f6011c03a8388808f020403f819700e5009e03f814300d2009c1f28063013e063a01bc07f030a04ec02d8036803301640c5801904aa074c07e403781b6017a013c02700fe050c02881a0804f01fc0a180de8027009c00980450cde029c6ff4027802601344b98027005b084c4814027809a004c4b989ab08f60a04444804b004e00b44a08037008e269201bc07f028601a410f80510686068402e819f02c202e2016c04d002625cc140804b1356009c01680d90bd500be038807f066a01ec0c280fb00a900b6026807f026a054c0c48079043201aa013c013111201344b988c900fe012401689a5005e250402785530796009c3e487c30f8a1f1c355873f0d9a1de40678acb06ae0c3c05782090c8200da013c3cb0aa6013c23d807f004d00be009804d12e601fc038802f00f5012e009808c808f011c2d88d80805f16740958054804f1aa4057830f11d9004e0098043009a009631a80928027004c022866f014e33fc017401385ce013403f8635117a232c01380250026154432287ad13be012c45b80f7061e02bc354404b809a22f446585510c8a1eb44ef807b0b3a1aa2006c04d00fe167405780a30366003418382fb0096035437c40bd866a01e2044c157011100a60538028801b013403f803b071a0e1421f833303660744006824503bd02260cc808880bf017c038802a817701fc176407382f202640fa8014801f2e3c0078b8f00e5005e0838016806700cc00b40b9822a005a059c1e1002d02be1de8016812f025c00b40ad824a005a053c0f1002d0116022801680a3014400b40a384d6005a04fc123002d027612b801681130dac00b408182f6005a03fc1f3002d01f615a801680f70ba400b4071846e005a035c2bf002d01a60f2801680cf033400b406584d2005a031c06b002d0186034801680bb142c00b405b8486005a02ac50d002d012e19680168083073400b403b8a1e005a01bc30500761cdc0a4876f015900b61088016804f0a04436402591620a0c411401d80aa032200bc0170c5e005c02a80c900f618ec00bc017004a00b405d8027003a00dc31a854b0c8a1eb42d482e5009a018a01bc01d009618d4012c037004a00240138017008202ea02bc13f01ad01060628bfe806f009400489a5003a09d4033816f006e0bfc06e815b011200246178111039e054201bc1d300c205bc0048c2f006e054408d8177027e18fc0a180f3033d00de0b781b300c204440aa4027804a0074013827500120e42013c01d004a009c4f8866f19fe098413a802f817e05b2013c9f1004a0024013402b83fa0614112402784c237fc3374025804a009c05d802d0a8e19144df887a804f0134012802b017600b42a38181004e00740c1879f008200dc47382ad005d00ae05c802b003a010c0168025046a02ec2d6818101460fc414289408057009c01583ff06321e745f389aa80570074003802b050a26aa015c01d005a009411a80bb0a8e181c0c081ab004e005c4f8866d0cde33fc01580ed08e207fc0ca819f02d612c41658131030e04740da4025804a007431a804b85ce09d40094025803a0094025801d004e002c05d8017005a2ffc0a1803711ce197400580d90b6a060407480f90cce08bc08787c9044e075c12f824d0e1207bc0b5809f00b606441ed8137035a18741d780148097009c00e804b014e0092025c9ab0016269a016c01d04ea00b41408064806b054c09a8173006a17940cd822705fe03740964037826a05ca013c6310176007402b8027009609d401b4057803a181c13a863f00cd012e00e802585ce00944d2403798b201ba016c01d004f0a04016401f80da070200ec01f0086007402680070002027200ec01d019204140d5828919e500860008020803f01c400ec01d00ba29a400ec01d017600dc02b8027003e0414025401f8a9608d407386310b5a19143d0801f0c19009e01b8105003a015c03e863113e2009c0b883f707ba06c203ec0d300af03240828037803a02ec03e8181006e152c4f886450cda16740724037803a00dc4f8866f0cda02fc0d3810d02d100de02680ff002e007403e80bb000e27d430389f1002e02ec3378cff0cda00ac0ff858f008620fc04a8037104606540cf8c59027a015c089407d80fa010c04a407d8012010c149404b93e2240433780cb0cd9007600e81050095007600e8a7f017a0072033c8c90016231a020c5e5028601f40b4401d8082007413c881e803b012c00380170176007403f854b0c8a1eb44ef81a301de010c0408824803b01040258007002e02ec03f801d04f20402020c04b0176005c03380af0176001c00b807f008223242a581a30c8a09c41558081115d010623d80b3046206042da8041055e2b0c3e4872b0e1234dc0f482b1038a031c0d188e6818f04d415040b38092010c0934067800e002c0338169003a0a2c05b404b8096005a057c86d0c6a2222040c135016601b403a81da80ff010c05b401d847a151c00e85a90092191417287ac803b06042d68547055e11ec0c180f5008202bc0e186fb0f9205141e480d103761c24107801d03dd012e0188004806b055c0ca402b8cda)) (q (ReplayFast.packedGroup 4 0x1c0c2a8807f104e04bc0278085033603841e985e5119e061c01c8022802b0134001862f04ea001405b802702d2001c0108071009a000c13b800d0aa201fc32287ad0f66277c366812f01c20214467819b028204d42f280bc800b000c13b8275009a001c010800480272a243d689df0f6e1c0c395855105e22e344158e930d32047c04580a10dc61bd401f814e801b02ac40f4003800601344b9802d0086000c00980170502013403f801f003600340d4805716be061402f80d502be05d40b281a4801b004c00b800d00b2009c02680190182114424f810b0162005200cc07f0026005c00f8059000612a400c8057074a0e8401d401b8026005c001801b1191007e02c813f0206030c0ce84a903a6026c04c80148033005c0098003033e0674254818503a60f845af4017811a000e00980030c5e021a007c1850056086400b400d809a01fc09a8153022e01e2001ccc500860134009862f003e0094026802702ba00bc00786450f5a1ecc4ef86cd0006038401a8d0c80070134013800f0c8a1eb44ef805900fe023c01b800d0082000c00c4041818606a404180668033016400c84a90216005404c806707422afa006c06d011e0164026800d00821ce4001404180da01da017c027008200bc5b5404180e2016403f80410166026409f81030186) (ReplayFast.packedGroup 3 0x10c00280010006013401e80950151000e00280310006240a002c275000601bc31f8000800718c4000c04d0006190c0328009008a010c0028031003a001c0008095051201f4007805300210026001804d012e010c001800b009a05a40028031000e02dc0018009055e16c423d86690f861d7c032807f006500161428003800a01344b9802d04ea000a002c043009a000c0028275012a00f402280290cdd0016021862f00060994026827704ea001c05b800d000a009c0b480150122005c000836f047a20a40094017800609dc026800d004e05a40488a890f661b343d689df0f6e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  intro h14 h28 h44 h58 h59 h64 h74 h90 h92 h94 h122 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u92 (R u90 (R u74 Z1317 74) 90) 92)
  have u82 := (R u92 (R u90 (R u74 Z1328 74) 90) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3924,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1128 u82 82) u94 94),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2850⟩,⟨⟨(R u71 Z328 71),Z3992,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u92 (R u90 Z1431 90) 92),Z2358,Z3252⟩,⟨⟨Z631,Z4075,Z631,Z631⟩,Z1659,(R (R Z2565 u49 49) u58 58),Z3514⟩,⟨⟨Z877,Z4144,Z877,Z877⟩,(R u37 Z1885 37),Z2699,Z3776⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3941,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1174 71),Z2211,(R Z2909 u128 128)⟩,⟨⟨(R u71 Z368 71),Z4010,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1495 u89 89) u94 94),Z2378,Z3331⟩,⟨⟨(R u7 Z716 7),Z4095,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1749,Z2636,Z3614⟩,⟨⟨Z958,Z4160,Z958,Z958⟩,(R u101 Z1932 101),Z2755,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3958,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1202,Z2261,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4043,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1562,Z2424,Z3386⟩,⟨⟨Z764,Z4111,Z764,Z764⟩,Z1799,Z2657,Z3656⟩,⟨(R u92 Z1014 92),(R u101 (R u71 Z1997 71) 101),Z2783,Z3875⟩⟩,⟨⟨⟨Z287,(R Z3975 u14 14),Z287,Z287⟩,Z1229,(R u101 Z2310 101),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z541,Z4059,Z541,Z541⟩,Z1598,(R Z2484 u128 128),Z3449⟩,⟨⟨Z802,Z4128,Z802,Z802⟩,Z1850,Z2678,Z3712⟩,⟨Z1076,Z2052,Z2803,Z3906⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3928,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1139 7),(R (R (R Z2143 u10 10) u44 44) u58 58),Z2872⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3996,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u92 (R u90 Z1435 90) 92),Z2365,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R Z651 u69 69),Z4079,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2588 u122 122),Z3534⟩,⟨⟨Z918,Z4148,Z918,Z918⟩,(R u101 Z1898 101),(R u37 Z2716 37),Z3783⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3946,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1184,(R Z2220 u123 123),(R u121 Z2940 121)⟩,⟨⟨Z387,Z4014,Z387,Z387⟩,Z1502,Z2385,Z3337⟩,⟨⟨(R u7 Z725 7),Z4099,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1754,(R Z2644 u123 123),Z3618⟩,⟨⟨Z968,Z4164,Z968,Z968⟩,(R u101 Z1936 101),Z2764,Z3854⟩⟩,⟨⟨⟨Z158,(R Z3963 u14 14),Z158,Z158⟩,Z1213,Z2268,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z494,Z4047,Z494,Z494⟩,Z1581,Z2435,Z3403⟩,⟨⟨Z776,Z4115,Z776,Z776⟩,Z1818,Z2661,Z3663⟩,⟨Z1028,Z2025,Z2790,Z3879⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z3979 u14 14),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u59 Z1360 59),(R u101 Z2317 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4063,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,Z1608,(R u121 Z2516 121),Z3475⟩,⟨⟨Z810,Z4132,Z810,Z810⟩,Z1865,Z2682,Z3739⟩,⟨Z1098,Z2056,Z2808,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3933,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1148 7),(R u74 Z2161 74),(R Z2883 u64 64)⟩,⟨⟨(R u7 Z340 7),Z4001,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u92 Z1440 92),Z2370,Z3317⟩,⟨⟨(R u74 Z689 74),Z4086,(R u74 Z689 74),(R u74 Z689 74)⟩,Z1724,(R (R Z2593 u82 82) u122 122),Z3578⟩,⟨⟨Z926,Z4152,Z926,Z926⟩,Z1905,(R u101 Z2734 101),Z3806⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3950,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1193,Z2251,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4035,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1553,Z2408,Z3353⟩,⟨⟨(R u71 Z740 71),Z4103,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1759,Z2648,Z3633⟩,⟨Z982,(R u101 Z1940 101),Z2768,Z3861⟩⟩,⟨⟨⟨Z163,(R Z3967 u14 14),Z163,Z163⟩,Z1221,Z2273,(R u121 Z3138 121)⟩,⟨⟨Z500,Z4051,Z500,Z500⟩,Z1588,(R (R Z2458 u44 44) u64 64),Z3427⟩,⟨⟨(R Z782 u14 14),Z4119,(R Z782 u14 14),(R Z782 u14 14)⟩,(R Z1839 u44 44),Z2665,Z3670⟩,⟨Z1051,Z2031,Z2794,Z3896⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3984,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1384,Z2329,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u74 Z573 74),Z4067,(R u74 Z573 74),(R u74 Z573 74)⟩,(R (R Z1628 u28 28) u64 64),(R u121 Z2529 121),Z3500⟩,⟨⟨(R (R Z833 u25 25) u49 49),Z4136,(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,Z1869,Z2687,Z3754⟩,⟨Z1105,Z2060,Z2815,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3937,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1167 71),Z2201,Z2889⟩,⟨⟨(R u71 Z363 71),Z4005,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1470 u25 25) u61 61),Z2374,Z3322⟩,⟨⟨Z705,Z4090,Z705,Z705⟩,Z1729,Z2626,Z3609⟩,⟨⟨Z950,Z4156,Z950,Z950⟩,(R u37 Z1910 37),(R u101 Z2745 101),Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3954,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1197,Z2256,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4039,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1557,Z2415,Z3380⟩,⟨⟨(R u71 Z748 71),Z4107,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1763,Z2652,Z3651⟩,⟨(R Z995 u28 28),(R u37 (R u7 Z1971 7) 37),Z2773,Z3866⟩⟩,⟨⟨⟨Z191,(R Z3971 u14 14),Z191,Z191⟩,Z1225,(R u37 Z2285 37),(R u121 Z3149 121)⟩,⟨⟨Z529,Z4055,Z529,Z529⟩,Z1592,Z2463,Z3436⟩,⟨⟨Z794,Z4124,Z794,Z794⟩,Z1845,Z2674,Z3696⟩,⟨Z1060,Z2048,Z2798,Z3900⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3988,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u92 (R u90 Z1423 90) 92),Z2340,(R u59 Z3230 59)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4071,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R (R Z1632 u28 28) u64 64),Z2553,Z3508⟩,⟨⟨(R (R Z859 u82 82) u89 89),Z4140,(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,(R u37 Z1876 37),Z2692,Z3762⟩,⟨(R (R Z1123 u82 82) u94 94),(R u121 Z2106 121),Z2834,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3925,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1129,(R (R (R (R Z2140 u10 10) u41 41) u44 44) u58 58),Z2855⟩,⟨⟨(R u71 Z330 71),Z3993,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u92 (R u90 Z1432 90) 92),Z2359,Z3253⟩,⟨⟨Z632,Z4076,Z632,Z632⟩,(R u37 (R u1 Z1666 1) 37),(R Z2567 u58 58),Z3515⟩,⟨⟨Z880,Z4145,Z880,Z880⟩,(R u37 (R Z1888 u5 5) 37),Z2700,Z3778⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3943,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1175 71),Z2214,(R Z2910 u128 128)⟩,⟨⟨(R u71 Z369 71),Z4011,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1496 u89 89) u94 94),Z2380,Z3333⟩,⟨⟨(R u7 Z719 7),Z4096,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1750,Z2639,Z3615⟩,⟨⟨Z961,Z4161,Z961,Z961⟩,(R u101 Z1933 101),Z2758,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3959,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1209,Z2263,Z3052⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4044,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1563,Z2427,Z3388⟩,⟨⟨Z765,Z4112,Z765,Z765⟩,Z1813,Z2658,Z3658⟩,⟨(R Z1019 u82 82),(R u101 (R u71 Z1999 71) 101),Z2784,Z3876⟩⟩,⟨⟨⟨Z288,(R Z3976 u14 14),Z288,Z288⟩,Z1233,(R u101 Z2311 101),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z546,Z4060,Z546,Z546⟩,Z1600,(R Z2485 u128 128),Z3469⟩,⟨⟨Z804,Z4129,Z804,Z804⟩,Z1852,Z2679,Z3713⟩,⟨Z1083,Z2053,Z2804,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3930,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u7 Z1141 7),Z2145,(R Z2880 u64 64)⟩,⟨⟨Z334,Z3997,Z334,Z334⟩,(R u92 (R u90 Z1436 90) 92),Z2367,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u74 Z679 74),Z4080,(R u74 Z679 74),(R u74 Z679 74)⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2589 u82 82) u122 122),Z3572⟩,⟨⟨Z919,Z4149,Z919,Z919⟩,(R u101 Z1899 101),(R (R Z2722 u49 49) u61 61),Z3795⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3947,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1187,(R Z2221 u123 123),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z398 1),Z4015,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1504,Z2388,Z3339⟩,⟨⟨(R u71 Z733 71),Z4100,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1755,(R Z2645 u123 123),Z3619⟩,⟨⟨Z970,Z4165,Z970,Z970⟩,(R u101 Z1937 101),Z2765,Z3858⟩⟩,⟨⟨⟨Z159,(R Z3964 u14 14),Z159,Z159⟩,Z1215,Z2269,(R u121 Z3132 121)⟩,⟨⟨Z496,Z4048,Z496,Z496⟩,Z1582,Z2444,Z3405⟩,⟨⟨Z777,Z4116,Z777,Z777⟩,Z1830,Z2662,Z3665⟩,⟨Z1032,Z2028,Z2791,Z3880⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3980,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1362 u25 25) u28 28),(R u101 Z2320 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4064,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,Z1609,(R u121 Z2519 121),Z3477⟩,⟨⟨Z811,Z4133,Z811,Z811⟩,Z1866,Z2683,Z3746⟩,⟨Z1100,Z2057,Z2810,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3934,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1161 71),(R Z2164 u122 122),(R Z2884 u64 64)⟩,⟨⟨(R u7 Z343 7),Z4002,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u92 Z1445 92),Z2371,Z3318⟩,⟨⟨(R u74 Z691 74),Z4087,(R u74 Z691 74),(R u74 Z691 74)⟩,Z1726,Z2594,Z3579⟩,⟨⟨Z942,Z4153,Z942,Z942⟩,(R u37 Z1906 37),(R u101 Z2736 101),Z3816⟩⟩,⟨⟨⟨Z88,Z3951,Z88,Z88⟩,Z1194,Z2252,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R u65 Z424 65),Z4036,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1554,Z2409,Z3372⟩,⟨⟨(R u71 Z742 71),Z4104,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1760,Z2649,Z3635⟩,⟨Z989,(R u101 Z1941 101),Z2770,Z3862⟩⟩,⟨⟨⟨Z164,(R Z3968 u14 14),Z164,Z164⟩,Z1222,Z2275,(R u121 Z3142 121)⟩,⟨⟨Z503,Z4052,Z503,Z503⟩,Z1589,(R (R Z2460 u44 44) u64 64),Z3432⟩,⟨⟨Z787,Z4120,Z787,Z787⟩,(R Z1842 u44 44),Z2666,Z3689⟩,⟨Z1054,Z2033,Z2795,(R Z3897 u14 14)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3985,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1393 u89 89) u123 123),Z2330,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z599,Z4068,Z599,Z599⟩,(R (R Z1629 u28 28) u64 64),(R u121 Z2532 121),Z3501⟩,⟨⟨(R u65 Z849 65),Z4137,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1870,Z2689,Z3756⟩,⟨Z1106,(R u121 Z2093 121),Z2831,Z3915⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3938,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1169 71),Z2203,Z2892⟩,⟨⟨(R u71 Z364 71),Z4007,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1472 u25 25) u61 61),Z2375,Z3324⟩,⟨⟨(R u7 Z707 7),Z4091,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1732,Z2627,Z3610⟩,⟨⟨Z952,Z4157,Z952,Z952⟩,(R u37 Z1912 37),Z2748,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3955,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1199,Z2257,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4040,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1558,Z2418,Z3382⟩,⟨⟨(R u71 Z749 71),Z4108,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1765,Z2654,Z3652⟩,⟨(R Z996 u28 28),(R u37 (R u7 Z1973 7) 37),Z2776,Z3868⟩⟩,⟨⟨⟨Z247,(R Z3972 u14 14),Z247,Z247⟩,Z1226,(R (R Z2299 u41 41) u61 61),(R u121 Z3150 121)⟩,⟨⟨Z535,Z4056,Z535,Z535⟩,Z1594,Z2476,Z3437⟩,⟨⟨Z798,Z4125,Z798,Z798⟩,Z1846,Z2675,Z3707⟩,⟨Z1067,Z2049,Z2799,Z3901⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3989,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u92 (R u90 Z1424 90) 92),Z2341,Z3231⟩,⟨⟨(R (R Z623 u5 5) u14 14),Z4072,(R (R Z623 u5 5) u14 14),(R (R Z623 u5 5) u14 14)⟩,(R u92 Z1637 92),Z2560,Z3509⟩,⟨⟨Z865,Z4141,Z865,Z865⟩,(R u37 Z1879 37),Z2693,Z3763⟩,⟨(R (R Z1124 u82 82) u94 94),(R u121 Z2109 121),Z2837,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3926,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u7 Z1132 7),(R (R (R (R Z2141 u10 10) u41 41) u44 44) u58 58),Z2856⟩,⟨⟨(R u71 Z331 71),Z3994,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u92 (R u90 Z1433 90) 92),Z2361,Z3257⟩,⟨⟨Z635,Z4077,Z635,Z635⟩,(R u37 (R u1 Z1672 1) 37),Z2568,Z3527⟩,⟨⟨(R Z889 u26 26),Z4146,(R Z889 u26 26),(R Z889 u26 26)⟩,(R u101 Z1891 101),(R u37 Z2703 37),Z3780⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3944,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1177,(R Z2217 u123 123),(R Z2911 u128 128)⟩,⟨⟨(R u71 Z370 71),Z4012,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1498 u89 89) u94 94),Z2381,Z3335⟩,⟨⟨(R u7 Z722 7),Z4097,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1751,(R Z2641 u123 123),Z3616⟩,⟨⟨Z964,Z4162,Z964,Z964⟩,(R u101 Z1934 101),Z2760,Z3830⟩⟩,⟨⟨⟨Z141,(R Z3960 u14 14),Z141,Z141⟩,Z1210,Z2266,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u74 Z488 74),Z4045,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1571,Z2430,Z3390⟩,⟨⟨Z768,Z4113,Z768,Z768⟩,Z1814,Z2659,Z3660⟩,⟨Z1023,(R u101 (R u71 Z2000 71) 101),Z2786,Z3877⟩⟩,⟨⟨⟨Z290,(R Z3977 u14 14),Z290,Z290⟩,Z1341,(R u101 Z2313 101),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z551,Z4061,Z551,Z551⟩,Z1604,(R Z2486 u128 128),Z3470⟩,⟨⟨Z807,Z4130,Z807,Z807⟩,Z1853,Z2680,Z3715⟩,⟨Z1089,Z2054,Z2806,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3931,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1143 7),(R u74 Z2150 74),(R Z2881 u64 64)⟩,⟨⟨(R u7 Z335 7),Z3998,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u92 Z1438 92),Z2368,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u74 Z683 74),Z4083,(R u74 Z683 74),(R u74 Z683 74)⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2591 u82 82) u122 122),Z3574⟩,⟨⟨Z922,Z4150,Z922,Z922⟩,(R u101 Z1901 101),(R u101 Z2729 101),Z3799⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3948,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1189,(R Z2222 u123 123),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨(R (R (R Z410 u10 10) u25 25) u41 41),Z4016,(R (R (R Z410 u10 10) u25 25) u41 41),(R (R (R Z410 u10 10) u25 25) u41 41)⟩,Z1509,Z2392,Z3351⟩,⟨⟨(R u71 Z736 71),Z4101,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1757,(R Z2646 u123 123),Z3620⟩,⟨⟨Z973,Z4166,Z973,Z973⟩,(R u101 Z1938 101),Z2766,Z3859⟩⟩,⟨⟨⟨Z160,(R Z3965 u14 14),Z160,Z160⟩,Z1217,Z2271,(R u121 Z3136 121)⟩,⟨⟨Z497,Z4049,Z497,Z497⟩,Z1583,Z2450,Z3408⟩,⟨⟨Z778,Z4117,Z778,Z778⟩,Z1831,Z2663,Z3666⟩,⟨Z1041,Z2029,Z2792,Z3881⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3982,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u92 Z1372 92),(R u101 Z2322 101),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4065,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1614,(R u121 Z2523 121),Z3488⟩,⟨⟨(R u1 Z814 1),Z4134,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1867,Z2684,Z3752⟩,⟨Z1101,Z2058,Z2811,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3935,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1163 71),Z2170,(R Z2885 u64 64)⟩,⟨⟨(R u7 Z344 7),Z4003,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1447,Z2372,Z3319⟩,⟨⟨(R u74 Z696 74),Z4088,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1727,Z2621,Z3589⟩,⟨⟨Z943,Z4154,Z943,Z943⟩,(R u37 Z1907 37),(R u101 Z2738 101),Z3820⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3952,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1195,Z2254,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R u65 Z431 65),Z4037,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1555,Z2411,Z3373⟩,⟨⟨(R u71 Z745 71),Z4105,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1761,Z2650,Z3641⟩,⟨(R Z992 u28 28),Z1957,Z2771,Z3863⟩⟩,⟨⟨⟨Z180,(R Z3969 u14 14),Z180,Z180⟩,Z1223,Z2276,(R u121 Z3143 121)⟩,⟨⟨Z515,Z4053,Z515,Z515⟩,Z1590,(R (R Z2461 u44 44) u64 64),Z3433⟩,⟨⟨Z788,Z4121,Z788,Z788⟩,(R Z1843 u44 44),Z2667,Z3690⟩,⟨Z1056,Z2034,Z2796,(R Z3898 u14 14)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3986,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u92 (R u90 Z1421 90) 92),Z2332,Z3211⟩,⟨⟨Z612,Z4069,Z612,Z612⟩,(R Z1630 u64 64),Z2537,Z3505⟩,⟨⟨(R u65 Z853 65),Z4138,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u37 Z1873 37),Z2690,Z3759⟩,⟨Z1112,(R u121 Z2096 121),Z2832,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3939 u14 14),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1171 71),Z2205,(R Z2906 u128 128)⟩,⟨⟨(R u71 Z365 71),Z4008,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1473 u25 25) u61 61),Z2376,Z3327⟩,⟨⟨(R u7 Z710 7),Z4092,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1734,Z2632,Z3612⟩,⟨⟨Z954,Z4158,Z954,Z954⟩,(R u37 Z1913 37),Z2753,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3956,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1200,Z2258,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4041,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1559,Z2420,Z3384⟩,⟨⟨(R u71 Z751 71),Z4109,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1773,Z2655,Z3653⟩,⟨(R u92 Z1001 92),(R u37 (R u7 Z1974 7) 37),Z2780,Z3873⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z3973 u14 14),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1227,(R u101 Z2304 101),Z3158⟩,⟨⟨Z538,Z4057,Z538,Z538⟩,Z1595,(R Z2482 u128 128),Z3439⟩,⟨⟨Z799,Z4126,Z799,Z799⟩,Z1847,Z2676,Z3708⟩,⟨(R Z1072 u69 69),Z2050,Z2800,Z3902⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3990,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u92 Z1429 92),Z2346,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z628,Z4073,Z628,Z628⟩,(R u92 Z1638 92),(R (R Z2562 u49 49) u58 58),Z3510⟩,⟨⟨Z868,Z4142,Z868,Z868⟩,(R u37 Z1880 37),Z2696,Z3764⟩,⟨(R Z1126 u94 94),Z2112,Z2841,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3927,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u7 Z1137 7),(R (R (R Z2142 u10 10) u41 41) u58 58),Z2859⟩,⟨⟨(R u71 Z332 71),Z3995,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u92 (R u90 Z1434 90) 92),Z2362,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R Z647 u69 69),Z4078,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u101 (R u65 Z1692 65) 101),Z2573,Z3528⟩,⟨⟨Z917,Z4147,Z917,Z917⟩,(R u101 Z1892 101),(R u37 Z2710 37),Z3782⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3945,(R Z61 u10 10),(R Z61 u10 10)⟩,Z1182,(R Z2219 u123 123),(R u121 Z2939 121)⟩,⟨⟨Z386,Z4013,Z386,Z386⟩,(R Z1499 u89 89),Z2382,Z3336⟩,⟨⟨(R u7 Z723 7),Z4098,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1752,(R Z2642 u123 123),Z3617⟩,⟨⟨Z966,Z4163,Z966,Z966⟩,(R u101 Z1935 101),Z2762,Z3832⟩⟩,⟨⟨⟨Z155,(R Z3961 u14 14),Z155,Z155⟩,Z1212,Z2267,(R u92 Z3098 92)⟩,⟨⟨Z493,Z4046,Z493,Z493⟩,Z1579,Z2432,Z3401⟩,⟨⟨Z775,Z4114,Z775,Z775⟩,Z1817,Z2660,Z3661⟩,⟨Z1025,Z2011,Z2788,Z3878⟩⟩,⟨⟨⟨Z293,(R Z3978 u14 14),Z293,Z293⟩,Z1358,(R u101 Z2316 101),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z4062,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,Z1606,(R Z2487 u128 128),Z3471⟩,⟨⟨Z809,Z4131,Z809,Z809⟩,Z1858,Z2681,Z3716⟩,⟨Z1097,Z2055,Z2807,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3932,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1146 7),Z2154,Z2882⟩,⟨⟨(R u7 Z339 7),Z4000,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u92 Z1439 92),Z2369,(R Z3263 u123 123)⟩,⟨⟨(R u74 Z685 74),Z4085,(R u74 Z685 74),(R u74 Z685 74)⟩,Z1712,(R (R Z2592 u82 82) u122 122),Z3577⟩,⟨⟨Z924,Z4151,Z924,Z924⟩,(R u101 (R Z1904 u69 69) 101),(R u101 Z2732 101),Z3801⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3949,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1191,Z2250,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4034,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1515,Z2407,Z3352⟩,⟨⟨(R u71 Z739 71),Z4102,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1758,Z2647,Z3632⟩,⟨⟨Z976,Z4167,Z976,Z976⟩,(R u101 Z1939 101),Z2767,Z3860⟩⟩,⟨⟨⟨Z161,(R Z3966 u14 14),Z161,Z161⟩,Z1220,Z2272,(R u121 Z3137 121)⟩,⟨⟨Z499,Z4050,Z499,Z499⟩,Z1586,(R (R Z2456 u44 44) u64 64),Z3424⟩,⟨⟨(R Z780 u14 14),Z4118,(R Z780 u14 14),(R Z780 u14 14)⟩,Z1834,Z2664,Z3668⟩,⟨Z1050,Z2030,Z2793,Z3895⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3983,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u92 Z1375 92),Z2325,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4066,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,(R Z1627 u28 28),(R u121 Z2525 121),Z3491⟩,⟨⟨(R u1 Z817 1),Z4135,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1868,Z2685,Z3753⟩,⟨Z1102,Z2059,Z2813,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3936,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1165 71),(R (R Z2192 u41 41) u44 44),Z2886⟩,⟨⟨(R u71 Z362 71),Z4004,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1469 u25 25) u61 61),Z2373,Z3321⟩,⟨⟨(R Z702 u94 94),Z4089,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1728,Z2624,Z3608⟩,⟨⟨Z947,Z4155,Z947,Z947⟩,(R u37 Z1908 37),(R u101 Z2742 101),Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3953,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1196,Z2255,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4038,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1556,Z2414,Z3375⟩,⟨⟨(R u71 Z746 71),Z4106,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1762,Z2651,Z3645⟩,⟨(R Z994 u28 28),(R u37 (R u7 Z1962 7) 37),Z2772,Z3864⟩⟩,⟨⟨⟨Z188,(R Z3970 u14 14),Z188,Z188⟩,Z1224,(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨⟨Z519,Z4054,Z519,Z519⟩,Z1591,Z2462,Z3434⟩,⟨⟨Z791,Z4123,Z791,Z791⟩,(R Z1844 u44 44),Z2670,Z3691⟩,⟨Z1058,Z2035,Z2797,Z3899⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3987,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u92 (R u90 Z1422 90) 92),Z2335,(R u59 Z3229 59)⟩,⟨⟨Z618,Z4070,Z618,Z618⟩,(R (R Z1631 u28 28) u64 64),Z2541,Z3506⟩,⟨⟨(R u65 Z856 65),Z4139,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u37 Z1875 37),Z2691,Z3760⟩,⟨Z1118,(R u121 Z2102 121),Z2833,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3940,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1172 71),Z2209,(R Z2907 u128 128)⟩,⟨⟨(R u71 Z366 71),Z4009,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R Z1494 u89 89) u94 94),Z2377,Z3328⟩,⟨⟨(R u7 Z713 7),Z4094,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1735,Z2633,Z3613⟩,⟨⟨Z956,Z4159,Z956,Z956⟩,(R u37 Z1915 37),Z2754,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3957,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1201,Z2259,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4042,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1560,Z2421,Z3385⟩,⟨⟨Z758,Z4110,Z758,Z758⟩,Z1791,Z2656,Z3654⟩,⟨(R u92 Z1005 92),(R u101 (R u71 Z1988 71) 101),Z2781,Z3874⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),(R Z3974 u14 14),(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,Z1228,(R u101 Z2307 101),Z3178⟩,⟨⟨Z540,Z4058,Z540,Z540⟩,Z1597,Z2483,Z3443⟩,⟨⟨Z800,Z4127,Z800,Z800⟩,Z1849,Z2677,Z3710⟩,⟨(R Z1075 u69 69),Z2051,Z2802,Z3905⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3991,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u92 Z1430 92),(R Z2351 u14 14),Z3251⟩,⟨⟨Z629,Z4074,Z629,Z629⟩,(R (R Z1656 u94 94) u128 128),(R (R Z2563 u49 49) u58 58),Z3512⟩,⟨⟨Z876,Z4143,Z876,Z876⟩,(R u37 Z1883 37),Z2697,Z3775⟩,⟨(R (R Z1127 u82 82) u94 94),Z2117,Z2843,Z3923⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
