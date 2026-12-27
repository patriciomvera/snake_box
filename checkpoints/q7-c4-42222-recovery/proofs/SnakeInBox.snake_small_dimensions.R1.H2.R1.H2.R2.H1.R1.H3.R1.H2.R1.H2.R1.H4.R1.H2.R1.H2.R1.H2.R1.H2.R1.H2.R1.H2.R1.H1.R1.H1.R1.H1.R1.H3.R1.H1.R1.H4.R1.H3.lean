import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136350717116456) (lf 155653) (lf 155653)) (lf 88255274378863047984037892) (lf 8412634141899923931268) (lf 136904835899593)) (node (node (lf 112711552966797) (lf 17047224384) (lf 112711552966797) (lf 112711552966797)) (lf 130303739125901) (lf 1958095) (lf 1728691)) (node (node (lf 12147925125) (lf 15435956326) (lf 12147925125) (lf 12147925125)) (lf 12550840499) (lf 123709622509769) (lf 3244315)) (node (lf 4228112407) (lf 11658630516849915559964) (lf 12913153249393756454942) (lf 11275395112))) (node (node (node (lf 1089541) (lf 11543642156) (lf 1089541) (lf 1089541)) (lf 125905692565637) (lf 43985364631620) (lf 59930565189677)) (node (node (lf 927837191354318982) (lf 16913031292) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243495) (lf 6107603027) (lf 2072701)) (node (lf 963857191810515078) (lf 64875347197974) (lf 1794139) (lf 3277117)) (node (lf 53330676293649) (lf 140200686117051) (lf 1859683) (lf 14227767303))) (node (node (node (lf 7231862348606289805445) (lf 12080513076) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005338427555) (lf 876635) (lf 138554371768492)) (node (node (lf 14027071633) (lf 15435874383) (lf 14027071633) (lf 14027071633)) (lf 62125695688745) (lf 50583239802948) (lf 3162371)) (node (lf 102815008792731) (lf 4228341787) (lf 68725987057749) (lf 3244363)) (node (lf 15100813457) (lf 106115624206496) (lf 59380406698020) (lf 92369446043676))) (node (node (node (lf 9731907717) (lf 136351925076026) (lf 9731907717) (lf 9731907717)) (lf 10994736881380318609451) (lf 14832771277) (lf 62129789829168)) (node (node (lf 46732801122323) (lf 123159664394326) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766673) (lf 1761367) (lf 3162383)) (node (lf 88521223397517) (lf 3959857197) (lf 123709890928797) (lf 3244397)) (node (lf 12013887651) (lf 55531042086981) (lf 531481387455791142) (lf 138548935098396)))) (node (node (node (node (lf 548899) (lf 102266124582956) (lf 548899) (lf 548899)) (lf 125905424130211) (lf 56630687899719) (lf 1117020815994978472)) (node (node (lf 647185) (lf 14227767363) (lf 647185) (lf 647185)) (lf 792728653582860428) (lf 62128917192777) (lf 991351)) (node (node (lf 117108525670533) (lf 16643981424) (lf 117108525670533) (lf 117108525670533)) (lf 12550824083) (lf 14564384969) (lf 3178789)) (node (lf 12819112095) (lf 11658900736126092673052) (lf 53332690051105) (lf 12080701492))) (node (node (node (lf 2483200005) (lf 102266661453876) (lf 2483200005) (lf 2483200005)) (lf 8412526037914533249156) (lf 114912455614601) (lf 68727060930637)) (node (node (lf 3288473609) (lf 116561655005256) (lf 3288473609) (lf 3288473609)) (lf 11879702695) (lf 14430150867) (lf 68727664902236)) (node (lf 1319061) (lf 1581237) (lf 4501428942933745877018) (lf 3350935)) (node (lf 106113677910173) (lf 140200551866527) (lf 7181492323) (lf 15033171975))) (node (node (node (lf 319495) (lf 105565599039546) (lf 319495) (lf 319495)) (lf 26940786663461) (lf 1794253) (lf 62129856929839)) (node (node (lf 1543675923) (lf 16644694136) (lf 1543675923) (lf 1543675923)) (lf 62125695672361) (lf 50583239688212) (lf 3252619)) (node (lf 120409073885339) (lf 105015911276699) (lf 68725987057693) (lf 3178833)) (node (lf 1335331) (lf 680003) (lf 130307766132933) (lf 105563585773596))) (node (node (node (lf 11342585993) (lf 13087801408) (lf 11342585993) (lf 11342585993)) (lf 102816082649251) (lf 15906480325) (lf 974947)) (node (node (lf 10182836931262867980292) (lf 138552827412566) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 864788446912512144) (lf 531476438915366934) (lf 3293455)) (node (lf 121506572181645) (lf 8389091373) (lf 139103053717709) (lf 3211631)) (node (lf 29139809902627) (lf 97926681115943859833552900) (lf 131407143526599) (lf 102265856147496)))) (node (node (node (node (lf 1335429) (lf 109962706092076) (lf 1335429) (lf 1335429)) (lf 99517413531813) (lf 127008023060679) (lf 7449960547)) (node (node (lf 9961593105864873607174) (lf 15033172035) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1062946280693858444) (lf 101553901283135817486237712) (lf 2039929)) (node (node (lf 1237015) (lf 17047683192) (lf 1237015) (lf 1237015)) (lf 29140413874196) (lf 15101272277) (lf 3211559)) (node (lf 855771900802187414) (lf 35738356244511) (lf 53332622934048) (lf 12886007872))) (node (node (node (lf 10000343173) (lf 109963242962996) (lf 10000343173) (lf 10000343173)) (lf 3154452519) (lf 8560262138234951729288) (lf 68726792429613)) (node (node (lf 5436219409) (lf 136352864600136) (lf 5436219409) (lf 5436219409)) (lf 12819226795) (lf 14430134419) (lf 16980476124)) (node (lf 1777801) (lf 2039989) (lf 120960977617050) (lf 3342661)) (node (lf 123708011454623) (lf 4362592305) (lf 15369789603) (lf 15436144742))) (node (node (node (lf 1368199) (lf 12482895930) (lf 1368199) (lf 1368199)) (lf 26391030841352) (lf 1679437) (lf 140203773452463)) (node (node (lf 10403094675) (lf 2080975) (lf 10403094675) (lf 10403094675)) (lf 62126769446953) (lf 117112149942421) (lf 3326211)) (node (lf 981871590655615122) (lf 104466155454634) (lf 123709890978005) (lf 3211615)) (node (lf 3422904355) (lf 1728707) (lf 1062977070778040484) (lf 10469629980))) (node (node (node (lf 24740957888517) (lf 116561118134336) (lf 24740957888517) (lf 24740957888517)) (lf 1417261) (lf 15906480269) (lf 1007699)) (node (node (lf 12147925139) (lf 136354475212896) (lf 12147925139) (lf 12147925139)) (lf 3959857203) (lf 118761685926038) (lf 3227925)) (node (lf 990879889489084556) (lf 8389140533) (lf 9298167940976811344076) (lf 3342703)) (node (lf 24741763391493) (lf 125908377215173) (lf 1044962122311188646) (lf 109962437656616)))) (node (node (node (node (lf 1335443) (lf 117659287601196) (lf 1335443) (lf 1335443)) (lf 125906229469349) (lf 44535120453701) (lf 62129722712165)) (node (node (lf 1302663) (lf 917571) (lf 1302663) (lf 1302663)) (lf 4228259887) (lf 941365585509941392) (lf 8389615675)) (node (lf 10256777031044682629126) (lf 99517749035156) (lf 15101272265) (lf 3326251)) (node (lf 53330676293663) (lf 4228341791) (lf 123709823844512) (lf 13422878792))) (node (node (node (lf 13221601413) (lf 117659824472116) (lf 13221601413) (lf 13221601413)) (lf 6912598055) (lf 745549) (lf 139104127590573)) (node (node (lf 14026940557) (lf 14228774996) (lf 14026940557) (lf 14026940557)) (lf 16040583343) (lf 51132995625029) (lf 17114710206)) (node (lf 10404368998033204142098) (lf 2039977) (lf 53332555816989) (lf 3293511)) (node (lf 106113677893777) (lf 35738289045536) (lf 59930162520133) (lf 16912449543))) (node (node (node (lf 40134926016521) (lf 123157785346106) (lf 40134926016521) (lf 40134926016521)) (lf 15637749925) (lf 6241755205) (lf 62129856946257)) (node (node (lf 14161240211) (lf 14227996756) (lf 14161240211) (lf 14161240211)) (lf 97318524526761) (lf 990910679573217428) (lf 3227913)) (node (lf 6241394717) (lf 4362559541) (lf 121510733455517) (lf 3342687)) (node (lf 12013838499) (lf 55530505183301) (lf 1062977070777794724) (lf 123155772080156))) (node (node (node (lf 95118293082253) (lf 126456722931776) (lf 95118293082253) (lf 95118293082253)) (lf 97318390292645) (lf 778319) (lf 679987)) (node (node (lf 117110136283283) (lf 15301738596) (lf 117110136283283) (lf 117110136283283)) (lf 417827) (lf 123709622509781) (lf 3227927)) (node (lf 2214846487) (lf 3557138461) (lf 9298167940976408625308) (lf 3277179)) (node (lf 55528088969221) (lf 117111747289221) (lf 128108608659657) (lf 123156577386536))))) (node (node (node (node (node (lf 286725) (lf 138549740404776) (lf 286725) (lf 286725)) (lf 88255274414894044026257412) (lf 8412670170696942895236) (lf 128108474212521)) (node (node (lf 918820095555379332) (lf 13423370312) (lf 918820095555379332) (lf 918820095555379332)) (lf 130304007577765) (lf 1712209) (lf 15168323762)) (node (node (lf 14295408773) (lf 136354877866086) (lf 14295408773) (lf 14295408773)) (lf 12148170915) (lf 136904298930391) (lf 3178785)) (node (lf 6375596055) (lf 11658900736126495391788) (lf 12913148743045081579550) (lf 11543085063))) (node (node (node (lf 1409359877) (lf 136350985551916) (lf 1409359877) (lf 1409359877)) (lf 125906229436549) (lf 43985364631560) (lf 68727060930661)) (node (node (lf 1187857) (lf 2080835) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 5704933395) (lf 8389615725)) (node (lf 10134659209) (lf 64874541793302) (lf 6376104027) (lf 3309885)) (node (lf 10625612834976808796176) (lf 140200686117039) (lf 6913040483) (lf 14228185172))) (node (node (node (lf 1105927) (lf 136351522422836) (lf 1105927) (lf 1105927)) (lf 783718705347707014) (lf 12175328519692063703106) (lf 130307430383788)) (node (node (lf 14027202705) (lf 917583) (lf 14027202705) (lf 14027202705)) (lf 62126769446959) (lf 50583239802900) (lf 3187075)) (node (lf 120407194837147) (lf 8254906427) (lf 53332555767837) (lf 3260747)) (node (lf 15101075617) (lf 1597507) (lf 55531914428452) (lf 94568469331996))) (node (node (node (lf 92918464454789) (lf 138550948364346) (lf 92918464454789) (lf 92918464454789)) (lf 96218878664867) (lf 15906513101) (lf 508967238280806448)) (node (node (lf 46731190509573) (lf 125358687682646) (lf 46731190509573) (lf 46731190509573)) (lf 106114751733905) (lf 52232641470535) (lf 3211535)) (node (lf 121506840682651) (lf 3959857181) (lf 139103322218701) (lf 3260781)) (node (lf 8338730055520019054755) (lf 55531042021381) (lf 531485236082032678) (lf 17046929436)))) (node (node (node (node (lf 9518817198302440767492) (lf 105564659515436) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413499043) (lf 98530627489893313900199942) (lf 7449976939)) (node (node (lf 385055) (lf 14228676692) (lf 385055) (lf 385055)) (lf 1062946280693907620) (lf 53331750363153) (lf 7986798679)) (node (node (lf 117110136348821) (lf 16912449648) (lf 117110136348821) (lf 117110136348821)) (lf 837768498751226002) (lf 16711885015) (lf 3227941)) (node (lf 10671579287) (lf 1564735) (lf 53332689952801) (lf 12482723847))) (node (node (node (lf 4630683653) (lf 105565196386356) (lf 4630683653) (lf 4630683653)) (lf 1368103) (lf 128107132035209) (lf 68727060930605)) (node (node (lf 5435957257) (lf 123158724870216) (lf 5435957257) (lf 5435957257)) (lf 12819243183) (lf 14698586323) (lf 16980476124)) (node (lf 1220745) (lf 16711688373) (lf 14832853203) (lf 3178821)) (node (lf 123705863954589) (lf 864796144299262110) (lf 6913024035) (lf 15033491552))) (node (node (node (lf 581639) (lf 12482797626) (lf 581639) (lf 581639)) (lf 26940786647049) (lf 1794255) (lf 62129856897071)) (node (node (lf 1812111379) (lf 16912449615) (lf 1812111379) (lf 1812111379)) (lf 62126769446957) (lf 121510599237843) (lf 3260675)) (node (lf 102815008776339) (lf 105015911211163) (lf 68725718556749) (lf 3211601)) (node (lf 2617548835) (lf 811075) (lf 128108474179749) (lf 10469531676))) (node (node (node (lf 13490069641) (lf 109964048269376) (lf 13490069641) (lf 13490069641)) (lf 95669055742114) (lf 13758931085) (lf 974931)) (node (node (lf 10182981046450943836164) (lf 17047404630) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 864788446778294416) (lf 531472590289027094) (lf 3326223)) (node (lf 720662262378037388) (lf 8389091357) (lf 121510330736797) (lf 3244399)) (node (lf 55528088969251) (lf 117111747322053) (lf 131407143297191) (lf 105564391079976)))) (node (node (node (node (lf 1597573) (lf 11543371820) (lf 1597573) (lf 1597573)) (lf 95119098552453) (lf 7896134315035445444742) (lf 8255299691)) (node (node (lf 1187975) (lf 15033983072) (lf 1187975) (lf 1187975)) (lf 1433647) (lf 123709085556937) (lf 16712007896)) (node (node (lf 2080563219) (lf 17047715964) (lf 2080563219) (lf 2080563219)) (lf 12148170917) (lf 136903762026697) (lf 3309863)) (node (lf 1318945) (lf 4362592303) (lf 53332622835744) (lf 1597447))) (node (node (node (lf 11074084997) (lf 12080242740) (lf 11074084997) (lf 11074084997)) (lf 6912548903) (lf 8560262142083443769480) (lf 110016382146554406048989228)) (node (node (lf 2951695242168969035784) (lf 138551887888456) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 16040452267) (lf 14698569875) (lf 16980476124)) (node (lf 972865490509791368) (lf 1581225) (lf 1810525) (lf 3211591)) (node (lf 10805813393) (lf 4362592289) (lf 15504007331) (lf 917511))) (node (node (node (lf 1630343) (lf 13893058618) (lf 1630343) (lf 1630343)) (lf 26391030824968) (lf 5436448837) (lf 139654017630414)) (node (node (lf 12013707411) (lf 117661971955796) (lf 12013707411) (lf 12013707411)) (lf 62125695639569) (lf 121510599237829) (lf 3350935)) (node (lf 981886983952621714) (lf 104466155454618) (lf 139103322218715) (lf 3244383)) (node (lf 3615787041520735256611) (lf 1859779) (lf 8707908163813707907236) (lf 13892812828))) (node (node (node (lf 9887797121271134789636) (lf 117660629778496) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288703013) (lf 8707854109071898083468) (lf 1007667)) (node (node (lf 14295408787) (lf 138553498501216) (lf 14295408787) (lf 14295408787)) (lf 3557187619) (lf 972895731106496662) (lf 3277077)) (node (lf 990878240020267148) (lf 4362444829) (lf 8265136760400524181660) (lf 3252619)) (node (lf 55528357437477) (lf 117111478853765) (lf 1071984270166769830) (lf 11274936360)))) (node (node (node (node (lf 1597587) (lf 123156845821996) (lf 1597587) (lf 1597587)) (lf 125905424130181) (lf 40136939708425) (lf 68727060930667)) (node (node (lf 1433735) (lf 1597552) (lf 1433735) (lf 1433735)) (lf 7449485359) (lf 1008921229322190992) (lf 8255266875)) (node (lf 10671546515) (lf 4228177943) (lf 16711950553) (lf 3309873)) (node (lf 35736342732817) (lf 11732417495893935505438) (lf 123709823778976) (lf 647175))) (node (node (node (lf 11074183301) (lf 123157382692916) (lf 11074183301) (lf 11074183301)) (lf 88859811084653856798556166) (lf 876621) (lf 130307497500845)) (node (node (lf 11879456905) (lf 14362001487) (lf 11879456905) (lf 11879456905)) (lf 8781505959783715651750) (lf 51132995624981) (lf 2089150)) (node (lf 10404369013426501156891) (lf 136352328220840) (lf 68725718605909) (lf 3342663)) (node (lf 123705863938193) (lf 12953575601) (lf 55531981545509) (lf 16912539772))) (node (node (node (lf 9740061023700435124228) (lf 125356808634426) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 15637815465) (lf 7315497029) (lf 62129856946225)) (node (node (lf 7748434236364146507923) (lf 136353669906516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783085) (lf 972894631594852500) (lf 3293449)) (node (lf 6241361941) (lf 4362559533) (lf 139103053766813) (lf 3228003)) (node (lf 15235063971) (lf 55531042054213) (lf 1892455) (lf 125354795368476))) (node (node (node (lf 112710479126669) (lf 12885819456) (lf 112710479126669) (lf 112710479126669)) (lf 97318390292621) (lf 909391) (lf 549504032302579762)) (node (node (lf 10537312389) (lf 136354743648356) (lf 10537312389) (lf 10537312389)) (lf 417811) (lf 119311441764553) (lf 3277079)) (node (lf 4228128799) (lf 8389042221) (lf 53332690034775) (lf 10469212167)) (node (lf 55528894341157) (lf 125907840311429) (lf 128108608659625) (lf 125355600674856))))) (node (node (node (node (node (lf 286727) (lf 17047027752) (lf 286727) (lf 286727)) (lf 95119098552483) (lf 8412670172895966150788) (lf 1049465172316979368)) (node (node (lf 918828891648401540) (lf 647235) (lf 918828891648401540) (lf 918828891648401540)) (lf 130304007577741) (lf 53331750395977) (lf 8121147495)) (node (node (lf 14295670933) (lf 138553901154406) (lf 14295670933) (lf 14295670933)) (lf 12148170899) (lf 15101272279) (lf 3211553)) (node (lf 6375858207) (lf 11658900736126495326236) (lf 1843297) (lf 11543830572))) (node (node (node (lf 2483101701) (lf 138550008840236) (lf 2483101701) (lf 2483101701)) (lf 6641602578041397330052) (lf 43985364615176) (lf 62129722662989)) (node (node (lf 5435957261) (lf 2080963) (lf 5435957261) (lf 5435957261)) (lf 7449600047) (lf 6107619411) (lf 8389615709)) (node (lf 1319063) (lf 64875347099670) (lf 6376087635) (lf 3326269)) (node (lf 10625756950164884652048) (lf 140200686117023) (lf 7181475939) (lf 14362001415))) (node (node (node (lf 73735) (lf 138550545711156) (lf 73735) (lf 73735)) (lf 1035923583082487942) (lf 1695949) (lf 1957999)) (node (node (lf 7674638256168252833928) (lf 1695856) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605737) (lf 46734747664404) (lf 3195139)) (node (lf 102814874558611) (lf 8254873627) (lf 68725987057741) (lf 3293515)) (node (lf 123708011454609) (lf 565315) (lf 59380406452260) (lf 98966515908636))) (node (node (node (lf 13490004101) (lf 17047175226) (lf 13490004101) (lf 13490004101)) (lf 102816082665643) (lf 14027432077) (lf 62129789599792)) (node (node (lf 46732801187861) (lf 14362214486) (lf 46732801187861) (lf 46732801187861)) (lf 864788446912544936) (lf 52232641372183) (lf 3244303)) (node (lf 121506572230805) (lf 8389091381) (lf 123709890863261) (lf 3342701)) (node (lf 1351717) (lf 97926090784102505085681668) (lf 131407277777123) (lf 94569274638376)))) (node (node (node (node (lf 1106053) (lf 11543273516) (lf 1106053) (lf 1106053)) (lf 125905692565667) (lf 98531217785703672605851654) (lf 7315742819)) (node (node (lf 647199) (lf 14362001475) (lf 647199) (lf 647199)) (lf 1062946280693907596) (lf 62128917192721) (lf 974951)) (node (node (lf 117110136283269) (lf 2080880) (lf 117110136283269) (lf 117110136283269)) (lf 1482805) (lf 123709622493385) (lf 3309861)) (node (lf 12819095707) (lf 4362592315) (lf 53332555735073) (lf 12483354682))) (node (node (node (lf 4630814725) (lf 12080144436) (lf 4630814725) (lf 4630814725)) (lf 25841275035683) (lf 7969930299079227113608) (lf 62129722466349)) (node (node (lf 3288604689) (lf 125357748158536) (lf 3288604689) (lf 3288604689)) (lf 16040468655) (lf 14295916691) (lf 2072812)) (node (lf 1777813) (lf 1482921) (lf 14832853147) (lf 3195205)) (node (lf 12953329823) (lf 1144019871287591070) (lf 106993846205060452603936802) (lf 15301640199))) (node (node (node (lf 1122439) (lf 13087752250) (lf 1122439) (lf 1122439)) (lf 26391030841380) (lf 1794243) (lf 13503521126143666798638)) (node (node (lf 3422724115) (lf 16913129596) (lf 3422724115) (lf 3422724115)) (lf 62125695672337) (lf 119311307530437) (lf 3285391)) (node (lf 120409073868947) (lf 102816351084699) (lf 51132995575837) (lf 3244369)) (node (lf 3422855203) (lf 1614019) (lf 130307497435301) (lf 13087506460))) (node (node (node (lf 110512261177481) (lf 12885549120) (lf 110512261177481) (lf 110512261177481)) (lf 102266259734699) (lf 15906611405) (lf 974899)) (node (node (lf 10182981059645553156100) (lf 125359358771296) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 1466419) (lf 531476438915268630) (lf 3178773)) (node (lf 8117288054694580748428) (lf 4362510381) (lf 139103053717661) (lf 3285391)) (node (lf 55528894275619) (lf 125907840344261) (lf 1071984270166999238) (lf 11274838056)))) (node (node (node (node (lf 1204359) (lf 13892943916) (lf 1204359) (lf 1204359)) (lf 125905692598437) (lf 8486466157489704943750) (lf 7449960491)) (node (node (lf 1302673) (lf 15301640259) (lf 1302673) (lf 1302673)) (lf 3288719403) (lf 123709085556881) (lf 8389615723)) (node (lf 5838659603) (lf 12148170901) (lf 14564368585) (lf 3195179)) (node (lf 35736342749213) (lf 4362592287) (lf 53332488618016) (lf 1105987))) (node (node (node (lf 13221568645) (lf 13893009460) (lf 13221568645) (lf 13221568645)) (lf 3154436131) (lf 8560262142083443753096) (lf 110016824868412175078228012)) (node (node (lf 10805715085) (lf 17047289928) (lf 10805715085) (lf 10805715085)) (lf 12819226791) (lf 8043744303020015894674) (lf 16980476124)) (node (lf 1269787) (lf 16711688361) (lf 53332555817045) (lf 3227975)) (node (lf 12953329821) (lf 35738356162593) (lf 1035953273856082082) (lf 1106032))) (node (node (node (lf 1122313) (lf 116560715481146) (lf 1122313) (lf 1122313)) (lf 11879653543) (lf 6241787981) (lf 131407076245678)) (node (node (lf 10403111059) (lf 123159530176596) (lf 10403111059) (lf 10403111059)) (lf 62126769446929) (lf 121510330671253) (lf 3178761)) (node (lf 1286173) (lf 104466155389082) (lf 123709890977949) (lf 3277151)) (node (lf 11208532131) (lf 1613893) (lf 1044961022799544484) (lf 116558702215196))) (node (node (node (lf 86321394720901) (lf 123158187999296) (lf 86321394720901) (lf 86321394720901)) (lf 7315267629) (lf 663631) (lf 811091)) (node (node (lf 99516339626131) (lf 17047486560) (lf 99516339626131) (lf 99516339626131)) (lf 3557187603) (lf 118761685827734) (lf 3326229)) (node (lf 990879889489035404) (lf 8389140525) (lf 9298167940976811344028) (lf 3187075)) (node (lf 29139809902597) (lf 125907571875973) (lf 1071983720075411622) (lf 13892911144)))) (node (node (node (node (lf 1597603) (lf 125355869110316) (lf 1597603) (lf 1597603)) (lf 99517413499013) (lf 44535120453641) (lf 62129722712109)) (node (node (lf 1433759) (lf 16644595832) (lf 1433759) (lf 1433759)) (lf 4228243499) (lf 1728595) (lf 8255135803)) (node (lf 14429642899) (lf 34088216215574) (lf 16711885001) (lf 3195197)) (node (lf 53328528777233) (lf 106115691405487) (lf 123709555343520) (lf 1105999))) (node (node (node (lf 13221666949) (lf 125356405981236) (lf 13221666949) (lf 13221666949)) (lf 127004935774371) (lf 745551) (lf 139104127393965)) (node (node (lf 14026940553) (lf 15033172047) (lf 14026940553) (lf 14026940553)) (lf 1450033) (lf 46734814781461) (lf 17114710206)) (node (lf 10404369013426501148690) (lf 1531963) (lf 51133398294557) (lf 3162443)) (node (lf 123708011454621) (lf 12953575585) (lf 59930162274341) (lf 2080775))) (node (node (node (lf 9740205138888510980100) (lf 126456320278586) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8560081976655523119240) (lf 7315628109) (lf 62129722499121)) (node (node (lf 1220629) (lf 138552693194836) (lf 1220629) (lf 1220629)) (lf 106114751766697) (lf 990909030104334484) (lf 3326217)) (node (lf 3394345040695296950284) (lf 4362559517) (lf 123709890928845) (lf 3178861)) (node (lf 11476983971) (lf 46734143692805) (lf 531485236082262086) (lf 10469900316))) (node (node (node (lf 95118293049477) (lf 136352327729216) (lf 95118293049477) (lf 95118293049477)) (lf 95119232770189) (lf 1712335) (lf 1859795)) (node (node (lf 12147990677) (lf 138553766936676) (lf 12147990677) (lf 12147990677)) (lf 3959840803) (lf 136903762043093) (lf 3326231)) (node (lf 6375612447) (lf 8389042205) (lf 53332690034719) (lf 10470088732)) (node (lf 55528894275589) (lf 125908377182341) (lf 136904835915977) (lf 126455112319016))))) (node (node (node (node (node (lf 286739) (lf 98967589650476) (lf 286739) (lf 286739)) (lf 99517145063587) (lf 1630279) (lf 1117020816129196200)) (node (node (lf 385041) (lf 1597519) (lf 385041) (lf 385041)) (lf 130303739076749) (lf 62128917192781) (lf 8121147479)) (node (node (lf 99516339626117) (lf 17047535718) (lf 99516339626117) (lf 99516339626117)) (lf 12550824099) (lf 136903762043081) (lf 3326241)) (node (lf 10805829787) (lf 11658900732827557789724) (lf 53332690051153) (lf 12080021511))) (node (node (node (lf 4630585349) (lf 17047060524) (lf 4630585349) (lf 4630585349)) (lf 8412490009117514285188) (lf 114912455614661) (lf 62129722662957)) (node (node (lf 2214731785) (lf 13422420040) (lf 2214731785) (lf 2214731785)) (lf 11879702699) (lf 5839151123) (lf 8389501021)) (node (lf 1777815) (lf 12953493673) (lf 8255168603) (lf 3277119)) (node (lf 10805829789) (lf 140200551866543) (lf 6778806307) (lf 14362402902))) (node (node (node (lf 188423) (lf 17047126068) (lf 188423) (lf 188423)) (lf 1384489) (lf 1679555) (lf 62129856929895)) (node (node (lf 1204243) (lf 16643981391) (lf 1204243) (lf 1204243)) (lf 26941055115281) (lf 414377900465750036) (lf 3227907)) (node (lf 120407060603027) (lf 4501284809600976371738) (lf 53332555702301) (lf 3342667)) (node (lf 8265006124671624773776) (lf 581699) (lf 130307497681093) (lf 102265050841116))) (node (node (node (lf 110512261111941) (lf 12885450816) (lf 110512261111941) (lf 110512261111941)) (lf 102815948431523) (lf 14832738501) (lf 62129655382064)) (node (node (lf 46732801122309) (lf 136353804124246) (lf 46732801122309) (lf 46732801122309)) (lf 797232803100295312) (lf 531476438915366982) (lf 3260687)) (node (lf 121506572230797) (lf 3959791645) (lf 139103322218653) (lf 3162479)) (node (lf 24741763391523) (lf 97926681079912863791333380) (lf 131407277777095) (lf 98967321215016)))) (node (node (node (node (lf 1204357) (lf 13087637548) (lf 1204357) (lf 1204357)) (lf 125906229436579) (lf 98531217821735768159698950) (lf 8255283307)) (node (node (lf 647215) (lf 14362894422) (lf 647215) (lf 647215)) (lf 1062944631225090188) (lf 101553310987325458780586000) (lf 974935)) (node (node (lf 7822230220957683957892) (lf 138555109113976) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557072917) (lf 136904298930389) (lf 3326245)) (node (lf 12819095703) (lf 35738356244527) (lf 53332622934096) (lf 12885426183))) (node (node (node (lf 2508919334607006007301) (lf 13087703092) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 2751782947) (lf 8560226109437932765320) (lf 68726792429645)) (node (node (lf 5436088337) (lf 13422690376) (lf 5436088337) (lf 5436088337)) (lf 11745452199) (lf 14698602707) (lf 2072796)) (node (lf 1777825) (lf 16711590057) (lf 14698569883) (lf 3227973)) (node (lf 15100813471) (lf 1581121) (lf 15504023779) (lf 15301927012))) (node (node (node (lf 1237127) (lf 109963645616186) (lf 1237127) (lf 1237127)) (lf 22542538801160) (lf 119860593524930) (lf 13503516619794991923246)) (node (node (lf 3025491222364862709779) (lf 2080847) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 35737416572945) (lf 121510330785989) (lf 3293443)) (node (lf 837756402579759250) (lf 855786745484361882) (lf 68725718556701) (lf 3342673)) (node (lf 6644097059) (lf 1630403) (lf 1062977070778040516) (lf 109961632350236))) (node (node (node (lf 13490266249) (lf 13893107776) (lf 13490266249) (lf 13490266249)) (lf 102266259726498) (lf 14832738445) (lf 1007715)) (node (node (lf 10537312403) (lf 15033303136) (lf 10537312403) (lf 10537312403)) (lf 434227) (lf 118761685926086) (lf 3195157)) (node (lf 990879889489084564) (lf 4362510365) (lf 139103053652125) (lf 3309935)) (node (lf 29140078370853) (lf 112713432342661) (lf 1071984270166999206) (lf 13087604776)))) (node (node (node (node (lf 1335431) (lf 116559775957036) (lf 1335431) (lf 1335431)) (lf 99517145063557) (lf 1646665) (lf 1941613)) (node (node (lf 1433745) (lf 15302418532) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 123709085524113) (lf 8389615707)) (node (lf 5838725143) (lf 12148056213) (lf 16711885013) (lf 3309867)) (node (lf 53328528793629) (lf 4228341807) (lf 123709823844560) (lf 1597575))) (node (node (node (lf 11074117765) (lf 116560312827956) (lf 11074117765) (lf 11074117765)) (lf 6912532515) (lf 647245) (lf 139104127590605)) (node (node (lf 11879456909) (lf 14227767375) (lf 11879456909) (lf 11879456909)) (lf 16040452263) (lf 1744981) (lf 2089198)) (node (lf 10404224882845128286226) (lf 2040001) (lf 68725987057755) (lf 3260743)) (node (lf 15100813469) (lf 4362477601) (lf 1876069) (lf 16644104312))) (node (node (node (lf 40134925950981) (lf 117660227125306) (lf 40134925950981) (lf 40134925950981)) (lf 11342766217) (lf 7315529805) (lf 139654017433774)) (node (node (lf 12013756563) (lf 125358553464916) (lf 12013756563) (lf 12013756563)) (lf 91882494649641645491191824) (lf 990910679573217476) (lf 3211529)) (node (lf 2214830101) (lf 102816283967642) (lf 139103053766869) (lf 3318163)) (node (lf 11476967587) (lf 46734412161093) (lf 1062975421309026468) (lf 117658213859356))) (node (node (node (lf 95117487743109) (lf 125357211287616) (lf 95117487743109) (lf 95117487743109)) (lf 7315234853) (lf 647239) (lf 811059)) (node (node (lf 117108525670547) (lf 126459138850916) (lf 117108525670547) (lf 117108525670547)) (lf 483379) (lf 118211594469526) (lf 3211543)) (node (lf 1302559) (lf 8389140509) (lf 9298154428528259072156) (lf 3219847)) (node (lf 55528894308389) (lf 125908377247941) (lf 136904835916005) (lf 116559507521576)))) (node (node (node (node (lf 873787397950718084) (lf 126455380754476) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229502117) (lf 44535120437257) (lf 68726792478821)) (node (node (lf 1695903) (lf 16912449603) (lf 1695903) (lf 1695903)) (lf 7449468971) (lf 5839167571) (lf 13946297033705294348346)) (node (lf 14429708439) (lf 64875347197990) (lf 9150593986187843240136) (lf 3244349)) (node (lf 53330676293661) (lf 106115691405471) (lf 1013430876934635680) (lf 1695879))) (node (node (node (lf 13221798021) (lf 126455917625396) (lf 13221798021) (lf 13221798021)) (lf 127005338443943) (lf 876623) (lf 138554371768524)) (node (node (lf 11879587985) (lf 15301640271) (lf 11879587985) (lf 11879587985)) (lf 26941189365801) (lf 51132995510293) (lf 17114710206)) (node (lf 87421711769747) (lf 4228341803) (lf 53332555767885) (lf 3195211)) (node (lf 12953329809) (lf 12953460897) (lf 59380406698052) (lf 2080903))) (node (node (node (lf 9740205152082650513412) (lf 12483166266) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 10994736874783114616866) (lf 14027432133) (lf 62129789829200)) (node (node (lf 46731190509587) (lf 17047388244) (lf 46731190509587) (lf 46731190509587)) (lf 97318390276241) (lf 990910679573102740) (lf 3326221)) (node (lf 88521223397525) (lf 8389140539) (lf 139103322218709) (lf 3195245)) (node (lf 12013854883) (lf 55530236715013) (lf 531485236082262054) (lf 136349911810076))) (node (node (node (lf 112710479093893) (lf 138551351017536) (lf 112710479093893) (lf 112710479093893)) (lf 130303739125925) (lf 1695943) (lf 1859763)) (node (node (lf 14295474325) (lf 17047519332) (lf 14295474325) (lf 14295474325)) (lf 3959840787) (lf 14564384981) (lf 3195163)) (node (lf 2080595991) (lf 8388976669) (lf 53332690001951) (lf 11274616839)) (node (lf 88253503491431971867082756) (lf 7822338331541218279556) (lf 128108608430249) (lf 11275206696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x165248ac3f109ad 0xc822a3c4870a8e 0xe5448bc4e90cf2 0x177a48cc1170afe) (w 0xa3248dc2390c96 0x45c190491d8696 0x24862af86aa923f 0x110c36387730e81)) (q (w 0x25c1d549238016 0x4441904925812a 0x113a494c4f7124f 0x1b1a495c5570ad2) (w 0x1b8a363c00b0d92 0x2c04886c50eee 0x3c00c82268d93 0x24be2598682925b))) (q (q (w 0xa4414681d704dd 0x24ce02a80c49263 0x36a49ac3d50989 0x15242c849378236) (w 0xea403c80a09273 0x24436986ea9277 0xa42375c73b0da7 0x14cc354493d80f2)) (q (w 0x177c33b8322927f 0x42c18c49418d1a 0x25160a083529287 0x13624a3c1c10141) (w 0x13ba4a4c0f3095a 0x1554227494b8952 0x8cc2ef494d8aca 0x254630b86ac929f)))) (q (q (q (w 0x1aca4a9c4ab0d05 0x17ec2f749558ada 0x67c2c849578b5e 0xe2c35d49598a86) (w 0x25762b686ae92b7 0x1a0a495c92b0d5d 0x1ddc39f495f8b62 0x258604884430dc6)) (q (w 0x1a0a4b1c64b0c8e 0x17dc349496583b6 0x147428488e692cf 0xcc4196880092d3) (w 0xca419687ea92d7 0x21343c6801e92db 0x25c625680da92df 0x2824b9c0f3003d))) (q (q (w 0x21f24bac7a31172 0x210a4bbc3390666 0x222c00f4979865a 0xcb4199882a9117) (w 0x25f6108881c92f7 0x1c524bfc6390d65 0x18e435647158eee 0x1bfe3bb86fe9303)) (q (w 0x1ac24c1c5430991 0x127c26249858a66 0x16c44b984da930f 0x70c09949738cfa) (w 0x10c422f84049313 0x12ac26c498b8866 0x263e1d086ba931b 0x2824c8c8ff10b6))))) (q (q (q (q (w 0x2824c9c2ab0312 0xbbc18f439f873e 0xf341e78430932b 0x170a4ccc01f132f) (w 0xbbc188499b8b46 0x267e1d48880933b 0x13ca4d0c3f10ba9 0x1db439b49a38822)) (q (w 0x269635d88f48e6f 0x269e23484670d55 0x17524c2c6171309 0x18e42e849a98b5e) (w 0xc624d6c21f1357 0x16bc2e749af8416 0x26ce15880a09363 0x26d61848307003d))) (q (q (w 0xe2c1a949b786a6 0xdb41b888249373 0x26f6133828a9377 0x2824dfc5410b29) (w 0x20224e0c3a3074a 0x1f824e1c36d06b2 0x19f426c492b9256 0x271e2b386ae938b)) (q (w 0x272628a80ff0265 0x2824e5c5330d5d 0x6244d949cd85b2 0x61c4d9c35306ae) (w 0xe7e1ce839e830f 0x13624e7c1b70265 0x274607f856d0952 0xd5a4e9c26706ad)))) (q (q (q (w 0x50405049d58282 0xe9c1d480a093af 0x276e1d088d093b3 0x26960d781891349) (w 0x277647983751035 0x110a4efc35b10c5 0x99c1a7473f8e7e 0x278620884f6869f)) (q (w 0x173a4f1c6170d65 0x14cc26e49e587e2 0x275e13289d693cf 0x273a4f4c26706a1) (w 0x6dc43a49cf8a32 0x7dc47d49eb836a 0x127c27449ed9086 0x2a405383b893df))) (q (q (w 0xae4159835093e3 0x17fc20946578cae 0x123433349f3882a 0x17024fbc2d513eb) (w 0x1cf422149f98b46 0x1dd439546c38d86 0x110c07383e70e7a 0x1a5c34a84c30982)) (q (w 0x252a39ec6a90ce2 0x40c26d49fb8822 0x27fe25584d693fb 0x1752500c4af09dd) (w 0x1a0a501c21b07fa 0x17e42ea4a058952 0x1372503c5af07e2 0x83400f4a098956)))))) (q (q (q (q (q (w 0x1dd43764a0b8442 0x3ae00580eb0d82 0x2836373876d0e4d 0x73617781cd0405) (w 0x346068852d02a1 0x2822507c46d089d 0x8cc1274a098aae 0x284e119824c9423)) (q (w 0x285602380490645 0x285e3468233063d 0x16bc20885f90be1 0x286e24484229433) (w 0x17d20d7c1af128d 0x19942108645080e 0x28762858966928f 0x175250fc66f0b81))) (q (q (w 0xe5c18f4a2187ea 0x2041484a238462 0x110c3668742944b 0x1ac423881748d9b) (w 0x5d2513c1b50e87 0x17ec2e84a298102 0x28b630086929457 0x1322517c3d50991)) (q (w 0x19d42624a3187b6 0x189c2e04a338b86 0x150c5184a358b46 0x1541294a3781ca) (w 0x28ee1ed85c49473 0x110a51ec5a30b7d 0x12242ca47418e82 0x29062448424947f)))) (q (q (q (w 0xc62521c46b0bad 0x127c2614a45843e 0x292631e8a24948f 0x2443a487750dc1) (w 0x2936040828e9497 0x1772527c5fd0d25 0x1b8c0484a518b46 0xb8416d80a08dc7)) (q (w 0x295620485e094a7 0x130a52bc1b9073d 0x175a52cc3110cf2 0x28f252dc3d50c2e) (w 0x7dc4ce4a3d87b6 0x297e33884c294bb 0x248a530c5410985 0x10c2531c5a90b56))) (q (q (w 0x3bc00f4a6580de 0xdc44404a6781f6 0x15642274a699226 0x1a0418c4a6b8ad6) (w 0x23445354a6d89b6 0xdec4134a6b914a 0x29c6245842294df 0x1362539c5570a61)) (q (w 0xbbc1914a758ada 0x29e60fb825294ef 0x1f8a53dc3010631 0x1d1c2214a7d86fa) (w 0x29fe1bb88808e8f 0x5ac295846f0ae1 0x14ac5074a8182de 0x283e1e886af0d5a))))) (q (q (q (q (w 0x287a541c5b30d05 0x2984542c6a9061e 0x1dcc36c4a878a82 0x1224229873c8db3) (w 0xc7a544c5410cce 0x1dcc3974a8b8716 0x1dd4360800a951b 0x1e40d98174951f)) (q (w 0x12942bd84e69523 0x2a560a2816e9527 0xa2254bc26703c5 0x2a6e1028a9984ce) (w 0x21ea54ec3db1465 0x1e340504a9f8c56 0x15e422485749543 0x15e624486668aeb))) (q (q (w 0x2a8e223844d0ae1 0x1302552c49f09d5 0x270435d4aa78ce2 0x2aae24b859c9553) (w 0x2ab60fd81ef0ff5 0x15d2557c52b09dd 0x174a558c1b50386 0x26a22e9c2150b5e)) (q (w 0xc3c26149a9842a 0x1aa433786710b82 0x2a2a559c6170a66 0x191412e86bd0456) (w 0x2a2432f82bd00de 0x21d439e84c108a6 0x19c43e488810aaa 0x21ec22786a906fa)))) (q (q (q (w 0x2acc43b8603042a 0x105c299861708da 0x21bc436886710d2 0xbbc344837b1016) (w 0x2ace08e84f09517 0x21cc1338509003e 0x13044da849f06ae 0x8542ec83d507ea)) (q (w 0x170a55ac79110d2 0x19ea55bc675097a 0x2a1c26086a30b72 0x2ad2543c30f156e) (w 0x13042b8849d0a5a 0x8542ec83d508ce 0x1aa255ac4b70a66 0x130c2de8ab98ce2))) (q (q (w 0xbbc543899d0992 0x2ad443b4a878d12 0x202c3508875150e 0xd944248a8b06f6) (w 0x25343e44a8b8a66 0x2ad6437886906fa 0x2ad443a4a8b9516 0x2a2c3018877150e)) (q (w 0xb4c02e4a8b8a66 0x18cc117824d049e 0x1b5c36087610016 0x1cbc3bb87750ee6) (w 0xf9c306872d0e56 0x18ce25e845b0cf6 0x249a360c49f0981 0x26d41a980db0716))))))) (q (q (q (q (q (q (w 0xd944ce884901ba 0xbbc344879110d2 0xc34545833a8e5b 0xb6c1e0472f8d22) (w 0x1f1a3b0c9c10142 0xf02426c84d129a 0xe2c1e049278742 0x10161e684049517)) (q (w 0x31423780790aed 0x1efc1cf88649577 0x2afe03c816a957b 0x2b06222844b0ae1) (w 0x26d2561c52d06a5 0x14b4561816b00fa 0x5ac4eb828c958b 0x15d4562857108de))) (q (q (w 0x285a563cac11546 0x11b42b84ac985de 0x2a8c2ba8ac5158e 0x7c4da834e958f) (w 0x2b1c077816501f6 0x209a1a7caa30aea 0x7dc40e4ac78742 0x2b3630b86a89597)) (q (w 0x130c0f286710522 0x14cc06e816914b2 0x1a8425b857502d3 0x11842b8852d02d6) (w 0xb840358079018a 0x1a8425b85751562 0x27041b28abc959f 0x1a8425b8ac115a3)))) (q (q (q (w 0x2b561d087be95a7 0x2b3c56983650f1a 0x1234169866495a7 0x2b66230849a95af) (w 0x1b9a42eca1910b9 0x283404846e78eda 0xb041698a0d8736 0x2b7655883c095b7)) (q (w 0x1cbc35084b715a6 0x9ec533816a95bf 0x299e0a0835504ce 0x38418786a30c65) (w 0x1b045238a89004e 0x94a319ca8705de 0x18ce5238633061e 0x47c09981650321))) (q (q (w 0x214431988570a12 0x1fa442c884b0f16 0x105c0508a6710be 0x12dc5608aa30aea) (w 0x14cc1b282bd0d42 0x10b406e8a2e9513 0x18cc3d385090266 0x14c3d587b50f02)) (q (w 0x13c021879d0f2a 0x2b6420b85331512 0xaf435084b71582 0x2b861b288589513) (w 0x2b8e3d580a114ce 0x8ac119885d10ad 0x29e4128863310b6 0x1fa4425878b10a2))))) (q (q (q (q (w 0x284533836510be 0x2b8c5448055009a 0x2a8c2ba84170a66 0xaf435084b71582) (w 0x29e653380a090bb 0xb7416d868910b9 0xdec5698acf15be 0x1a8425b872f1562)) (q (w 0x59407d89b690bb 0x8cc50c881e936f 0x12dc56e4a898456 0x20245638acf8d42) (w 0x4ca569c37b06ca 0x2a241918111136e 0x2a1c40c881d0a12 0x1ac17187e50c66))) (q (q (w 0x1e0c5588aa3082e 0x15d43c28813101a 0x202456386a1096e 0x206c34482ef06ca) (w 0x4ca171c2bd0a66 0xc8c128811100aa 0x20742848a8902ca 0xa9c543881906aa)) (q (w 0xccc3f282e70c66 0x2b1c56982bd05c6 0x1a2417783651012 0x2034409881b1042) (w 0x14cc558885d0f06 0x15d41bd872f082e 0x24c2171c6a1096e 0x14b42b8846d123a)))) (q (q (q (w 0xb8403c816902d6 0x12dc2ba80970372 0x270443242e78d42 0x14645588aaa8c67) (w 0x26de23e859c90bb 0x2ac44db89c11579 0x1a8425b885d0a32 0x112c2bb4aab86ca)) (q (w 0x23441cf4445888a 0x1e7c227444b8742 0x155455585778f2e 0xd944324aab8aca) (w 0x12dc2228ad0957b 0x43c09944458d42 0x54027800d009a 0xc3442e8aab088a))) (q (q (w 0x146435084b71562 0x1e5c3cf894c888b 0xdf41b287c690bb 0x11162228ace9557) (w 0x299a563c3651099 0x2b4e0508ad1914a 0x13d256ec7971299 0x1aec5694adf823e)) (q (w 0x1a8425b8ab115ba 0x111416d82e10776 0x14644db8155158e 0x26de35084b71562) (w 0x26dc1dd86bb14f9 0x203c4a643bb888a 0xdf43e14445902a 0xb8c1dd8445136f)))))) (q (q (q (q (q (w 0x282171c37b0e5e 0x14ac4da801f126e 0x59c03e826504ce 0xa44145857100f2) (w 0x15d45608aa3144a 0x5ac1d3893a8777 0x15c42968ac51102 0x1e445608aa308da)) (q (w 0x1cb2222c6a10aea 0x88450581451502 0x5a422283bb03ca 0xd9442487911546) (w 0xeee35084b70aea 0xb7c050899f14cd 0x1c0a222c79105b2 0x68c381c6e10eea))) (q (q (w 0x8c4051872d8122 0xe2c155831f05d2 0x1cbe3f5886d0f1e 0x111439786bd1101) (w 0xeec15e86650c8a 0x163c0c9817d10ee 0x21ec2448a3f150e 0x15d40aa8ac11546)) (q (w 0x212417786a1096e 0x21d4299868906ca 0xe7a1ddc2e310d6 0x1a8425b8ac105ce) (w 0x7c133828c888b 0x51455d806108da 0x1e42b8816b08c2 0x2a8c222834f158a)))) (q (q (q (w 0x12dc2ba81691562 0x2b541e041698d42 0x5a425b86a11562 0x13d43d341698776) (w 0x2a8c2228a78869f 0xb8416d85751582 0x111635084b71562 0x1efa2bac5af0be9)) (q (w 0x1ec450b838b0d7e 0x1ebc33286450aea 0x1e0454382ef0912 0x14c3d587990f6a) (w 0xaf4299844500a2 0xb8c1dd816905ba 0x2b04173863282d3 0x1e341dd86a1096e))) (q (q (w 0x139a173c36502d2 0x242222c58f0832 0x191432f46338e06 0x2ac417383c08e07) (w 0xeee35084b70776 0xb9c1b286bd10c9 0x216424486650c8a 0xd940b4884f10be)) (q (w 0x5a61dd82bd05c6 0x202440583a1159d 0x1afa173c37b06ca 0x1cbe33283bb8c8a) (w 0xb9c15e88210912 0x20244088a6f0742 0xdec405881b06ca 0x13020b4c2e302d2))))) (q (q (q (q (w 0x2ad40b442e3956e 0x2344452894c85cf 0x1a8425b8ab1124e 0x2841cf8ad08f1b) (w 0xb6c35084b71562 0x263c3c688d105c2 0x128c25089228f1b 0x296426181f503d2)) (q (w 0x24ee4c787e2926f 0x1df23c6c37d0f1a 0x1e343cb879f129a 0x214c426478d86fa) (w 0xdf417381690f1a 0xe8435e42e786ca 0x77e0ef86828f1b 0x2054407894d02d1))) (q (q (w 0xb9c4db837b05ce 0xd94424416986f6 0x1e5e0fb88f885cf 0x1aa4314861b126d) (w 0x2a823cfca610ce2 0xdf43e4484d90a6 0x11b4237828c926f 0x267e4ec8880929b)) (q (w 0x5d40a48081089d 0xd2c1444a6782de 0x6cc4cf4a6f82e2 0x3740f2899c94f3) (w 0x29be03c8a9114de 0x1e444378169133e 0xb9c3c8886f14f2 0x1f44da8356933f)))) (q (q (q (w 0x6240c6817104f6 0x21dc31d844e94f3 0x26740f281f7051e 0x1fac06e81490696) (w 0x2fc16f8a9102e2 0x21a453c80a100f2 0xb9c155879110de 0x13024cfc99f02d2)) (q (w 0x12cc06d4a7987aa 0x113c0a080ef0236 0x99c4da80a1003e 0xa2c512807d04ca) (w 0x3745334a258522 0xa4403c8a2494cf 0x7c0f28a98944b 0x37407780fb133a))) (q (q (w 0xa22540c0791522 0xd424ebc17113ae 0x1f41408a99936a 0x2a024ebca2513ae) (w 0x28963c8886902d2 0x275c0f28a670621 0x21bc4348169144a 0x27a24ebc2ef0f22)) (q (w 0x3bc07d801f136a 0x282c5438876936b 0xd540b081450512 0x69c2a080a104ca) (w 0x21a44eb89eb0366 0xc8a4ebc79110de 0x275c1734a258456 0x5a44da817493af)))))))) (q (q (q (q (q (q (q (w 0x2a624dac79110d2 0xa3a533c27b00fa 0x21dc39e8a0b0c2e 0x26fc5438a3f090e) (w 0xa9c43d8355028a 0x2fc0d385410142 0x219c4da819313d6 0x1e444eb8a6710da)) (q (w 0x267c173886910de 0x267e0a283528e7b 0x2824dacab914c1 0x1cf449b49bf85be) (w 0x170433b83108e7b 0x275e2d881e2926f 0xe7a4c9c0bf1325 0x15044da4a0b94de))) (q (q (w 0x4b42cc49b58c2e 0x37449889b515c2 0x282c04b80791522 0x27045058abc9263) (w 0x24c639e81691262 0x3124dac5410d51 0x24c41e04a0b8256 0x276c1e049318e7a)) (q (w 0x276c1b2885293b7 0x2a498c73d1262 0x249c53e46c58d8a 0x24239ec73d1262) (w 0x104453246e78dce 0x276e20885ec924f 0x2aaa532c5a30bbd 0x34239ec9310e7a)))) (q (q (q (w 0xacc13540d182ca 0x104e1e7841282cb 0x16d220ac3cf0829 0x120432945b587a6) (w 0x100e1e684028ca7 0x12d2200c3cd0801 0x14412144b587a2 0x195624086548487)) (q (w 0x482122c0510489 0x11f424d4121809e 0x126623e84988937 0x2b621ffc3cd07fd) (w 0x11c08c447d88fa 0x123e23a848e8233 0x1032205c04b0815 0x12c207440d8096))) (q (q (w 0x16e022805a881f 0x17202fc04500bd 0xf141f2405d808a 0xfa61e283e887cb) (w 0x160a2c0c4790b01 0x11ec327458388f2 0xf9e1e283e68c9f 0x1932248c4750921)) (q (w 0xf2c2d6464d88f6 0x8ee024823a8b5b 0x27ca498c303135d 0x12ac53949af879e) (w 0x174e2fd85d293e7 0x289a48dc68d1235 0x265c4c54a278ade 0x25ce1e989729317))))) (q (q (q (q (w 0x195a04fc09f030d 0xf2c53141878902 0x246634789188caf 0x2b6a495c7cd1255) (w 0x1134562499785a2 0x1b46368800a94c7 0x2a365c6cb0015 0x1b94048400b8d9e)) (q (w 0x1b8637080908d9f 0x110a048c6e90121 0x1d6c2d644438e8a 0x1a7e3bc869e8b5b) (w 0x1b82372c7750ecd 0x1ddc37746e18eea 0x1bbe3bb871c8dd3 0x1b1238ec7770ebd))) (q (q (w 0x1ddc39f46c58eee 0x1cd63b987348e7f 0x1be2378c7730de1 0x1dcc38546f98ee6) (w 0x16b63b985ac8e17 0x1b2a3a2c76d0ec5 0x1d5c39c46cb8eda 0x1b6e3ab86da8e73)) (q (w 0x242005c7570015 0x1d5c22140918eae 0x1b7639486dc8887 0x1bd236fc7290dbd) (w 0x1ca437e46f58e52 0x1c1e39487068dfb 0x1c62387c7290e1d 0x1ca439247198e52)))) (q (q (q (w 0x1b4639486d08e4b 0x7a1e9c3d3003d 0x111c00f43cd879a 0xf461e8801e888f) (w 0x7a1e1c3c3003d 0x113400f43cf879e 0x1ca63c9801e889b 0x7a3abc887003d)) (q (w 0x203c00f475b9106 0x1d8e3f7801e8ebf 0x7a3b3c8a5003d 0x1f3400f476d912e) (w 0x1dd6447801e8ee7 0x7a3bbc82f003d 0x227400f477990d2 0x1f36450801e8f27))) (q (q (w 0x7a3f7c893003d 0x6c227401f9136 0x4e009844e8037 0x102a00ec01d089d) (w 0xf1c206440b878e 0x103e1e3840e881b 0x1032205c4770815 0x11dc207440d88ee)) (q (w 0x104e23f8412881f 0xf0a20ac47f0829 0x14c1e743c38f2a 0x113e0218728879f) (w 0x26ba394c79d0ead 0x1e643ad447f88fe 0x1d6e3c2875e8eaf 0x1d9a3afc7810ec5)))))) (q (q (q (q (q (w 0x1ebc3b647638f7e 0x1db63be87728ecf 0x222a3b9c7a70ee9 0x1e243bb47758f46) (w 0x1de63c887788eef 0x1f323bec7b70f25 0x1eac3f747938f76 0x7e3da801e8f47)) (q (w 0x24aa04fc099013d 0x18bc10047ab8fa6 0x2a3c36387090e82 0x20e01c80828403) (w 0xc1c3e6c3cd09b9 0x6c3ba47ef8d02 0x20be0a6844c901f 0x1134417830906ad))) (q (q (w 0x220e177832090d3 0xd5a443c68109b9 0x21a62968869060e 0xe7c050814106a9) (w 0x46c0a580da9117 0x1ffa08dc309095a 0x25c2447c7fb0c46 0x169c33d48938612)) (q (w 0x226e2d2867a912f 0x227616d82e11115 0x1372450c82f06a5 0x157423948a588d6) (w 0x1132249c3eb0926 0xa42495c309060e 0x26be1fe803f0c7e 0x299e1e187290d91)))) (q (q (q (w 0xc8c08882570265 0x4ac12e42578456 0x62c06a812094df 0xd741b988088317) (w 0x174423483fe94e7 0x17dc2d78a7d8baa 0x1f0c1ad87c69503 0xb2c3334a7394e6)) (q (w 0x2a660f98a34950f 0x1bae23b86eb081d 0x1df2550c2c90ccd 0x211a551c01d0036) (w 0x7c40174ab18d76 0x38c03883dd00ae 0x1c600e880e805f 0x203e00e801b0ed9))) (q (q (w 0x2ad600e801b12dd 0x1d6a55cc4110859 0x13d255dc01b003a 0x741e84abd880e) (w 0x13c402984af0962 0x121c4b04ac189ea 0x2b1e1818792958b 0x1a4a567c2d11215)) (q (w 0x28ea568c5fd0a0e 0xb443ee4ad38c4e 0x2b66168882095ab 0x1df256dc35910c5) (w 0x1aca56ec10701ea 0x1de2570c175050e 0x2b8e00e801b0026 0x7400d80130eed))))) (q (q (q (q (w 0x2b9e25184c295cb 0x166255dc0131575 0x4c55145038a06 0x2ad60098ab49547) (w 0x1782574c5071459 0x2bae34682330b46 0x2bb636787350819 0xf54577c4070841)) (q (w 0x185c32285cf0bda 0x2bc62d786670cca 0x2bce29a853f0e8d 0x248a57ac3db0b85) (w 0x288257bc0e101ce 0x150c2614af98446 0x2bf6244866495f7 0x2b9257fc1f30b81))) (q (q (w 0x18943334835906a 0x2c0631b883495cb 0x203a565c1ef1595 0x278c2e0480f8026) (w 0x21be4378ae29607 0x20da571c38b0775 0x4c0384b0586b2 0x2c16582885480e3)) (q (w 0x27604e809505d1 0x2c1e1f685f90b9d 0x2c2625085350985 0x2c2e30c85a50b81) (w 0x1c0a586c4110be9 0x6c3af47038c2e 0x1d02587c013003a 0x1fd45874b118c4a)))) (q (q (q (w 0x17141f0873e8feb 0xf142624b0f9616 0x5642614b138792 0x130c22c84c4962b) (w 0x121c29f858e962f 0x2c6e11781d29633 0x2c7623a84790b25 0xa9412685bd0cc1)) (q (w 0x1a0a150c2c10542 0xee258fc3d107a6 0x18e447c4b2185a2 0x2c963b7864e9647) (w 0x2c9e22a84530991 0x2ca623a847b0cc9 0x1642595c57d0b21 0x87c4764b2d8a6a))) (q (q (w 0x19243a04b2f9036 0x2cc636286c70dc6 0x96126802504a1 0x1652599c1e50499) (w 0x7ac2e04b35833a 0xb24168880a966f 0x2cee34389ee9673 0x74009801b003d)) (q (w 0x2cf631b88c5918a 0x1c259fc63d1189 0x6c3c940719172 0x22e6466801d0026) (w 0x199c1518a4b091d 0xa7c1a348cd8cc2 0x292e3b4864e853f 0x2c2c58786250e7d))))))) (q (q (q (q (q (q (w 0x2d061cc8320961f 0x19825a1c6850bb9 0x1f40204b458c92 0x1a7458b8746968f) (w 0xc8258bc6710d36 0x1c241014b4985ee 0x79c117824c9697 0x2d3632385dc83cf)) (q (w 0x1f9a5a7c4af0d05 0x25825a8c7e906b2 0x2d4e45f88950f5a 0x2d562d785f90ba1) (w 0x185c3538a2f0bad 0x2cde2d38b3696af 0x2d6623a847b0cbd 0x5fe0c0817f068d))) (q (q (w 0xd1e1e483c50981 0x2d6e23a84790b1d 0x152c5aec6290d51 0x3d408387a296bf) (w 0xaf43304b618fb2 0x2d9625084c096c7 0xc641828303003d 0xb5e38d82d696cf)) (q (w 0x20aa38dc2f7142d 0x28ca5b4c35f06ca 0x1b1a5b5c3e303f2 0x23025b6c7410b4e) (w 0x11dc2d085af1686 0xb045a248c188f6 0x2d165478b4a9687 0x288a5a5c6750bc1)))) (q (q (q (w 0x16942df4a2385ee 0x2dc6327866496df 0x9325b9c21f0bad 0x19ea5bac2a30536) (w 0xbfe17f8b778946 0x1dd217ec2fd112d 0x164244bc10701ea 0x2bfa5bcc1790306)) (q (w 0x128c2624b7b8b4a 0x24f6170893c96fb 0x2dfe25983050d05 0x2e061cc83970d9d) (w 0x2e0e41885fd107d 0x258a5c2c6231369 0x199c330848d090e 0x2e1e308867a92c7))) (q (q (w 0x2e2618283030ef9 0x1d6a5c5c0f50631 0x19d42604b8d8446 0x2e461ed8b8f8b7e) (w 0x17b415bc2b70485 0x18c457f4b938be2 0x2c241eb8960972b 0x8cc1284b978992)) (q (w 0xf6c33785be9733 0x136a5c2c623170a 0x2e6e1f885d50cfa 0x1b125cec10514f5) (w 0x248a5cfc2f905f6 0x2dea5d0c4a5094e 0xf42004b7b8c42 0x2e961b7887e9747))))) (q (q (q (q (w 0x267a5d3c2d11425 0xc1c4f4499f8612 0x2ea64cf879313d3 0x102a5d5c1fd0621) (w 0x128c2f086c50e66 0x20a25d6c66b093e 0x4625d7c37106be 0xc7c36581810df6)) (q (w 0x145426d4bb18646 0x13742e686b29767 0x2ed62b48ab48b9b 0x2ed25dbc68109b1) (w 0x16bc2f84bb58aae 0x2eee4298ab49773 0xc825dac8531769 0x2ed43574bbd92b6))) (q (q (w 0x12240cf8594976b 0x285a5e0c543177f 0x154c55a4bc392b6 0x2f1635788530ac6) (w 0x1aec35b82b90ca9 0x2ad25e4c865178f 0x214e429855b0ade 0xe8c32a4ab58d5e)) (q (w 0x291a5e5c6bb0d6e 0x2ad43e34bcd9396 0x21245e288591782 0x11b43574ab5866e) (w 0x1ab45e7c643178b 0x2f4e28e869297a3 0x213c5e985fd1791 0x144c5274ab5956a)))) (q (q (q (w 0x2ed65da88549793 0x189c3304ab5956a 0x1cc6368873097a7 0x2bda5eac03f07fd) (w 0x27e257bc5350a7e 0x2ad442f4bd783ee 0x2b162468ac4956b 0x13625ecc3f313f9)) (q (w 0x1bbc1c34bdb8aae 0x12a426b46ef8dc6 0x2c4630c8b1097bb 0x216a5efc49f09cd) (w 0x173a5f0c82903ee 0x7bc1294bd597aa 0x2f962c5866497c7 0xffa5f3c4890b25))) (q (q (w 0x16c42ea85d10c6e 0x2fae0f2831897d3 0x2fb6106822112dd 0x2fbe21683d50b7d) (w 0x20225f8c66f0d51 0x192c3324bed97da 0x2fce0fb824c8c97 0x2f5a5facbf10b7d)) (q (w 0x15ec4b04bf78c46 0xf6c2104bf98afe 0xcdc5d7884897f7 0x2ad61988ab510c6) (w 0x15e25fec1f71425 0x188c2df4bff85a2 0x187c0f589229803 0xc0c182896e9807)))))) (q (q (q (q (q (w 0x301e31185c0980b 0x1b26118822f0d91 0x285c11986770bbd 0x302e0a185309813) (w 0x164a5a5cb4b09cd 0x199a606c0ab014e 0x276a607c0a90156 0x30462d78a19056e)) (q (w 0x304e0dc81a90141 0x1b1a60ac1f70b89 0x1cac1f24c1783da 0x39452c4c19951e) (w 0x7dc1be8863176a 0x19dc0ad8310976b 0x2ed42998b0303ee 0x2c0e0fb837d10c6))) (q (q (w 0x16525dac57b0889 0x1fa20adc15702b6 0x16945b64b039606 0xdbc199884896db) (w 0x19dc2e04b039606 0x131433a85be9837 0x297e52f86a8983b 0x1ada60fc0e5148d)) (q (w 0xc2c58f4c218902 0x7400d80130aee 0x11c62388a429847 0x290e15882b503c5) (w 0x2d5e2a08b5714bd 0x309646486371545 0x211a3e9c7d3101d 0x23fc45a88df146e)))) (q (q (q (w 0x2e961be8ba4901f 0x8a24dfc2ab137d 0x137a613c00f0032 0x131a614c0ff0a2a) (w 0x27e2615c3c9078a 0xac41354c2d8c46 0x3e41e64c2f86ae 0x1012618c4d909ae)) (q (w 0x1d242484c3388d2 0x1d260b286be8923 0x201a61ac6230cc1 0x209261bc36506d2) (w 0x30de61b884506c2 0x100261cc36b0f91 0x30ee26d84d908ce 0x30f62b585590025))) (q (q (w 0x30fe103821707a1 0x1ada03ac07502d5 0xf41ff4c418caa 0xf641ef89229887) (w 0x311e2d18a54988b 0x312624581a10b29 0x312e2d9823d0bdd 0x1ac251ac1fb1469)) (q (w 0x14c2094c4d8ade 0x19d449a85d48827 0x17ec5dc4c4f8b42 0x3c61788a09773) (w 0x5360a683090032 0x314239816302a1 0xcc13c827f06a6 0x228603b800f007e))))) (q (q (q (q (w 0x1d8a617c45f0931 0x3146468801d0036 0x3aa629c3f109b5 0x14cc2604c558046) (w 0x1d1c2058b4c98af 0x128425186d10e76 0x23440098c50969b 0x1f40a2876298a3)) (q (w 0x218262cc17502de 0x14c20a4861956a 0x11fe029847e882b 0x3012041c46b0105) (w 0x3cc08d4c058602 0x23264648aa28237 0x208240ac8151575 0x42c44b4aa39646))) (q (q (w 0x27e04a809e912f 0x1baa55dcb3f1041 0x16bc58346eb8096 0x2e2e1828b8a960f) (w 0x30423f7c3090fdd 0xb043254c118bf2 0x2e861e48ba08c97 0x30625f4c01117d1)) (q (w 0x113c5334c19878a 0x30263468c0894cf 0x245a364c0490d91 0x11e45fc49178d1e) (w 0x2b1623a8ac497f3 0x26ba622c3c51889 0x308455449af8072 0x2ed62528bb49553)))) (q (q (q (w 0x2eb2598c47b1661 0x2ca44b14bad8cea 0x233659488cc92c7 0xbaa5cbcc2b172d) (w 0x532172c2e5012e 0xfe44d7414d802a 0xf261e48bac85d7 0x1aaa466c0491199)) (q (w 0x19f42e749af8aae 0x30860a48530975b 0x30ea615c14902e5 0x2a5a61ec4d9187a) (w 0x2a5e18385b3040a 0x179e35b85e709dd 0x316e105821d0f25 0x1662319c6330349))) (q (q (w 0x168c57f4c5d8a0a 0x7d40f486c698bf 0x2ace2588ab298c3 0xa22631c14906a5) (w 0x83c18c4c6584ca 0x31a62a084c898cf 0x3072635c14902e1 0xff44434c6d87b6)) (q (w 0x31c61ce835498df 0x274a639c3a106a1 0x2124e9c1491256 0x31d60b78173016a) (w 0x1932538c05914e1 0x1b143b7802505a2 0x31de23d86e30122 0x104a63ccbc50d59))))))))) (q (q (q (q (q (q (q (q (w 0x135a63dc50b0a3a 0x211a63ec3eb0ad6 0x188c2e24c7f86e2 0x320e1b8883c9903) (w 0x2932642c3710fcd 0x44200846912ca 0x724b2c267060e 0x321e26b8a4d8ad6)) (q (w 0x5c00889d312ca 0x321c1fb801c92cb 0x5c00889d312ca 0xaac44e83ac92cb) (w 0x259463e801c990f 0x322600b801113a6 0x250a645c63b0039 0x18f400e4c8d8416))) (q (q (w 0x274c2b686b3191f 0x2432648c0170022 0x72649c8811642 0x325600b801113a6) (w 0x2a6c64bc0810039 0x326600b801113a6 0x5c00889d3192d 0x17d42548412992f)) (q (w 0x1faa64dc683030e 0x1f9c4018c9d86e2 0x20c41b8886a993f 0x328e1b8887a9943) (w 0xdc443a4ca59082 0x5d2653c8f31076 0x29340b84ca9949a 0x32ae00b801113a6)))) (q (q (q (w 0x13f625484fd1911 0x32b63fc82d111dd 0x2a6c16f89d9190d 0x32be64b8267002e) (w 0x28405d818b0265 0x32c60c689930556 0x145c64d86050d25 0x326e50989048c0b)) (q (w 0x284c41f4cb39006 0x32cc1b887e7196b 0x210416887e6996f 0xdc456788029973) (w 0x2a42567ccb71972 0x75430289d9149a 0x32c414682891916 0xd5c64b818d195e))) (q (q (w 0x145c4b2867d06a2 0x5c00889d301fe 0x13f627e830704ce 0xa3a302c0ff02e9) (w 0x78a4b2c20d1916 0xc1c1028a9b04aa 0x133c0ba425584ce 0x17f420a44cf89a2)) (q (w 0x32ca20ac435085a 0x134643f890b05a2 0x32be4158bf710ed 0xdc441d4cb190f2) (w 0x133c5268c289967 0x444e98c89192e 0x133e27e8513002e 0x2012526c1b313b1))))) (q (q (q (q (w 0x64c1de8a4d1926 0xe2c64b8255099e 0x144c644867d06a2 0xc1c133801709fa) (w 0x21fc590890a84ab 0x133e63f8880877b 0x13f61de8acf195d 0x329427e8b2110f1)) (q (w 0x64c1c58c9f077a 0x326414481e514ae 0x25941838c8d1326 0x444e98267192e) (w 0x170447f43bd802e 0x241227ec6a90cde 0x14cc27e88fd13f2 0x31cc1cf80ff1522))) (q (q (w 0x1344401451392ba 0x2b3c658887a89a3 0x27e43fe44d189a2 0x257428984d10ff6) (w 0x742b5847289a3 0x24142d185c307aa 0xaac05080c30c46 0x32ac30b828d031a)) (q (w 0x274c1338c97077a 0x21da289c0170022 0x2b3e47e8a5786e2 0xa3444e8513107a) (w 0x25941838c8d0c2e 0x444e98267192e 0x32944854513802e 0x185c146889d0a26)))) (q (q (q (w 0x274c133896509a2 0x325c4ae80170022 0x2102268c307191a 0x2b3a289c7ff0f2e) (w 0x5e463b479783ee 0x8cc17d8647064a 0xee450b8c091236 0x20ac41f86850b46)) (q (w 0x1e5c3c3882d107a 0x20023cbcc9f0716 0x28c289879713da 0xaf4155889d0142) (w 0x72426881e50512 0x274c133896504aa 0x32ac0c680170022 0x323464b895d077a))) (q (q (w 0x26fc54d44d1860e 0xef4655818d09a2 0xef664b801712ba 0x1702268c99d0fcd) (w 0xb7c4e649bf83ca 0x27a24e6c0171536 0x31cc64e43bd877a 0x32444018267100a)) (q (w 0x2b3e1838c8d0fce 0x306254bc23d152d 0x2a4263bc027083e 0x19cc354853301fe) (w 0x31fe4218689063e 0x31fe63f8bf314ad 0x31fc4228bf311f9 0x185c655818d0142)))))) (q (q (q (q (q (w 0xa3c15e889d1326 0x8ac0ea82410512 0x444e9826712ca 0x9541838c8d002e) (w 0x2a5c64b8acf1922 0x31fe4f4838b077a 0x274c4c980ff1951 0x27a464b80170022)) (q (w 0x37429981749913 0x21f463989109927 0x267264cc84306e2 0xe7c0dc84fd1926) (w 0xac07544fd98e6 0x26744418c150192 0xdc43c788670d12 0x7240aa84fd14ae))) (q (q (w 0x185c64c838b096e 0x78c0f28c89051a 0x9544f485b318fe 0x444e98965191a) (w 0x2b3c00b830704ce 0x324e1de8a97192e 0x120c0c98a390189 0x20ac16886670772)) (q (w 0x324c4238c7313b2 0x79414686170716 0x27a42d98c7f03c6 0x2b3c1838c8d1912) (w 0x99c64b83bd152e 0x13f46514a39802e 0xa3430b8a391082 0x16cc63f81e303ca)))) (q (q (q (w 0xc1c6468c8913d2 0x99c64b8965077a 0x13f600b801113a6 0x315251ccc731225) (w 0x267444182530192 0x31cc43f82d10d12 0x242c489889f0f72 0x79427e8845121e)) (q (w 0x27a41c58c7f03c6 0xef42d98a97159e 0x12dc64682551922 0x99c18381c902aa) (w 0xef6647891284ab 0xef414744fd851a 0x444e98267192e 0x5e436443bd802e))) (q (q (w 0x220c567c0e701c2 0x1d2c2474c55933a 0x313400e4c7f8d8a 0x274c1de82831226) (w 0x325c27e80170022 0x5c00889d304ce 0x94c2418932877b 0xa2430b81e50cce)) (q (w 0x16840f144fd851a 0x24ce12685c10456 0x241411585b303c5 0x1b1c17d8a17063e) (w 0x7dc0fc83870e3e 0x72430b82831266 0x99c1388307067a 0x21121c3c89f0f72))))) (q (q (q (q (w 0x794105824d18aa 0x64c27e8387051e 0x200c16886890772 0x2374465889f10fe) (w 0xcea1c3c0a304ce 0xe1c647828f0416 0x95400889d302aa 0x27341c58c730d22)) (q (w 0xd444ec8c970752 0x5c1de830704ce 0xee4567899c870f 0x82c41e8883132a) (w 0xb44344828f03ca 0x225443b88d7191e 0xe1c47e87fb117e 0xea44ec89cd0146))) (q (q (w 0xef463983510716 0x99c64b8965060e 0x95400b801113a6 0xef6348833a870f) (w 0x227414782050416 0x99c00b8c97051a 0x2b3c647890a959f 0x5c00889d3070e)) (q (w 0x2b3e54786d4870f 0x31361a380e10d89 0x72283c5071571 0x5c00889d30ade) (w 0x191457e4ab98d62 0x742b288f30d6e 0xaac1748095190e 0x242c146889d057a)))) (q (q (q (w 0x5c00889d31166 0x325c133828f040a 0x7262ac9e91572 0x9542018c5508e6) (w 0x5c00889d312ca 0x27a2201cc9704ce 0x100c06182e90556 0x81400b828d113a)) (q (w 0x100e64b8267051e 0x1054239c0dd1269 0xd5c0c5851d0266 0x2fc05d80c3093e) (w 0xab420882e911d2 0x100c2fe85ef0be2 0x22740ed81d5060e 0x5c12a88dd051a))) (q (q (w 0x81455c8387121e 0x326c64b8267051e 0x81415e8ab91006 0x325c147828d03ca) (w 0xe2c4f442ad84ce 0x78c2d98c9a8807 0xc1c0fb824d0456 0x19a418f441584ce)) (q (w 0x3f453d49358cee 0x23f420a88451573 0x11b40b84415857a 0x200c4ea89cc98ab) (w 0x323c1838283082a 0x99c64b8965055a 0x1056008801713a6 0x200c4228a5d11f9))))))) (q (q (q (q (q (q (w 0x323c4b2817501ba 0x5c00889d3055a 0x1054144820b1536 0x724eac267192e) (w 0x10544ea8c89929a 0x99c00b801113a6 0x17f451d88b293ab 0x61a648c8fd0bde)) (q (w 0x237430b8c91149a 0x259412a8387121e 0xa240ed81d503ca 0xab46478c97082a) (w 0xd4400b801113a6 0x326c183826713aa 0x200c485887f05a2 0x105414481e51536))) (q (q (w 0xab46478267192e 0x28e400b801113a6 0x99c18382ad191e 0x61e00b801113a6) (w 0x20c2156c20b108d 0xe1e41b86231476 0x17f42f786451869 0x9540ed81e5070e)) (q (w 0x99c64b828d057a 0x2a0a1c3c1870416 0x21ac2838415896a 0x30c6408a3b07aa) (w 0xdc417488710176 0x81400c83510556 0x325c146889d0c46 0x79400b801113a6)))) (q (q (q (w 0xc1c1338255030e 0x82c0c38ca5070e 0x325c1468017113a 0x6420a438784ce) (w 0x141e2a08a30882b 0x1a841b88ca7106e 0x21c4283887493ab 0x10542818ca113aa)) (q (w 0x32240d9817501ba 0xc1c267835113b2 0x274c13383870506 0x61c10580170022) (w 0x2a0a20acc9704aa 0x6425a84cf860e 0x5c00889d304aa 0x10542fe85f10822))) (q (q (w 0xe744f4441583b6 0xe7a1cec0171826 0x5d2283c3c11416 0x22741ce80dd1912) (w 0x325c00b801113a6 0x2674423439d84ce 0x82c0f28c7313ab 0x325c00b889d0512)) (q (w 0xe761ce830704ce 0xe7454b8c9d030d 0x28e60b488709417 0x10560ea839d0829) (w 0x1b145858b751495 0x267407380e10cc2 0x21c42ed81c90c46 0x61c433878f04aa))))) (q (q (q (q (w 0xe7443b8a0b10f6 0x274c1338c9712ca 0xd42525c0170022 0x21f439e8881149a) (w 0x292c15e8289082a 0x61c183887710e2 0x274c1338c9712ca 0xe7412a80170022)) (q (w 0xa3c0ea83869497 0x292a1c3cc9704ce 0x295a525c18706e2 0x25945058a4b03ee) (w 0x444e98267192e 0x282e1ce8187002e 0x23ea525c689063d 0x78c1158a4b0662))) (q (q (w 0xd441c585b30416 0x2cc2526c30704ce 0x19840bc8a578a76 0xee401286a916be) (w 0x19b433982fb064a 0x7241a8838b149a 0xaf446b87ad112a 0x8ac14786170512)) (q (w 0x99c2d9820b03c6 0xba405188f9060e 0x82c14481e30552 0x325c4b28307107a) (w 0x5c00889d304ce 0x2a5c2d9818704aa 0x27a2526ca0b073a 0xe7404b8095075a)))) (q (q (q (w 0x78c15482e8875b 0xeb415682a98512 0x16cc64b8267060e 0xab6505839d152e) (w 0x114c20f8a571831 0x11c0bc86a9078a 0x94433982fb0b7e 0x7e45258935064a)) (q (w 0xa0c0f189330456 0x64c27e86670cc2 0xb440e486890772 0x172141c0a30c46) (w 0x19b418e43ad8db2 0xf8c640431d864a 0x1054421432583f2 0x210a20aca0b0416))) (q (q (w 0x146c2cf44fd81fa 0x13f407e883b0cdb 0x13f6299854102ea 0x72068c0d10cd9) (w 0x344336c17508da 0x3442bc883a81a3 0x1ada068c62305a2 0x20c45c1842f0bd6)) (q (w 0x4461985db01a2 0x30c05d80bf12ca 0xea412a8a0b1572 0x105414481e306ae) (w 0x274c0c385b30506 0x276464b8a4d0022 0xab4183826706a2 0x37452f4415802e)))))) (q (q (q (q (q (w 0x236c27e866d1267 0xaa405f80c30506 0xc1c1058289051e 0x444e98267192e) (w 0x2a5c2d98255002e 0x29343118a0b073a 0x7dc41f40c3830e 0x290c12244fd91ee)) (q (w 0x19b6133830703c6 0x19b6336820b1909 0x227443b81f71055 0xc7a525c1e50512) (w 0x5d429986a90ce6 0x295e43e868901fa 0x32d255cca131201 0x61c65882d106e2))) (q (q (w 0x274c1338c9712ca 0x17825afc0170022 0x20c428e842d080e 0x2ec3cb884301a2) (w 0xd5c4c989d90146 0xb4435081c906a2 0x30cc1238289013a 0x32540f2828f08c6)) (q (w 0x1a3411982550b46 0x61c5258c8303ee 0x25945af84fd060e 0x444e98267192e) (w 0x320c0fb8847002e 0x325c4b28b5f1496 0x5c00889d304ce 0x310464340d1830e)))) (q (q (q (w 0xa2404e83510556 0x325c18380d10416 0x346123801704ce 0xaf406881e51571) (w 0x3f42898a1289fb 0xa3c23681751202 0x259415e899309fa 0x444e98267192e)) (q (w 0x3441238c95002e 0xa241058ca489fb 0x3440c38267192e 0x34427e89e881a3) (w 0x1fac0ed866c81a3 0x13f61338a9b0512 0x5d41b880fd0fcd 0x19b40ed828f08da))) (q (q (w 0x13f44c987eb04ce 0x325c0c38c9501a2 0x31520edc01713d2 0x8144e6828f0282) (w 0x27a427e899303b6 0x5c1338c9701a2 0x5d2068cc95030e 0x222c60980c50256)) (q (w 0xa34231894d0576 0x227414481d5192a 0x4ae1338c97002e 0xe7c0dc850702e9) (w 0x253423186530256 0x34444e8c73051a 0x5c1338c97060e 0x64c1dc40d1992a))))) (q (q (q (q (w 0x76e07e81748257 0x76a156c2ad01a1 0xa24147899308da 0x5c3f381db8416) (w 0x264c1158a56873f 0x82c061828903c6 0xd441cf838b0b66 0x34454b839d1416)) (q (w 0x5c1338c97192a 0x13f60c38623060e 0x28ec3228b0d1061 0x12d40f281d50cc2) (w 0x32e41418a83051e 0x188c27e88371056 0xe7c1c585b30032 0x282c156835113b2))) (q (q (w 0x32540688a97073a 0x274c1338c9704aa 0x61c18380170022 0x259452688768507) (w 0x444e98267192e 0xab6068839d002e 0xa0c42180c310f9 0xd441cf82ad0716)) (q (w 0x34454b839d1416 0xc1c1338c97192a 0x30c0ed88408187 0x325c64a830706a2) (w 0x344505801704ce 0x76e20184148187 0x20aa141c3310185 0xe1c141884103b6)))) (q (q (q (w 0x344505839d055a 0x29843fc41db8186 0x2a0c24e84b50a06 0x3743fb83070032) (w 0x29ec23682a9017e 0x1f9c1058289051e 0xe7450580c303b6 0x325406885b3152e)) (q (w 0x99c64b8255030e 0xc1c00b801113a6 0x30e244865e817f 0x34624086b711a1) (w 0x76e2b7855b0039 0xc8a141c3011775 0x7dc12742a98192 0xc76119831c855b))) (q (q (w 0x1b4a1c3c27d06ad 0x87c53d439d8342 0x17436c86ce873f 0x105613583508807) (w 0x74a0eec1dd0485 0x12b41e844818b4e 0x2c5227ec20f0446 0x7dc49b450382ae)) (q (w 0x123436a805c8a0f 0x199c1298a8f0912 0x1f40b9451383ce 0x2c38681fe8ca7) (w 0x1c36368873a8cdb 0x19923cbc48d1669 0x25743ef488b8156 0x23461b8836f121e)))))))) (q (q (q (q (q (q (q (w 0x15b42ab85690fa5 0x15ac2ac88b89203 0x164a49bc8dd0fc2 0x206222ac59108aa) (w 0x137a4b2c8e30c72 0x155c49b499387e2 0xdb44bf8822939b 0x158c2a988c893a7)) (q (w 0x11c41ff4a4b8d5e 0x12bc6104a578072 0x21dc0fb8c069537 0x269c5d14ab98cd2) (w 0x2322586c4d709b2 0x136258ac5570ad2 0x314259ac4d7007a 0x1f8c5afcc790ab6))) (q (q (w 0xdc43e44b838d5e 0x17625d1cba50fc2 0x137a1fdc22107f6 0xfea603c10907f2) (w 0xdec40543fb8c76 0x23a260cc9bb10fe 0x1a3c3eb4c358d1e 0x253401d81749883)) (q (w 0x54a62ac0810512 0x320e0b581750a5a 0x321e413837b1225 0x2e0a644cb5f0d5d) (w 0x22045348c8f86de 0x324e34788729923 0x21e2620cc4106de 0xdc46494c958d1a)))) (q (q (q (w 0x156c40a4c35986a 0x158c2a98c509927 0x28606880a0992f 0x6ba4d9c0d11365) (w 0x34450741af81a2 0x270606889c0941f 0x1d824ecc0d113b1 0x34400e476181a2)) (q (w 0x2276068889c803b 0x294a560c0d11581 0x34400d4a5381a2 0x4e06880128037) (w 0x308a609c0d11825 0x34412a4c2381a2 0x61e068818684ab 0x30f2645c0d11915))) (q (q (w 0x3445054c3d81a2 0x29360688a4c9417 0x76a05fc0d1017d 0x148c2c140d181a2) (w 0xc243d141db8b2a 0x2ab456587e49933 0x326e00e8772955b 0x170264ec14701b5)) (q (w 0x15a44374ca192a2 0x23de34688f69947 0x90a482c68d1209 0x26142ca4ca583aa) (w 0x32a60c28be6994f 0x209a655c55b0fe9 0x1c2657c9131302 0x31e43578cb18ab6))))) (q (q (q (q (w 0x23d42b387e2996b 0x1ff634687fc996f 0x1d5a65dc3590fd1 0x2da44244cbd803a) (w 0x33061f984de997f 0x240a661c3711005 0x156c4644cc58d1a 0x33263ef8cc78ade)) (q (w 0x243c4e9c36f13a6 0x15bc6584ccb86e2 0x25743d54cb18faa 0x333e58a86ae999b) (w 0x1f7a603c56b180d 0x3094411855b06f2 0x334635786ad1302 0x3142669c56d12fd))) (q (q (w 0x33563578c790aae 0xf3266bc6370d55 0x15dc66cc01b003a 0x1f6266dc3fd07ee) (w 0x4c1124cdd86fa 0x6c009876699bf 0x4c00e87a299c3 0x6c64d4ce38036)) (q (w 0xd8c3f04c9b8026 0x339e1b2886099cb 0x12c43414ce98742 0x12a427d8c7c99d7) (w 0x31f62ad86b289f7 0x33b62b585590035 0x33be25b8901126d 0x2322678c56919c5)))) (q (q (q (w 0x44455e4cf38c7a 0x21241b187c8957b 0x21c41b888dc99eb 0x33e61b8877899ef) (w 0x21fa56dc37115b5 0x215256dcadb197e 0x33ee46e8cbf86ca 0x215e474836510ad)) (q (w 0x33d41b783590f8d 0x2b6e1868ada99eb 0x11fe2fa847f0bdd 0x2bd267ec0ef0ef1) (w 0xb4457e4af58cd2 0x340603580a099ff 0x136426f84ab19b5 0x2b8e57186649a07))) (q (q (w 0x11fa682c6390bad 0x3bc3be447f8ca2 0x1a3c64d4d0781f6 0x310463c86af0ab6) (w 0x1aac4d78cf09883 0x310461a4d099242 0x2412568cad1186b 0x7dc33483711942)) (q (w 0x30d464a8ae911ee 0x33823fecad10ffa 0x1f6c40e855b149a 0x23dc0fb85c091ef) (w 0x1f0247bc6170cd2 0x1abc47b89059956 0x23de63c86ad143a 0x287425480ff1879)))))) (q (q (q (q (q (w 0x2bd2526cc350a16 0x293467b4ad183ee 0x22cc50e88fd15a2 0xdb447b8ba31006) (w 0xd6455a8c3506de 0x1dba47bc7fd06e2 0x179a526c64f0016 0x308a2f3c693095e)) (q (w 0x156466d469398f2 0x298e5318c20956b 0x4c00d801d0ecd 0x179c63c886e95a3) (w 0x3bc64e45e78a16 0x21bc08e84b10612 0x173c110863b0ef2 0x101c21083d50baa))) (q (q (w 0x282c2fb85af1726 0x2ae456d8ba31832 0x2ae643f87eb0912 0x1de423085550025) (w 0x27ac559859d18ba 0x2b6c5058ab910ea 0x142c2f38ba31832 0x21ac648887b186a)) (q (w 0x32445e387fd11ee 0x131418785c28bcf 0x179a3fec66b0cd2 0x6cc05045e78672) (w 0x274627f89d091ef 0x26aa505c63b1191 0xf6c2df49ab842a 0x12bc27784111162)))) (q (q (q (w 0x19a430b863d1192 0x2ba607d8b469573 0x23ec55ccab90d59 0x243c41188db13a6) (w 0x21f41b8836d11a2 0x1a3c473868d1206 0x27ec58648d18bce 0x193a481c4a9162a)) (q (w 0x332c43e49d38c16 0xf6c3fe49fb8bce 0x236c45889fb11f6 0x239c46884ff0a12) (w 0xcdc2f3c5e70d1e 0x6fc0d680a08ffb 0x6fe11085d6835b 0x119c0ba48d187fa))) (q (q (w 0x24424fdc3ff0102 0x1ff46684b0d8ffa 0x1a3c48188e6962b 0x2c32481c7fd162a) (w 0x2ae44114b478d76 0x1a3c47388fb06c2 0x1ff448188db162a 0x2c345a383a110c2)) (q (w 0x2bd446d49038bce 0x240c4b484ff1162 0xc344bb880113da 0x179c58a88fb075e) (w 0x239e3fe868f11ce 0x239c4878ce9168d 0x33143fe85e71222 0xff44fe45e78ffa))))) (q (q (q (q (w 0x239e63c88148ffb 0x4a481c53314f1 0x4c56049698ade 0x14c0d78c5d0ac6) (w 0x6be27884f5095e 0x27b62ad856f10dd 0x1ec0ba49fd8f92 0x51406d4a798ade)) (q (w 0x179e34485e69573 0x2b062ac856b1069 0x1dd257ac4ab1841 0x1e4a586c0ef01f6) (w 0x1df258ac0ef01f6 0x1aca5a3c0f10202 0x2a3c3764c2198ae 0x2ebc56d88448ddb))) (q (q (w 0xf6c1718a30986b 0x16942d38af6987b 0x2bde2e18c3d153a 0x31062b7807f02e9) (w 0x270c414835b100d 0x317666187e69387 0x26ec4228375100d 0xf6c0fb8af69377)) (q (w 0x2c3607f8b0c95ef 0xf4a648c55918a1 0x15dc009801d0036 0x155c2b484cb0d06) (w 0x3256162824c8997 0x1cfa576c47715d9 0x32762c884550a6a 0x1b3a39cc7390e25)))) (q (q (q (w 0x3aa655c1950336 0x3ec3bb4cc38192 0x332e2a18c1e998b 0x1de2668c35d12dd) (w 0x1de2670c0f10202 0x5ba674c20f0446 0x2afc0504d0b8ab6 0x340255fc015028a)) (q (w 0x29c3194d01809a 0x25a62ad89689a1b 0x5aa687c57f09d9 0x30341294d11834e) (w 0x34562ad8ce29a27 0x1f3247bc1a711ed 0x3bc3d147cd87a2 0xd643e24d1781f6))) (q (q (w 0xf9c2604d1986ba 0x129c06484ea9a37 0x347e39d840a9a3b 0x344a690c0b10b25) (w 0x50468842c7858e 0x344e25487fc9a23 0x328a691c52f0969 0x12742734d258aae)) (q (w 0x29d607f8a749a4f 0x10c2694c0dd148d 0x34ae03783f10c06 0xfd4574c22115d1) (w 0x34be25085829a5b 0x34c661d803f09b5 0x325255cc4b11571 0xf6c4cd4c958466))))))) (q (q (q (q (q (q (w 0x33a667483189a67 0x90a69ac3e30b85 0x45436442438526 0x5aa69bc31f0642) (w 0x34821c3c145070e 0x7545404d21815a 0x16bc5c985f10022 0x34e618086829503)) (q (w 0xc642d081e50b85 0x18ce05786329a77 0x17c42f681d5056d 0x338c30b8c7c856f) (w 0x342e0a48d0a98fb 0x1b0422ec45d0b89 0x14cc5c84d3d87c2 0x1b2c37980e89a7f))) (q (q (w 0x7ac0fc84a31a83 0xf6c61e8a310982 0x1c36386840c9463 0x2ae6184811d1571) (w 0x2a0267ec0fb19f9 0xe42004a818bee 0x3516096839e9a87 0x31821cec1990739)) (q (w 0x39452c84c30946 0x17e42d789ac9a8f 0xb3c0cd83b89a93 0x352e1198c468337) (w 0x2ae2678c55719e1 0x1946964ab981de 0x194e07d86529a5b 0xc626a6c2a3063d)))) (q (q (q (w 0x9402e4d4f843a 0x83c111877c9aa3 0x34d60fc8d349aa7 0x2db24dec20b1379) (w 0x2adc260867b07c2 0x7dc52e80e101ce 0x8cc5324d5585de 0x1654052815c9aaf)) (q (w 0x1b3c251819d027a 0x3946a384c30e02 0x2af44a040a58a86 0x199209ec2330bc6) (w 0x156c00d415d958a 0x2a062098a80957b 0x24ba661c22f1985 0x6340a8492f8612))) (q (q (w 0x3566032804082a3 0x3845734d5b87aa 0x127c251811895cf 0x357e1af88089abb) (w 0xc1c3414d61904a 0xd440a883569ac7 0xf44603801282a3 0x95612a84ab095a)) (q (w 0x31925a5c4091695 0x84c12e4d6585b2 0x2df60708b7c9acf 0x16525d5c0e71755) (w 0x2c60d083b90162 0x194e0a4855b0ca5 0x35a63138489150d 0x17526b5c2b506a1))))) (q (q (q (q (w 0x12ac5ed4d6d8bf6 0x81411e825c97b7 0x35be31e86b0840b 0xfbc0204d718ade) (w 0x16436443ef80de 0x2dc63b48b709ae7 0x29ea6bac10312e5 0x13f426d4d7783ca)) (q (w 0x29b61f88a6d09fb 0x13f61f884fd140d 0x2cdc2d386a30cf5 0x136c2338c909af3) (w 0x51444981271862 0x2fc10e8763095a 0x1f8c4138865173a 0x1efc1bb837506be))) (q (q (w 0x116422e4c31820a 0x117651785d888b3 0x28be29f84870b29 0x31aa648c3e10991) (w 0x14cc52c4c6b8ab6 0x128425181389af7 0x1d3e36e874e8273 0x2a6a6bec63d10dd)) (q (w 0x1c943a34a9b8ab6 0x3d4083801e9aff 0x335e2b78cd69b03 0x1d6a56ec0bf15b9) (w 0x2b743ef4d838b62 0xe41ff4add9046 0x361601684c887ff 0x61e0aa818716c1)))) (q (q (q (w 0x1f9410e820b0ebd 0x81c10b875a96c3 0x1772103cb610422 0x7a10bc3c70796) (w 0x1df25b0c20f0446 0xd5a6c3c21d0416 0x3bc6624d898a5e 0x362e1658bd2998b)) (q (w 0x36360b780791365 0x1dda6c7cc631171 0x5d40b7807d028a 0xf2c2df4d91817e) (w 0x1f400f4d93878a 0x36560b78175028a 0x1a0a1c3c309070d 0x87453d4d899b12))) (q (q (w 0x366603080c49b2f 0x32f600d80131979 0x123a6cdc6371029 0x190a6cec05d0e9e) (w 0x1c4411d4d9f84e2 0x2dbc2d389350e7e 0x18ec0094da18b7e 0x20d26d1c5d114fa)) (q (w 0xddc3ee4da58c76 0x152c31786a89b4f 0x218456e839e9b53 0x1df256ec8431046) (w 0x2b726d5c17500fa 0x1146864add86ee 0x365605f8d949a1b 0x30d26d6c5330d81)))))) (q (q (q (q (q (w 0x32aa6d7c3af065a 0xf546d64cab8e6a 0x36c630b86609b5b 0x19843328457091d) (w 0x1dfc16882509b67 0x1aca022c0450092 0x19d42634db59602 0x26ae2d789aa898f)) (q (w 0x350a0eec2af03b9 0xc0c64642af88d6 0x273625b89cc991b 0x30d2678c55f19e1) (w 0x3f46624c35875e 0x26562f38994998b 0x25fa441c5e71105 0x17ec4d44d438ab6))) (q (q (w 0x36de3458c469353 0x2bb25ecc51517b1 0x16bc6b64aed8096 0x29de2f38a769adb) (w 0x2412493c509124d 0x1a3c6a5490588da 0x316605f8c589a97 0x18ca5b6c3cb16d9)) (q (w 0x14140d7463388ea 0x2d2e3458b4a835f 0x228264ecb1d1939 0x1a3c69b48a1812a) (w 0x351e1a38d469a6f 0x1ac2335c66b1699 0x249a5a6c46108c6 0x1a346ab49278bfe)))) (q (q (q (w 0x31360738c4c9aaf 0x228209ec68d0279 0x127c33548a18892 0x35562f38d548cd7) (w 0x20024d5c5fb1355 0x341c6d5497992f2 0x33d667a87c49b57 0x36e6009801d163d)) (q (w 0x29ea06cc0d91a45 0x170c44a4d238422 0x16fa6ddc3c50796 0x15c6b94dbd8c5e) (w 0x16c0f68ace9ae7 0x370601f83cc9b7f 0x2e6a660c1031981 0xfc430189a11aea))) (q (q (w 0x2cd407b83cc9737 0x316c4124d7589ae 0x3dc08487a298b7 0x37162568c3a9b87) (w 0x13626e3c10902e9 0x16a42ee4d759aea 0x43407c87a29b93 0x26fe2d089be9b97)) (q (w 0x2b761b8837515b9 0x2b726e6c56b09b9 0xc044a14add86be 0x37462ab88349b9f) (w 0x1ffa01cc03902e9 0x12442c94dd38596 0x82c410445588aa 0x33c43574491803e))))) (q (q (q (q (w 0x375e02e82529bab 0x2d926ecc30f1839 0x2e7c33d4b658a76 0x37761b788449bb7) (w 0x20fe41f84111071 0xffa5eacbd50ba1 0xd7c3f443ff88d6 0xdd44ef4ddf9006)) (q (w 0xddc6ee49df9ac2 0x36366c681729ac3 0x2db42e18c030b7d 0x2db42e14c0396ca) (w 0x36466c888069bbb 0x9842404de18f8a 0x360605f8d808903 0x1e9644687a512c1))) (q (q (w 0x353a446c2230631 0x1a1c5ef4d4f820e 0x11dc5ef88ba9bc7 0x282e505882297bf) (w 0x2f7a3d2c8bb0f49 0x15944794bdf88f2 0x7cc1264de58fc2 0x37a600d8db89bcf)) (q (w 0x37a26f5c4a10985 0xacc32a4de98aee 0x37b66b88de88567 0x27da6f7cc791bd1) (w 0x932653c48d194e 0x165213bc66104ee 0x292c4784df1891a 0x37ce1c688589497)))) (q (q (q (w 0x26c26fac543148d 0x211a4d3c9a70c6e 0x325c47a4c8f991e 0x6260c483aa992f) (w 0x1aba1d5c53f1921 0x127427b4c919a2a 0x19562ed86549bef 0x37e603182130081)) (q (w 0x13c250fca1f0d51 0x278c3334dfb895e 0x1eec1ba875a9bfb 0x37fe00a800d002e) (w 0x2d60b980b502dd 0x267c1ab83a704d5 0x75c3a44e01828a 0xc7c5cf874a83af))) (q (q (w 0x1d2646683e3091e 0x1d22701c4f70f4d 0x1a246368c1d164e 0x12fc6ee47498cce) (w 0x1f72593c53f0a6a 0xdbc3ee4e0586e6 0x1ac42b788c49c0f 0x185c3a488ec9c13)) (q (w 0x1ea444886b312fe 0x34562b78d148e93 0x41e08380f50ec5 0x305a6bdcd7b0d61) (w 0x14942c04c1783fa 0x2052292c4eb09da 0x338a2c0c56b0ab2 0x1b1a705c56b0ab2)))))))))) (q (q (q (q (q (w 0x333c46d4e0d846e 0x384666d85d69c1f 0x2ad626d8ab509b1 0x102709c4ab1bd1) (w 0x30aa70ac07d05d6 0xdbc41b4c2b8ab2 0x1abc2ab8b3e9c2f 0x37443574e198d5a)) (q (w 0x38762b48c229c37 0x2952623c685188d 0x60c4414a558d0e 0x38861d9872c9c3f) (w 0x281c1078223079d 0x202c1b488489c47 0xd424efc9df10fe 0xb146e941d783ae))) (q (q (w 0x389610783d09ba7 0x42c66b8e130b99 0x88c7124e139286 0x1c6e1c6871a9c4b) (w 0x17c223fc23f08fd 0x7cc3f54e278c12 0x30f2714c8771016 0x28cc07080e7164e)) (q (w 0x3e453d4e2b87b6 0x379e1648de69c5b 0x13a4273811715d9 0x139c08a870c9c5f) (w 0x2f72386c49f1676 0x1b943274e3189f2 0x190a372c3e50e56 0x34943574e338892)))) (q (q (q (w 0x196e32d8a129c6b 0x21ba71bc63b0035 0x328c3554e398956 0x18dc6dc4ca3935e) (w 0x31c271dcb4f0bae 0x3722638cc1304ca 0x120c3324dc98c8e 0x318c00d4e3d885e)) (q (w 0x39062ed8bc69c7f 0x1aa2721ca8d0e99 0x258230fc6950c3e 0x932722c2d30582) (w 0x18ec4374e4783de 0xf341e884d69c93 0x15dc00e80130036 0x39366be880a9c97))) (q (q (w 0x207e40e899b103d 0x393e422836b0f89 0x33967278aab19c9 0x34ac5018209079d) (w 0x1eea5cdcb9b0c06 0x34ae3c8878906e2 0x33661f983eb19b1 0xc8c18f81810231)) (q (w 0x2e846228dbc9c9f 0x108a252c4a7094a 0x1b8c24286c500ae 0x13ca5d0ca7112c2) (w 0x178208ec4b1023a 0xb4c3734e518466 0x29743af4e538582 0x395607780fb01ba))))) (q (q (q (q (w 0x9ba515c5af1455 0xa441478e57854e 0xc0c3bc89df00fa 0x396618c83050602) (w 0x5bc03e81450ef1 0xcea72dc0bf02ea 0x39761868691048e 0x396a72fc6171829)) (q (w 0x2b6c60c80bf19fa 0x396e72485d699fb 0x21ba730c11f0265 0x398e26c856b0ab2) (w 0x3974415810b09fe 0x20ac0858e629ccb 0x4545d04e639cba 0x16a449a8323054a))) (q (q (w 0x178c2bf86770b56 0x10245a58a551526 0x5d252ac6870466 0x1a0c09785af055e) (w 0x1454085855909ba 0x11ac09781749697 0x2e86085856b09ba 0xc0c09780390ef1)) (q (w 0x15645a584dd060a 0x295443c8ba110de 0x21cc731851510d6 0x1e3c43688671cca) (w 0xe672e882b0216 0x20403f81d5044d 0x250c67481751c4e 0x19f4097856b0216)))) (q (q (q (w 0x12ac43784ad0d02 0x75625486910826 0x38a440586310b89 0xf541fb8c8d10ee) (w 0x75460384df0ef2 0x295443c886f0ad6 0x1e3c436886710d6 0x42c25684ab048e)) (q (w 0x12a44398e5d1056 0x30a20eac87f0072 0xe21fbc56b07d6 0xe60ea83f71c72) (w 0x1de20eac3ad0ed5 0x2e2c07e8d2d1262 0x21ec3118877043e 0x3974415887f10d6))) (q (q (w 0x87c07e8e58875b 0x28c21fbce5d1056 0x21dc43cc54102aa 0x1e3c43383ad07ee) (w 0x21fc01c88711cba 0x380467443ad8c2e 0x3f44ef83011102 0xeb454f880a87ef)) (q (w 0x35fc1c043ad90fe 0x1a5c2608b9507c2 0x26d45f886710d2a 0x5544368867067a) (w 0x21c42a083ad1cba 0x54fc87f0072 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14942159955973048942596),(9,14631403653),(13,14631403667),(14,14631403683),(15,89070240825456),(18,26391030841349),(23,3136275280045185146885),(28,623986162183982993525640265769),(34,92366560567303),(45,1188972292932182020),(46,1188989885118226436),(47,1188989886728839172),(56,119860996178004),(58,5903665253400882323589),(65,108312365498509),(72,14942214005766452543494),(78,105564995911839),(79,102816283893919),(80,95668115996806),(82,1081708657905456406800761696594807218466168838),(88,436899745752399889),(90,990878240020267153),(95,102815948365981),(97,508967238280945737),(104,139103053308061),(108,117661972979867),(117,207993875130472236912331505668),(131,1144013822027341973),(140,1252047977422446610),(141,117110539018387),(142,118761685827731),(144,117658348609682),(149,88515048620080),(156,10404346509172259651611),(158,972895724394831913),(166,120409074008211),(168,8043622687135627444370),(173,53331682893845),(174,18777576767990946488850379194694352902),(178,131403183644834),(180,8154023897059201384501),(191,4501271293853754974231),(195,554653661560417910808780963936),(196,864796144299262113),(197,14362566807),(205,292768063391244305),(214,106114550341766),(215,1139534415212691606),(223,8707894651363544899717),(230,10773348927049614794756),(234,1652860646737387524),(235,9408695264337355702437),(237,105784588312519601408966686),(238,11476992167),(239,124258908168355),(243,26391299301411),(256,11419197076555677939049360733958707010131013451780),(258,70126220726139199461548168),(259,815242252061605928),(267,64878568857667),(285,10847144907794660253730),(289,92370185240623),(290,126455515512999),(298,65289853522527713026613382),(299,65288230010875997896753202),(315,4169459583008668721190),(321,981896881100972090),(335,36876332954686169194815514),(336,4169419062158102487081),(340,531452246370721811),(342,454892702174330888),(343,125357748953229),(345,16040902827),(347,8560329705973257404581),(355,3579091713406389223441),(363,122105640140007374858846224),(369,3726656680788855390229),(370,105564995944616),(371,864793391425650741),(373,9298118388183951843461),(382,4501537034272000925731),(383,4501537032622934810643),(398,56629009915926),(402,4612194980716322562053),(419,6174711875),(423,972886381230612566),(451,56523665383615327406030995),(462,123616244075262640916799494),(463,1031427131153162388),(469,454916894383251476),(470,623979814031995795379149340713),(477,17114316911),(478,105565197238393),(481,89070240825411),(484,255041340828938943801141018628),(486,887298196832829572),(487,109412279795844),(488,950348591616016516),(489,1022406185653944452),(498,11953868503918762827780),(499,11953940561512800755716),(500,11953940565911115702276),(503,61964864607565883355791493),(507,623990997887369566475305328704),(509,1044961021390069893),(511,116561655931021),(512,1026932878649892996),(513,193140408490507957776205004804),(514,1026937276964839556),(517,179226167279687),(518,179227241021511),(519,179227241136199),(521,14362935495),(522,7010605019008161120418),(545,14942340130748496445506),(546,292183169190877664491053064261),(547,923326993851793540),(549,869299743993495686),(550,986377388634980484),(551,89070240825351),(554,117269937010192386619605008),(556,55531578957860),(558,71335183677927803335647252),(568,1031448573240443021),(569,108311895253074),(574,123160135082128),(575,9408879933364970578089),(576,49515893028487522547644576202355933219),(583,12396644407632368042000),(584,6678464528894581932076),(585,8707876629818814046348),(588,114912656949392),(589,123159329734800),(594,170158797780179414380721013967311155019780),(602,981902380739747986),(611,445906946349367316),(613,1139532216323973298),(615,127007687401635),(616,810740294588071956),(637,968391031631978653),(638,571997517122971441599870042246),(641,46734747377693),(643,486444288650321940),(649,153825576393764435997897452283204170989572),(658,105785363080274845922213910),(675,508960089374457885),(698,1071983720276738214),(699,14631403655),(700,508966138030923824),(704,995412627181248556),(705,1576312102422495262),(726,14647192232167689969698),(730,126459139874978),(742,76473007690320084378886292),(745,8707903660212067082409),(755,974901),(770,990909026748571788),(783,68726658211932),(793,29017208250474767954706438),(805,508963388110790697),(806,1648379043718709294),(807,1648378493627318318),(809,9335038892431375573125),(810,16040444007),(811,255045572327589054522597621764),(813,4169464120147293052964),(821,1260132316336918792846868206885571883733925892),(822,1338767792904755849467804898082820),(841,139102852169908),(847,14757953772948514619450),(864,50583374045252),(865,14352044320389790793794),(866,14499438098204019703812),(867,14647012050793696116740),(868,193138594917351635189179219972),(869,14794586003383372529668),(870,14794766178158820032578),(871,14610172612439680614406),(872,15089733908562725355524),(873,15089787958356128956422),(876,3252489),(877,3318025),(878,3350793),(879,3350797),(880,14351918195407746891782),(881,14462598659850004201478),(882,2251609940124371713167009396408324),(883,14794640053176776130566),(884,3219733),(885,3763523139640452431888),(886,10219793473103403728900),(887,20604616106232043150359809046951886854),(888,3252501),(890,3350805),(892,3252503),(894,3350807),(895,3219739),(897,131407545245776),(899,3350817),(901,3252517),(902,164716273771710582422527523291590125731844),(903,3350821),(906,3219755),(908,3350827),(909,56629211389993),(910,3219821),(914,3350845),(916,89070240825423),(918,193137990638882247014594248710),(919,1148522366168072240),(920,11990680904179520684036),(922,3252551),(923,3285319),(924,2679079),(926,3570132465858263811203232050970677),(927,14499618272979467206722),(928,14610298737421724516418),(929,9335043405925735178388),(930,3285357),(931,15053020595190753755202),(932,23112492623234367724173680579380474965375305547792),(935,2760969),(939,900808995714924616),(941,774708206148550700),(943,756693807639068712),(944,77076142222855768844140678),(945,139648849559684),(947,1026909785281298532),(950,729668911339962396),(953,963859390498111574),(954,954852191243370580),(955,810737003167514676),(956,864780198695960640),(958,1116981777828708472),(966,140203706032315),(969,1134996176338190460),(971,508960090381066257),(975,170159960773531231882384267237159247970310),(977,1008895386771816544),(978,529870376669163829950157144080),(981,117108458356764),(998,66498779121444518171295876),(1001,119860458913820),(1015,66498779234051551420006532),(1018,119860459012136),(1022,1031443076219551877),(1031,76775202215699648395091997),(1034,119860459044908),(1039,8486529189183997968420),(1047,8080516166485946712196),(1050,119860459110452),(1055,7416487432919978786868),(1062,837765198806908986),(1065,1139532214243139642),(1067,1135024766324490293),(1070,123709890470023),(1072,12483231802),(1076,8154447271713762754692),(1079,119860459208768),(1084,26088634968572637987587968842317766662),(1089,4161183766),(1091,990909029164671124),(1093,508967234253758473),(1094,1031423832416747653),(1095,1026913082406707240),(1097,7859155233203050152083),(1099,815240603533221972),(1101,4501537037571811065906),(1102,58337570675921678262050950),(1104,34564086254850300066267488124841107589),(1106,8117526774615312072845),(1116,138553096503420),(1120,125909316083791),(1122,14631403632),(1124,136354073247864),(1126,2292179709278148300181285718179856),(1128,8707894651364685750405),(1139,139102852055084),(1147,95668317429894),(1152,139103053717532),(1153,121509256011858),(1154,9335119975916029411356),(1162,8449599696438547857609),(1163,51682885484566),(1164,53332152950815),(1165,62129319985199),(1166,71333670855769177309012108),(1167,531472588946685983),(1168,139104060448981),(1169,2150158270771006118228631549427716),(1170,105565935583377),(1171,1040449724913057961),(1172,7933045816476425502770),(1173,986391134744920196),(1174,1026915284316102803),(1175,124259512311955),(1176,99517413482644),(1177,671105071203450965),(1178,6644285478),(1179,1135028610454421532),(1180,563003286043754525),(1181,106115422715932),(1182,8707732492637753811089),(1183,121504424476780),(1184,60480052051990),(1185,959366238378950813),(1186,855786745484271773),(1187,571996608583481896766594908208),(1188,120960776315027),(1189,118761685950662),(1190,995408229403304106),(1191,531485236082262057),(1192,2072685),(1193,124259512524978),(1194,139104060350621),(1195,1071983720276500646),(1196,436900846606229533),(1197,2089023),(1198,16980287645),(1199,125908175700131),(1200,2150158270771006118235229424582662),(1201,2292179711394543328832672076382214),(1202,9335119972063175688236),(1203,136904701681880),(1204,139103053258885),(1205,12147687464),(1206,12147228712),(1207,837758600931737658),(1208,7859114700806403817619),(1209,69219378967641615043182724),(1210,954858789118541908),(1211,11342381120),(1212,136347495333928),(1213,11341922356),(1214,8412530542063915925548),(1215,139103590645933),(1216,16980418733),(1217,436895897662758932),(1218,16979435613),(1219,47834460618772),(1220,8302007716801749876872),(1221,574473094970082794893887996036),(1222,990912329042010260),(1223,17114341563),(1224,125357278396474),(1225,8449599696438547783828),(1226,4161183782),(1227,279798025256529416402686427142),(1228,574469467638996418572978274436),(1229,56631627382820),(1230,3557064724),(1231,104466155282579),(1232,8560320698775009566884),(1233,8523368657784919367830),(1234,10805829728),(1235,1139538264577581261),(1236,1040457421158719657),(1237,1139537714687090857),(1238,9335097462319832539309),(1239,139104060399829),(1240,1062977070912282820),(1241,6899884012822066233478),(1242,563017030879158357),(1243,774704906203734060),(1244,102816283836479),(1245,138550546104385),(1246,8707705475438841536675),(1247,124805643599973),(1248,1148524020670529670),(1249,102266662387777),(1250,1022438076189417620),(1251,16980385949),(1252,7859218286896838000776),(1253,2072669),(1254,995415928467324956),(1255,8301940143016130019464),(1256,139102651064477),(1257,1648378493828644910),(1258,139650056618004),(1259,8449410519962276364451),(1260,1148522920890466438),(1261,8781695141208057897161),(1262,1135030262943187009),(1263,138551351525548),(1264,1040449725517078678),(1265,16980344941),(1266,8707908163813708046537),(1267,959382182505381981),(1268,104466155413667),(1269,88521222914112),(1270,1139532214645792832),(1271,531476438915391510),(1272,35738288791561),(1273,139102919499930),(1274,508966138030718993),(1275,508966138030858257),(1276,59380540940324),(1277,524947030216778343764529938564),(1278,1139532214645030940),(1279,990912329042010308),(1280,120411020517574),(1281,8560320698775009304709),(1282,124259244089522),(1283,1040457422299799716),(1284,1139531116543770772),(1285,9150652539580336504876),(1286,193137991266184144307630505990),(1287,2072787),(1288,56627600588808),(1289,56628070391844),(1290,7919255559),(1291,56629009989673),(1292,1040457422434017446),(1293,508960089106333704),(1294,136904701681879),(1295,563009333827960868),(1296,8560320698774203957381),(1297,64875145846825),(1298,91817140174870),(1299,1139523418619879572),(1300,8117490725474308169876),(1301,1062976521021759652),(1302,136904567357641),(1303,508960089911697440),(1304,2048751176628414411501050836254726),(1305,454910296172298260),(1306,508963389520125997),(1307,3726679198787327926301),(1308,66800973817955370804969525),(1309,486444290798067748),(1310,486445391383535689),(1311,508960090381426720),(1312,508960089106317320),(1313,8338788606713825362083),(1314,1031423832416952468),(1315,50583374045204),(1316,9334975835989278490781),(1317,139104864895072),(1318,2251609940123707495251472887627780),(1319,136904701575369),(1320,531485236082286662),(1321,869292046472691846),(1322,2454426607009606120078737112637446),(1323,69219342056131922356371597),(1324,414377898519330836),(1325,1031448570488528965),(1326,55528894308372),(1327,563009333223923732),(1328,563003285440184340),(1329,4442367695447091975749065837281414),(1330,531485236082286630),(1331,3286111874179291240596150509764612),(1332,139654889734197),(1333,139652809531549),(1334,69218973125754596474650758),(1335,8560081976655523119253),(1336,436889300727308305),(1337,102266125385793),(1338,1139529467276443805),(1339,3557081110),(1340,9334975827192111595665),(1341,102816485245076),(1342,70126147164364328548991108),(1343,139650862653469),(1344,75264155698214696579039400),(1345,127007687327907),(1346,4612172462718655569941),(1347,508966136890007597),(1348,69218936178207301413707815),(1349,106114684551231),(1350,3252549),(1351,14351864145614343290884),(1352,990887036314615953),(1353,531478088451285062),(1354,8117409653533988520083),(1355,1040434329870999715),(1356,508963389520060457),(1357,1139531116677914781),(1358,454910296507842580),(1359,5111642645618381422474414063616041),(1360,508966136889843753),(1361,1139541005369638956),(1362,531472590490353686),(1363,67626139820100),(1364,140200685731974),(1365,102265051390005),(1366,1026915284315185189),(1367,995415928669397190),(1368,12752158772),(1369,14497276051),(1370,8449581680390569173140),(1371,454910297178931221),(1372,118210050629779),(1373,1139541012483276844),(1374,1139532215451099283),(1375,463042169349179571497212215443),(1376,995412627718119476),(1377,995415926924337330),(1378,2292174757820739162940200003551238),(1379,9297974263098257735804),(1380,56629010014249),(1381,1026915276597567525),(1382,130300517498972),(1383,9777071615334374490116),(1384,125358956970084),(1385,4169419070954866581540),(1386,702597279286370332),(1387,508967237542289425),(1388,774654873324322857),(1389,138551351525429),(1390,1117018610058854465),(1391,118761685827743),(1392,76472675437231183485968532),(1393,1148480032755671088),(1394,508962288599408688),(1395,50583239565331),(1396,8449491586404232265861),(1397,56631627399209),(1398,3763460089245669244944),(1399,109406776270916),(1400,70126220964796988389924912),(1401,123314344747336099095494722),(1402,990912328840470685),(1403,2048763556028991764277431701413894),(1404,8560320698774204096645),(1405,436895898602283028),(1406,508967237542551600),(1407,486444291670253609),(1408,9335119980317432512564),(1409,837725059920863261),(1410,954865387664212033),(1411,1062976521022054601),(1412,53332421550100),(1413,62129588445220),(1414,89070979162196),(1415,973055026759360682935169073188),(1416,119687825596956837415600194),(1417,5704802324),(1418,1134996177076527228),(1419,123314971882583162079371284),(1420,508960090515742797),(1421,3615787041520936583203),(1422,6510207008),(1423,801729803912790148),(1424,508942496181854240),(1425,1139541009463378020),(1426,1819515279467397166),(1427,16783471070798656966043445651969196036),(1428,7583948848),(1429,436899747496984607),(1430,436900847009046560),(1431,8264956587270854148140),(1432,153826074712310752356334116195437035700228),(1433,90712930852902),(1434,990910679573217413),(1435,59380406231075),(1436,864785694038827049),(1437,544987237797502998),(1438,1139541013222342768),(1439,1139541012483776624),(1440,531457194978435094),(1441,508966138701799465),(1442,2028404384168011847711556643110916),(1443,1116992224263053432),(1444,64875347271702),(1446,16980254925),(1447,124259512541362),(1448,837768498012233768),(1449,564532698138107373520033136656),(1450,1062976521022021796),(1451,69219341839917901845012500),(1452,7584186447),(1453,6510313551),(1454,563017031214661709),(1455,139654957080733),(1456,1031423831544316016),(1457,97314363261036),(1458,68725584339012),(1459,815241702440730736),(1460,105565196886075),(1461,454910294360227845),(1462,250093812170447533423001124868),(1463,59380809375812),(1464,118478899763831958443261998),(1465,8707894651363544965293),(1466,61026049794084),(1467,4501537032622934736915),(1468,53332488216599),(1469,58830650449961),(1470,46733808017427),(1471,124259512262803),(1472,14610172621787475607558),(1473,17047724060),(1474,4612194980717128228937),(1475,4501537039771236974642),(1476,1116992225403764856),(1477,99516809453715),(1478,69217681669002059599462444),(1479,486444291267928132),(1480,486444291267928137),(1481,8560329705973257404578),(1482,563005485335552041),(1483,144295842330118957532808900163662967341062),(1484,56628070391816),(1485,567044850271465209527587192966),(1486,117110539198628),(1487,1769950940862922756),(1489,138551351279669),(1490,138551350435869),(1491,508963387104108580),(1492,76169337240737896247361660),(1493,454910295165779973),(1494,1062977070777917636),(1495,102266662002753),(1496,2393537278866775064637289384689668),(1497,959382182841319572),(1498,35666890761363059643064389),(1499,990910679572963476),(1500,1040457421292904614),(1501,119860459159610),(1502,140195651797014),(1503,4169401060404647960605),(1504,4169401056556357263389),(1505,140194645164073),(1506,16980484301),(1507,2089190),(1508,136904701550793),(1509,17114644673),(1510,139094060081172),(1511,139104127582380),(1512,16980410540),(1513,508967237810782253),(1514,71335183677961896250147016),(1515,486445391383273513),(1516,117112082866309),(1517,1139531116745236628),(1518,990910679707459780),(1519,117655663714383),(1520,8412553066102185599013),(1521,238717171549937672),(1522,4169459609950059102241),(1523,508960090515644448),(1524,76473118411316372855619747),(1525,99517748903973),(1526,8449446546009173213228),(1527,534852968530387144605004767330),(1528,68726725304412),(1529,454892702644117542),(1530,563009333827960900),(1531,4612194981816908029993),(1532,2150175607069896720337866078683142),(1533,454910296977907782),(1534,463926290513526825),(1535,4169450602749328105513),(1536,563012082607079492),(1537,170157966688113974223202846770516189036548),(1538,99517815881786),(1540,60480052248617),(1541,990912328638914717),(1542,53332622319625),(1543,62129654865929),(1544,8523427204579470934178),(1545,869290396399935622),(1546,486444289657053225),(1547,119989614136321549866778630),(1548,138551351410741),(1549,59380406312996),(1550,486444290798026772),(1551,414379000178581533),(1552,1139540453801738308),(1553,119860459159732),(1554,9335169524312118607992),(1555,1026919682362613907),(1556,990909029500354717),(1557,8080633273820288024716),(1558,563012082741321764),(1559,114912388489360),(1560,1144031415488192577),(1561,1067478470241067140),(1562,138550948823105),(1563,138550546104379),(1564,864776898751234107),(1565,68916741670855888258367620),(1566,454914145604149284),(1567,7785341243557791547526),(1568,9334975827192111595653),(1569,954875284611965077),(1570,2150185509078721673959301611405318),(1571,4464575992130506924070),(1572,436899746289295377),(1573,1071984270166532259),(1574,118780356360881986638880774),(1575,8560320664682497744916),(1576,17047437516),(1577,8449581680390569533588),(1578,61963942288379895728021637),(1579,121501739794500),(1580,76774906955189633609343124),(1581,9297974255401676275756),(1582,1135006073418686504),(1583,486445391383207977),(1584,119988322805682997972582406),(1585,986392784549593245),(1586,6899875013320668119180),(1587,1031423832416870548),(1588,563003285440069652),(1589,9335038892430503157900),(1590,486444290798067732),(1591,8449599694786998206597),(1592,58337570657900681810362502),(1593,1148524020402372778),(1594,66498447125092136012382340),(1595,207998410152006948694886785030),(1596,2072781),(1597,16711884999),(1598,9335061419774287126624),(1599,15952379012785535331404239574199746564),(1600,563012082606833700),(1601,56220954281838906400981132),(1602,810740300292562984),(1603,139654889570357),(1604,17047724189),(1605,1067479020399337635),(1607,139654956744769),(1608,1139533864718540896),(1609,9335047908976412041260),(1610,463906498767298596),(1611,139654957080672),(1612,8264983616569360810080),(1613,119861130395734),(1614,118780872923781789446062112),(1615,1135012671294603304),(1616,139094999711780),(1617,1139540462392574016),(1618,95668787273893),(1619,9334561461385602269201),(1620,4169401049958616137759),(1621,98832563738330700483633158),(1622,1008898681950707761),(1623,139653345673260),(1624,1139532215987372060),(1625,1008905280966885441),(1626,139102449279060),(1627,1144053408404865052),(1628,810740296265924657),(1629,837761894030155816),(1630,119860459274312),(1631,954865383973224501),(1632,990910679573143685),(1633,1703885827184854609008989537615876),(1634,89070979162164),(1635,1139547059998924920),(1636,1139547059998621724),(1637,436896998315434013),(1638,139102516117532),(1639,139104865656952),(1640,6862918458832794951709),(1641,1139536614101721245),(1642,17047724245),(1643,139103590523037),(1644,981901830245621894),(1645,125908712857797),(1646,1008892086827352117),(1647,65893984251321865720864930),(1648,864790645130305600),(1649,123159933714528),(1650,1135009372759621691),(1651,102262970974261),(1653,124259243802771),(1654,121510330343571),(1655,121510330073116),(1656,139103053717600),(1657,9335169524311380041848),(1658,864793395117391900),(1659,1135023667215499317),(1660,7084279387717310062645),(1661,1135023666812846133),(1662,76170444067893170131173429),(1663,4169459609948582846505),(1664,110512596828297),(1665,1031445275444158612),(1666,9335083949869669654692),(1667,1116981778567045240),(1668,139104060350560),(1669,9335038892430503157908),(1670,29017097570010325697396745),(1671,4353868498392762802198),(1672,842260552029995148),(1673,1031443076353794181),(1674,1139533865859391584),(1675,1008895387510153312),(1676,98966516015163),(1677,802215371997000544479961743364),(1678,531472589483319315),(1679,224306144018503),(1680,53332622581777),(1681,842272647731814548),(1682,1139532216055365696),(1683,950324398870159430),(1684,81919790997589),(1685,138551351476359),(1686,1031434827197554821),(1687,12913148740845991256094),(1688,68916741670855888258506900),(1689,463926292661215268),(1690,454917444138770437),(1691,1764762774113387491315339862605828),(1692,124258908332213),(1693,8375637058863158304836),(1694,454911396825112612),(1695,995354898055471177),(1696,163423802475829895813851561988),(1697,1139536614504374429),(1698,1031443624230297773),(1699,119989282180496616283414534),(1700,9335092958718527447213),(1701,463926292795433001),(1702,531485783086219311),(1703,815249400700051589),(1704,79791760641907464358461449),(1705,9150616484391481917560),(1706,20272775686898107076244985668524384262),(1707,60480052568105),(1708,7416473913328091103365),(1709,7416329789343385296965),(1710,1252047431223459863),(1711,837764097080041516),(1712,138550545227805),(1713,124258908332195),(1714,6899870508621260685452),(1715,70124191570778093303955589),(1716,4169419077551936512045),(1717,842270998598598823),(1718,1040457421158686884),(1719,139102986543277),(1720,139101979648157),(1721,193140711459882176623574925321),(1722,66498890031626627358892166),(1723,102816485113893),(1724,37783285749467202860687395),(1725,9335115397541893799956),(1726,9335119974268373672000),(1728,6899897530218219479152),(1729,8449631197442186706988),(1730,414377897445457925),(1731,9150400307211321622648),(1732,1017933924859789482),(1733,508967237810921517),(1734,544750141135454404167666401414),(1735,76169853763090456987803772),(1736,544750141209182833666945351724),(1737,7248584771),(1738,66497819940298878983766128),(1739,842272647731642501),(1740,7674638256168252833925),(1741,9335119980317432447020),(1742,29017208385604196312883204),(1743,130307430383661),(1744,147018932215537896646305129084232128643112),(1745,574473397570499607670585401508),(1746,8744788135111843749940),(1747,85770296492097),(1748,563017030409297997),(1749,614084756788930541569180844152),(1750,121509256028245),(1751,138550948732993),(1752,130299712094256),(1753,101553938307238249435103248),(1754,9335083946572611223604),(1755,463926292795432998),(1756,981896880899375238),(1757,15301369892),(1758,563005485335814212),(1759,16782842217052138693245135130174996484),(1760,887299847174111366),(1761,8265100700813488201824),(1762,68916741670850387210559620),(1763,8117526747124300087429),(1764,531486885618180166),(1765,8265100711259184210016),(1766,7859258844035113263252),(1767,959369537115160733),(1768,9335047913926362038324),(1769,92363339210797),(1770,16980287584),(1771,79791760641907464224243716),(1772,3984951630217435586597),(1773,973057747469680141503882641412),(1774,2048746222752747775117194059366404),(1775,1135009371953569832),(1776,544750141209182828712700510236),(1777,544987237797503046),(1778,9298154421375527026716),(1779,508962286250303526),(1780,14631403698),(1781,50583642480660),(1782,1139530564438958237),(1783,16980328626),(1784,508960090381090833),(1785,1008908577555357759),(1786,436896998315237396),(1787,118210788769875),(1788,59243748495756043683463301),(1789,120411020517526),(1790,1139531659587747888),(1791,138550008930369),(1792,77075920884451479804682387),(1793,945864783466389590),(1794,85769423691821),(1795,85769423691829),(1796,1139540462727831664),(1797,1008927826861334624),(1798,119989687923290146848423940),(1799,139104864895060),(1800,8707894651365021622436),(1801,76473007690320082432835741),(1802,5111694635776075894001662027694213),(1803,954862082686722077),(1804,139102516519024),(1805,1139527817404776500),(1806,9335047916675745136820),(1807,52230963503135),(1808,193137688407427343357300572166),(1809,69823915650907828718575762),(1810,8449559144797226287238),(1811,614088083364364582276597874854),(1812,8412580083309285474341),(1813,250093207523070283724399869958),(1814,959369537115160723),(1815,292184680348129662029934215184),(1816,1013430876867567812),(1817,130307430506668),(1818,139102516674624),(1819,1067479020399337619),(1821,5132016674574107112406196358889606),(1822,574464934056645516159544574000),(1823,7527127368818981314707),(1824,2089063),(1825,2761029),(1826,18777495598732707710884511605890203654),(1827,238717171549937702),(1828,8744788135112649056320),(1829,990911779286196428),(1830,9335119974268372779052),(1831,10256921177020896165906),(1832,531481387455791145),(1833,121198982731834944844447750),(1834,6198835678227706191925),(1835,102266461053090),(1837,567044850345175619681226358848),(1838,105561236873257),(1839,1067408641587847209),(1840,7969961801734012698760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d2e42486991369 0x21fc01c8871153e 0x2d2c43f4a9f875a 0xe61d6803910e2) (w 0xe7c18c820f07ed 0x2a7c43b80390602 0xe672e882b01fa 0x371a1d6cc7102e1)) (q (w 0x2f1c48343f780fa 0x2a7e1f186c6920f 0x14925a5c1970b21 0x14963738aed0eaa) (w 0x312576c30118e5 0x18ac55040338066 0x1a5c29b86a89743 0x301e1c58320978f))) (q (q (w 0xc62639c6dd0ee1 0xdc63a4c8d8202 0xde2248c2b0292 0x30ae25484ff09b1) (w 0x31c413281610519 0x33b40b74ce99826 0x57e0af8c709aff 0x2c2a5a5c5431695)) (q (w 0x15043cf4dc7982e 0x341610a8d048f3f 0x371e3678dc712c1 0x38e62a0862314bd) (w 0x38e272cc2131ac9 0x2a162a08623150a 0x38e624682d30ccd 0x359a72ec6970e81)))) (q (q (q (w 0xddc3b6406380c6 0x398e2b485769acf 0x15da732c9810eb5 0x156c2bb4e678c7a) (w 0x39ae1b1876c9cd3 0x39b62b485570aed 0x1abc3dd4e6f8f76 0x39be1be8e6f06fa)) (q (w 0x2f6c3ad86811bd9 0x1de4695836d14ea 0x5407f8133036a 0x13400b800d009e) (w 0x39bc3b64bdb8f12 0x5c006801517b6 0x399c35a4bdb8f12 0xccc3c04e639cc6))) (q (q (w 0x155c4bf87af14ba 0x541bc875b1cc6 0x250a731c017001a 0x347098ded044e) (w 0x32043da4ded802e 0x250c0f28a450f5e 0x12ac6f687bb1bfe 0x137c26c83d50d02)) (q (w 0x15ac2ac85769287 0x1de40e389431c27 0x41419681330652 0x34027801517b6) (w 0x264049804d002e 0xf5436087a69287 0x1e64241842d09ea 0x13c2a088790b2a))))) (q (q (q (q (w 0x14c02687950086 0x21e6186832d0f02 0xe341c983950ddd 0x1eec3da8ca71642) (w 0x1de43ce804310f2 0x1e040aa8015001a 0x9c400b830d065a 0xe3459087b48ddf)) (q (w 0x1bbc3d78a45180a 0x1e0400a800d0ef2 0x5c1868cc5065a 0x30141c584148ddf) (w 0xb141ad83b9109a 0xcb43c086ef0f0a 0x2640498193038e 0x1de44a187750136))) (q (q (w 0x5c00680150f46 0xd3e523834e882b 0x374662876d0a86 0x13402784150266) (w 0x250c3ba87a300a6 0xc3400b8015001a 0x14c027834e882b 0x10561948414869f)) (q (w 0x31b45be8c171621 0x1e543ce804307b6 0x101424d842c8ddf 0x262c12d8a49080b) (w 0x1ebc3da86ef0f32 0xdb40f2875b12fe 0x24c029804d133a 0x250c3ba84150f12)))) (q (q (q (w 0x96e00b8015001a 0x10c3d7830f1bb9 0x1dd407380e10f3a 0x1bbe00b8015001a) (w 0x25fc43cc36d0f09 0xcec12d84bf0dde 0x1db43dd81b50ef2 0x150c29f85410a6a)) (q (w 0x1dd43d186910a66 0x5c00a800d1286 0x1ed2377c4150f12 0xf542168799147e) (w 0x120c27a87a70d82 0x13c0c986ef0b2a 0x1dd43d18053009a 0x5c00a800d1286))) (q (q (w 0x5c1a787748ddf 0x13c377813301ba 0x344a18015009a 0x1ebc4bf875a869f) (w 0x543c08e5503de 0x1de2524c017001a 0x1eec524833304b6 0x2c241a785330a82)) (q (w 0x4cc06e810f133a 0x1dd420a87890dde 0x1e8c026804f1286 0x43e00b800d002a) (w 0x39a212dc6230cbd 0xb42df434f8ade 0x1ce411d441593f2 0x39b435746ef881a)))))) (q (q (q (q (q (w 0x1ed430b8bfe8e73 0xd743dd8cef0d66 0x54006877906be 0x2046ff4943802e) (w 0x5bc0a485771bda 0x1eea524ce1302ea 0xf5426e84cb06ee 0x389c2d0867d0b86)) (q (w 0xdcc3ad8d450f5e 0x4bc0f28a490eda 0x250c4268c050632 0x10c3c08a550f62) (w 0x14c02887950f3a 0x1e6404d80990126 0x43c27f87a70a2a 0x543d18779020a))) (q (q (w 0x1a441948017001a 0xdbc3b644cb865a 0x3400a856d1287 0x4b45044a49802e) (w 0x25fc31e85770802 0x1ed42448a870eb6 0x1e8c52486b30c2e 0x1e2408785150f32)) (q (w 0x5400687790996 0x29262658d2b002e 0x2bd45edc0810aed 0x15da57ace1302ea) (w 0x5bc0408bff8292 0x6d457a4ca782ea 0x1db4426875b01fe 0x24c1be836506f6)))) (q (q (q (w 0x3400a809b0132 0x29242658789002e 0x56c2448e1895eb 0x1db41bc875b1cc6) (w 0x3400a87a312ba 0x43c28a8799002e 0x1eec52484cb0f12 0x335c2bb44cb95ea)) (q (w 0x1b3434f8d549493 0x1e543ce80430af6 0x1b2415f824c95eb 0x164416381170e5a) (w 0x34f45938af51676 0x38452487af16f6 0x21344ce8d0b01ce 0xccc3c0836103de))) (q (q (w 0x24c3ca879d0086 0x1dd43d1809b0132 0x1db40da83af0d42 0x132c0068015002e) (w 0xafe087812d0f0a 0x172163cd431491 0x8bc126824f0152 0x1e5402186d90d8e)) (q (w 0x934054824e9493 0x1ed4585874695eb 0x8bc38686d10af6 0x1e543ce80430466) (w 0x2e0259dc4170d12 0xe1459d899515ea 0x34f40708a490e3e 0xccc3c08a5d03ee))))) (q (q (q (q (w 0x10c16387af1756 0x1a843ba87a30f3a 0x5400b876d075e 0x138428f8417001a) (w 0xbbc265810f0d22 0x1e2215fc2bf04e2 0x16bc30342c78652 0x27ec31c85d90bae)) (q (w 0x19142ba87b093f7 0xb241268afd0466 0x1ed44fd878503de 0x6d4348805300a2) (w 0x1e0457b87af025a 0x10c16387a30666 0x132c3ba87950f3a 0x1e6400b8015001a))) (q (q (w 0x8922bac10f0a12 0x2bdc3d785751302 0x14243cc83330f02 0xb1c18682bf0f4e) (w 0x1e8c3ca879d0086 0x1db42658775021e 0x8960068015002e 0x35c42bb855b15c1)) (q (w 0x2147348174857f 0x24c15f822719ae 0x28a2113c017001a 0xf54217849b08fa) (w 0x1e740218b270d82 0x1dd40498053009a 0x3400a87a30996 0x43c28487a7002e)))) (q (q (q (w 0x8543d78e2b0f32 0x39c070836d0eb6 0xcb412c8789133a 0x1e7402181e5044e) (w 0x1e8c3bc84cb0eea 0x89e00b800d002a 0x5400683590ef1 0x342c2bb4259802e)) (q (w 0x5d40408259109a 0x26c04c8093069e 0x1e2443c832d0f12 0x3400a8779065a) (w 0x36c41454259802e 0xba4137864505a2 0x1ec43ad85f50f6a 0x30141c68a1706b6))) (q (q (w 0xc6433f82ed0602 0x89c12c87810676 0x26c049805300a2 0x5c00680150ef2) (w 0x1db4087812f0d22 0x89400b800d002a 0x33e2112c10f025a 0x89e00b8015001a)) (q (w 0x1e246028cc517d5 0x1eec3bc835f044e 0x5400b876d044a 0xac6a04259801a) (w 0xbe417d84c30982 0xafe3ca80430cf2 0xd3e364832d0f01 0x1e243ca879d0192))))))) (q (q (q (q (q (q (w 0x2984251834e88fb 0x1eec3ca879d08fa 0x35143d7434f8f12 0x11f62648dff07c6) (w 0x35143cc8c3d0f5d 0x1b043d38dff0a12 0xd7c4268541021e 0x26c26587750ef2)) (q (w 0x89c3c480990126 0x543d182250f76 0x96612c8017001a 0x2de41a7802b08f9) (w 0xafc190831f04b2 0x43c05882270f12 0x1dd41af884d0a82 0x26c11287bb0996))) (q (q (w 0x1e8c3bc80990126 0x1a2400b800d002a 0x9666fb87a6844f 0x14c02786c10982) (w 0x132c3ba8541069f 0x5c00680150f46 0x267423e87888aeb 0x1504087802d0056)) (q (w 0x1e8c26587750f76 0x11f600b800d002a 0x13c5308a4704b1 0x132c3ba854100a6) (w 0x5c00680150f46 0x19346ab840c84b3 0x2b1468e87350ed2 0x15ec49187410e7e)))) (q (q (q (w 0x35e43cc85090f4e 0x1ebc229861f1462 0x35142ca85910f02 0x37fc1d982bf065a) (w 0x1e740218d2b06e2 0xe4c2a0810f0f2a 0xd7c426847d072a 0x12f404c80930136)) (q (w 0x89c2ba87a304b2 0x8943dd87790d12 0x5400684cb0eea 0x105c5244227802e) (w 0x8bc72784e10a3e 0x31844ce80e71246 0x10c36687410df6 0x43c34887950f3a))) (q (q (w 0x15043448ae705de 0xb1c3d182250f76 0x342658775044e 0x1ed212cc017002a) (w 0x150434a86a90c36 0x1eec3d184cb0eea 0x5400b800d044a 0x3745ff816e857f)) (q (w 0x6d4228845b14be 0xd9442683af02d2 0x1dd411287bb0a82 0x26c16387a30996) (w 0x5c3b680990126 0x11f6113800d002a 0x2c2406e8bdb02e9 0xafc23e82590a42))))) (q (q (q (q (w 0x1e041d78169036a 0x1eec1bd875b0666 0x1e8c2658775044a 0x5400b876d058e) (w 0x329a12cc227001a 0x6d412c84c901ba 0xd9442683af02d2 0x1e8c26587750a82)) (q (w 0x1d6c04c80930136 0xb1c11287bb06f6 0x5c006876d044e 0x150c1a74225802a) (w 0x132c3ba87a3044a 0x89e00b8015001a 0x13c24e849f1c05 0x29143d7425980a6))) (q (q (w 0x1e6427b83db0d02 0xafe029804f0a12 0x29242e08b110f69 0x105c3ca831903ca) (w 0x29143d78b6d0a3e 0x1e9c2bd80df0086 0x1e041b9875b057e 0xdbc3c480dd065a)) (q (w 0x67c2ca8453021e 0x256412c84c30056 0x8942a186910ef2 0x3426587750f46) (w 0x1e741138017002a 0xdbc3c4835d180a 0x5400682250ef2 0x1eba113c329002e)))) (q (q (q (w 0x1d6c3cc8a371302 0x1e9c1bc87bb0a12 0x89c3c48ccb06fa 0x1dd43d18225021e) (w 0x5c00a800d0996 0x89618682c6821f 0x13402780fd139d 0x5c00680151ace)) (q (w 0x9662328498844f 0xd7c2d78c050d05 0x5400687790f62 0x168453e42bf802e) (w 0x102430381e51ca2 0x1ed415f85db174e 0x1a241138799096e 0x43c19687810d22))) (q (q (w 0x5c00a800d0ef2 0x389c6028d3a857f 0xf6c6a587b106be 0x14c02882bf0f5e) (w 0xcb43c082270f32 0xddc3b680fd021e 0x5411287790d22 0x5ba113c017001a)) (q (w 0x89c25a80d90aaa 0xddc3b680fd036e 0x1de427084b7021e 0x5c00a800d044a) (w 0x31e42a98576844b 0x1eec08786af044f 0x141427a4225844a 0x14c02782250f4e)))))) (q (q (q (q (q (w 0xca43c84225821e 0x124c71387b0857f 0x5442bb899b04fe 0x27144c683d50106) (w 0x1a44029805109be 0x1ebc53d81e50602 0x1db41b9875b073e 0x1340278133036e)) (q (w 0x43c288832d057e 0x41400a8017001a 0x26c04c822512ea 0x15742bb40518126) (w 0x25d408780510aa2 0x24c04d8099044a 0x4cc0db876d19a2 0x25d415f8511020a))) (q (q (w 0x340278015044a 0x264049804d002e 0x1eea027c10f0136 0x544b78365138e) (w 0x1e240878017001a 0x544b78e6b009e 0x13c3c48017001a 0x20e29d8dea80a3)) (q (w 0x1efc3c8898f00a1 0x5400b894280a3 0x13c3c48051001a 0xebc4e38d2a844b) (w 0x43c0278051044a 0x14663c8d2a809f 0x43e02783370f6d 0x14402783310f6d)))) (q (q (q (w 0x34720876280a3 0x142112c017002a 0xce43db4051821e 0x176c303410f809e) (w 0xb1e2d78906857f 0x241a1a7c5db0b69 0x17b448344658bca 0x124e2f8890688fb)) (q (w 0x241a265c5ef120d 0x17d448344f58be6 0x9162ed824489ef 0x241a28fc5f9120d) (w 0x17fc48345758bfa 0x16be2fd89068aef 0x241a2dac5f7120d 0x17a448345b38b66))) (q (q (w 0x17a632889068bcb 0x241a208c411120d 0x17ac483423d847a 0x8fe11f89068bd7) (w 0x241a120c241120d 0x268c48345ed92ce 0x17c650c89068bdf 0x241a2f9c947120d)) (q (w 0x287448345f5940e 0x17e654189068bef 0x241a2e9c5d3120d 0x2d5448345fb95e2) (w 0x17fe58389068bfb 0x241a303cb93120d 0x3044483464d9792 0x1e064d889068ca3))))) (q (q (q (q (w 0x2f2a3c2c9db120d 0x2ee448347898bb6 0x1e6654b89068f23 0x241a3d3c9e1120d) (w 0x249c48344cf899e 0x1ec64d489068f5f 0x241a3dac957120d 0x2a0448347bb9a92)) (q (w 0xade15b89068f7f 0x241a102c205120d 0x13f4483484d9ada 0x21e64d5890689fb) (w 0x241a493ca4f120d 0x269c48349439896 0x207e2ed881e928f 0x241a4abce23120d))) (q (q (w 0x28ac48349679c4e 0x11fe23f89069347 0x1eda159c5db0565 0xddc3c945db809e) (w 0x165c42e82270eda 0x105c02880930932 0x5c00a800d0ef2 0x15d4326898a844f)) (q (w 0x89c3ab8a2d044a 0x542ed8053009a 0x176c19b800d002e 0x1e4a112c5db0a36) (w 0x1d9c1b8836d1cca 0x1e543ce804315ee 0x5400b82250f46 0xcdc3bc875f001a)))) (q (q (q (w 0x5c2ed83310eee 0x2644ba8015001a 0x1012021c0930136 0x10c3ab851d145a) (w 0x13400b800d002a 0x176c028809300a6 0xcc46954043844a 0x1361d786a10bb6)) (q (w 0x1dda021c7390085 0xe8443083650656 0x1343bc87630d76 0x176c02780430f26) (w 0x360068017002a 0x3200ac1f7174d 0xb24330400d821e 0x14446788e4a802f))) (q (q (w 0x2c343e640438b0a 0x3425b876d19de 0x13e350836f009b 0x14cc3ab8a3f003d) (w 0x41426d87cd0a2a 0xf441e6804f0eee 0x1e8c350804d033e 0x3422684470086)) (q (w 0xd3445080a08087 0x3154148891d04ca 0x1f40a0816314a6 0x13e006846108da) (w 0x1752028c55f1c61 0x28ea029c2c70b6a 0x263c43d409383e6 0x294c70a409990be)))))))) (q (q (q (q (q (q (q (w 0xff401f80350c82 0x28201ac00d0212 0x344b9403f801a 0x286006844a8137) (w 0x2702087c00d1365 0x344ec4163801a 0x89e0068760844b 0x111a1a6c00d0e79)) (q (w 0x3444e4405801a 0x112e0068868888f 0x26621e8c00d07a1 0x3422645db801a) (w 0xf4e00683d2889b 0x1fba1e6c00d0799 0x345294641801a 0x1cf6006892a8e73))) (q (q (w 0x2c7a3b0c00d105d 0x346094795801a 0x1ede0068aa88f3b 0x6b23f7c00d187d) (w 0x3453141ad801a 0x1f3600687cc905f 0x13f242ec00d14d9 0x3412a44fd801a)) (q (w 0x21a60068d7484ab 0x363244ec00d1b71 0x345cd4907801a 0x24ae0068e3a923b) (w 0x23da4b9c00d1b81 0x3466c48f7801a 0x262e0068c7092eb 0xeb24ccc00d1c49)))) (q (q (q (w 0x3467443ad801a 0x36006815e934f 0x57e2b485571189 0x54204cc0991219) (w 0x26a600c8267017e 0x9ce127827304a1 0xab414c80a90805 0xc8c56481811426)) (q (w 0x2a611982ef0bce 0xab65be80e716d9 0x23ca201c4831741 0x260440d49ab9baa) (w 0xadc5f486069363 0x16d463d851d0672 0x249a4d9c2c70bda 0xdbc3ec49c18a3a))) (q (q (w 0x2766132803e939f 0x241c112814106a2 0x276e05f8d171522 0x32624f0c0a3007d) (w 0xb2472349fb860e 0x289c6858ce2940f 0x37407287d913d6 0x89a50cc3af133a)) (q (w 0x156c0b78a910286 0x1f644f58a2719c6 0xc4440d80dd01ca 0x286442c82f106c2) (w 0x23cc47a88d5075e 0x7bc4d888ec844f 0x89e479822703ee 0x89e11383330ff1))))) (q (q (q (q (w 0x3242178c0a106a5 0x273a4d8c8f30c7a 0x273e43a86b11a2a 0xdb43ec89b11035) (w 0x89c4e7887506de 0x2472113c9ab11e6 0x155c357491d8a2a 0x273e193883a9363)) (q (w 0x27ae16183930771 0x2866113832d1075 0x16dc1388bd111e5 0x289e1ad8858943b) (w 0xd6c42c8a0f1a71 0x23b4113883b058e 0x2f32514c8f3143a 0x32540f2831901ba))) (q (q (w 0x1fe451488d511c2 0x20ec47983011432 0x11cc4954a2b844e 0x127425889990632) (w 0x20ec47983011a72 0x4044464473844e 0xc640f28c94911b 0x16c444687a301e2)) (q (w 0x20ec1808a2b08e6 0x235450e88ed044e 0x289c50c87f91452 0x24ae163868288e7) (w 0x1e8c2568cf10b99 0x4144468319041e 0x20ec2398a270602 0x287447688f3044e)))) (q (q (q (w 0x66c0ca874888e7 0x26a41c5844b0772 0xd7442c826713d2 0x3c43ec87a30606) (w 0x1fe406e80fd0202 0x89c41d8cad11de 0x206c46a8a1911e6 0xc6c292419b88e6)) (q (w 0x71c59080a3072a 0x1ea445e8193013e 0x27e1188689075e 0x26e42068cab0771) (w 0x4cc088818b154a 0x1ea445e88e1013e 0x2e9c1808689082e 0x94c02a824d0462))) (q (q (w 0x32b40cd8a7b03ca 0x89c41d88d511de 0x27e3ec8a190ff2 0x276a08ec4110239) (w 0x47404f8d71157a 0x79410e8ba70f46 0x28643fc830114f6 0x66c49888f511de)) (q (w 0x20ec47984731036 0x2e2c3d1409f844e 0x4cc129806503ca 0x64c0bc81111a1a) (w 0xd741dc83210fb2 0x21646f982f71446 0x22f40cd8931013e 0x1fe4113883b195a)))))) (q (q (q (q (q (w 0x11cc40d86891432 0x35c463e8666813f 0xc843ec81790c66 0xbdc511835d0772) (w 0x32b43d488591be6 0x28643fc88f311de 0x71e239881b0d12 0x29ec09783870f45)) (q (w 0xc0405f81871a9e 0xee20c3c2271076 0x52c4f043878a06 0x2e9c118831b0a4a) (w 0x3c453d81e5049a 0x26e41ca87a9117a 0x52e113883b0602 0x1e8a18dc21d1919))) (q (q (w 0x9940a5831b13d2 0x1f641c3838b06a2 0x127c0e38301030e 0x1a2404f850911c2) (w 0x1fe446a88ef195a 0x20ec239881b1432 0x1a0a04fc417044e 0x26ac04f414b8b42)) (q (w 0xc6433f84f6813f 0x108c0f28645080e 0x343431982530cca 0x285c190822b02f2) (w 0x1f6407e8a23063e 0xbdc1c6835d0772 0x27c45587a9117a 0x1a2465688ef0ff2)))) (q (q (q (w 0x71e50c82271076 0x2a7430b8ab71841 0x23b40f283db1476 0x89c41d839f14f6) (w 0x22ac239881b11e6 0x216446a819b013e 0x6541dc419b838e 0x9343ec8d73072a)) (q (w 0x12b461d818704a6 0xe7c0f287a3018e 0x66c0828b9d1262 0x71c42c83010636) (w 0x27c4558891117a 0x11cc40d8cad0ff2 0x27e50c82271076 0x21d20c3c27117a1))) (q (q (w 0x20ec04f81958652 0xcc441d409f844e 0x27e04f88f1044e 0x66e18183050f45) (w 0x71e2d989531351 0x1ce413d81410759 0x345c0ba4227888e 0x28403c80bf0372)) (q (w 0xdec40d440d8fb2 0x3cc26d4473813e 0x1a844ee81948a4b 0x11ce239883b013e) (w 0x267a2e6c51509f9 0x180c51047498716 0x206e0a0803e8c07 0x114c1f28e43091d))))) (q (q (q (q (w 0x23ce1bb809e91c3 0x36ba4a9c371013d 0x254c41d49ab8d42 0x43c0b749db865a) (w 0x51467680b5816a 0x11cc05f89fb0f46 0x27761b2883a821f 0x276c43a809f064e)) (q (w 0x28660a28d7e93c3 0x1e8c50ece0b07ed 0xd3446a8dc31432 0x11cc05f887505ba) (w 0x39643d142dd813e 0x1e744c5814502c2 0x23c2513c473017e 0xc9c41d82dd066a))) (q (q (w 0x21d44f08859144e 0x273c04f8cdd13b6 0x1f6216ec9db10ea 0xb6401f433586d6) (w 0x28471f42d985be 0x2fc03e80790f46 0xd7c04f48f188e6 0x65604f89dd032a)) (q (w 0x23c6239808111e1 0x319213cc279088d 0x273e0d4879d0e72 0x23d24edc4470511) (w 0x27760ca8859131e 0x187c35486c71cb9 0x27863118b37064a 0x23ce4ee88f310e9)))) (q (q (q (w 0x345c04f839f1965 0x216447987d9017e 0x277443a8473032a 0x1e8c03e8d58944f) (w 0xf8445589e1018e 0x16fc0f283d507b6 0x1ea4354866f0b82 0xb743fc88bd1122)) (q (w 0x65442c80bf1a2e 0x23bc31188d508e6 0x1f6451388ed013e 0xc0441d47a991e6) (w 0xfc132835106e2 0x267c3d1807d1a22 0x2fc68b8a91044a 0x1ea4299854f0fb2))) (q (q (w 0x65442c88f508e6 0x23544ee8875013e 0x11cc50e810e832b 0x87408747a9832a) (w 0x42c1af88591b9e 0x254c41d83770fb2 0x1fe60ca8473013e 0x1f411089cf0f51)) (q (w 0x11cc05f8dc3021e 0x382c0ca410f832a 0x1ea604f837d0fb2 0xd4132888706a1) (w 0xfdc0d4879d134e 0x273c50c4035844e 0x27ec11487a311e2 0x43c3d4840d006a))))))) (q (q (q (q (q (q (w 0x1f6442c80bf1b86 0x1a84186837d06ca 0x65416e8473013e 0x320201ac7f910ea) (w 0x79459784dd07aa 0x27c71684ad01f2 0x20ec0ca847304e2 0x2bb447a410f806a)) (q (w 0x11cc3d1822984ce 0x1fe443a80351076 0x4346cb410f821e 0x10363118a1e85bb) (w 0x9c453d81e5165e 0xb740878533013e 0x11cc0ca80351076 0x43c1148dca821f))) (q (q (w 0x6543fc887508e6 0xcd2087c0351076 0xd441d81950216 0x8a604f810f10b2) (w 0x221c2eb85331599 0xbaa19ac67f07fa 0x1f6444383f7077e 0x188c354836b0a66)) (q (w 0xc640cd833511da 0x43c42c86990d42 0x1fe443a84730452 0x27c01a883b032a) (w 0x12b44f386a88337 0x32043d1862307aa 0x66c0f2821d165e 0x216434c82291262)))) (q (q (q (w 0x27c01a883b021e 0xd60ca847304e2 0x27e508841b15d5 0x26e1f885150135) (w 0x23ba04fc09f1335 0x15142ca4035806a 0x954434410f890a 0x11ec2ee4195817e)) (q (w 0x271c3e8419b88ee 0x8a61bd83791196 0x66a12ace41119d 0x22fa0cdc4e70cea) (w 0x145c45b89b317f6 0x2704453847708ea 0x11dc23a8bfa85d7 0xefe12a85ed117e))) (q (q (w 0x22dc1b7895d0fa1 0x270445382eb077e 0xbae19b886d04aa 0x21b417583711195) (w 0x1cc41f442eb866e 0x21b40e183c0877f 0x230c59482bd05a2 0x13c408888830716)) (q (w 0x135a1f4c8bb0952 0x1442af88bb1a4e 0x14623c84770a22 0x3cc081801d0e51) (w 0x2f7426d85690aae 0x1f4220dc4a909fe 0x14cc2a484df01fe 0x13fc20d88cb0b1e))))) (q (q (q (q (w 0x137220dc47908ea 0x14cc0ac87d101fe 0x11e423a858f163a 0x106c45d84e7093a) (w 0x106e2f3847908ee 0xdc406e898910d9 0x7a41df44738622 0x129c088847303ee)) (q (w 0x139c27688cb0cf2 0xd428883e900a2 0x11e423b84b70836 0xf5444284370f36) (w 0xb4459440518bce 0x21444c7886d1186 0xefe46588cf06ca 0xae40d781111105))) (q (q (w 0x233c35d86b70716 0x26142c741af877e 0x11ec23a88c30cbe 0x15045ad43bf88f2) (w 0xd41df88cb07d3 0x14445b8bdf035e 0x108c210805500ae 0x14623b84750bce)) (q (w 0x185c31186b51195 0x230c2c7865f0a66 0x6be23c847b08ea 0x106e30b8b591185) (w 0x6bc45f85af0f02 0x6be02887f304aa 0x11d40d783d50841 0x174c45f41af88ee)))) (q (q (q (w 0x11d421083d507b6 0x8544d1447388ee 0x188c49088ca890b 0x11cc45b8485117e) (w 0x2ca430b82cb1026 0x1443f9825516b2 0x11ce46181af006a 0x233c1b2898f10a1)) (q (w 0xd449084ed9196 0x106c239886d035e 0x341411488128837 0x6bc01a80510fe6) (w 0xf6c45f82c707aa 0x22dc23a84770842 0x21b427682550836 0x1044249405188e6))) (q (q (w 0x6c0098728835f 0x18dc2ff4229803a 0x11ce16886648837 0xd2276c50d0069) (w 0x143c01a41bd837a 0x143e28d80348a1b 0xd2288c5110069 0x6ec01a451b8ace)) (q (w 0x6de0db80348377 0xd22afc5610069 0x159401a45618ac6 0x15762ae80348ac7) (w 0xd224bc4970069 0x146401a4495892a 0x140628080348a33 0xd2282c5050069)))))) (q (q (q (q (q (w 0x70c01a44f989f2 0x15462a880348387 0xd22a9c5530069 0x6c401a45558aaa) (w 0x6ae0d580348363 0xd20e2c1c50069 0x167c01a41c18382 0x159e2cb80348acb)) (q (w 0xd22cbc5990069 0x167401a45998b36 0x126e2c2849a806b 0x15ca2b8c5850ae1) (w 0x145466045738b0a 0x166e19e8ce48b0b 0x181208ec5090239 0x156401b459d836a))) (q (q (w 0x167e0288af6806f 0x38822e9c0511c55 0x1a3c717460582f6 0x1c36347870c8d6b) (w 0x1ca628c81c30ac9 0x1abc2b085530451 0x11dc6f143bf877e 0x11dc0cd473188f2)) (q (w 0x1ac20cdc68b08f2 0xae432a468b8ac2 0x165c06085668f37 0x15742a882288f3b) (w 0xae401f879d0f47 0x13c435d86b7031e 0x63e46784f90952 0x96a3d1c7a309ad)))) (q (q (q (w 0x232c12dc47b08ea 0xb1c4f247a9877e 0x188c5a987d98a3e 0x23c04680890c2e) (w 0x232c21f843d086e 0x1444538255077e 0x41427e47f996b2 0x96c461483b89da)) (q (w 0x96e45f83bf1196 0x1a343f982330bc5 0x11dc286832f0bda 0x14363fc883308f6) (w 0x58c0e280b90069 0xa2c14882b30d7a 0x18ac15e8813043e 0x11d432f8b290c2e))) (q (q (w 0x230c1df88cb08f6 0x230c12d87f91066 0x12741ea87a282c7 0x20ec45384e70842) (w 0x11e423b847502c6 0x22ec34387f91066 0x63c12d850d118e 0x12120b1c8cf1186)) (q (w 0xb4440987f30336 0x197c59486170c56 0x11ec23a816310da 0x230c0c7825b1176) (w 0x58e28883bf1196 0x23042108a5b0cbd 0x63e23d847708ea 0xf541f88421114d))))) (q (q (q (q (w 0x22ea0cdc47708ea 0x137424e84a909ce 0x14cc2a487d10216 0x11e423b84750b1e) (w 0x66c1df88cb02c6 0xace5ad81628337 0x14cc2a48c290fa1 0xefc46581630566)) (q (w 0x20cc02888a707e2 0x1ea445f41638336 0x58e34488c302c6 0x66e17583311065) (w 0x231a0b1c163118e 0x231a0c7c19b031e 0x58c45b819b0e62 0x12bc1f682288337))) (q (q (w 0x140430b84ef175a 0x11d446183e90cbe 0x147c1df88cb08f6 0x1e942088163116e) (w 0x23421b843d0336 0x22621f8089011e 0x20cc10c818f1185 0x23604488a700a2)) (q (w 0xf54409861716e5 0x11d42108ba116b2 0x20cc1df88cb08ee 0x2343f988c300a2) (w 0x96c1638089114e 0x102c6e4405184aa 0x1d4c3a887350e7e 0x8644be408980a2)))) (q (q (q (w 0x23e06886ae811b 0x282068c52f0d05 0x127c1c3416380f2 0x66e00e8cde831f) (w 0x165a114c0590dd5 0x14432b42558386 0xace028899684b7 0x1b3a100c0510401)) (q (w 0x1443a042eb80a2 0xefe02886e0870f 0x1b8a048c0510121 0x14437343e980a2) (w 0x10f602886d2886f 0x1cfa21fc0510e8d 0x144366447580a2 0x11e602886c288ef))) (q (q (w 0x2c3a221c0510885 0x1444b0447b80a2 0x14060288b8089cf 0x2e5a286c051162d) (w 0x144506465780a2 0x1a3602886c88d0f 0x3112361c05115e5 0x14433546c980a2)) (q (w 0x29602880a48cd7 0xe72366c0510e59 0x14469b439d80a2 0x1b4e0288b6c8d9f) (w 0x248a370c0511b41 0x14460146e380a2 0x1bae0288b268dcf 0x3912302c0510c09))))))))) (q (q (q (q (q (q (q (q (w 0x144588472d80a2 0x1cfe0288e528e63 0x2952252c0510949 0x1446e3474180a2) (w 0x1e7e028879e8e8f 0xab2054c0510151 0x1584437405180a2 0x27042fb87be855b)) (q (w 0x1f244f686ae8bef 0x18e41bc880a8f47 0x11f23d1c7a30d5a 0x38d443847a58c8a) (w 0x1f4608289308f53 0x1fce1f28a8d070d 0x5ca3fcccd70035 0x1d52409cc75114a))) (q (q (w 0x154448a47378e6e 0x157c61448338956 0x154c038483b87e2 0x2d60a480b490a3) (w 0x10d242ccac30ae5 0x214221ac51d0aea 0x32d446e457598f2 0x5aa428c85506be)) (q (w 0x237c11280790366 0x214642880bf112e 0x214441b8cb519ed 0x23c1354851875e) (w 0xdd446e8357012e 0x1c2428c851102e 0x5241ba88dd14f2 0xc0442888f701fa)))) (q (q (q (w 0x353c3ba4869812e 0x5144348817017e 0x1aea428c30110a2 0x31e40384869844a) (w 0x71401f486d91ba 0xddc43841b18362 0xcb43fb48758742 0x154c0cf83b905a2)) (q (w 0x21d446e886d0d5e 0x1aec1d088710716 0x21443ea486d91b2 0x8941d0887110da) (w 0x154c35748518d76 0x214642888de90db 0x18fa43ac411155d 0x195435b44498892))) (q (q (w 0x195619488708c7f 0x2216428885506be 0x214442a835d0ca9 0x221446e8cb50faa) (w 0x17f452b85d68cab 0x87c2fe4851858e 0x9c20f88e0910b 0x94c2e28667181e)) (q (w 0x224631381f30592 0x122424380270dc9 0x94c5ba8b7b0b8a 0x189c44886670cc2) (w 0x1b9654c82c903e6 0x325244bc233188d 0x195458248a583e6 0x10cc22f8430914f))))) (q (q (q (q (w 0x3ec07787628863 0x188c5f88c0088bf 0x14f42a6843e9157 0xa406f84c10da2) (w 0x17145b786750b4e 0x15361ed85bf18da 0x1966241865917dd 0x314245bc6231839)) (q (w 0x325c35748bb8aa6 0x199413a865e917b 0x6dc28c8564917f 0x1f44cf87629183) (w 0x5aa461c0bf0522 0x9ec0d4814108be 0x111e05f84470e72 0x2fc0a2804f0ec5))) (q (q (w 0x9e44d383c0809f 0x5240278c5084f3 0x37408389d4809f 0x9e4050807902d6) (w 0x13c4c580bf03ca 0x28422388c2820f 0x24ca083c107127a 0x237c5af89130a66)) (q (w 0x9e6083861714d6 0x9e4417816302d5 0x41c2368c510a56 0x3162027c04f1316) (w 0xfa083c04f036a 0xa441328463018a 0x1d8c01d8c550062 0x2040b881450282)))) (q (q (q (w 0x1cf41784031817e 0x5241d6807900fa 0x41c006803118a2 0x93a006c04f044e) (w 0xf8437140318d1a 0x19bc2df8d35009f 0x41e30f8b370d52 0x1b4c0f582f91635)) (q (w 0x131c69a41638d8e 0xc7a071c0e307c6 0x7441178261053a 0xe1c371871702c6) (w 0x187c083862f0886 0x986327866283a3 0x1f8a13cc30519d5 0xdf46438865001a))) (q (q (w 0x1f02006c6a106ca 0xb3c5cc42f1864e 0x2be057858e875b 0x11ac0a387f90801) (w 0x167426e816f0a2a 0x3c2b681b514ea 0x1642200c0f3095a 0x86c30140af815e)) (q (w 0x19ec08a86d28437 0x130422286b4888f 0x163a222c0af093e 0x10666f186c10832) (w 0x164201cc0390f91 0x13a2235c0af0d9a 0x217a253c4a7022a 0x131e3ee8821044e)))))) (q (q (q (q (q (w 0xf6c51d89850d81 0x180e28885968b3b 0x2312331c3711215 0x6ba38bc5610aa6) (w 0x2afa0d7c5b3047a 0x8941d383a90366 0x23123fcc0ef133e 0x1e6c35d482f8aa2)) (q (w 0x194c55d8e089187 0x2fc48687f9003e 0xd6442f8e071042 0x125c01a46538cc6) (w 0xae40c446638382 0x165c35b86bb044a 0xdb432948c78f3a 0x231e28288c68ca7))) (q (q (w 0x1d0e6f4856f0e85 0xf42465c5330ac9 0x269401f48cf895a 0x235612b81c18382) (w 0x252a417c55d105d 0x30ac09044f989f2 0x25405e81331292 0x2caa05ec4df185e)) (q (w 0xcb441c48e18a6a 0x1f52477c35911db 0x154c2cc48f1961a 0x23d631b801a91e7) (w 0x24563ee835d10bd 0x208a490c0d10a61 0xcc44dd49238672 0x202a499c6a11046)))) (q (q (q (w 0x24ce4118933066e 0x17b249ec55713fd 0xbbc41188271786 0x26bc2b488149297) (w 0x201c4a58bcf0d56 0x1f9449988250662 0x248e41185171246 0xcdc19889bb1015)) (q (w 0x146c35749339046 0x1abc63c8c929297 0x2f443c489b292a7 0x248c4118933104e) (w 0xdbc4a987c28f13 0x1e2440589331247 0x1e264118331100e 0x2062411c86d1b35))) (q (q (w 0x2052499c543148e 0x205c3578c790aae 0x25f64ae87c292c3 0x27224c4c5b50f01) (w 0x1ac0d9892d0242 0x13ec40a406b865a 0xea403582248243 0x145427e806b83ae)) (q (w 0x42c01b83010242 0x12a40354121904e 0x209c40f83d509b6 0x42c18081e510ba) (w 0x3292035c5150242 0x4864b381dd1ad6 0x1fbc1038413013e 0x34c433e84ad0952))))) (q (q (q (q (w 0x7943c48691103a 0x1ac40883010216 0x1d6c2568ab4813f 0x27c085820f0446) (w 0x1a4444b8120813f 0x207440883010f12 0x1fbc33e84131032 0x48603584ad040e)) (q (w 0x380440a89731b99 0x1f92103c0370bf2 0x209c1038897065a 0xc0408588190242) (w 0x1ac4088789103a 0x2052035c09f09fe 0x12b40a288130ad6 0x1ac10782230eb6))) (q (q (w 0x1f0a01bc10b006e 0x2082035c82506ee 0x1464331409f881a 0x6be2bb81ae8243) (w 0x373a103c20f1719 0x115c2124037806e 0x16b45bb44fb88b6 0x179c18881e918c2)) (q (w 0x23604689a289fb 0x267435381e508b9 0x185c2d7808d100e 0x2a7c262408d903a) (w 0x117633c82f905f6 0x209c3c486891779 0x1fbe17d8b768b5b 0x802409c689129d)))) (q (q (q (w 0x2b9c0168e4f046e 0x26743538a470992 0x1be4196880705de 0x91c0468083070e) (w 0x188c344880d0f06 0x2084314861b0f12 0x1a9c5738c60811b 0xf743714201933a)) (q (w 0x393c544822f1022 0x132440c86790946 0x1a243c18a470986 0x20341c386f90f12) (w 0x207e194880a87bb 0x2a5444bc80906be 0x29ec404494f81fa 0x81c194880b06be))) (q (q (w 0x3f40db894f929e 0x14cc2a0854f0f86 0xe1c100880707ba 0x207404687e50106) (w 0x2084311861b0c52 0x253a046c80d0f06 0xafa100c7c301fa 0x2df41f38c4f082e)) (q (w 0x13f43718a8d0fde 0xf7617785b7070e 0x2054238807f1b05 0x11c60ba816f0292) (w 0xfa472781170645 0x13f637b82d30492 0x184433d849d099d 0x133e3c486890c8e))))))) (q (q (q (q (q (q (w 0xc7c19181810565 0x1d6c26786610492 0x1e0c1ee847101f6 0x6dc3448691101a) (w 0x7d40f2880905de 0x1f943c4899d03d2 0xf740778a9487bb 0x201c1b288090d4a)) (q (w 0x152c29980830402 0x15042a787c3036e 0xaea100c08d14be 0xfc112824104d2) (w 0x209c32286470eb6 0x2054330807f00f6 0x5040a482e51672 0x5bc1948809028a))) (q (q (w 0x169433d82f702ea 0x1e2434487e50d2a 0xa4c327424181fa 0x102c680866115d6) (w 0x44c08a81330e5a 0x4d40a080cf0222 0x3f4408878302de 0xe1c39a87c3100e)) (q (w 0x225c40684430ede 0x9041c386e308ba 0x204425c88070a32 0xc9445b8507166e) (w 0x6dc100881d18da 0x14cc041880d0f06 0x153c3e185410a96 0x20e04687e514be)))) (q (q (q (w 0xc62046c98f104d 0x1f0c1808a95040e 0x20c4104201900e 0x202c19689ba8107) (w 0x2022120c0830d42 0x9043508c37011a 0x20e0418241064e 0x19ec07482f90dd9)) (q (w 0xac2dc86a30fde 0x1984410408d897a 0xec41c982330c9e 0x3243b783210646) (w 0x19cc34b86e30886 0xf8404686a9166e 0xddc40687830056 0x1a2430f8083061a))) (q (q (w 0x23619687e50f12 0x19d42518d3503a1 0xd7c0468b650982 0x1a24405880d0f06) (w 0x2363c4832d0fca 0xbe41178749063d 0xac07486f30d96 0x31c55c88190d82)) (q (w 0x1e0c1808319040e 0xc3406e8689101a 0x20746af87c30f12 0xcb43f28377011a) (w 0x16b2046c0831016 0x74604182fb0192 0x74437383251041 0x20c25f8783101a))))) (q (q (q (q (w 0x2024100881d0a96 0x14cc2a081b706be 0x202c1bb87c3011a 0x1f94186808301ba) (w 0xbec1544083865a 0x8c014824e811b 0x128c6de86e683a3 0xca404142018cea)) (q (w 0x1a5434b83868107 0xdc44c7880a8483 0x20c40383651012 0x26dc4034083904e) (w 0x2092154c10501fe 0x201c3e1837d0d5e 0xaee615810501fe 0x16fc5b785a30c9d))) (q (q (w 0x171c3d2865e87bb 0x159222ec6170b92 0x45436440bd817a 0x129428884eb1526) (w 0x37241ea83df09be 0x36dc2048c01046e 0x45c68744a58b46 0x92c02d86d5077e)) (q (w 0x197c14d8423181e 0x181419044238912 0x163c69081590cf2 0x1a243c18be709d2) (w 0x376a25ec4890f12 0x15fc5fc83e90d2a 0x201c177867a899f 0x1f942ca83270d4a)))) (q (q (q (w 0xb5416980ad1016 0x20343c184e3099e 0x1b32267c7890d12 0x12f41db8159022e) (w 0x133c5f3858f1a42 0xa6c3c185c10846 0x1a24244865f0af2 0xf641ef86230f12)) (q (w 0x110e221876e897b 0xf6425e85a50c9e 0x20342bc829b178e 0x12f631184890cbe) (w 0xf745b785450885 0xa6c25e86231156 0x12242bc8bc70cbe 0xaa42528623101a))) (q (q (w 0x206441086af104a 0x1e0c3c486890576 0x182411f88d48537 0x1a24348847d09ee) (w 0x110e28889c50f12 0x209c2f481c10ac9 0x110c322865f0906 0x137c1ea8c010cee)) (q (w 0x188c252829b0a22 0x104c40c8783103a 0x209415484170576 0x1e2434488210d5e) (w 0x110e4cc83188537 0x1abc41282a91a05 0x75c23844a58536 0x20243e183a1036a)))))) (q (q (q (q (q (w 0x201c61b837d1832 0x221c26e84ad0886 0xa6c35788250552 0xca461b41d7904e) (w 0x1904404835f1016 0x108420482c70d06 0x75c1ea83fd099a 0xa6c25285110912)) (q (w 0x208435788250552 0x358a0ebc2bb1032 0x16040eb429b8b62 0x2092154c5151022) (w 0x171430b8955013e 0xf541f8881d1596 0x16040eb84df1022 0xccc3f282a901fe))) (q (q (w 0x209204fc329100e 0x171430b86a712aa 0xf541f8881d1596 0x14cc0eb84df1022) (w 0xca43f28807013e 0x27e07f82a90666 0x4620ebc35d12f9 0x162c22284c30192)) (q (w 0x1992154cd5d0b1a 0xaa4410866713a6 0xe7417587710df2 0x68451183210e36) (w 0xcb43f2894b0332 0x1e243448783102e 0x29cc0eb838d05ee 0xe3419e83b91386)))) (q (q (q (w 0x3a20ebc35f104a 0x130c01580c906b2 0x1bc437c8d5d0982 0xaee0588b7905d6) (w 0x201c1968ad90fc9 0x193a0ebc1d706b2 0x9421fec771046e 0x6846f844459aa2)) (q (w 0x1b1460b848088e3 0x6041f482eb0e2a 0x12061778a77132a 0x2de4252c3950641) (w 0x8e41c98934897b 0x36144ce44cd9236 0x133e57386c5189a 0xb5424682250e5d))) (q (q (w 0x19145b144e38146 0xf543d7881889d3 0x1202275cb7d022a 0x29942058647022a) (w 0x16062d18a770bc2 0x1ab44118e3311cd 0x171e5fc86b48b5b 0x162c18f82f90e19)) (q (w 0xb0c33086670546 0xf8c2e389eb0726 0x127c4fb868907c2 0x1ab471988148c23) (w 0x11d406e8b088d47 0x11140f286d70632 0xe7447046a7849a 0x1da43b88475087a))))) (q (q (q (q (w 0x1a9c11982a30c9e 0x1e0c180832d0fca 0x25840eb8809101a 0x1a8c22885ad13ee) (w 0x208435686170cc2 0x313421e83fc8d4f 0x11d45848535097a 0xee21fec2a305de)) (q (w 0x353235ac199072a 0x160432746c98726 0x10f41fe873b0ee2 0x2eac35a86c907d2) (w 0x1984353880705de 0x75c344880d0f06 0x1e2440e89f712c2 0x16b435686171042))) (q (q (w 0x12021fec6a308a2 0x384626867b039e 0x128458485350a4e 0x16061778475193a) (w 0x1ebc08982370da1 0x206418f83210d86 0xfa448c8395097a 0xbbc5d583b70b02)) (q (w 0xb0c3f2832d100e 0x20343c183fd05a2 0x27dc4b081d70d12 0x185c4108789103a) (w 0x1a8c23484510b5a 0x1eba1fec8110d5a 0x246440c840b1b92 0x1a243c1873307d2)))) (q (q (q (w 0x16b430b878913ee 0x204435686a308d2 0xb443f282c307fa 0x347c6e445819042) (w 0x45408984eb087a 0x160436283b10642 0xcb440382ef03da 0x1e0c16882c30fca)) (q (w 0x16b44fb8689101a 0x2dbc1f18b0b1022 0x2084356861707fa 0x13ae40e89610f12) (w 0x1d1c3f2832d100d 0x185417587ef02c6 0x198435a86130c92 0x16945b783e309d6))) (q (q (w 0x20343c183fd0882 0x20744fb89610d12 0x1ab430b88210f12 0xff635184510b5a) (w 0x197c3278c7300b5 0xb441618b6f084a 0x15e41ed84890052 0xff451d8c6d147a)) (q (w 0x185c410881d13ee 0xff64b085ad0d5a 0x24ca275c613170d 0x3f42d887c3169e) (w 0x81c18c875b01ba 0x248c4038301111a 0x16b41fe8d9b029a 0x75c40489610d5a)))))))) (q (q (q (q (q (q (w 0xff63318224840f 0x1aa2c0c4ed1065 0xdc4dd406b840e 0x205c03581d71012) (w 0xde10388250106 0x165a035c98f1011 0xdc40f41b18362 0x744169848083af)) (q (w 0x201a103cbf3011a 0x283c27741d783ae 0x146412a45ad8822 0x1f0c1b1806a84ab) (w 0x1c32035c0371016 0x1ac41346158af6 0x27c40b406b83ae 0x1ac01b880b0106))) (q (q (w 0x254c0354037904a 0x7ec2e24037806e 0x20e27483c080d7 0x27d204fc95d1969) (w 0x282443741d7859a 0x198e607805a859b 0x1b8a156c5530559 0x1a8e26084a30942)) (q (w 0xfa2353c5350981 0x164a376c1990342 0x122e624848b0a46 0x148e363811705d5) (w 0x19aa38ac9010d5d 0x1cce2d183db07c2 0x1d2621f81c90da1 0x41e3548697020d)))) (q (q (q (w 0x1ae43228d570bd1 0xff435d475b874e 0x1dbe1d3835087fb 0x211c46186b7108d) (w 0xf761ee86608f07 0x1e0e4188783124d 0x1e265c28ac1106d 0x21043c485631069)) (q (w 0x33140b581750292 0x1f1405f807911ee 0xddc4dd83a7044a 0x1a8441e8783175e) (w 0x120c2b24789908e 0x1e2419b882a8f4b 0x1f0e2a988348f13 0x15e23f2cc790d5e))) (q (q (w 0x1e0c3f2880792a2 0x15843e147e59082 0x20ac65c87e48f87 0x1e2442283370672) (w 0x315c35747899562 0x14743c147e5908a 0x17b43c4451d9062 0x17de19c85f68f07)) (q (w 0x20f45c283db0fc9 0x20e441b849f0bee 0x1e0c28585170a1e 0x143e28e88411c82) (w 0x211a28ec2010981 0x6fc01b450f8a1e 0x1e0e11286be837f 0x3a23c4c54516b9))))) (q (q (q (q (w 0x1f9652386c10056 0x13641ea853317e9 0x318c41a480989b6 0x20361ba882a9017) (w 0x20460be8179122d 0x1f4a40acac50cbd 0x379228dc8b90a36 0x15c228dc51b0ac2)) (q (w 0xda40bc405089a 0xd941594215842a 0x20762d983d29033 0x1f7c01b87f91b0d) (w 0xddc1ba831910c2 0x12341f4481f86be 0x12ac236889c9043 0x314c4c98681095a))) (q (q (w 0x209610680369047 0xda413c885006d 0x333c48748339a86 0x225e28c8596910b) (w 0x227625980dd01b5 0xc2a461c5550a35 0x154c56848d581a6 0x186c396815c91c3)) (q (w 0x185c4d3834c82bb 0x239e0b489b5044e 0x265248bc68514a1 0xda491c397046a) (w 0xaec190492792fe 0x24d62c686669267 0x253e1f08aa71b51 0x88e111851f1441)))) (q (q (q (w 0x175c4a9c21f006d 0x2a824aec6170c56 0x39c5b549618c4e 0x25f61648bd292cf) (w 0xda4c5c2d30d99 0xb2401b49979302 0x26961818c669337 0x3aa4d3c361132d)) (q (w 0x23e24d7c1d1011a 0x24416b49b39aae 0x31e45618ad085af 0xe3442d83010d5e) (w 0xe2c6ab832910ee 0x1c7436b49b79812 0x2ac22b84450c6a 0x2bf412886610cca))) (q (q (w 0x6d41b187da8e3b 0xe2c15e82b30782 0x11c47c8a070e3a 0x204c2d489410302) (w 0x20f43508c090466 0x1c724ddcd57136e 0x21dc1b688f905a2 0x1a844db883d1376)) (q (w 0x204c2d482331aae 0x1c2405183be936f 0x9940a08203007e 0x1f6c01b824d004a) (w 0xdd41d8835306a2 0xdc441e830106ee 0x11c1af839310b6 0x16ac11989410302)))))) (q (q (q (q (q (w 0x23f4604838b1026 0x20f24ddcd57136e 0x271e43b89c58652 0x1c9c4e383650735) (w 0x25040c08047086e 0x26dc47e8c090466 0x22b21cdc9bb1aae 0x4cc47c851515fa)) (q (w 0x239c05f8b0d11ae 0x91c1be8aad0fb6 0x216c02a89c510ee 0x288c0d6824d04a2) (w 0x21dc34482930532 0x34444ec89da8e4f 0x2c344cf876700fa 0x216c3ed88e7017e))) (q (q (w 0x20f41b2837d155a 0x28c57a81e50652 0x44412387270736 0x204c33782331282) (w 0x26dc47e8c090716 0xe6e6ab89bb10ee 0x185c31c899b0cc1 0x211442086ad0e4f)) (q (w 0x13f2456c3290736 0x1c76344871d0532 0xb5a473c9811215 0xb5e1268af50532) (w 0x21024cdc33d0131 0x239c1b289b78652 0xdc43d899b10be 0x4dc29b852891cf)))) (q (q (q (w 0x1e241be84e504b6 0x1bdc38e8e4f06ca 0x85c63086c50e02 0x11c34485e31aae) (w 0x302411989410302 0x16ac33a866f0cee 0x4de0fa88130b52 0x123439d86dd0889)) (q (w 0x96e57e86650816 0x122432f84fb0c69 0x206439d87650816 0xa64169824b087a) (w 0x355c09b811504b6 0x60402386890bc6 0x16a460482331282 0x185c2e841379026))) (q (q (w 0x105c24482bf0cbe 0xb4c21e873b0816 0x91c348825b0532 0x164c0ac86cc84b7) (w 0x7d44ce41598b1e 0x2f1c29485390712 0x7440ac865d158a 0xbac39083410d8e)) (q (w 0xa64169873f0566 0x9409b8b4482b3 0x4542728159049a 0x355c10b88e704b6) (w 0x60402386890bc6 0x168460482331282 0x16a42d586750cde 0x56209bc39b1026))))) (q (q (w 0x604023811509ca 0x3244ce877682b3 0x1bec0ac8e4f018e 0x88412682d70e7e) (w 0x4dc0f2821f041a 0x1a242f18217006e 0x8cc4a08181008e 0x19d433786771812)) (q (w 0xe6c40985a90b56 0x5661648276826f 0x8cc09b81ef1082 0x21c457d87c8841b) (w 0xc64194810501fa 0x25b8606 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,14942159955973048942596),(6,139650929762357),(9,14631403653),(10,4169428086949677539369),(11,508967238280519721),(13,14631403667),(14,14631403683),(15,89070240825456),(18,26391030841349),(23,3136275280045185146885),(24,163420478003621937428312424452),(25,62870636617056572025176197),(26,118761215754336),(27,1409068),(28,76169410730434827995389980),(31,11678236816),(33,9335011857087903858753),(34,92366560567303),(38,7859042638813111222300),(39,17614319690375003425671461013129576452),(40,2048768509300564448245748093591558),(41,1121522214451314790),(45,1188972292932182020),(46,1188989885118226436),(47,1188989886728839172),(49,70124191570778093304029317),(53,486444289657053229),(56,119860996178004),(58,5903665253400882323589),(65,8818412966425591160940),(68,7119417958886962507314070311993410),(70,64873736347667),(71,16979878045),(72,1823983139865886726),(73,3984951630217771065385),(76,7516717114),(77,1031449123533430916),(78,105564995911839),(79,16979828820),(80,106115691405456),(82,132044513904444946054317118216818370256902),(84,255046176126303465952711327748),(87,53332622934033),(88,436899745752399889),(90,8117553783566880710804),(94,66498890031621129666461792),(95,102815948365981),(97,508967238280945737),(104,124259512238235),(108,117661972979867),(113,3726656680787043393541),(117,207993875130472236912331505668),(131,2535568626033715974153988802232326),(135,563003284903239712),(140,1252047977422446610),(141,117110539018387),(142,118210990071910),(144,13490069600),(149,88515048620080),(155,36574064790962840864653353),(156,10404346509172259651611),(158,972895724394831913),(165,14094319715),(166,120409074008211),(168,8043622687135627444370),(172,508967234052628518),(173,53331682893845),(174,1393950400817108175408430378374103640238702598),(175,139103053717616),(177,65964988037048598108664762930160517124),(178,131403183644834),(180,8154023897059201384501),(191,4501271293853754974231),(195,16980410413),(196,864796144299262113),(197,14362566807),(199,3210116310532077518877),(202,8117540287062253871261),(205,8043699249428938686629),(213,88521357631584),(214,12953436321),(215,968384432145981542),(216,990910678230745184),(219,10805813344),(221,88521223315552),(222,106113677893728),(223,8707894651363544571948),(224,11678261344),(225,12953329760),(226,106113677795424),(227,7859155246398733312102),(230,10773348927049614794756),(232,22542538678277),(234,1652860646737387524),(235,508966138030694417),(237,105784588312519601408966686),(238,11476992167),(239,124258908168355),(243,26391299301411),(256,2535551290037130582417103078342660),(258,70124191570778093102628966),(259,10779834711715632418667016386262996639544221278214),(262,445694988207527861804549349413),(266,125905424130092),(267,64878568857667),(269,1031448572972048517),(273,8449626709787826757734),(274,140200551866512),(275,8117436689976502100125),(276,252565762612883706233334513673),(285,10847144907794660253730),(286,92919941062758),(287,96218610196582),(288,1783494180170465346),(289,92370185240623),(290,95668787273831),(298,120959769518176),(299,65288230010875997896753202),(300,114912388055181),(301,54709944603758217967173652),(304,906206264896276632062570922030),(313,24741763399688),(316,124259243827347),(321,981896881100972090),(333,125908175773859),(335,36876332954686169194815514),(336,4169419062158102487081),(340,46193066430428145082171861348724752407),(342,1139532214645293120),(343,125357748953229),(345,34154478955102280763031558),(347,8560307172579944472678),(349,16118755641045094923383051018603520006),(351,1117020814115668071),(355,15369789542),(358,76472417322442784578371648),(364,97318390276254),(366,959369537115234437),(369,3726656680788855390229),(370,105564995944616),(371,864793391425650741),(373,1783450743219552262),(376,869294244354129948),(382,4501537034272000925731),(383,4501537032622934810643),(397,99517749108869),(398,56629009915926),(402,4612194980716322562053),(410,567040919897271695007047196794),(419,6174711875),(422,435807185773673309542933856309),(423,125359560605799),(451,1783483732595408962),(461,8412260293646519902249),(462,15089873537195483340806),(463,1031427131153162388),(469,454916894383251476),(470,463906498498666504),(477,17114316911),(478,105565197238393),(479,1751925545827958790),(481,89070240825411),(484,255041340828938943801141018628),(486,108312768168068),(487,109412279795844),(488,116009349562500),(489,124805442584708),(494,110620881945343517501292590),(498,11953868503918762827780),(499,11953940561512800755716),(500,1765436344710070278),(503,61964864607565883355791493),(507,8117526754271327133829),(509,1044961021390069893),(510,1148536665725689952),(511,116561655931021),(512,1139527816666390675),(513,941321049180839977),(514,112710814679172),(517,179226167279687),(518,563012082607030308),(519,179227241136199),(520,118210990497894),(521,14362935495),(522,486445391383642117),(524,36573585135081780534747209),(525,1139536613565079654),(529,160632054722863840550249467074015202951172),(536,8560262140434176327816),(538,9187415407943922810982),(539,1805968741356404742),(542,1841997538375368710),(543,1837526928123854914),(545,8449559144798098718866),(546,9740205156482844770320),(547,166077403219102023152304405796330175250436),(548,138554371768539),(549,995415926722871428),(550,120407396073604),(551,89070240825351),(554,117269937010192386619605008),(556,55531578957860),(558,71637304312773573274812496),(559,139648849649813),(562,131407277744230),(565,240188780772613882345525837830),(568,508960090381361169),(569,508967236401635369),(570,1769972933713297474),(571,1806001730732261442),(572,1751958535203815490),(573,118781131196211020866011172),(574,1071984269831225446),(575,9408857408767146664038),(576,1182076980565666561858748454793265325837172740),(578,1062975417752035430),(581,3579078218002280480785),(583,12396644407632368042000),(584,6678464528894581932076),(585,1044959371652808806),(586,114912723607648),(587,114912455172192),(588,114912656949392),(589,114912656490593),(594,531460493513318422),(595,64877494984723),(602,981902380739747986),(606,4353868501141206482975),(611,66498041319215767084171292),(613,1071984269830963302),(614,62129319714863),(615,118780356360889134739636230),(616,810740294588071956),(625,9408681712851106668561),(627,262470491963644309505084358662),(628,131403518713964),(629,531485786106380338),(630,119311307448416),(634,1071984267951915110),(635,1071980969417031782),(636,118211795796064),(638,65134565397583670928625804070141181958),(640,1783460091014545414),(641,46734747377693),(642,14564384864),(643,486444288650321940),(646,15053097153634834538516),(647,16711581748),(648,14564368480),(649,153825576393764435997897452283204170989572),(652,14564270176),(653,995415372738592796),(654,2535551292152824553718998972284932),(655,128108474212454),(657,1764733057506782404837633412874244),(658,972894631594852499),(675,508960089374457885),(678,32644723754743981976821766),(680,121510733455456),(681,139103053766752),(682,121510732996704),(686,121510330736736),(687,121510330343520),(688,139103053652064),(689,121509793472608),(690,990910679237263456),(691,120960776274016),(696,9298154428528259072097),(697,8154442781860312612961),(698,1139532215987470420),(699,128106594902118),(700,508966138030923824),(704,1031444725486919776),(705,1576312102422495262),(706,120960574890117),(715,120960775880800),(716,120960239009888),(717,138550545973307),(718,9334507412693858197540),(719,250093207523047761877972361222),(726,1139529467410587750),(727,128108473950310),(729,15235047526),(730,136904835899494),(739,144296673199033324092681575876366193262598),(742,8449568162992671064166),(745,30528955996465790372315142),(749,70125667436400930001584260),(754,131406874861670),(755,974901),(756,140203772993638),(757,131404995551334),(758,136904567357542),(759,7969961829224621981798),(760,1031442525658071142),(761,559599072347929463170869526576),(762,1031441426146426982),(763,136904567324774),(764,115460667629670),(765,70126146655397089462788144),(766,1062975419631042662),(767,1062975419899781222),(769,120960574554208),(770,2324496937014083584006),(771,8560307172579944448102),(776,90553272495622284484348333646318574386653091280199686),(778,164713615214299536932287651276083913867268),(783,68726658211932),(793,29017208250474767954706438),(799,17114185831),(800,8117526761969183522948),(805,508963388110790697),(806,136903493492838),(807,1648378493627318318),(808,8449577170191053504614),(809,7516725301),(810,14228562004),(811,17614238565688349123615164721960976390),(812,4381498186131399628723096438718545),(813,4169464120147293052964),(817,9740389837052848447492),(821,153824745646596532329866161666842381303812),(822,1338767792904755849467804898082820),(835,19345137664821423367127046),(837,139104060285024),(838,19948788832312304915841028),(841,139102852169908),(847,14757953772948514619450),(849,2150163224646783453100124716187652),(851,436899197338927172),(858,53330676416543),(864,50583374045252),(865,15053020599040051159106),(866,14499438098204019703812),(867,14647012050793696116740),(868,531485783287545903),(869,14794586003383372529668),(870,19344510362924130330869766),(871,215421516399301276877184958468),(872,15089733908562725355524),(873,30529029805961730265759748),(876,3252489),(877,3318025),(878,3350793),(879,3350797),(880,17946646998967028325384162886027690024),(881,262470491963644302907209203716),(882,508962288867581993),(883,20771236167982058110976582817532657668),(884,3219733),(885,2048763558447101491265794411118596),(886,14462684238689358585862),(887,30830265051100523125858338),(888,3252501),(890,3350805),(892,3252503),(894,3350807),(895,3219739),(897,131407545245776),(899,3350817),(901,3252517),(902,20106642474785449706552222261916516356),(903,3350821),(906,16980287516),(907,139103052890208),(908,3350827),(909,56629211389993),(914,3350845),(915,9335119980310385508393),(916,990906280721260640),(918,2292174755704602402217194485432326),(919,1148522366168072240),(920,14610330273066020192322),(921,18777434778740693498603868589167525892),(922,3252551),(923,2875719),(924,106114751766686),(926,120409074065540),(927,14794797680813739851782),(928,299612622925977306830674927622),(929,9335034383883073462420),(930,3285357),(931,153824413177316021212194034775603890225158),(932,403600492662010000414735384580),(935,2760969),(939,900808995714924616),(941,1148520721061552169),(943,756693807639068712),(944,986391133604241540),(945,139648849559684),(947,1026909785281298532),(950,729668911339962396),(951,1148520721263485098),(953,963859390498111574),(954,954852191243370580),(955,810737003167514676),(956,864780198695960640),(958,1116981777828708472),(960,1062977070777794662),(961,140203705983120),(962,8781695138458540515430),(966,140203706032315),(968,1031433177661751398),(969,1134996176338190460),(970,97867407704196),(971,508960090381066257),(972,842268249416818790),(973,16040583271),(974,120960775757920),(975,2535581004224924668349536939442182),(977,1139536612691542069),(978,990910676015513681),(979,968389382095683686),(980,139101106503744),(981,117108458356764),(983,968384433957970022),(984,1031432078418583654),(986,1071982616738316390),(987,17114341520),(989,9335083936124767674470),(991,75264081843683307013079142),(993,1139532213839986740),(998,8117526748223207784580),(1000,117110136479907),(1001,119860458913820),(1004,1062975420436652134),(1010,83419276146178875927527442),(1015,549504032302604307),(1017,262470492258837264976979705860),(1018,119860459012136),(1020,1148520720927793299),(1022,1031443076219551877),(1027,1139472834641862704),(1028,65289853518002669700874341),(1029,61662227405366195851075636),(1030,864790092890669101),(1031,76775202215699648395091997),(1032,47832916828191),(1033,544996034964373545),(1034,18777576772945426987448546528529203206),(1035,76170481051454408871673953),(1037,842268798367260816),(1038,124804368728166),(1039,631424380114883123996164816961),(1040,118478899723288014642987014),(1041,8744788134014546944148),(1042,125905155678252),(1043,8707894637618642337836),(1047,121510329974880),(1049,1139536614504243244),(1050,119860459110452),(1053,1031441426146369632),(1055,7416487432919978786868),(1062,1031432078150107238),(1064,8707894643664815759462),(1065,1139532214243139642),(1067,1135024766324490293),(1068,547233577959705025670653640801),(1070,8449581680389965389972),(1072,12483231802),(1076,17114292368),(1078,16980336736),(1079,119860459208768),(1082,8154447287659701805158),(1084,1139536611417333862),(1089,4161183766),(1090,136353737048184),(1091,990909029164671124),(1093,508967234253758473),(1094,125906229543045),(1095,1026913082406707240),(1096,4169419077002918731817),(1097,7859155233203050152083),(1099,120959769247840),(1101,4501537037571811065906),(1102,8080475629690918428693),(1104,34564086254850300066267488124841107589),(1106,463926291318808617),(1107,116560715481153),(1109,563012082607030340),(1110,477882336329172358043558903849),(1115,4612194980716322783252),(1116,138553096503420),(1117,1144053408405749856),(1118,17047724128),(1119,62129789599789),(1120,990906280720965728),(1121,995381837633945628),(1122,14631403632),(1123,1148538865688510560),(1124,136354073247864),(1125,972891879459520605),(1126,2292179709278148300181285718179856),(1127,117112149655684),(1128,8707894651364685750405),(1130,837768498751226005),(1136,9335079443521799487584),(1142,117659086274612),(1143,963863234761728059),(1144,954852191444303900),(1145,1139531116207931488),(1146,1139541013222342803),(1147,11678261405),(1152,139103053717532),(1153,121509256011858),(1154,9335119975916029411356),(1155,66497819962824023946248340),(1162,102265051283521),(1163,544996034964398150),(1164,53332152950815),(1165,62129319985199),(1166,8449626716386238996626),(1167,531472588946685983),(1168,1017934476763349170),(1169,32439150174243),(1170,105565935583377),(1171,139103590645804),(1172,7933045816476425502770),(1173,125908175700070),(1174,1026915284316102803),(1175,124259512311955),(1176,99517413482644),(1177,160629395942323999849636197761013430583302),(1178,4169450602750670143521),(1179,1135028610454421532),(1180,563003286043754525),(1181,106115422715932),(1182,1139531116745236676),(1183,121504424476780),(1184,60480052051990),(1185,1071984266005733478),(1186,855786745484271773),(1187,1139538264443166822),(1188,120960776315027),(1189,16979828832),(1190,995408229403304106),(1191,563005484933226573),(1192,2072685),(1193,125906229436460),(1194,139104060350621),(1195,69218862391245859177250918),(1196,436900846606229533),(1197,2089023),(1198,69219341984063878125723757),(1199,125908175700131),(1200,508962288599146537),(1201,2292179711394543328832672076382214),(1202,9335119972063175688236),(1203,454910295165706245),(1204,139103053258885),(1205,12147687464),(1206,12147228712),(1207,837758600931737658),(1208,7859114700806403817619),(1209,108312969625746),(1210,119861063262405),(1211,11342381120),(1212,136347495333928),(1213,11341922356),(1214,508967237810757673),(1215,139103590645933),(1216,16980418733),(1217,436895897662758932),(1218,16979435613),(1219,47834460618772),(1220,1121526064956866662),(1221,2292070756348705861980943829663750),(1222,990912329042010260),(1223,17114341563),(1224,125357278396474),(1225,8449599696438547783828),(1226,4161183782),(1227,16980418604),(1228,1031440325292630162),(1230,3557064724),(1231,104466155282579),(1232,8560320698775009566884),(1233,1062975417483559014),(1234,125906229420180),(1235,139103589326901),(1236,981887535050760355),(1237,102265923805249),(1238,9335097462319832539309),(1239,2393532327106285881722863687475206),(1240,16980336853),(1241,1026882295074447401),(1242,563017030879158357),(1243,12952928308),(1244,102816283836479),(1246,8707705475438841536675),(1247,124805643599973),(1248,16711753830),(1249,102266662387777),(1250,125357278396468),(1253,2072669),(1254,995415928467324956),(1256,139102651064477),(1259,8449410519962276364451),(1263,138551351525548),(1265,16980344941),(1268,104466155413667),(1269,62126769430560),(1271,531476438915391510),(1272,35738288791561),(1273,139102919499930),(1275,508966138030858257),(1276,59380540940324),(1278,1139532214645030940),(1280,120411020517574),(1281,8560320698775009304709),(1282,124259244089522),(1283,508935897971236902),(1284,1139531116543770772),(1285,9150652539580336504876),(1287,2072787),(1289,56628070391844),(1290,7919255559),(1291,56629009989673),(1293,508960089106333704),(1295,563009333827960868),(1296,8560320698774203957381),(1297,64875145846825),(1298,91817140174870),(1303,508960089911697440),(1305,454910296172298260),(1306,508963389520125997),(1308,66800973817955370804969525),(1309,486444290798067748),(1310,486445391383535689),(1311,508960090381426720),(1312,508960089106317320),(1313,8338788606713825362083),(1314,1031423832416952468),(1315,50583374045204),(1317,139104864895072),(1318,2251609940123707495251472887627780),(1324,414377898519330836),(1326,55528894308372),(1327,563009333223923732),(1328,563003285440184340),(1330,531485236082286630),(1331,3286111874179291240596150509764612),(1332,139654889734197),(1335,8560081976655523119253),(1336,436889300727308305),(1339,3557081110),(1340,9334975827192111595665),(1341,102816485245076),(1343,139650862653469),(1346,4612194980717128228917),(1347,508966136890007597),(1349,106114684551231),(1350,3252549),(1351,14351864145614343290884),(1352,990887036314615953),(1353,531478088451285062),(1354,8117409653533988520083),(1356,508963389520060457),(1357,1139531116677914781),(1358,454910296507842580),(1361,1139541005369638956),(1362,531472590490353686),(1363,67626139820100),(1365,102265051390005),(1369,14497276051),(1371,454910297178931221),(1372,118210050629779),(1373,1139541012483276844),(1377,995415926924337330),(1378,2292174757820739162940200003551238),(1379,9297974263098257735804),(1380,56629010014249),(1383,9777071615334374490116),(1384,125358956970084),(1385,4169419070954866581540),(1386,702597279286370332),(1387,508967237542289425),(1389,138551351525429),(1390,1117018610058854465),(1391,118761685827743),(1393,1148480032755671088),(1394,508962288599408688),(1395,50583239565331),(1396,8449491586404232265861),(1399,109406776270916),(1402,22542538801169),(1404,8560320698774204096645),(1405,436895898602283028),(1406,508967237542551600),(1407,486444291670253609),(1408,9335119980317432512564),(1409,837725059920863261),(1412,53332421550100),(1413,62129588445220),(1414,89070979162196),(1417,5704802324),(1418,1134996177076527228),(1420,508960090515742797),(1424,508942496181854240),(1425,1139541009463378020),(1426,1819515279467397166),(1430,436900847009046560),(1432,153826074712310752356334116195437035700228),(1433,90712930852902),(1434,990910679573217413),(1435,59380406231075),(1436,864785694038827049),(1438,1139541013222342768),(1439,1139541012483776624),(1440,531457194978435094),(1441,508966138701799465),(1443,1116992224263053432),(1444,64875347271702),(1445,436900846605951005),(1446,16980254925),(1448,837768498012233768),(1451,69219341839917901845012500),(1455,139654957080733),(1456,1031423831544316016),(1458,68725584339012),(1459,815241702440730736),(1460,105565196886075),(1463,59380809375812),(1464,118478899763831958443261998),(1466,61026049794084),(1468,53332488216599),(1469,58830650449961),(1470,46733808017427),(1471,124259512262803),(1473,17047724060),(1474,4612194980717128228937),(1476,1116992225403764856),(1477,99516809453715),(1479,486444291267928132),(1480,486444291267928137),(1482,563005485335552041),(1486,117110539198628),(1487,1769950940862922756),(1488,563012081197359145),(1489,138551351279669),(1490,138551350435869),(1492,76169337240737896247361660),(1493,454910295165779973),(1495,102266662002753),(1496,2393537278866775064637289384689668),(1497,959382182841319572),(1498,35666890761363059643064389),(1499,990910679572963476),(1501,119860459159610),(1503,4169401060404647960605),(1504,4169401056556357263389),(1506,16980484301),(1507,68726725288027),(1514,71335183677961896250147016),(1515,486445391383273513),(1516,117112082866309),(1518,990910679707459780),(1520,8412553066102185599013),(1521,238717171549937672),(1522,4169459609950059102241),(1523,508960090515644448),(1526,8449446546009173213228),(1528,68726725304412),(1530,563009333827960900),(1531,4612194981816908029993),(1532,2150175607069896720337866078683142),(1534,463926290513526825),(1536,563012082607079492),(1538,99517815881786),(1539,105011279708182),(1540,60480052248617),(1541,990912328638914717),(1542,53332622319625),(1543,62129654865929),(1546,486444289657053225),(1547,119989614136321549866778630),(1548,138551351410741),(1549,59380406312996),(1551,414379000178581533),(1553,119860459159732),(1554,9335169524312118607992),(1555,1026919682362613907),(1557,120960709206164),(1558,563012082741321764),(1560,1144031415488192577),(1561,1067478470241067140),(1562,138550948823105),(1564,864776898751234107),(1565,68916741670855888258367620),(1566,454914145604149284),(1568,9334975827192111595653),(1569,954875284611965077),(1576,17047437516),(1577,8449581680390569533588),(1580,76774906955189633609343124),(1581,9297974255401676275756),(1582,1135006073418686504),(1583,486445391383207977),(1584,119988322805682997972582406),(1585,986392784549593245),(1588,563003285440069652),(1589,9335038892430503157900),(1590,486444290798067732),(1591,8449599694786998206597),(1595,207998410152006948694886785030),(1596,2072781),(1599,15952379012785535331404239574199746564),(1600,563012082606833700),(1601,56220954281838906400981132),(1602,810740300292562984),(1604,17047724189),(1605,1067479020399337635),(1607,139654956744769),(1613,119861130395734),(1615,1135012671294603304),(1616,139094999711780),(1617,1139540462392574016),(1620,4169401049958616137759),(1623,139653345673260),(1624,1139532215987372060),(1627,1144053408404865052),(1628,810740296265924657),(1629,837761894030155816),(1630,119860459274312),(1631,954865383973224501),(1633,1703885827184854609008989537615876),(1634,89070979162164),(1635,1139547059998924920),(1636,1139547059998621724),(1637,436896998315434013),(1638,139102516117532),(1641,1139536614101721245),(1642,17047724245),(1643,139103590523037),(1645,125908712857797),(1648,864790645130305600),(1651,102262970974261),(1655,121510330073116),(1656,139103053717600),(1657,9335169524311380041848),(1658,864793395117391900),(1659,1135023667215499317),(1661,1135023666812846133),(1662,76170444067893170131173429),(1663,4169459609948582846505),(1664,110512596828297),(1666,9335083949869669654697),(1667,1116981778567045240),(1668,139104060350560),(1672,842260552029995148),(1673,1031443076353794181),(1676,98966516015163),(1677,802215371997000544479961743364),(1678,531472589483319315),(1680,53332622581777),(1681,842272647731814548),(1682,1139532216055365696),(1684,81919790997589),(1686,1031434827197554821),(1687,12913148740845991256094),(1689,463926292661215268),(1690,454917444138770437),(1692,124258908332213),(1694,454911396825112612),(1695,995354898055471177),(1696,163423802475829895813851561988),(1699,119989282180496616283414534),(1705,9150616484391481917560),(1707,60480052568105),(1708,7416473913328091103365),(1709,7416329789343385296965),(1710,1252047431223459863),(1712,138550545227805),(1714,6899870508621260685452),(1716,4169419077551936512045),(1719,139102986543277),(1720,139101979648157),(1723,102816485113893),(1725,9335115397541893799956),(1726,9335119974268373672000),(1728,6899897530218219479152),(1732,1017933924859789482),(1733,508967237810921517),(1735,76169853763090456987803772),(1736,544750141209182833666945351724),(1737,7248584771),(1738,66497819940298878983766128),(1740,7674638256168252833925),(1742,29017208385604196312883204),(1743,130307430383661),(1745,574473397570499607670585401508),(1746,8744788135111843749940),(1747,85770296492097),(1749,614084756788930541569180844152),(1750,121509256028245),(1753,101553938307238249435103248),(1754,9335083946572611223604),(1757,15301369892),(1759,16782842217052138693245135130174996484),(1762,68916741670850387210559620),(1764,531486885618180166),(1768,9335047913926362038324),(1769,92363339210797),(1770,16980287584),(1771,79791760641907464224243716),(1772,3984951630217435586597),(1775,1135009371953569832),(1776,544750141209182828712700510236),(1777,544987237797503046),(1779,508962286250303526),(1780,14631403698),(1781,50583642480660),(1783,16980328626),(1786,436896998315237396),(1788,59243748495756043683463301),(1789,120411020517526),(1790,1139531659587747888),(1794,85769423691821),(1798,119989687923290146848423940),(1799,139104864895060),(1800,8707894651365021622436),(1803,954862082686722077),(1804,139102516519024),(1805,1139527817404776500),(1806,9335047916675745136820),(1807,52230963503135),(1812,8412580083309285474341),(1817,130307430506668),(1819,1067479020399337619),(1820,508966138030661649),(1822,574464934056645516159544574000),(1828,8744788135112649056320),(1829,990911779286196428),(1830,9335119974268372779052),(1831,10256921177020896165906),(1835,102266461053090),(1837,567044850345175619681226358848),(1839,1067408641587847209),(1840,7969961801734012698760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x344a13bc32910f5 0x22b4530883709fe 0x19d413b882b1072 0x8cc0ac839b1026) (w 0x7a16bc13703de 0x32416b820d04b6 0x204c33a8941018e 0x794119813702b2)) (q (w 0x11c34482171762 0x16ac33b82331282 0x83609b81f11026 0x17212dc8ad10f5) (w 0x139436286d7181a 0x7c41068741022a 0x11c34485e3042e 0x9cc40985ab1282))) (q (q (w 0x96a0f8c233026e 0x11c343836906c2 0x4dc0ac89410302 0x7c4126829915ea) (w 0x164a09bcc090466 0x1cdc205415983b6 0xeb4055805902b2 0x10741d8825083b7)) (q (w 0x1d5439d81590816 0xecc0ed8437087a 0xe4c0c080470466 0x8cc4a086890bc6) (w 0xbaa0edcc09026e 0x9412886c7181a 0xed41df845483e3 0x13940f882d1059e)))) (q (q (q (w 0xe4c0ed8741022a 0x11c0c085ab026e 0x85c40985e31812 0x4de11986891282) (w 0x1aba0edc6d905d5 0x195441b415f82be 0x83620485e283e3 0x1aba12dc8391062)) (q (w 0x242c09b82738e2e 0xf0416d81b085af 0xdec01b8ac90716 0x6c61b8887b02d2) (w 0x26a16dc63b1189 0x1f7204dc67d17b2 0x4dc457883b06fa 0x8cc1068d5711f2))) (q (q (w 0x6c446c43418d12 0x146443d81c30682 0x83409b88af06e2 0xb5c47286890466) (w 0x369a1a0c9b70363 0xdc1cf838981fa 0xe6e1af885f06ea 0x6c416b884110f6)) (q (w 0x11120d8c9b30682 0x944055841d03b6 0x12c1c982d10cca 0xfc42c08e5a83b7) (w 0x87c16bc98710e2 0x1b1c41581d1004e 0x2ce4159850106ca 0x2ac63f421f85a6))))) (q (q (q (q (w 0x198433280250c52 0xb5a10fc86b043e 0x140436381d1005a 0x7941698b390566) (w 0x21ac10f824f04a2 0x21cc43b820d022a 0x168410b8d57026e 0x76c02588130b56)) (q (w 0x1a242f189410302 0x87e11981b11812 0x16042eb83291b49 0xca441b42d787e2) (w 0xca412d42d785ae 0xb44c389c505ae 0x45463086c703a2 0x168410b8d57026e))) (q (q (w 0x79410f88130b56 0xbac1648037049e 0x30244a0818105a6 0x178c02582510582) (w 0x96e34482330362 0x14440cac55f0329 0x215c1be88d30fae 0x393c0008203069a)) (q (w 0xbac37d870b04b6 0xb4c39f82c1006e 0x93c12882bd0592 0x16ac33b8d570d42) (w 0x6040ed804b1026 0x302434485e31282 0x87c0e182330362 0xb4c4454001826e)))) (q (q (q (w 0x123c3a7844483b7 0x19843328629083a 0x70c545420383b6 0x178c09b8203057a) (w 0x460482330d12 0x832000c1b1043e 0x1ab2101c2330d12 0x3022106c8e912ca)) (q (w 0x4dc0e182bd1516 0x21fc4c08876843f 0xb441648037043e 0x96e6ab80010362) (w 0x1074222874f1b65 0x96c2f181db0cca 0x6c409b82330d12 0x3384288885c84b7))) (q (q (w 0x21c443588770fa2 0xb44c3821f1056 0xbac63086c503a2 0x12c0c0811509fa) (w 0x178c4a086770b56 0x302434482171026 0xdc16082d3049e 0xb24168820d0406)) (q (w 0x6c4119825b04a2 0x609b80011aae 0x1ab435785531af9 0x12e23088b8805b) (w 0x4dc00085050279 0x4de1c688808003 0x4dc1948365108d 0x10fa09ec2f7142e)))))) (q (q (q (q (q (w 0x6c62508d5d0dfa 0x285c1c586bd0279 0x80e000864505ee 0x2106c3290f89) (w 0xbdc50b838b0776 0x1af445e8912842f 0xe2c00086450406 0x1782101c2f7142e)) (q (w 0x94210fc3c70796 0x29e36680a7015a 0x23fc0e489af14b9 0x10041fb8cd30ec6) (w 0x55434488df0ada 0x24345038037036a 0x1654267882084b7 0x16ac47f897f0a66))) (q (q (w 0x6c41a1867b0b46 0x191c01b825b145e 0x29c423890d140e 0x1c6c00081550652) (w 0xe6450a83231446 0x4dc344821f0406 0x4f448982f7142e 0x160c057413d8466)) (q (w 0x1bec37c84370ea6 0x291c58484c31aba 0x4dc19488468407 0x1f8c1b182f7142e) (w 0xda09bc217027a 0x34534413d832a 0x1d7431a400d8d42 0xf3426d419588f2)))) (q (q (q (w 0x87e1448036842f 0x265212dc1851c3d 0xf32144c2a3054a 0x12a45ee8949166a) (w 0x996132803685a7 0x2652169c4ff05a5 0x194c42042d792b6 0xcb4199834190f6)) (q (w 0xeee1af885e876b 0xf1e0e185050b2d 0xd21e5c9bd006d 0x36046ca43f78932) (w 0x191435b890c8803 0x10761da87ff0002 0x381205ac55b0169 0x22345b08b6701fa))) (q (q (w 0x53601b8301029a 0x2cf40a6835b10bd 0x118c216414d806e 0x12d428484110c86) (w 0xc0469c8319125a 0x3f4457835b10be 0x1542d083d507b6 0x94c57f85c50fba)) (q (w 0x23e471981f306e6 0xed43ff8dd3029a 0xdc30b88d9083a 0x26fc18c414d84ee) (w 0x115618280f116fe 0x3f424e8afb0fb9 0x2d9c18185f901ba 0x1b3a248c491003e))))) (q (q (q (q (w 0xee447282cf1232 0x4440c9812f1bf6 0x156c03e832102ea 0xbb442f8915071a) (w 0x874080831b14f6 0x1a2422a84910042 0x2c8c59f832910f6 0x226430b814d04e2)) (q (w 0x9cc20e83b50ffe 0x22ba0a6c6ad11b2 0xf541ed804100ca 0x8410e807d0a3a) (w 0x217c05f87f9003e 0xdc1bb835f0fba 0xe241cd88f906ea 0x1ffc44c87b3121a))) (q (q (w 0x1964858541076a 0xb3e2a082e318d1 0x1af2032c06504ed 0x158c46242778bd2) (w 0x1f740db84010aaa 0xdc1af885f06ee 0x242c194887b06ea 0x19646c814d00ca)) (q (w 0x53603283311211 0xda170c2e1006d 0xb7c01b42118422 0x886110803685bf) (w 0xda10ec21d006d 0x84c01b420b8416 0xb8e31c80368427 0xda148c291006d)))) (q (q (q (w 0x18f401b428b8516 0xe6e31d80368713 0xda040c081006d 0xa3c01b428d851a) (w 0x9b6138826c851f 0x212135c27104d5 0x99c01b408584e2 0x1f603e803684cf)) (q (w 0xda13fc27f006d 0x9ec01b4287850e 0xa16142803684f7 0xda131c263006d) (w 0xa0401b427d84fa 0x1de03b80368503 0xda03cc079006d 0x2a4401b44019262))) (q (q (w 0x5961388164883b 0xda1a6c34d006d 0x1ce401b4455929a 0x12d61388b388923) (w 0xda272c9ad006d 0x9c417244fb9752 0x1406450803685cb 0xda28ec9e9006d)) (q (w 0x322c01b453798b2 0xfee1fd80368a73 0xda2b6ca45006d 0x2fc01b439f873e) (w 0x16061388c18817f 0xda2d4cae9006d 0x9c44e145ab9a5a 0x178e6b880368bc3))))))) (q (q (q (q (q (q (w 0xda31cc879006d 0x368c01b463b9b56 0x190e48380368c7b 0xda33ece19006d) (w 0x359401b46fd99e6 0x1c5e6fc80368e03 0x277a38ec2711c51 0x38dc01b473984e2)) (q (w 0x1d3e72480368e7f 0xda3b2cd05006d 0x1e6401b47898f76 0x81610280368f33) (w 0xda031c063006d 0x121401b47b18f62 0x66e138819a890b 0xda16cc2d9006d))) (q (q (w 0x71c01b47b39352 0xb7616e8036838f 0xda18dc31b006d 0x1f4401b4227844e) (w 0x1f4646880368f77 0xda409cd6f006d 0x348c01b47f98ff2 0x9c61388e329033)) (q (w 0xda410cda5006d 0xb401b42db85b6 0xde29c85d0805b 0x30e20a8c26702a1) (w 0x1044439453986be 0xac4155821e9077 0xac61b588608557 0x1a0a42bc21d119d)))) (q (q (q (w 0x215c18c485d919e 0x1ecc46748578802 0x82c467487985ba 0x215c26e420b843a) (w 0x1804510488b910e 0x1bac2d386a28c03 0x171451985c30c4a 0xf8c39948999616)) (q (w 0x254c10887fa9143 0x3f46fa876c8423 0x22b6082877501ba 0x175c1718b570f25) (w 0x22be1e683d312a6 0x22f61bb83290ef1 0x48c33086590ccd 0x1b142f78b4309fa))) (q (q (w 0x2cdc2e0866b0dc6 0x128c35886171576 0x2c2426186790cea 0x105c4c183e307c2) (w 0x1a24284854301ba 0x13f619687f48247 0x1d9c45e87930246 0x1db44568773115e)) (q (w 0x41407e87750ae6 0x11341e783d101ba 0x1df4202844f0786 0x163433241238662) (w 0x13dc1688b210c8a 0xc8411582bb16ce 0x1c6c1ae838d063e 0xca41768a230ef2))))) (q (q (q (q (w 0xf4c53d83191776 0x101427e844f079e 0xcc43be8689089a 0xf4c189868289fb) (w 0xf4e09184fd07a2 0x254c27ec2e30bad 0x2ecc1e987748bdf 0x48e1e883cd0246)) (q (w 0x1de442483010635 0x1d5a1e9c4010652 0x24d459041238246 0x1acc032861705a2) (w 0x130a32cc5330fc2 0x2d02456c4a301be 0x1b9a457c2f716f2 0xed43ff46e787b6))) (q (q (w 0x4a609485648fff 0x146a08bc1170949 0x60c2c144a58aa6 0xc1407c856c917b) (w 0x1f4433f856c81f3 0xc5c26d410d821a 0x2a5431d420b8416 0x143a31dc0bf1a0e)) (q (w 0x24ec3e348c59746 0x1f844c78aaa91a3 0x239625286ae91a7 0xae40e048e78d42) (w 0x24561b887e0920f 0x1f24198850f11ce 0xcc4462492d866e 0xdb44cb48c5866e)))) (q (q (q (w 0x1f2446283310a1e 0x543e44931866e 0xce43ee87c1066e 0xcc428789310fb6) (w 0x270440387ce802b 0xb4449688c5002a 0x1f243ee83390f82 0x196c4fc4015866e)) (q (w 0x234261465b8002 0xf241f085210dc6 0x14cc51e85bf0fa6 0x1ab435786170712) (w 0x191c69a865b03d6 0x1dec11980011532 0x543ef86850f96 0x1f021e4c7db0b46))) (q (q (w 0x1f741e488078666 0x1f741198a068793 0xccc3e083c9132e 0x2b0c1d087e2918b) (w 0xc043578c790fa6 0xbc2462c8c50f8a 0x1f1c00a87df026e 0x269c1e44137918a)) (q (w 0x23143e381370f8a 0x4dc186859a826f 0x10fa09bc20d11a2 0x1f8a178c3810e4a) (w 0x1f821e4c38b0d7e 0x15ec59648c591ca 0x432283c891a3 0x462000c0150fbe)))))) (q (q (q (q (q (w 0x5e40d2805d0e82 0xbec18e83b913e2 0x2e7c38286f70dae 0x8cc0128251142e) (w 0x1f2c3bd800115aa 0x1f7c09b87c90f82 0xe542734001802a 0x246c2ef89950c8e)) (q (w 0xe544b188cc804b 0x21a43f141a58762 0x8cc04b863e8467 0xcb467a42338fc6) (w 0x609b80010466 0x5e431986590575 0x1f7416886670772 0x1a8425b877b0c2e))) (q (q (w 0xcb43e080150fbe 0xcb43e08a230d5a 0x1a241c682f70642 0x1f1c00a87df19ea) (w 0x11ec3ed4137875e 0x198439383e90492 0x8ce18f8a23115e 0x8ca128c6a10949)) (q (w 0x1a2430b87cb0ef6 0x201c17b80150fbe 0x28c35b838b0c8a 0x15cc29087b70d76) (w 0x31e43ee853304a2 0x1f8c25b86ad0d5e 0x4de3e381370f92 0x19bc34e804f0b85)))) (q (q (q (w 0xc7634d889a8467 0x1f222efc3d50f5d 0x1f4a319c7c10666 0x14242088a010862) (w 0x1092218c57700de 0x138c24485d31b7e 0x1294463442587b6 0x1f3c1ed8b7d084a)) (q (w 0x1a843e5877b0862 0x4dc19687c5075e 0x109600087e30f82 0x1f5c1ed89cb0d81) (w 0xff2218c7dd084a 0x129609b83fd8a32 0x18fe1618be513d5 0x378c54987470d92))) (q (q (w 0x119c573842f080e 0x2d341c486b10a66 0x1a24177811708a2 0x1d8444e831088a3) (w 0x18c0f2876d0e7a 0x17ac11282df04ba 0x2a9408886b70d76 0x409b8799080e)) (q (w 0x7942d08ca080c7 0xb7c115825d0926 0x1aec1c58225132a 0x138c22887d300c6) (w 0x1f5c3e5877b094a 0x15dc3f187dd084a 0x10c43e7806f0002 0x1f141b682ef1756))))) (q (q (q (q (w 0x1f7c3448137065a 0x18e31987c1002a 0x4543a3843b0901 0x10964ca8a770726) (w 0x18c3ed836d0c71 0x1f04319832d0f8a 0x263c3e440638002 0x14ac3e9443186da)) (q (w 0x1f1469c86af18f2 0x416381370862 0x12960488b2488a3 0x1f8c3ed8451132d) (w 0x19e4208892888a3 0x37452384c30fae 0xd5c1c5827f14f6 0x14ac2968ac30f9e))) (q (q (w 0x14cc2b98b9104e2 0x1ab44a88c79118a 0x425b83010d5e 0x1f7c34481370d42) (w 0x9c622885b7002a 0x1f3c208850909dd 0x7dc000877b0ba6 0x14ae28285ac89df)) (q (w 0xf6c51d89850981 0x283c277852b0f9e 0x29740fb8ab70002 0x9c43e2806308a2) (w 0x14ae30a86e289df 0x26540e9829d040d 0x7dc17785a7045e 0x1f3c29583fc840f)))) (q (q (q (w 0x10c41038d3d0b3a 0x1dec27787d70fc6 0x4dc19e80010f96 0x3841778bab0d12) (w 0x114452e81f71616 0x1f1400a87df00c6 0x2de4346406384e2 0x18e03187dc826f)) (q (w 0x81e5ca863117e1 0x1f1a138c0631229 0x18c469429d931e 0x26d2138c2710f92) (w 0x1f8a1fec6950c36 0x4742ed427184e2 0x10c62bb806f035e 0x18c3f083690539))) (q (q (w 0x1f843f183750f92 0x9c4106429d80c6 0x18c1af87e0841b 0x1e0a228c20d0f92) (w 0x1d34373848f0146 0x1dec08386c70a96 0x199c1928b370f96 0xb4431186610c8a)) (q (w 0x13be3ee80630fc2 0xee419081790879 0x1dec3c183c90146 0x1dc400a87df0d12) (w 0x128c36484eb0c9e 0x198432284ef05f6 0x403187e10c46 0x1f7c22887c70d12)))))))) (q (q (q (q (q (q (q (w 0xcb43e082d1002a 0x1f243ee82710f8a 0x54217dc7e3041a 0x3c43b682671b12) (w 0x4163839f111a 0x613887c50602 0x1cb421e86c90cc1 0xcb421f84bd0f82)) (q (w 0x26d41fe894f0ce6 0xbec5e389f70a82 0x1a2400087db0c46 0x8343e484510f8e) (w 0x1f843ee87cb0ef6 0x1f7c13887c500c6 0x1f52000c29d002a 0x14e400ac0010f56))) (q (q (w 0x116463b40638f8e 0x199c59b8c81081a 0x541cf87db0c46 0x7943b68253018e) (w 0xb740828a7b0802 0x1f543bd82d100c6 0x18e3e487dd0002 0x1f020a8c1051031)) (q (w 0x52031c063065a 0x563e4806306ea 0x1f541b88ccd1745 0x1f2400a87c50002) (w 0x18e181895e802b 0x21e2106c43d0eb1 0x12b44cc42718956 0xbee4c78014853b)))) (q (q (q (w 0xf261ea8aef08b9 0x198414b82991329 0x1c542cd42998512 0x618680010faa) (w 0x1f8c00082fb0f8d 0x1f1419480148003 0x25b43f340018002 0x2c0a00ac3af0666)) (q (w 0x153c08342fb86c6 0x335448944518c46 0x75222ecc3108b3 0x1714607864f07c6) (w 0x2dec0f986271b16 0x284c1298231121a 0x117446f8417049a 0xcb440282c503e6))) (q (q (w 0x158440941d591fe 0xd5a29cc8bb09df 0x100453d876104fe 0x120c09485738602) (w 0x1acc30b866718a2 0xc6c28c84ef0a72 0xd7448988650602 0x2014486837705a2)) (q (w 0x216229cc1d5065a 0x2c843578c790716 0x21941808539033e 0x5541bb835d1226) (w 0x2434196880508ba 0x64c4f58ac48a73 0x14dc1fe86b5178e 0xd7c43286231182))))) (q (q (q (q (w 0x166e24188a30f7a 0x31c3b1807d1ab1 0x2fd408381e507aa 0x2fc2cd8533081a) (w 0x188c1af866710ca 0x407e8c891226 0x75448682d10a72 0x228c3de845d11be)) (q (w 0x41e196880511fe 0x20eac8ad08a1 0x335446f41bd837a 0x14e6194888088bb) (w 0x7e41004107820e 0x8062a082cf0982 0x22d41ed88ab1219 0xb3e47f8913020e))) (q (q (w 0x407e81b70a6d 0x80416785330a9e 0xdd408388b507b6 0x22043de835f10ca) (w 0x201447f89130652 0x237a100c8a3065a 0xca444082011862 0xb3e22e82019226)) (q (w 0xb3c4a88d3f0d5d 0x80408388b511fe 0x41b98996820f 0x41c3578b5f0403) (w 0xe7a167c3291102 0x41c1af886506ea 0x407e82cf1226 0xca453f41078a72)))) (q (q (q (w 0x41e08382cf1226 0x15e2167c0e51611 0x244a22ec2c90c56 0x344234539801a) (w 0x157c000459b820e 0x16761b688808abf 0x11622d6c5bd0531 0x27c00044598b36)) (q (w 0x1ccc3d7409f86f2 0x130c47583d503da 0x332c4c1880f133a 0x228c3de80e50a86) (w 0x91c3ff8bab0b6e 0x237c083884705de 0x1cc44fb45db88b2 0x1b5c02d81a10916))) (q (q (w 0x2df40f68c170d8a 0x16e1ed85d31482 0x186431286c30d45 0x22640f686d11bb2) (w 0x6861778bab16fa 0x1b0c2058dc90475 0xe5425e8919132a 0x1b14175873b0e22)) (q (w 0xbbc2f38c170da2 0x1f4020448b83da 0xa6424580c70ec6 0x1ef40f285bd13ee) (w 0xf5408388471146 0x18443d788ea8bd7 0x17ac58583d513f2 0x16c45a806f0342)))))) (q (q (q (q (q (w 0xd6443280bf08be 0x22041b687bd1146 0x2eac2ed80010666 0x1ffc22c88df05de) (w 0x17ae0838847048e 0x17ac30b8b5f0d61 0x166c48985db0002 0x17ae19988808bb7)) (q (w 0x244c4cb83330b39 0x211c2ed88ff0b36 0x166c657459d820e 0x10c628484308bb7) (w 0xdb4308c0bf0001 0x211c1ac886506de 0x117c29b4615820e 0xdb40008cb7036e))) (q (q (w 0xd6430a886506de 0x167408388470bd6 0x3cc2568bb288bf 0x1eba29bc3f1123a) (w 0x117c29c459d87ea 0x2e0a22fc107108e 0x244c083884706f2 0x13c60a45398b36)) (q (w 0x39c0708b0b166e 0x237c45187bd133a 0x41c42381f708b2 0x3144290845f100a) (w 0x23fc35886170712 0x244c4cb8b5f121a 0x2012027c5390b36 0x4072845f14ba)))) (q (q (q (w 0x237c0838847009e 0x14e42ed404f88b2 0x116402788fe88b3 0xbac3278ad6809f) (w 0xcdc48844598ed6 0x41c647404f809e 0x34489804f1102 0x220a006c107108e)) (q (w 0x3fc000404f82f2 0x14cc2a484df020f 0x2b6c09e8ba288bf 0x576314815c827b) (w 0x14e627788e10d5d 0x239a2cdc1b70001 0x150c00045db86f2 0x17ae06e80fd148e))) (q (q (w 0x1fd230ac4631b3d 0x42c00046338aa6 0x196610987008217 0x1fc234dc0390fd5) (w 0x200c3fd87f7170a 0x1a6c43e46a38ffe 0x1c0640688448da3 0x1c4600681b310d1)) (q (w 0x87a399c8690019 0x3210fc2d90426 0x1aec00647418d72 0x8941a480748e9b) (w 0xb1425a887a80eb 0x3403a86ba858b 0x200a03ac0fb0e22 0x23621a4c84517c6))))) (q (q (q (q (w 0x12d6420890b02d2 0x230a388c5050ac9 0x28e443f475982aa 0xdb43bc47639056) (w 0xc2418087770666 0x122a3b5c30700ea 0x122e1f183db0b5a 0x133416185771c79)) (q (w 0x15dc24945ad8d92 0x299c24082370456 0xc4458584bf097a 0x91c2f383cf0916) (w 0x6841ed875707c6 0x1092240c3c3089e 0x1dcc24981170456 0xf341e787af0aee))) (q (q (w 0x45e2f3844f0786 0x4543b9850909e5 0x940d283210222 0x2c2430b85bb022e) (w 0x120407086ad0622 0x1d5c271806f0b5a 0x6841f083db07c6 0xccc00f87670ef2)) (q (w 0xf341e7833d0eca 0x962f3844f0786 0x45e1b883330ef1 0xbb433f80250f26) (w 0x1d418087770d02 0x343b58309060e 0x1dd408b804c804b 0x1d43bb8155004a)))) (q (q (q (w 0x961808309060e 0x199432f82c102b9 0x96c2bd86bf0c8a 0xe8400f84890b1e) (w 0x14cc27f8773001a 0x1f3402684db0eae 0x5543ba8b0d1766 0x113c1e183cd0d02)) (q (w 0x943af83010eee 0x45e18380750612 0x5a41bd82270699 0x20c35c415d875e) (w 0x254400683a1003e 0x6d408b815d0f26 0x1d418483010eee 0xdc40264117860e))) (q (q (w 0x1d9a0aec1550eea 0xf340f281f709fa 0x38435a868c834b 0x694188824d01ce) (w 0x5741b884e30f26 0xdb416883c30cfe 0x1ddc08b8779003e 0x943af82ed0602)) (q (w 0x3418380750612 0x270451d8756804b 0x6944cb876717fa 0x185c1b6801f05a2) (w 0x1343c987750d5a 0xc043bb867f02aa 0xc1c18480250efa 0xc043bb837100ea))))))) (q (q (q (q (q (q (w 0x7e183830900ea 0x1de400f83390ebd 0x1d4012877d066e 0x1e4a00fc309060e) (w 0x263c3bc83711296 0x1d400f83010eee 0x7e00683070612 0x19442086530969)) (q (w 0x1361bd882a804b 0x326a03ac50f1085 0x20d208bc5530ac2 0x146c2ba8117183e) (w 0x57635085330aa6 0x69667885111c95 0x89e2d286210b81 0x18ea0f1c23d03c5))) (q (q (w 0xfd40df41b7836e 0xce64ad800c837f 0x6921fac5e90019 0x20d2cd090c6e) (w 0xddc00044258ab2 0x12063ac8000889f 0x225ac0650681 0xda443044e38ab6)) (q (w 0x16c410789a089e7 0x13f62ff886e841f 0x232228dc9d70ef9 0x146a2acc5550ac6) (w 0x15c228dcb891aa6 0x5d4000455b88da 0x146c52182448aeb 0x3c42d882670a3a)))) (q (q (q (w 0xc0453d831b168e 0x2122c953065a 0x16b607e851b86ba 0xca443e824510c2) (w 0xb8c0df82be8b63 0xd7c48742bf89ca 0x19fc5c482bf09cb 0x218419685b10ada)) (q (w 0x916194887d048a 0x3f447b8b8b1905 0xa44000809d054e 0xcb419e835d051e) (w 0x254c428832910fa 0x2d1a04ec245096e 0x254c53d828f04ce 0xa9c04e8860854f))) (q (q (w 0x254c25b824510a2 0xa9e1338356813b 0xc0453d80d1168e 0x282c487835f10c2) (w 0x914163809d05c6 0x2764a9832910fa 0x1392122ce570521 0xca443e88610d5a)) (q (w 0xa3c05b8224857f 0xf2e133851d0796 0x16c61a5816b089d 0xafc1e58b4714f5) (w 0x207c00642bf801a 0xca443e83170626 0xafe15f86ad121e 0xc5e19484e510f9))))) (q (q (q (q (w 0x1d6c47b855b0c75 0x25ac1bb80010892 0x12dc04e88fb10fa 0xc5c430890f057e) (w 0x6da04ec329001a 0x218443e844f0ab2 0x274194890f062e 0x99c22586ae813b)) (q (w 0xc6c2b98b47036f 0x27415f86fd0602 0xf2e38d85f8862f 0xf2c3be81470a35) (w 0x25ac15f86fd0a5e 0xca443e831710c2 0x146a1e5c09d0636 0xa1c06d812502d6))) (q (q (w 0x2d1c3be83190966 0xc5c43082bf0dfa 0x27418d832910fa 0x16b420040db8796) (w 0x21f418b886101b6 0x1c6c13b40db8652 0x302c03e803f0556 0xd740008cc7083a)) (q (w 0x1a041898b89062a 0x3415f86fd01b6 0xca443e896b013a 0x136204ec31710c2) (w 0x36e25585110aa2 0x236c1808105103d 0xca443e800d013a 0x9de04e88db110a)))) (q (q (q (w 0x2184272809d1c1d 0x276194887d04ee 0x9de26c8bb710ad 0x23f2143c68110ad) (w 0xe9c35f42bf86ea 0x5c322874311ee 0x5e05a88f90c2e 0x5c359856f15a1)) (q (w 0xc0400680fd016a 0xdb4000885b107a 0x5e15f837306b6 0x3215fc78d0019) (w 0x115c2e24317931e 0x1adc00643cb88a6 0x112e32a8e168893 0x1c2227c2650edd))) (q (q (w 0x2d422788f71882 0x2fc00f8775161a 0x114e00688a70ff2 0x42298cf703e1) (w 0x7c2225c3af0896 0xa9a225c44b06da 0x2b1425a42a781a2 0x16542c881850726)) (q (w 0xe4e3c383af0766 0xebc1dc82c30969 0x15041a383710726 0x7946eb44538896) (w 0x12d462e80410912 0x36642b882df08ce 0x5ac01f814900c2 0x1ddc010807d1a22)))))) (q (q (q (q (q (w 0xebc241800d0ff2 0x36442a080b10d42 0xdd405f8cc511ee 0x42258371175e) (w 0xc82058c3b706ee 0x291c3f280cd0192 0x20e2066c5410b06 0x40638ab90fca)) (q (w 0x2c4066858e88af 0x1b5c045829308a6 0x1bd41c984750ea2 0x112c2a08347087e) (w 0xfa045c37706e2 0x3422788f71b32 0x16541dc8483057a 0x22c03e801f073a))) (q (q (w 0x115c3bb807d1a22 0xd1c21f86f50726 0x2fc66287870a82 0x112c1b88baf06ea) (w 0x15e2045c3770002 0x43c25a83b70c52 0xdd41d785ab1062 0x253c41e83770002)) (q (w 0x2c61b8844b0a82 0x33600087f90019 0x1a544da861b0969 0x113c030803e821f) (w 0x188c006883d0b52 0x2d945e383d5096a 0x2c4688810f0116 0x3314066877700fa)))) (q (q (q (w 0xdc400080bf003e 0xebc5d7837706ea 0x3642045c6890896 0x3422788f712d2) (w 0x2112058c01f01f6 0x1af2066c08b12d2 0x6cc112835102ca 0x7c00880cd02ea)) (q (w 0x3ec04588450162 0x1fc41a4011801a 0x211407d80b50022 0xee2008c01f0116) (w 0x12d41658627126a 0x20e41c580dd148e 0x20d454d8c63016a 0x22c42283af107a))) (q (q (w 0x1ec03c844b003e 0x23c422407b807e 0x36d203fc26b0116 0x1fc1ab814902ce) (w 0x211401f807900f6 0x1dda03dc01f0116 0x1fe1a8899f04d2 0x7c04b800d044a)) (q (w 0x2c6112800c811f 0x2540a080b586a6 0x4400f808f00f6 0xfc112894480f7) (w 0x22c3588844811f 0x207411e84f6819b 0x191452382e5107e 0x199c2c680c512c6))))) (q (q (q (q (w 0xee468086b51b16 0x31b425a88310596 0x2c24066861708c6 0x29e406e8cc501de) (w 0x1e1c41683af0ade 0x23dc41e808b108a 0x4441a80950896 0x23c03d88f718d6)) (q (w 0xe2c0458845003e 0x1dda066c00d0e9a 0x1fa087c0bf0ff2 0x3408780cd074e) (w 0x202a008c011003e 0x335c00f80970162 0x23dc635883480ff 0x1ec0088cd700fe))) (q (q (w 0x804008c08b108a 0xbaa03dc08b108a 0x842388a651c1a 0x1ddc25a86450bd2) (w 0xc2434484bd0d7e 0xe9c227851d05da 0x1e1c41683af0526 0x440008543115a)) (q (w 0x112c03d800d107a 0x1794232842e80ff 0x1dc1098290812f 0x1112058c09505b2) (w 0x2112066c0e30d1a 0x25a087c08b0d5a 0x30cc34186b7069e 0x3c00c83090966)))) (q (q (q (w 0x80a00cc389106a 0x1c5c25e832301ba 0x19b41ea82f90396 0x1dc36985c10b7e) (w 0x19b2010c2470042 0x1e642d189f9082a 0x1dda04bc2470392 0x27ac01080970032)) (q (w 0x22b43c3882d0d12 0x151c41e85950906 0x2efc4188d01033e 0xebc03d800d096a) (w 0x25400880010a86 0x185c225807f0e66 0x43c1c488350a42 0x2cc200cc08b108a))) (q (q (w 0x38c59b8661030a 0x643f38cb91642 0x185c1c488350a42 0x28c25a8547021e) (w 0x1e1c41683af0e66 0x150c456808b108a 0x440008959033e 0xdcc225807b107a)) (q (w 0x1784008c0110002 0x199c22d86c08033 0xb4458c84870b06 0x3a2010c53f0872) (w 0x1304294802b0196 0x1ee250869d1612 0x1fe4198cd71069 0x1b0c332860b0ccd))))))))) (q (q (q (q (q (q (q (q (w 0x162c39740958b1a 0x1fe03f883c812f 0xe34499410f8c32 0x5963c3868905ee) (w 0x25e1c780971641 0x8060cc83910771 0x25e006809702c9 0x19e43388139053d)) (q (w 0x1d5426086ff086e 0x11c4010845b0ea2 0x12842de84c08043 0x4e63a284770c6a) (w 0x5963608d2f0981 0x16f441e82c70bad 0x4e43aa816507aa 0x20b43258b7503ca))) (q (q (w 0xbfa09cc60b0c2e 0xac07485b90d0a 0x2c240b286350c9e 0x1bcc3ae87710d3a) (w 0xefc21e84e70eaa 0x182c0108139086e 0x2c842c586650cce 0x20b423880970716)) (q (w 0xebc25a82010f0e 0x1f9c00c844b0116 0x32e4008882906ba 0x32e45718b208043) (w 0x16242c3800d096a 0x863f383af0042 0xe34590858d1bf9 0x111204bc7e70a66)))) (q (q (q (w 0x932074c6d90462 0x16f406586cb045a 0x1304294802b0de6 0x128434e8b0900f6) (w 0x32c07487308197 0x1ea065c787105a 0x1bb4273807b8dd2 0x1e1c416810f0196)) (q (w 0x2bc2c88b190402 0x2d22065c58f0912 0x1b5a09cc2bb0d12 0x3a4222838700f6) (w 0x198409c86490546 0x2c643c3882d0196 0x1fc2c78489015e 0xd7404b85910766))) (q (q (w 0x32e442287e71a32 0x22c1d78021096a 0x6400888290896 0x16f4119867a8043) (w 0x130401580c90b72 0x43c41e81b10986 0x199433086390b1a 0x20b436484cd046a)) (q (w 0xbdc18f83210f0e 0x8041ae80010d12 0xaea03dc38d0772 0x1ec03fc39d012a) (w 0xd743c3882d1632 0xee434482f70642 0x143433d407b871a 0x7fc25f84b90e1e))))) (q (q (q (q (w 0x19744fc85bf082a 0x168c11b83b70b26 0x2561c682f7063e 0x1ebc18e85c711dd) (w 0x20c437083d50972 0x91c2c98be70cba 0xaec29a8d211632 0x20b41ae83210586)) (q (w 0x1e1c1c6868905ee 0x249c41e8095076e 0x1ec16182bb0a66 0x1e1c41683af096a) (w 0x1a2417b8321048e 0x112c010835d071a 0x22c42280111052 0x357418e40218032))) (q (q (w 0xb5421b84e70df6 0x162449383b9107a 0xaec29985350a7e 0x1ee0c18787105a) (w 0xa5c4f586c917c9 0xc7c190835d00f6 0x12d41c6868905ee 0x4441480190042)) (q (w 0x22c22583af108a 0x1d9c07d841c8023 0x7c42d87f9011e 0x139a00cc92710b6) (w 0xf84238867b0a4e 0x68458586eb156e 0xc00480050bce 0x11c2003c2f3000e)))) (q (q (q (w 0x1a7c21b84770a7e 0x2600480050a4e 0x12ec2c184710419 0x346a010c4a1093e) (w 0xbac2c38489151a 0x1400389f70cbe 0x10ec309860f0006 0x8d4010867b0012)) (q (w 0x72c0e7831104b6 0x179c1d784b505ae 0xbcc002844b06b2 0x16144863e8007) (w 0x160c09d8115019d 0x1d5425180e10a6a 0x10dc36386ff099e 0x1e17782eb07d2))) (q (q (w 0x27dc25f85bd1339 0x2eac002800708e2 0xbbc12d836f0342 0x7c2278018800f) (w 0x26493885b017e 0x11c4267800507d1 0x400380090a66 0x112c12d800d06de)) (q (w 0x113c20e808e800b 0x7c06e8533000f 0x1458983471096 0x12d41b682ef142a) (w 0xdbc00083af0006 0x3404583590bce 0xcea001c44b0022 0x1f40b5834b043e)))))) (q (q (q (q (q (w 0x2c543c983a911ee 0x2fc3fc86bb089e 0xdb4002c01f0d22 0xd640018863001a) (w 0xdbc000808b075e 0x1400640038022 0xdb41b78001186a 0x160458011075e)) (q (w 0x12fc00481a10969 0xdbc00083af0a66 0xaa200cc44b001a 0x8d411b82eb0df2) (w 0x8e420c870c8043 0x133c37b86ed0232 0xecc4ca88830042 0x1644057858f097a))) (q (q (w 0x39c17785e70032 0x1a00cc44b01c2 0xd1c4258533003e 0x267450a80dd0032) (w 0x41ac836d05de 0x3400185e706de 0x1e2258011000a 0x66225830f1625)) (q (w 0x1984010c4eb09cd 0x8ea03dc3b1072a 0x1c4c275840b0bba 0x10f404884e70e76) (w 0x1ec4ca88830226 0x27dc14c848b094e 0x6842de85bb0972 0x7dc0fe8a1500b6)))) (q (q (q (w 0xd6400482ef03da 0x14cc29a853f096a 0x400685e7075e 0x1c00c844b06de) (w 0x260088003000a 0x35740e584cf0ded 0xecc26189951106 0x6641778a15061e)) (q (w 0x6400485e70b22 0x1c22580110006 0x11c0248a768007 0x441b68002800f) (w 0x261b680748007 0x2008c0bb05d1 0x665d78377003e 0x118428084670081))) (q (q (w 0x10d461e88b2808f 0x10447e81e5142e 0x22e423084670b52 0x5ac01f814900c2) (w 0x23dc3c9807d1a22 0x34487844f0ff2 0x24dc67787590006 0x7c05f8b150a66)) (q (w 0xebc56d82ef0002 0x31741b8836d06de 0x113c0064049861a 0x50403dc03f00b7) (w 0x12420e86430117 0x7c1b680bf162a 0xebc56d836f0002 0x184023404986e2))))) (q (q (q (q (w 0x13ec47b803f02ea 0x504040844f06a2 0xe2c4dc8d8f001a 0x11e00f80bf162a) (w 0x5ac06281490095 0x1a420e81b305be 0x12e05f8b1500f2 0x894227881b06a5)) (q (w 0x124025801f001a 0xdb41d78adb008e 0x11e1b7800106e2 0xdbc000801f0169) (w 0x400f836d0116 0x168c23f404986de 0x30542df8b510b42 0x282460583d5007e))) (q (q (w 0x178c30b8bbb0956 0xc4e880ff12aa 0x214c493885b1296 0x124186836d10c2) (w 0x11c1ac836f0002 0x4b42cb4049801a 0x214c20e80ff0006 0x11a025c1b310c2)) (q (w 0x25a43ca40618d5e 0x1fe400f80bf00c2 0x402380490096 0xc341b6835906de) (w 0x15a4409401f801a 0x1262a888b8808f 0x1984025c6450e81 0x1a62ae804880c3)))) (q (q (q (w 0x17b2045c8cf0a49 0x22ca047c5f70a2e 0x199433084890c56 0x25604d85368123) (w 0x20d408b8d290631 0x31e40ae40978a66 0x21c204dc6af1baa 0x2e412c40af8896)) (q (w 0x276198809c816b 0x1c5a05dc30104e1 0xb1c11140bf80ee 0x3a618387b28197) (w 0x110a035c62700d5 0x128435340ff8d02 0xde4128036821f 0x2e8a08cc3c50fe5))) (q (q (w 0xc1c0e3413999fa 0x5762a5894e8277 0x4f20b2c17b1021 0x168c20a413d8b02) (w 0x60e33a866a82eb 0x32054c1f70151 0xe8c00641998742 0x6c61d2800c8343)) (q (w 0x320e3c3a90019 0x514000400d874e 0x51e0a38000828b 0x20b0c1610001) (w 0x504000413f827e 0x50e0a180008283 0x20b3c1670001 0x15bc00041498292))))))) (q (q (q (q (q (q (w 0x73e2b580008397 0x2040c0810001 0x3d400040fd81fa 0x3de07b800081eb) (w 0x2077c0ef0001 0x6cc00041b5836a 0x6e60dc80008367 0x2084c1090001)) (q (w 0x1f400040fb81f6 0x1e603c800080fb 0x20d4c1a90001 0x155400041a7834e) (w 0x8062b1800083fb 0x20ddc1bb0001 0x5bc00041ab8356 0x5ce0b9800082df))) (q (q (w 0x20b6c16d0001 0x5ac000417182e2 0x53e0aa814e8003 0x11220aac68f0845) (w 0x83632f816b8c8a 0xfa05ac0b50ae9 0x6ae2cb879d0356 0x87e07d80ef0ef1)) (q (w 0x88e224879b0e99 0x312112c0810521 0x196401f81bb092e 0x3a43bc806700fa) (w 0x5040a2814905b2 0x125c03c80c480cf 0xb443f406d80da 0x8b634889768377)))) (q (q (q (w 0xb211ac95110fd 0x8e6198882b0bb6 0x4e410081fd10dd 0x20ac43f837d0b36) (w 0x2a211cc2390662 0x20ac3c782ef1756 0x1e3c2cf886a8153 0x1fac198882b10ce)) (q (w 0x8e64e08239045a 0x8e45eb8bf70469 0x1fac198882b10f6 0x3641a94235845a) (w 0x1d3c27e40d98d06 0x1de211cc2c7125e 0x6fe3a78037037e 0x8ee3bc82210c01))) (q (q (w 0x6fc0a4835704ce 0x6fe16385b50472 0x119c0a2821f02e5 0x26245ea83ff12e6) (w 0xb1c3a780370c7a 0x1e8c5d28adb0b02 0x21dc2da83311056 0x13c201bc4b7046a)) (q (w 0xf4000850b024a 0x1de4110807d00a6 0x24bc0a484af0536 0xb1c25b87bf006e) (w 0x1e8c5d28adb0b02 0x8b411a88771056 0xc1c11d40378662 0x2e9401b81bf0612))))) (q (q (q (q (w 0xb1c3d1858115b6 0x8d443b83311056 0x14e3d480378446 0x21ba092c04b0cbd) (w 0x2ba0dfc1cf084a 0x30ea116c0370a2e 0x2bc3bc88cf01ee 0xd5a07bc22d006e)) (q (w 0x8d613380e90292 0x8e6083855f09bd 0x263211dc98d10dd 0x8b42f64259884a) (w 0xc1c17342698446 0x2bc5db80d30ef2 0xcc4415822d006e 0x3da069c05310fe))) (q (q (w 0x2e9456d8581046a 0x34c198882b00a6 0xfe411d40d384d2 0xdc05780d3007a) (w 0x2e94212403d845a 0x2bc01e846710de 0xcc44158053006e 0xf4111864c807b)) (q (w 0x233a01ec037015e 0x2b6c2c0813b0212 0x6fc26b40d3974a 0x8b401b80af01a6) (w 0x20ac5d2803d0446 0x21ba069c0530662 0x34c26f8259039e 0x14c01b80af174a)))) (q (q (q (w 0xf4198882b045a 0xf60838c2a806f 0x21f443f837d0071 0x8c5204039806e) (w 0x9ec1aa40538056 0x1e40b840d382e2 0xe5c12483dc81ef 0x1c74190808d0702)) (q (w 0x324415897b12da 0x1b4c02887250ed2 0x10fc23a86770cd2 0x2dbc2df854d0052) (w 0x22dc0ae8b650b8a 0xf6c31188670f1e 0x72c358408d90ee 0xa4461381528213))) (q (q (w 0x138c358413b8002 0x6fe2d981de82a7 0x243a0efc0f31411 0x68401f422d89e6) (w 0xf4410b423b8362 0x414009801d0036 0x22ca134c5510a22 0x9c640188fd0126)) (q (w 0x310a00bc01710ed 0x3c6e2427b89aa 0xa5e15785748527 0xa7e085855f04ed) (w 0x10c2154c2970471 0x7c43f42bb8b3a 0xb5600f88448587 0x3ee03e80fb0ae9)))))) (q (q (q (q (q (w 0xa4216bc3f50e81 0x1dc23684610066 0xc2418387768067 0xa461828ac680ef) (w 0xa4216fc50515bd 0xfa172c67f15f2 0x5041a942e780f2 0x31e42718ad085d3)) (q (w 0xbfe47e82f38d5e 0xd5a183c6ad11f9 0xe2413f8ad10ec2 0xc0453d831b060e) (w 0x100417f835d10b6 0x6dc074430791fa 0x3c43b3835d10b6 0x23f417f83070202))) (q (q (w 0x4041bb82348203 0x4ac2d841b78602 0xd4c1ab827d0716 0x8441688377028a) (w 0x6dc3b380f114f6 0x4ae18081010636 0x216a0dbc1c705d1 0x23e4080812b06be)) (q (w 0x136c4ba8c3a8203 0x514449812704b2 0x5c080400f801e 0x5e19683af0ff6) (w 0x4060e780810ae9 0xa5a095c2d7007d 0xa7c2af888b09da 0xc0402d42118216)))) (q (q (q (w 0x5c1948876846b 0x6641b1885a802f 0x20f40a9827d8e9a 0x9f441e4153802e) (w 0x54c5688109002e 0xd8c18b88608213 0x9f611d83c082a7 0x238c29c8ccb05e5)) (q (w 0xe2456889b111ae 0xa5e00b883d0212 0x2d2a174c553078d 0xbcc05282ff84b6) (w 0x20f444a87ad067a 0x26c446b8521002e 0x296084838915a2 0x4442ba812d09e1))) (q (q (w 0xe2c11d888300f2 0x138c0da84af0e9a 0xa64052885b06c6 0x5c41e861705d2) (w 0x4241c48ad11546 0x2642052c7fb052e 0x5c41e80a506c2 0x4261648512814b)) (q (w 0xd52052c3330149 0x3dc0b880a10502 0xe2411240f78292 0x5c00f883c844b) (w 0x29605288770503 0x137a14bc16b15f9 0x367c23484630252 0x21da094ccf11a12))))) (q (q (q (q (w 0x20f2140c281062e 0x29447e801706ca 0xaa200bc28110b6 0x2962af8511020e) (w 0x205a069c14101a5 0x15c422a803304ce 0x15d40008149028a 0x1cf42b8403380f2)) (q (w 0x41a9846f00fa 0xa0621385648283 0x160a154c19906a1 0xbce2c78753032e) (w 0xc1e0fe82010025 0xda0e3c1c7007d 0x7c43e433b803e 0xdd443e433b8676))) (q (q (w 0xcec03a809d0662 0x103429981388677 0x5c43d81f70d42 0xbc21a5c7eb0b36) (w 0x187c1f086970d32 0xfa178cbf50d52 0x1d0427a818d056a 0x10ac214865f0c8a)) (q (w 0x62c09985650906 0x1de20c6c86b0a32 0x21ac0c6811d0802 0x1fbc32386e2831b) (w 0x1f40c685a31aae 0x1a942ba816f00f2 0xbc4299853b0a96 0x1a24433878f0b36)))) (q (q (q (w 0x20ac07e8b37064a 0x2bc00b808d0c46 0x21ec2cd882b0422 0x6363f5833b0696) (w 0x14cc28c87a512c1 0x21ec046840d10d6 0x21ea108c0170b36 0x1c7410882b58dca)) (q (w 0x63600b87eb031a 0x6dc02d82e70ae9 0x14cc5f080190423 0x2e3c51d835f01ba) (w 0x7c41883db116e 0x28ea1a5c0170c46 0x6dc01f434f8c46 0xd3c4278353846a))) (q (q (w 0xd7c03c807d180a 0xd3e20685330aea 0x3243228a250995 0x19842d086770cd2) (w 0x30046c98a3d0dce 0xf6c45b815d008a 0x213a1b8c62305a2 0x7e41b8835f14f6)) (q (w 0xd2c07e834f03ca 0xd2e00b86910c12 0xd3e0fe82011069 0x1dda1b8c18d003e) (w 0x30d41c6c611028a 0xdc42ba816f00fa 0x63400f86a10b36 0x19cc603874086e3)))))))) (q (q (q (q (q (q (w 0x4442ba85330d52 0x340401f813300f2 0x166c1808235036e 0xeb21c7c0fd0a32) (w 0x1da4247864f181e 0x1a5c36484750e96 0x187c35483e10ce6 0x199c3308d9317ea)) (q (w 0x120c46582d10c46 0x188c16886890cce 0xd2c2cd8519082e 0x12dc0c6859b096a) (w 0x7fa1a5c33b002e 0x169c02884790e12 0x22dc014cb6f0052 0x12d44478a3b1802))) (q (q (w 0x2d943bf87ed096e 0x16fa028c01707b6 0xf6c63685c50052 0x1fc40ae80508053) (w 0x1461a5833b002e 0x1e4337893f0ae9 0x377c18083530b82 0x3120ffc0fd0d42)) (q (w 0x1e424b838f09d2 0x8d41a981b71a02 0x32143448ddf0602 0x12d444786a10b36) (w 0xcec25b834b00a2 0x41c1b84051831a 0x1440578511053e 0x21f2028c18d06ea)))) (q (q (q (w 0x7c03a40c5806e 0x243a19dc09d031b 0x7c03a833111ce 0x6ea1a5c0c500a2) (w 0x1c421b8c051003e 0x17cc29984130906 0x8ac2d084c10926 0x28cc12685c3156e)) (q (w 0xc621c7c3db1a66 0x15d403e83918522 0xe3c1c9c1e50902 0x1a442cd86091166) (w 0xe3e07e82d1002e 0x94c3338c0f1b39 0xb442e283e107c6 0xa4462d8318872b))) (q (q (w 0x5bc099807d01aa 0x94c24080550aea 0x35607e82d10b36 0x1124241864508e5) (w 0xe4c06a439d806a 0x211407e838f0a32 0x12dc25a88e70b36 0xdc4028834b0376)) (q (w 0xa7c6ea884481ab 0x354057434b8a22 0x35602883710696 0x3541a5c8e71005) (w 0x189c13840d580a2 0x105c1ca4371802e 0x5c31381f306e2 0x14443f890b1122))))) (q (q (q (q (w 0x2ba06ac01701aa 0x239c06a43719baa 0x2992028c0510696 0xfd433086850492) (w 0xdf441540d58c8a 0x165c483874c8493 0x185c283434b8892 0xd2a1c7c1f71af6)) (q (w 0x39454e886b0a32 0x20ac1b882ad03ee 0x1d321c9c24910fe 0x21240908235038e) (w 0x2341b5871d10d6 0x5c1c9887b081a 0x71e05780510a9e 0x9a21cac36b1091))) (q (q (w 0xe4c0e382698aba 0x9da1d0c01700a2 0x41443d84b71122 0x71c1d080170a22) (w 0x71e00b80510726 0x17404380ab04c1 0x37aa055c6d70ed2 0x11ec362853d01be)) (q (w 0x171459b80270156 0x28ec62f825316f6 0x1e3c013c62703e6 0x21ec01682c510ce) (w 0x1440e3887f06e2 0xce40c7402d802e 0xdbc41c8cb90157 0x37e01680af00a2)))) (q (q (q (w 0xdbc42287c30695 0x14406f850506ee 0xddc02840df805a 0x272130c02d038f) (w 0x37c016805106e6 0x2ae05588e886e3 0xe2c04b827f06a1 0x4c5dd818f180a)) (q (w 0x1ab43578553022e 0xc341ae80ab09de 0xe7204bc37305a2 0x141443182350382) (w 0x154c1418dee8157 0xd7405584ef0696 0x12d404b850506e6 0xb4028826106e2))) (q (q (w 0x198204bc0df015e 0x3584684861702d6 0x25c028834105a2 0x9a413b402d805a) (w 0x41428884b70dca 0x25c130802d1216 0xb604b8dd5002e 0xcc404bc01f0a1d)) (q (w 0xb40e387ea8157 0x13bc31986ae81bf 0x37e01680df1006 0xb43f5837300a1) (w 0x87c0b7402d81be 0x212430880670b36 0x1a84415876306ca 0x91c4b64051818a)))))) (q (q (q (q (w 0x234435805100cf 0xa2028c0af005a 0xf6c5c78b650a96 0x23618083528053) (w 0x1461be805110f5 0x20ac06fc32d0059 0x1a24062405180a2 0x1a842cd8138822f)) (q (w 0x92441580510abe 0x144033802c80a3 0x19c02640518376 0x19e0168051009b) (w 0xab435586150acd 0x239c2a6886b0a32 0x19c43f83b50c4e 0x14400b88670f1e))) (q (q (w 0xfda033c0af005a 0x158415c8189124a 0x14141a584490e9a 0x6ee2cd80a4831f) (w 0x6ec0e3c37912f5 0x6ee0338051005a 0x157c2cd82810471 0x21cc27c81c70a22)) (q (w 0x6ec033802d00a2 0x21405c856484c3 0x4cc1f5818b02da 0x166c08382390b0a) (w 0x5b603785110abe 0x14441be812910fd 0x6ec13084e102da 0xb44bd805100ce)))) (q (q (q (w 0xb64036803e80a3 0x16e2cd81b700b6 0x20a401488310032 0x364c1af801f0f0e) (w 0x1ea00cc623048e 0x641da4029836e 0xb5200cc377065a 0x2bc00c8067865a)) (q (w 0x6600b802d00a2 0xcb4036c36d0e01 0x64028802d00f7 0x64196809a8033) (w 0x2c43bb409b805a 0x63c24c832d01d2 0xd2c2b085531566 0x1d3415c81c1006a))) (q (w 0x20fa058c5050892 0xb7c1968407122e 0x185c0588121007e 0x191427083b50cbe) (w 0xae40e080350906 0x7c28284490e9a 0x14400b833b0136 0x1ac02d0032)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,720660612707876892),(1,954862085170012225),(2,9298113875234784026689),(3,434183),(4,98964100096045),(5,14942159955973048942596),(6,12819325103),(7,68916630976867999245557788),(8,864788446912512137),(9,14631403653),(10,12952436776),(11,1867876),(12,1135032464651583584),(13,14631403667),(14,14631403683),(15,532533),(16,160631722050744379929568263652048187293702),(18,1135028616360304752),(19,2292162374792683257947692518842374),(20,842270996517191708),(22,125357211844704),(23,3136275280045185146885),(24,163420478003621937428312424452),(25,41874982201103597483019781765073305628),(26,1026937276158705708),(27,16711680064),(28,9298023757608678498345),(30,120960709206044),(31,11678236816),(33,9335011857087903858753),(34,92366560567303),(35,139102516781100),(36,9298154425778942476384),(37,1556591),(38,864784045576814637),(39,34088417501215),(40,125357211254848),(41,508960089105932293),(45,60755422319652332248596508),(46,1188989885118226436),(47,1188989886728839172),(48,104461188825136),(49,125908175724707),(50,116560380239984),(51,138549807513665),(52,1135028616427438176),(53,508962287793905709),(54,1135012671293759533),(56,119860996178004),(58,12080578612),(59,842272098378350644),(60,79724055724060),(61,1135012670555562029),(62,77524495597596),(63,10322937015498602797630338382550693848143517376518),(64,112709404557340),(65,8818412966425591160940),(66,918813498284212269),(68,7119417958886962507314070311993410),(69,7969952814326168576132),(70,842272645784633372),(71,16711983206),(72,76169705842318359369482285),(73,3984951630217771065385),(74,125908377215145),(75,16711581761),(76,7516717114),(77,1026938377013297248),(78,12147687468),(79,139093858492461),(80,106115691405456),(82,8412674674294086434844),(83,158470229188258412396575686662),(84,475423380547952873354734075945),(85,2039873),(87,14228652116),(90,8117508754716224552988),(93,959382731657486380),(94,66498890031621129666461792),(95,7231884866604762177580),(97,508967238280945737),(98,12885884992),(101,1031434827734229094),(102,2943835855570124448448111649901298985046523920),(104,124259512238235),(105,544751048161878524514430976028),(106,591788233747640943404185362469),(108,8338892208197959377074),(109,120410818642016),(111,125357211951200),(113,3726656680787043393541),(116,119859318120492),(117,207993875130472236912331505668),(119,10000424988),(122,99515802738716),(123,586850077621892256734734811164),(124,1031441424804110380),(125,990879887877570588),(126,12147925020),(127,1031440325292490898),(128,7859236301294742634524),(131,14295408668),(132,18777536180879447642951109752410652676),(133,117110136283164),(134,8707894644215712358444),(135,53332421550148),(139,12885876800),(140,32039855012065095822385156),(141,117110539018387),(142,118210990071910),(145,54709870740239971923853356),(146,104461188825168),(149,104464209018982),(155,1967621532470229373401921438744580),(156,9298149910631489732661),(157,21559691732340582691772360120473151383186583158812),(158,9298131907780000088117),(159,87421577486364),(160,343041350080030839184338865065755500970012),(161,120407194820636),(162,102814740275228),(163,120406926319644),(164,120409073868828),(165,14094319715),(166,14228562032),(167,837756402512576541),(168,959369537115201580),(169,106110925578269),(170,18777536180885795536652366220607143940),(172,12913157748044910034974),(173,53331682893845),(174,68726255427661),(175,16980287600),(176,88521089064988),(177,65964988037048598108664762930160517124),(178,5838741535),(179,121506437898268),(180,8154023897059201384501),(181,111),(183,990879889287708700),(184,990879889287643164),(185,990876590350106652),(186,59380540940293),(191,4501271293853754974231),(193,18777434739126007520320986244756586500),(195,16980410413),(196,864796144299262113),(198,12080578625),(202,307042076882518959892279607340),(204,12953575611),(205,8043699249428670226477),(208,12953575599),(210,1139536614437593184),(211,10805829660),(212,106113677910044),(213,990910676955037724),(214,12953436321),(215,968384432145981542),(216,12953575583),(217,10805714972),(218,12953329692),(219,102816283877404),(220,106113677795356),(222,106113677393948),(223,115459929432166),(225,12953329760),(226,106113677795424),(227,92913027883037),(229,139103053651996),(230,10773348927049614794756),(231,121510330736668),(232,22542538678277),(234,2535581005434108827956737793564678),(235,508966138030694417),(237,508967233783996425),(238,11476992167),(239,1139531116543770771),(241,68310876614821645363994726),(243,26391299301411),(248,14227767348),(254,121510732496924),(255,246392350684165985019626473285195825184796),(256,121509792972828),(257,240188176051368584409149243398),(258,70124191552760394246045740),(259,563005484932898857),(261,7969952814327443791916),(262,7584186448),(263,8560320691627378516131),(264,66497819962816876515786780),(265,92919806599212),(266,125905424130092),(267,65289853518010367826083972),(269,1031448572972048517),(270,99516876365868),(271,864780198896730140),(272,125905155432492),(273,103),(274,9334975835988673527836),(275,58830650449956),(276,252565762612883706233334513673),(278,1135043458022441005),(281,167436538844779713884246411355742506369028),(282,102816485335084),(284,972894630654509084),(285,12953575568),(286,92919941062758),(287,96218610196582),(288,1783494180170465346),(289,92370185240623),(290,71333486316264248367480876),(292,864790092890767389),(296,139103052759068),(298,120959769518176),(299,65288230010875997896753202),(300,986407079945338908),(301,6375776287),(305,96218744381484),(306,102816082649132),(307,102815814148140),(309,95668988559405),(310,102266259726381),(312,623990695951003994810305126445),(313,16979460192),(315,8117540287061851013164),(316,124259243827347),(317,995407681258299541),(318,106114684551312),(319,130303604858924),(322,130304007315500),(323,959382731254562860),(324,7449518127),(325,1062946280492531756),(326,1062946280492335148),(327,1062942981554798636),(328,1135006623913246844),(329,8412688192242478907539),(331,62128917127216),(332,62129655160879),(333,125908175773859),(334,1031441426817654949),(335,7969952806075401338908),(336,4169419062158102487081),(339,8338914712451395379244),(340,106115422896298),(341,860283747102195756),(343,125357748953229),(344,102262970974237),(345,34154478955102280763031558),(346,7084004634050615943209),(347,8560307172579944472678),(349,1031442525658095718),(351,15973490875),(353,138551351017525),(354,105556404969513),(355,15369789542),(358,76472417322442784578371648),(359,436899197338689565),(361,120960709206178),(362,138550545711169),(363,12752117862),(364,97318121750572),(365,1067479020398837804),(366,959369537114906668),(368,106114751537196),(369,139104127590444),(370,76170886956406666973044860),(371,783713206043770908),(372,1139531116677963872),(373,1783450743219552262),(376,20771378184468201260269488914552946716),(377,980477830959753113290982826013),(381,102261359812637),(382,4501537034272000925731),(383,436895896656142365),(387,121504961134620),(395,1581243),(397,99517748781100),(398,4353913542086423437362),(402,4612194980716322562053),(410,567040919897271695007047196794),(412,63),(413,8053596204),(416,12886376560),(419,6174711875),(420,76168968220261083785830408),(421,14765719648),(422,435803255473469442647319289900),(423,995394480138256412),(451,1783483732595408962),(452,139104127393836),(454,56523923592980962855976988),(455,9334507411592198823956),(456,9297974254852054745212),(458,864793391425650717),(461,130307497500716),(463,1031427131152957484),(469,454916894383251476),(474,1384560),(477,102262970908737),(478,105565197238393),(479,1751925545827958790),(481,89070240825411),(484,71637304308223793420697673),(485,55530773651492),(486,108312768168068),(487,109412279795844),(488,116009349562500),(489,6678387967696352788524),(494,110620881945343517501292590),(498,11953868503918762827780),(499,11953940561512800755716),(500,1765436344710070278),(503,61964864607565883355791493),(506,16040452198),(509,1044961021389742124),(510,563012083009724501),(512,99516742271020),(513,941321049180839977),(514,112710814679172),(518,563012082607030308),(519,179227241136199),(520,118210990497894),(521,14362935495),(525,1139536613565079654),(530,121510733455388),(536,968384432145727590),(542,1841997538375368710),(543,1837526928123854914),(546,9740205156482844770320),(547,166077403219102023152304405796330175250436),(548,238),(550,120407396073604),(552,2535581005433850487957568239058950),(556,8032114009535237776278403963666438),(558,4612194978516494032937),(559,7969952814323685138525),(565,240188780772613882345525837830),(568,508960090381361169),(570,1769972933713297474),(571,1806001730732261442),(573,118781131196211020866011172),(574,1071984269831225446),(576,121504357154844),(578,1062975417483051052),(584,106114751643692),(585,1044959371652808806),(586,114912723607648),(587,114912455172192),(588,114912656949392),(589,114912656490593),(594,33551602663442038795665414),(602,116561118437488),(606,4353868501141206482975),(611,66498041319215767084171292),(613,1071984269830963302),(615,118780356360889134739636230),(616,810740294588071956),(625,139103053766684),(627,262470491963644309505084358662),(634,1071984267951915110),(635,1071980969417031782),(641,46734747377693),(642,14564384864),(648,14564368480),(652,14564270176),(654,104466155331628),(655,128108474212454),(657,1764733057506782404837633412874244),(661,11053788210661799799913761435122181803055656255492),(675,508960089374457885),(678,32644723754743981976821766),(680,121510733455456),(681,139103053766752),(687,121510329843740),(694,1031423832416747564),(696,9298154428528259072097),(698,990879888884989980),(699,128106594902118),(700,508966138030923824),(704,138551350435885),(705,1576312102422495262),(715,120960775880800),(716,120960239009888),(717,10805313564),(727,128108473950310),(739,144296673199033324092681575876366193262598),(742,8449568162992671064166),(745,30528955996465790372315142),(749,139094663798829),(751,968384432145481797),(755,974901),(757,815233452680601685),(759,9335083949869669720108),(760,1031442525658071142),(762,1031441426146426982),(765,70126146655397089462788144),(766,1062975419631042662),(769,120960574554208),(770,2324496937014083584006),(771,8560307172579944448102),(776,102815276302364),(783,68726658211932),(796,1139536611148349484),(800,8117526761969183522948),(807,1648378493627318318),(808,8449577170191053504614),(811,17614238565688349123615164721960976390),(813,4464621029227231518756),(817,9740389837052848447492),(830,139102516019244),(835,19345137664821423367127046),(837,139104060285024),(838,19948788832312304915841028),(841,139102852169908),(845,76169410942117206836117532),(849,76170739305892333002432552),(858,53330676416543),(864,50583374045252),(866,14499438098204019703812),(867,14647012050793696116740),(868,531485783287545903),(870,19344510362924130330869766),(871,215421516399301276877184958468),(872,76171477085565691886043164),(873,30529029805961730265759748),(876,3252489),(877,3318025),(878,3350793),(879,3350797),(881,262470491963644302907209203716),(882,508962288867581993),(885,2048763558447101491265794411118596),(886,14462684238689358585862),(887,30830265051100523125858338),(888,3252501),(896,1135012671293653037),(897,131407545245776),(899,3350817),(901,3252517),(902,20106642474785449706552222261916516356),(906,16980287516),(908,3350827),(910,8412580081103282741285),(914,3350845),(915,9335119980310385508393),(916,990906280721260640),(918,2292174755704602402217194485432326),(920,14610330273066020192322),(921,1532048),(922,3252551),(923,2875719),(924,138551351525421),(926,120409074065540),(927,1067479020399124524),(928,1949886),(931,153824413177316021212194034775603890225158),(932,403600492662010000414735384580),(934,190),(943,756693807639068712),(945,76170481051470903827701824),(954,954852191243370580),(955,810737003167514676),(956,864780198695960640),(960,1062977070777794662),(962,8781695138458540515430),(964,9335083936124767092780),(968,1031433177661751398),(969,1134996176338190460),(970,97867407704196),(971,508960090381066257),(972,842266049990410284),(975,2535581004224924668349536939442182),(979,968389382095683686),(980,139101106503744),(983,968384433957970022),(984,1031432078149599276),(986,1071982616738316390),(989,117110136397868),(998,8117526748223207784580),(1000,8707894651364685422636),(1004,1062975420436652134),(1010,83419276146178875927527442),(1018,119860459012136),(1022,1031443076219551877),(1023,917544),(1028,65289853518002669700874341),(1034,18777576772945426987448546528529203206),(1035,76170481051454408871673953),(1040,8744788135111842758700),(1041,8744788134014546944148),(1042,125905155678252),(1043,8707894637618642337836),(1047,121510329974880),(1050,119860459110452),(1053,7416487439517048553536),(1062,1031432078150107238),(1064,8707894643664815759462),(1070,1017930625720795268),(1078,16980336736),(1079,119860459208768),(1082,8154447287659701805158),(1089,4161183766),(1091,990909029164671124),(1093,8117526766917120065580),(1094,125906229543045),(1095,1026913082406707240),(1096,4169419077002918731817),(1099,120959769247840),(1100,18777394204017965327564128991555141636),(1104,2292167331389244811841292552388614),(1106,463926291318808617),(1109,563012082607030340),(1110,50583239368723),(1111,531478088518164511),(1116,138553096503420),(1118,1576312102422495255),(1119,62129789599789),(1124,136354073247864),(1127,117112149655684),(1128,436899197473169440),(1130,837768498751226005),(1139,16979329052),(1142,117659086274612),(1144,954852191444303900),(1145,1139531116207931488),(1146,1139541013222342803),(1152,139103053717532),(1153,121509256011858),(1154,9335119975916029411356),(1164,53332152950815),(1165,62129319985199),(1167,531472588946685983),(1168,1017934476763349170),(1169,32439150174243),(1170,105565935583377),(1171,139103590645804),(1173,125908175700070),(1175,124259512311955),(1180,563003286043754525),(1182,1139531116745236676),(1185,1071984266005733478),(1187,1139538264443166822),(1188,120960776315027),(1192,2072685),(1193,125906229436460),(1195,69218862391245859177250918),(1196,436900846606229533),(1198,69219341984063878125723757),(1200,508962288599146537),(1201,2292179711394543328832672076382214),(1203,454910295165706245),(1206,12147228712),(1207,837758600931737658),(1208,7859114700806403817619),(1210,119861063262405),(1212,136347495333928),(1213,11341922356),(1214,508967237810757673),(1217,436895897662758932),(1219,47834460618772),(1221,2292070756348705861980943829663750),(1225,8449599696438547783828),(1226,4161183782),(1227,16980418604),(1228,1031440325292630162),(1230,3557064724),(1233,1062975417483559014),(1234,125906229420180),(1237,102265923805249),(1240,16980336853),(1242,563017030879158357),(1254,995415928467324956),(1265,16980344941),(1269,62126769430560),(1271,531476438915391510),(1273,139102919499930),(1275,508966138030858257),(1276,59380540940324),(1278,1139532214645030940),(1281,8560320698775009304709),(1282,124259244089522),(1283,508935897971236902),(1284,1139531116543770772),(1293,508960089106333704),(1295,563009333827960868),(1297,64875145846825),(1303,508960089911697440),(1306,508963389520125997),(1309,486444290798067748),(1311,508960090381426720),(1312,508960089106317320),(1315,50583374045204),(1317,139104864895072),(1318,2251609940123707495251472887627780),(1324,414377898519330836),(1326,55528894308372),(1327,563009333223923732),(1335,8560081976655523119253),(1336,436889300727308305),(1339,3557081110),(1341,102816485245076),(1346,4612194980717128228917),(1347,508966136890007597),(1350,3252549),(1351,14351864145614343290884),(1353,531478088451285062),(1356,508963389520060457),(1362,531472590490353686),(1363,67626139820100),(1371,454910297178931221),(1378,2292174757820739162940200003551238),(1383,9777071615334374490116),(1385,4169419070954866581540),(1389,138551351525429),(1390,1117018610058854465),(1394,508962288599408688),(1395,50583239565331),(1406,508967237542551600),(1407,486444291670253609),(1408,9335119980317432512564),(1412,53332421550100),(1413,62129588445220),(1424,508942496181854240),(1433,90712930852902),(1435,59380406231075),(1445,436900846605951005),(1451,69219341839917901845012500),(1460,105565196886075),(1463,59380809375812),(1464,118478899763831958443261998),(1466,61026049794084),(1468,53332488216599),(1469,58830650449961),(1470,46733808017427),(1471,124259512262803),(1474,4612194980717128228937),(1476,1116992225403764856),(1479,486444291267928132),(1480,486444291267928137),(1486,117110539198628),(1487,1769950940862922756),(1488,563012081197359145),(1493,454910295165779973),(1497,959382182841319572),(1498,35666890761363059643064389),(1499,990910679572963476),(1501,119860459159610),(1504,4169401056556357263389),(1506,16980484301),(1507,68726725288027),(1516,117112082866309),(1518,990910679707459780),(1523,508960090515644448),(1526,8449446546009173213228),(1531,4612194981816908029993),(1532,2150175607069896720337866078683142),(1538,99517815881786),(1547,119989614136321549866778630),(1549,59380406312996),(1553,119860459159732),(1554,9335169524312118607992),(1558,563012082741321764),(1566,454914145604149284),(1577,8449581680390569533588),(1581,9297974255401676275756),(1591,8449599694786998206597),(1596,2072781),(1600,563012082606833700),(1613,119861130395734),(1615,1135012671294603304),(1617,1139540462392574016),(1620,4169401049958616137759),(1624,1139532215987372060),(1629,837761894030155816),(1630,119860459274312),(1631,954865383973224501),(1633,1703885827184854609008989537615876),(1636,1139547059998621724),(1637,436896998315434013),(1645,125908712857797),(1648,864790645130305600),(1651,102262970974261),(1655,121510330073116),(1661,1135023666812846133),(1663,4169459609948582846505),(1664,110512596828297),(1678,531472589483319315),(1680,53332622581777),(1682,1139532216055365696),(1692,124258908332213),(1694,454911396825112612),(1696,163423802475829895813851561988),(1699,119989282180496616283414534),(1708,7416473913328091103365),(1709,7416329789343385296965),(1716,4169419077551936512045),(1723,102816485113893),(1733,508967237810921517),(1737,7248584771),(1750,121509256028245),(1754,9335083946572611223604),(1757,15301369892),(1768,9335047913926362038324),(1769,92363339210797),(1770,16980287584),(1775,1135009371953569832),(1776,544750141209182828712700510236),(1779,508962286250303526),(1780,14631403698),(1800,8707894651365021622436),(1805,1139527817404776500),(1806,9335047916675745136820),(1820,508966138030661649),(1830,9335119974268372779052),(1831,10256921177020896165906),(1839,1067408641587847209),(1840,7969961801734012698760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14141a5837304a1 0x14400c80350136 0xd600f80508033 0x2edc4d5805b0149) (w 0xb42cd81070abe 0xddc00c851100a2 0xd4422402d80a2 0x37c028806d005a)) (q (w 0x339a00cc0191baa 0x243c00c802d862e 0xd603a8019066e 0xb403a4051813a) (w 0x640de860280b7 0xc5c116406d8abe 0x14400c80350656 0x14618b82b0806b))) (q (q (w 0x1b3a04dc15300e9 0x20a441c82f7123e 0x1a246c9834d064a 0x33ec41b40a58c46) (w 0x14cc28281aa8163 0x2c41a682f1014a 0x8ec0d084910146 0xebc1c581990362)) (q (w 0x2963118d93037a 0x2941e082bd00c1 0x6aa030c1bd0c46 0x29603c8575025a) (w 0x6f411d81a1004a 0x941b284c68163 0x18405883c11082 0x6840524025837a)))) (q (q (q (w 0x1d34030c1bd0476 0x943fb87e702d2 0x1b401a8017075e 0x9600c83290032) (w 0xbec052c36b1051 0x5c00c81990163 0xf04170873281bf 0x5c06f80b10386)) (q (w 0x20a2012c0250032 0x20bc2cb40b185f6 0x64194802481bf 0x1d342408060804b) (w 0x66417d40618032 0x165a090c329108a 0x4a6288806980d2 0x4843a6415391ba))) (q (q (w 0x6400b802500c2 0x14cc2018728804b 0x20c442081f3081a 0x641bd81f10126) (w 0x1b4030c0170c62 0x1b601280190652 0x7c42a7840d00c9 0x5c0f9837b00c2)) (q (w 0x640e180de80c3 0x18425b88910a22 0x940368035002e 0xca41bd87e6806b) (w 0xd60128019006a 0x120412a827102a5 0x5c00c81c30c4e 0x9c46e40619216))))) (q (q (q (q (w 0xb24030889f0f72 0xd44018017004a 0xd400c81c30252 0x6419980351216) (w 0x9e1b08862804b 0x940cc886d0d25 0x663a680190652 0xda012c0390fd5)) (q (w 0xdf443f4035812e 0xd400f80398da2 0x1403a40358032 0xd600c80351056) (w 0x153c456845100c9 0x1b4406287eb10fe 0x2bc3c78867006e 0x16440c28b2080c3))) (q (q (w 0x111415184e70dda 0x198412084750db2 0x187c4da8bc708e2 0x188c0ae8045068e) (w 0x1961688541170a 0x205c2338c5b0081 0x440a281490ae2 0x1e401980010aea)) (q (w 0x3f411a808d0c22 0x288c03f83208023 0x67c008886305ee 0x227c3dc82d11642) (w 0x4619c80af0d12 0x89c4fb8b750949 0x189c6c581f3114a 0x1ee448786b50022)))) (q (q (q (w 0xcc405782d100ca 0x5143af406d80c2 0x340403c80410002 0x23430883d5036e) (w 0x7945c78301046a 0xddc0ff80fd1bbe 0x200c447854106ea 0x184057806d0d46)) (q (w 0x53400b8019006a 0xe44154035806a 0x1940a6406d806e 0x18403640658006) (w 0xcea030c019002e 0x2bc00c837500ca 0x632032c061002e 0xce4590406d800a))) (q (q (w 0x1fe4878193096a 0x184032806d0662 0xa2030c0350032 0xc041bb80658366) (w 0x327c1ba835f0fd2 0x2282036c7eb1006 0x184036408d83da 0x8c41274035806a)) (q (w 0x1654439841f17f2 0x2ecc27f886b1272 0x170c31783d50416 0x187c05d8b9d0b82) (w 0x20ac1b58849020a 0x81c433878f06fa 0xa540b140618a92 0x1a342738387049a)))))) (q (q (q (q (q (w 0x21ac43983df176a 0x65c1058bb309fe 0x170c030862f07aa 0xfc051814b0b82) (w 0xf4c6bb80c70236 0xc0405d82350c3e 0x21241038105173a 0x1a241be836b1056)) (q (w 0x5c2a488670f1e 0x21fc00c80c50fd6 0xd400c80370da2 0xdc1de818c806f) (w 0xb74180879480c3 0xddc007406d8f76 0x3e08280bb00da 0x4044b881470035))) (q (q (w 0x105c149812f024e 0x9641f5801a8127 0x24c42785151766 0x414143831b12de) (w 0x134c02040938f76 0x10609781310aea 0x96413b81cf1775 0xc4c602807d0082)) (q (w 0x4141ba835f0126 0xabc09785748083 0xa1c13b84dd0a2a 0xddc0204093820a) (w 0xdc01a8375001e 0x33bc049400f80c2 0x104372890a8083 0xc2020c017096e)))) (q (q (q (w 0x23a41ef857f083e 0x22cc29985910b2a 0x136c5d984dd09fe 0xfc2e180a307aa) (w 0x52c0f280c70236 0x2ec5ce806d046a 0xd741b988630602 0x41444f8041033e)) (q (w 0x3c16a80170032 0x1fd2007c037006a 0xdd404981cf084a 0x3c401806106ee) (w 0x5ca007c035006e 0x116443d40358292 0x393c1c28231115e 0x169437b87230a56))) (q (q (w 0x1704267800b0d8e 0x2a42f38867166e 0x13041f082ef0ba6 0x297407086eb156e) (w 0x20ac4b3878f03ee 0x1941084037818a 0x185c4fe86b28083 0xde350803700c3)) (q (w 0x2ba036c9fd0081 0x21ca01bc0370e2a 0xf841f1811d0a56 0x28ec59b85c510d6) (w 0x31c06288670f1e 0x79432d8b0b00c2 0x100418d83190ef2 0x25e062887b01fa))))) (q (q (q (q (w 0x28ec2e28d5b10d5 0x1004122828e8153 0x35415587408177 0x15d40d981a7007e) (w 0x185c72680a909c6 0x1de403e821d0176 0x2bc04b83050602 0x31443d80fd0802)) (q (w 0x24e4808092812f 0x6400b8037012e 0x20ec27b4037801e 0x8c424686450b8e) (w 0x379c4b0897d0456 0x21ac5bd88670f1e 0x2bfc1e585a10cea 0x189c4b08a9915a6))) (q (q (w 0xdc38e887b0dca 0x296201bc019002e 0x1ea404bc0e50a86 0x5c00c882b03ee) (w 0x1a342be8b4a8153 0x1b8c36b805d049e 0x30f43cb8b370d8a 0x22b444c83e11616)) (q (w 0xc7a05dc54301c6 0x171c17c822f0542 0x1a241f0849f0a56 0xc6c074812281ab) (w 0x15401840df8602 0x1184424842d115e 0x104443a886f01be 0x3544398509023a)))) (q (q (q (w 0x21ac58586890cb6 0x1e3c44c83d5187a 0x185c35980c510ce 0x22b4433878f0176) (w 0x150c43d879701c6 0x150c45783828063 0xbac16080cc80ab 0x22b4344854d00aa)) (q (w 0x1cc202ac5430f2e 0x1b5c02a85bd021e 0x2c36286c70e46 0x38c018800b83d6) (w 0x1e3c3508543115a 0x31443d830d10ce 0x290412586668063 0xf345ec886b0912))) (q (q (w 0x17142df814b060a 0x185c651405587aa 0xa1c02382cd00aa 0x21ec00b87bb020a) (w 0x2ba02ac019001e 0x5c05480550062 0xc601b800f0032 0x21ea02ac62710f5)) (q (w 0x154433878f0176 0x6401b80310e3a 0xad400b4037802e 0x632018c031006e) (w 0x6401884b70006 0x4c00d8122806f 0x138c30b8b9100ab 0x1abc3568c790a66))))))) (q (q (q (q (q (q (w 0x5c00c80fd0802 0x2b3a054c037001e 0x1a34126844503d6 0x11c40718347030a) (w 0x25644568bc11642 0x114054819f0a86 0xdc04e84b505a2 0xc400c8017096e)) (q (w 0xdbc1c48e1a806f 0x11c6e886b28153 0xc438a836f0152 0x2a60078037015e) (w 0x26c42998a3f00a9 0x67c3dd80470d5e 0x2bc05480930032 0x19f40078031006e))) (q (q (w 0x61c0078037015e 0x138c7264031801e 0x126a01bc6af0d5a 0x241435740a98182) (w 0xe243fa40c18d5a 0x1fac0558800819b 0x3c453d40ab8062 0xc6c133827f0ebe)) (q (w 0x1fa4296830106ae 0x1ab4357835d019a 0x1f46ac40cd8182 0x3c066800281ab) (w 0x2ac01887eb0032 0x24c00f87e6819b 0x28fc3f840938fd6 0xf543598bb30a66)))) (q (q (q (w 0x7942e085c30c2e 0x1fa41808b9d0296 0x1f9c082828706ba 0x334049819f003e) (w 0x1fac00c8017001e 0x3e01887ff0062 0x306c049c6c90949 0xc640f28b0b13f2)) (q (w 0xd6c35a87e90602 0xdcc6c580fd0d12 0x189c1658a87091a 0x1ffc1b687e70efe) (w 0x6400b80ab001e 0x25ea007c0310fd6 0xc643f83b5150a 0x2fa055c4890419))) (q (q (w 0x1a04467802907e6 0x184408385151012 0x5ec0bc8320817f 0x33617782990d9a) (w 0x212405f80ab10d5 0x924415862306ca 0xed401880af10fe 0x64007824712da)) (q (w 0x2edc0204031802e 0xcec01840bf820e 0x16196800481bf 0x20d2055c6230155) (w 0x2fc0e7811b884a 0x20c41af85151052 0x140558377065a 0x3c00b80df003e))))) (q (q (q (q (w 0x1e2a002c0310032 0xed2055c78702a2 0xa2002c00f000a 0x3bc18480650066) (w 0x19a014c6110f26 0x16018800f000a 0x1de4726807d0069 0x27f402083090d66)) (q (w 0x198a018c611043e 0x305c54787310daa 0x2df40878a4103da 0x4ca019c3db0ba6) (w 0x142420884330152 0x127c468844680cb 0x4441a1806510e6 0x9741158a77063e))) (q (q (w 0xbbc5d5878f044a 0x45c517857700de 0x1cc02f80b280cb 0x1b7c36e843d158a) (w 0xc74295843f1246 0x21cc24f88d1022a 0x21ac08881330a12 0x219c1778bab0066)) (q (w 0x31408b8a2f0f1e 0x19e2848e6080bf 0x127c55282fd0ddd 0xe5c1a1806710e6) (w 0x69c02f832114ee 0x1bc15e82d902ee 0xbbc5d5803310d6 0x91c3c78867022e)))) (q (q (q (w 0x14ac4918ac480bf 0x21cc457859511a2 0x2c2c21880e10dd6 0x1940f28213133a) (w 0xcc4358a2f00be 0x31408b82ef1756 0x17e123878f10ce 0xbf433386250a55)) (q (w 0x45424680ad063a 0xd0c43986cd093e 0xc7c2848179072e 0x21ac115825714ee) (w 0x45c1778bab0066 0x91c3c78867018a 0x2b45b840658326 0x1a743668ac508f6))) (q (q (w 0x34f429582fd1246 0x3843758873115e 0x26745858ab70862 0xcc43581e50426) (w 0x31408b82ef1756 0x1ce123878f10ce 0x1da42038a9308e9 0x1914327862509ea)) (q (w 0x1b3424686650cce 0x19942c5870c8153 0xc7405482891246 0x5dc0338873093e) (w 0x1cc12e82bd05b2 0x1bc02f819300ca 0x2eac019886b0aee 0x219c062811705de)))))) (q (q (q (q (q (w 0xc442482470f1e 0x291c2c386648063 0x21cc32282bd0e1a 0x7240d78943040a) (w 0x1bc01880dd043e 0x2eac019886b0aee 0x1e3c43380c505de 0x177c4394031848e)) (q (w 0x150c66580e50992 0x2eac019886b0062 0x91c3c7886705de 0x17e184806c8063) (w 0xfbc43789fd0069 0x17c3bc807d0426 0x2b140ac40358c22 0x22437183210226))) (q (q (w 0xc7433d869d0686 0x28bc2d1891b0306 0x74c19f831e80bf 0x168c17781ed046e) (w 0x2b4572818280cb 0xd0c302867b091a 0x64c09981110642 0x1e3c439850900be)) (q (w 0x168c48d886b10ce 0x8cc18783aa80bf 0xd0c19081150dc6 0x127c18e867b0d3a) (w 0x219c3c7806500be 0x21242d182ef1756 0xcc435806f006a 0x219c08b82ef1756)))) (q (q (q (w 0xd601882470f1e 0x45445e8d2107d1 0x1d54067811312c6 0x1b8c23a83450b7a) (w 0xc7433d84c508ee 0x72430881831092 0x87c4ce8b090756 0x2eac019803501ba)) (q (w 0x246c3c7886705de 0x91c08b80310b46 0x1324046899c8067 0xcc2a180e50986) (w 0xc6433878f0062 0xce0d981a7007d 0xd65bc857f13dd 0x3c19680311055))) (q (q (w 0x1ea400c8017000a 0xc600783b5000a 0x1040b9807d0e79 0x50c0b7405f8292) (w 0xc2033c1a700cb 0x1b604e8075003e 0xa037c4af0f4d 0x640368073865a)) (q (w 0x1902044c031001e 0x41c02f80410026 0x1438a80888083 0x20d400e805480bf) (w 0x1562998557147e 0x77c50481030085 0x151c2738b6f07aa 0x148416988ed1232))))) (q (q (q (q (w 0x27ac41488350f32 0x67c02a835d0156 0x1544f189f71b26 0xcb4023801f033e) (w 0x15e420481548087 0x13fc28a88ed1062 0x5d42df83d509ae 0x1acc255861713f2)) (q (w 0x10c2d18055106a 0x1cc023832d0f0e 0x5c036801f033e 0x6402f8005001e) (w 0x221c6f440058062 0x122409240319412 0x3c00283b48087 0xd5c006826a800b))) (q (q (w 0x1ec026887e801b 0x12026c005001e 0x25e2004c0c50012 0x241868247065e) (w 0x9644ba4009801e 0x145426f81070a2a 0x1ffc1b68d691062 0x5c0018901020e)) (q (w 0x134002800f048e 0x3c19680090032 0x2674070852a80ab 0xf8c2d387af10e6) (w 0x2c2c2e083d507c2 0x2b4c4358a3500d6 0x64057887b0c4e 0x3c433878f0012)))) (q (q (q (w 0x1402a882b03f6 0x12dc04f4009802e 0x134002882b0012 0x26007832d00aa) (w 0x13600483730009 0x2400281c7001d 0x261948005809a 0x1fa40cc8083057d)) (q (w 0x1361998802801f 0x156002818706f6 0x1b9407380e10211 0x7ec4858627133a) (w 0x1541bd889f0f72 0x1560c380170032 0x17e02a80150009 0x7cc20685410dc9))) (q (q (w 0x61c422805f1082 0x15602a8019002e 0x15202fc3330fcd 0xccc06040558012) (w 0x1e409d406b800a 0x6640d8823b0922 0x9f2036c055000a 0x1ac42ba8079050a)) (q (w 0x138c0cc8c2280e7 0x1402a80730396 0x5c1c780dd0e9a 0x138c0e5883480f7) (w 0x6d403d80898d5e 0x32c4039407b800a 0x1ec41b8a5d01ba 0x1402a8017036a)))))))) (q (q (q (q (q (q (q (w 0x28c09b406b80d6 0xe2c11d89951106 0x1bac03dc74d00e7 0x7dc52e896701c2) (w 0x227c3dc83331006 0x5c03588dd108a 0x26c035c0050032 0xbfc3a3408d800a)) (q (w 0xb3c57387970532 0x260c1f084d10b7a 0x1fdc07285430ffe 0x5c3f387ed0efe) (w 0x26e00283330032 0x14054c31705f5 0x254405d40ab802e 0x210441b882d0f0e))) (q (q (w 0x38c45688410016 0x1e1c41688370a86 0x5c046809b0156 0x1403583af0032) (w 0x7dc04b400b80aa 0x2c46e8845009a 0x1400c801700d6 0x1c5405480168017)) (q (w 0x144d88047106a 0x194248404780aa 0x4041e08cef1172 0x1b2026c107036a) (w 0x3ac4e6802b1cbe 0x1e411780c90aea 0xe2c11d89951106 0x1ee425b899d009a)))) (q (q (q (w 0x200c0fb81b5113e 0x1402a81070666 0x5c0058047108a 0x26546618882809b) (w 0x134054884480cb 0x1400b800b008e 0xd94007400b8012 0x540da87ff111e)) (q (w 0x3e00580050666 0x2c002837d00bd 0xb4002400f801e 0x217a00ac0750016) (w 0x2c0028365062e 0xb04327865e805b 0xac1f285790912 0xe1c1888769151a))) (q (q (w 0x2f1c2a2867708ea 0x2fdc5858dbb0b82 0x2a143118c81081a 0x3c00c81f7005a) (w 0x20da016c0170016 0x14cc2a08575020e 0x20c432780c2808f 0x117c1c085151446)) (q (w 0x10fc41b87690e4a 0x15042a283d508ea 0x287c6408b0b185a 0x1363118bc7105a) (w 0xf643bb80d51061 0x1c843638477018e 0xe0408386110e3e 0x1a6441b83d51052))))) (q (q (q (q (w 0x187c35482f11156 0x188c5e3882d0f0e 0x1cb40bf80ce80bf 0x1c641ee80ed04be) (w 0xe1c21f87690de2 0x2dbc33a86d308ea 0x20c2035cb370b7e 0xf5422f85150086)) (q (w 0x1a6417b8a2300d6 0x5bc09a838d1052 0x1e403e81070476 0x15042a28047106e) (w 0x7940fc805f0a66 0x188c59b8bc7009a 0xb43c3882d1082 0x1a2402a83af036a))) (q (q (w 0x3c00a8019000a 0x75200ac0170016 0x6b4041402d8a92 0x10e0cc82d7057e) (w 0x11e07981030eed 0x105c08c84870249 0xf640cb872c809b 0x1344188579147e)) (q (w 0x22ac5e381f9005a 0x20b44208623081a 0x2c40cc837d0f0e 0x542a4836b0c3e) (w 0x5c00c800b000a 0x5841aa4005801e 0x1600480048017 0x222a004c1990a39)))) (q (q (q (w 0x3e08581cf07f2 0x3746708b090e91 0x200200ac78f10ce 0x9941aa4017864e) (w 0xddc1ca4019807e 0xa7c5b48828805b 0x454291404d805a 0x17e24c859880ab)) (q (w 0x5bc03e81450ee9 0x34c248406b8aea 0x1abc271869280db 0xbd4070831080fb) (w 0x23621284dc8107 0xfc132800b0519 0x6a40dc84910142 0x25e2128bba8017))) (q (q (w 0x1204dc3291089 0x12241e440a98b6e 0x1f9c41884850f62 0xc5c41440ab800a) (w 0x1f443bb40ad86d6 0x25a058c821095a 0x26944b78c6f001e 0x42c2b6839f01f2)) (q (w 0x2574354400f800a 0xcd43e683cd0a66 0x3e42b6800f0d32 0x1408589a512a6) (w 0xc6414e8682801f 0x12204bc0050602 0x1e4c0868c6f0736 0x1407c84010ada)))))) (q (q (q (q (q (w 0x154425589208093 0x41c2af80bc8167 0x208a05dc1c30a22 0x17d428a8825008e) (w 0x233a023c0050fb2 0x12ac00984ab003a 0x41c0da81010d06 0x2c205ec005058e)) (q (w 0x664341851d0956 0xb1c05e836b1052 0x7843bb40b1800a 0x12441e481470516) (w 0x19c637888702de 0x140da8107084a 0x41c0da8101106a 0x2f642080471062))) (q (q (w 0x1f44060c7030e81 0xdac41480770332 0x46c0b740c3800a 0x2094110877701ae) (w 0x41c0da80bd0202 0x210424480b10186 0x140238831058e 0x141638e108163)) (q (w 0x2f4412885c817b 0xb1c05988210fa2 0x1dc05240b3800a 0x2ec05986810ffa) (w 0x1402380b10a22 0xda40218828814b 0x10e05288410c56 0x29612380ab0681)))) (q (q (q (w 0x1f9c1a0816b19fd 0x11c418882b014a 0x157c05f40478e02 0x14441af882906ee) (w 0x10c4158701008e 0x1faa023c3290087 0x3c1dd40a59bbe 0x132007c02d0d36)) (q (w 0x2741cf800f0a22 0x11c1968105058e 0x1732007c0050086 0x2122026c005020a) (w 0x141638369012e 0x8e2055c10506ea 0x41406d851119b6 0x2ac00740b1800a))) (q (q (w 0xe42007c043008e 0x1408289530fa2 0xd6c04b88628087 0x4142bc86170086) (w 0x10e43f890b05a2 0x2c41b981050091 0x22cc04d887f0086 0x2114196804d1006)) (q (w 0x3e00282c7001e 0x12021c04b15f9 0xfb4002404787e2 0x12e10c80048093) (w 0x12026c5d90009 0x174400240978bae 0x2ae2e780048137 0x12058c5cb0009))))) (q (q (q (q (w 0x2a41f340b38736 0x30e1048004817f 0x12062c5c90009 0x2a40e640c78baa) (w 0x34e5018004819f 0x1206ac5fb0009 0x2fb400240db9602 0x386612800481bf)) (q (w 0x12071cb570009 0xe7c00240e587f6 0x3b666d800481d7 0x1207cc7fd0009) (w 0x2b74002410b9b6a 0x43e4ab8004821b 0x12089c73f0009 0x213400241159332))) (q (q (w 0x4662f88004822f 0x1208dc9930009 0x17d4002411d8ca2 0x48e28f80048243) (w 0x12092c7910009 0x251c00241278bfa 0x4be3c080048253 0x12098c2c70009)) (q (w 0x1ed400241339346 0x4de2d78004826b 0x1209dc41b0009 0x86c002414b911a) (w 0x5464138004829b 0x120a9c9970009 0x1f64002415590a2 0x576495800482b3)))) (q (q (q (w 0x1207fc0ff0009 0x23d400241618536 0x23e047800482c7 0x12065c0cb0009) (w 0x314c002416d8f62 0x5d6493800482e7 0x120bbc8230009 0x2a40ca4179904a)) (q (w 0x5ee16d80048153 0x120bfc7d10009 0x254c00241838c72 0x61e1718004830b) (w 0x120c5c7890009 0x15b4002418d8e4e 0x64e10a8004831f 0x120cac2210009))) (q (q (w 0x18c002419f8bde 0x25604a800480c7 0x120d0c9a50009 0x83c00241a78792) (w 0x6b663780048357 0x120d2c1a50009 0xb9400241af8576 0x25e0598096800b)) (q (w 0x2320d8c10d10f9 0x69c063408d8956 0x3b406341b38266 0x157c08d80ba836f) (w 0x2aa05dc511020e 0xadc1e7811301da 0x6540bc81930262 0x4dc09881b28157))))))) (q (q (q (q (q (q (w 0x46e18b88628227 0xec0ec807711a9 0x36c2558a0902ba 0xee0908159008e) (w 0xadc0ae8305021d 0x32c0d5804b119e 0x4c409181210076 0x36e24481128077)) (q (w 0x35e22680d713e5 0x92087cbc51bd1 0x3cc0b94025803e 0x5e40ca84ab079e) (w 0x48c09080ab056e 0x181a079c1310a2a 0x109402041138262 0x41c0da81010fea))) (q (q (w 0xccc1b2837d0fd2 0x2f4497844c82e7 0x10a0cac13102fe 0x14c0b280650566) (w 0x326c18883c3147e 0x10941768309197a 0x1040f286830a66 0x4c40bf8195119e)) (q (w 0x13fc3088007096e 0x33451f404381e6 0x1042998425197a 0x1c2f386171c72) (w 0x96407684da8083 0x1040bf8043119e 0x4c40cc86110132 0x40419980f3075e)))) (q (q (q (w 0xa2a020c107036a 0xfc18580df04c6 0x19c0a380790922 0x109434185310aea) (w 0x4040988bbb0956 0x2eea021c107036a 0x10c08381a7011a 0x10442f884f0912)) (q (w 0xdf408381b50202 0x3cc186817306ca 0x15442cb40438666 0x10c1be80ba80a7) (w 0x6dc49783cc8087 0x34c0c9816d0f32 0x94046c131026e 0x3c0218adb0086))) (q (q (w 0x58407c844c804b 0x4f204cc4ab125e 0x3c02180250a22 0x1134060817e804b) (w 0x10e0cc851d125e 0x10c45c80ed012d 0x1040ad831103ca 0x200c19e82ef0262)) (q (w 0x23407988b30912 0x9400782c31216 0x1e411d812a8083 0x41c21280670aea) (w 0x6d408088b9036a 0xd6443f8363020e 0x3c012804110c6 0x10e05988b88083))))) (q (q (q (q (w 0x1e4a046c3170585 0x2ac0bc80b10116 0x14c021817f017a 0x218c1ac887f0386) (w 0x940208511011a 0x3a012c00f0262 0x562020c02506f6 0x32a2045c51502ee)) (q (w 0x22cc02c86870c0a 0x37401180650116 0x26741bc823104a6 0x200c0f78a070592) (w 0xebc25b833d0666 0x227c007890b0f72 0x94020800f004e 0x8c2c0800e8047))) (q (q (w 0xdec0344023804a 0x3c01281c30a22 0x8fc09a40258046 0x3c012813c804f) (w 0x54c007c0230a22 0x9665d87ea8047 0xccc3f382c9052d 0x8c0af803b1062)) (q (w 0x3c04f800f0652 0x66a01dc023096e 0x1454090813b127a 0x106011800f008e) (w 0x11e24981bf0225 0x14440e180530349 0x53a01dc00f0076 0x25244f984f1023e)))) (q (q (q (w 0x13fc2ab8099007a 0x27c03b403d8952 0x3b45ee4053896e 0x281401180531c3a) (w 0xf427f84a901f2 0x85a01ec00f0262 0xf4082827900c6 0x4c427f84a901f2)) (q (w 0x10604a8040807b 0x8f446780d702b9 0xf40208413024a 0x3c098813701a6) (w 0x2f140298c2280b3 0x57402c80ed025e 0x34c092823d119e 0x104c0118131026e))) (q (q (w 0x1660078041007a 0x11a032c1030359 0x943f340478262 0x6fc27b8645031a) (w 0x1acc06281df089a 0x5740328053008e 0x8c09884ab0aae 0xec1a0803d0826)) (q (w 0x96020800f00b2 0x8c25b809f0215 0x1aca01ec025001e 0x14c6f44041821e) (w 0xf42b48c230026 0x96011800f004a 0x57403181ad0899 0x4c4255855716fe)))))) (q (q (q (q (q (w 0x2f1405e403d820a 0x137401884ad022a 0xc601e80ed020a 0xc448083731a49) (w 0xec011800f004a 0x104415b8126801f 0x62011c1310246 0x3dc0dc81a90142)) (q (w 0x5a465f40198292 0xc60258132804b 0x122452082290841 0xfc0a181708077) (w 0xd84343403d810a 0x8ac18f83230302 0x75c32f8645026a 0x2fa023c2ef0532))) (q (q (w 0x9a029ca8d0056 0x7446a0402787ea 0x22bc19182030192 0x184441482f71446) (w 0x1660e48787105a 0x1641b580091051 0x1a2408e81190456 0x3c41b85410fce)) (q (w 0x29c02c82428013 0x1f9c3c386890456 0x2e7c152831e80b3 0x8c4160870515fa) (w 0x29c402b86cd0346 0x21c0d140579436 0x1cec39a870708b2 0x195a032c057081e)))) (q (q (q (w 0x191457e82c102ae 0x1e5c41481990e82 0x163c0be806506d6 0x20c451f848907fa) (w 0x1a241d784e10012 0x1f9c2a08787105a 0x26420800f106e 0x28bc23b86f30fc9)) (q (w 0x101c02c8a931a3a 0xd4098847d0996 0x20b452381230d12 0x1c8a02cc00f106e) (w 0xb041c084450db6 0x1a604382311446 0x2a3440a8629017d 0x1a423584590af6))) (q (q (w 0xd41fe80590c8a 0x291c20b802b0d12 0x20b43c387e70a82 0x2fa02cc00f106e) (w 0x121c4688387151a 0x105c02c815b0a06 0xac24f83fd105a 0x20dc2a086c1148e)) (q (w 0x33c3674059801e 0x193c0438b75054a 0x1cb43b4870b15fa 0x2ed41eb8475070e) (w 0xd401580591062 0xff441c8a470d82 0x1a241d788410012 0x1f9c2a08787105a))))) (q (q (q (q (w 0x26422800f106e 0x19c41c380530981 0x26d452f8bc7090e 0x18ac22e83fd1742) (w 0x1f9c2a080091082 0x3c41b8845105a 0xfe033803e8013 0x8ec3a083f500e2)) (q (w 0x3c2ba808100f2 0x184442a4053836a 0x14c07783650eea 0x14e0da800f01f6) (w 0x5142b880e50ee9 0x23c40a040598a5a 0x940cc861100b2 0xdec1d781b500a6))) (q (q (w 0x24091800f06fa 0x184403540258666 0x1660078cfa80a7 0x184402980ef0ee9) (w 0xdec29980fb00b2 0x1aa2029c00f06fa 0x5f403286950c36 0x6d40298a3f0b1e)) (q (w 0x1e84444837d075e 0x16600788d90912 0x191457e82c11315 0x21540b281990e82) (w 0x6d40298365147e 0xdf401288a900b2 0xebc3d087f711b2 0x3c19980090d12)))) (q (q (q (w 0x2c00c817a804b 0x5a442f84c7069a 0x1b41a6400b875e 0x5a43f48199036a) (w 0x19c5dd4019875e 0x15d4248806d0102 0x39c03981b5069a 0x5a400c879f01ba)) (q (w 0xdec0058ae7075e 0xdf42a08365000e 0x240128541068e 0x12402640078666) (w 0x4440378043003a 0x4640bc822b14ee 0xa2005c123023a 0x660da819900da))) (q (q (w 0x1d041fa803f1171 0x15d404080790476 0x38e41df401d836a 0x134395825b0c2e) (w 0x7a41ea80bf0e1a 0x26744c381e503ea 0x218c511801d01ba 0x14cc29f80fb0032)) (q (w 0x23a40da8123082e 0x1ee400788dd1216 0x3943c94025913e 0x50429681450ae2) (w 0x64417340298c22 0x4fc24840018002 0x15c414680e5080a 0x429681670086))))))))) (q (q (q (q (q (q (q (w 0x101c552811104de 0x600788dd0226 0x1341f486171c71 0x40e48179099e) (w 0x218c511874107ea 0x374039801d0052 0x291c01a83d50056 0x6d40128ae70d82)) (q (w 0x242c00588e90246 0x1ee4401800f11ba 0x2c4748ccb113e 0x172000c00f11ba) (w 0x132c36a864503b6 0x79c11580e7151e 0x281c041899d0692 0x242c00081ef0592))) (q (q (w 0x1a2409884170246 0x1ee400788dd0012 0x2f9a000c803113e 0x2e12d8399009e) (w 0x7671c80210cbd 0x2a4306860f0cf5 0xec25c801d803a 0x644318a230016)) (q (w 0x1ee417781b501f6 0x14cc4858489113e 0x3c46e853f0a6a 0x288c005801c8043) (w 0x6d407d801910c6 0x14d429f8021093e 0x227c3dc82ef0a66 0x242c244800f11ba)))) (q (q (q (w 0x103c39b85828017 0x6603280570882 0x6452380e700f5 0x2b9c51f858f04b6) (w 0x227c3dc83af0016 0x242c244800f11ba 0xb3c1798a3e8017 0x2c66585431a8e)) (q (w 0x23743dc890b0912 0x1874526400b801e 0x22fc0f382310033 0x12241648a070212) (w 0x20c4ce80e71216 0x4459800b03de 0x23743dc889f1006 0x3c3448009000e))) (q (q (w 0x19140c640018666 0x4c43c28023000f 0x2ccc06340098246 0xd41ea802b0d1a) (w 0x2441c86c1148e 0x1a2441681310246 0x2e3f3800f106e 0x1e5c00582971061)) (q (w 0xccc3f382c9115a 0x2242a1884102a6 0x2e000800f106e 0x54c1bc831700f9) (w 0x26d2000c0010016 0x1312005c541154e 0x63c06e8683093a 0x185c1ea800b000a))))) (q (q (q (q (w 0x4c40c28151018e 0x185c00540058246 0x2e063809b07aa 0x2a000c3290001) (w 0xe41bd81370326 0x20ac057813110fe 0x2e000800f0006 0x30c11e80b714dd)) (q (w 0x1cf43ca817102de 0x4dc098892f0292 0x741b08848803b 0x60c299886f007a) (w 0x51c0b7401d8066 0x30c4fe886f0ef2 0x1b0406e83d5022e 0x6bc439801d148e))) (q (q (w 0x4ec00780af0066 0xc4158131029a 0x11a00ec027001e 0x12d424480d504ea) (w 0x60c09b801d10d6 0xc415878f0d12 0x36b4097401d801e 0x1162010c18702ea)) (q (w 0x1c34084825b0c3a 0x79c11880e70d8e 0xb14503899d0106 0x24439802103de) (w 0x219c05784170246 0x1fac00784b50f1e 0x8c407380188043 0x267404181e70cce)))) (q (q (q (w 0x7bc1628a07117e 0x844358489006e 0x2bc00e87eb096a 0xc415878f10ce) (w 0xde40a94019801e 0x20ac0058019003b 0xe00780010006 0x14057400b865a)) (q (w 0x1fc0084005801e 0x24c67f4011896a 0xff423884bd109e 0xbb4008854106be) (w 0x3f4075818f014a 0x2bc00280450d12 0x1b440078003096a 0x362002c00b0002))) (q (q (w 0x3fc2588145001a 0x3f4341800d8342 0x32c1ad8c050e72 0x24200cc00f0262) (w 0x6425a8dd302d6 0x43688003001e 0x3aa002c0050016 0xdac071884901ba)) (q (w 0x200a00cc18510fe 0x4c400c83770022 0x2bc002800b0006 0x21fa005c00f0002) (w 0x4005837f06e6 0x3ac1224005800a 0x119c13d828f0802 0x67c0c5817502aa)))))) (q (q (q (q (q (w 0x3c0988187030a 0xf3c5bf886e8017 0x32c07e81a10226 0x4609881230276) (w 0x21ac24480610ccd 0x1fac00582c50022 0xc002832d10f6 0x240c09740118002)) (q (w 0x3fc5bf81630082 0x32c602815d093a 0x1ab200cc1310246 0x52c3ca8b7f02c6) (w 0x860d081310602 0x278c0e584e31775 0x64010884f0af2 0x446e9835b01fa))) (q (q (w 0x12d4196800b015e 0x3c00080050006 0xf3c5bf801a8023 0x48c09d80cb0226) (w 0x213a00cc1a10262 0xf34065886b06ba 0x18c0ae8d39060a 0x150c06d84c1093a)) (q (w 0x3c09884b5015e 0x6e025811707aa 0x6400485eb10e5 0x1fac00780af096a) (w 0x8442440098036 0x18b430e8a23002a 0x22b4363866705d6 0x65c0ce802f03ce)))) (q (q (q (w 0x12d41628489147e 0x1e3c3f5800910d6 0x3c057854310ce 0xdcc344801b0016) (w 0xc00080110016 0x243c02d8001800a 0x91c00b80038002 0x404e40058002)) (q (w 0x3640ee81188013 0x3c09881990552 0x240658b89045a 0x4600080050006) (w 0x44458845d1211 0x1440080030012 0x32001c001121e 0x4c4341800f01fa))) (q (q (w 0x243c00181b0800b 0x332435940038002 0x1aba004c0030002 0xc00480e109c6) (w 0x1d400e80098002 0x2a006c0030002 0x24194887d06e6 0x60008003001a)) (q (w 0x1664001c12d0169 0x6f41a788970b2e 0x3bc3bb40098002 0xd3c3088de101f6) (w 0x1c042cd835f1052 0x442280091056 0x2e0de85968013 0x804240816900e1))))) (q (q (q (q (w 0x1464001400d83fa 0x3c006800b0b32 0x2400081bd075e 0x7c3b181388007) (w 0x24001800f0b36 0xddc41540038002 0x264228003015a 0xdbc1b1811b10fd)) (q (w 0xe004800306fa 0x2618280f5031d 0x2e602835f0ef1 0x362cd830701f5) (w 0x240c784010016 0xdd4424400981fa 0x1618080048017 0xca400483690015))) (q (q (w 0x2400280030002 0x2600080030652 0x3c41e882a701d1 0xc0453d86830636) (w 0x4c4016800b830a 0xdfc00183290012 0xca400140098012 0x63c00682908023)) (q (w 0x2c431400d81fa 0x4443f800d06ba 0x2400180010262 0x218c1b980048017) (w 0x2c194887f06b6 0x308a001c0030012 0x4dc094831710da 0x125c4798c22800b)))) (q (q (q (w 0xc5c3a6823b038a 0x2600080030276 0x15441c82e91845 0xe2c11d83210146) (w 0xbdc3c3882d0e9a 0x20a400287e71446 0x365e2868a8017 0xb2401781e70015)) (q (w 0x20dc13987e71062 0x239c0a98689001e 0x54a002c00d000a 0x2418b80050bb6) (w 0x20aa002c0010006 0x54c473837906e6 0x160008003000a 0x3418b83671775))) (q (q (w 0x260a988e710da 0xc043578553021d 0x4c418181e28017 0x2dfc0b1400f8096) (w 0x24940c4805e8023 0x32c00985530e9a 0x9b40078011079a 0x45c5e280270016)) (q (w 0x4c40c1804b0062 0x400180050012 0x1aac0038448800b 0x343f5886f0aa6) (w 0x54c1b988e6800f 0x9cc0048005000e 0x2322001c0010006 0x125446440058402))))))) (q (q (q (w 0x4001874d0476 0xc02d40078b32 0x1e00080068013 0x260018009121d) (w 0x5c42ba831501a1 0x1d342cc823b0172 0x1a005c1bd03fa 0x4c4000800b037a)) (q (w 0x24098800b000a 0x243a002c0030002 0x16002800300a2 0x1443e810d121d) (w 0x40018a4b0006 0x223011e 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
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
  intro h27 h28 h30 h44 h52 h58 h63 h64 h76 h92 h111 h117 h120 h122 h123 h125 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3996,(R u1 Z5 1),(R u1 Z5 1)⟩,Z887,Z1761,Z2687⟩,⟨⟨Z293,(R Z4078 u63 63),Z293,Z293⟩,Z1112,(R u101 (R u71 Z2000 71) 101),(R u121 Z2944 121)⟩,⟨⟨(R u76 Z480 76),(R Z4158 u120 120),(R u76 Z480 76),(R u76 Z480 76)⟩,(R u121 Z1268 121),Z2254,Z3445⟩,⟨(R u7 Z722 7),(R u30 Z1521 30),(R Z2406 u63 63),Z3900⟩⟩,⟨⟨⟨Z35,(R Z4013 u120 120),Z35,Z35⟩,Z909,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2760⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4100,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1146 7),(R u57 Z2070 57),Z3158⟩,⟨(R Z545 u91 91),(R (R (R u27 Z1364 27) u28 28) u155 155),Z2276,Z3602⟩,⟨Z778,Z1583,Z2488,Z3921⟩⟩,⟨⟨⟨Z87,(R Z4030 u120 120),Z87,Z87⟩,Z956,(R u37 Z1885 37),(R (R Z2801 u117 117) u120 120)⟩,⟨⟨(R u71 Z369 71),Z4122,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1189,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3317⟩,⟨Z628,(R u30 Z1450 30),Z2341,Z3665⟩,⟨(R u76 Z802 76),(R (R Z1656 u94 94) u128 128),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3960⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4062,(R u76 Z178 76),(R u76 Z178 76)⟩,(R Z1047 u5 5),(R u101 Z1933 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z450,Z4140,Z450,Z450⟩,Z1222,Z2170,Z3382⟩,⟨Z680,(R u30 Z1505 30),Z2368,Z3813⟩,⟨(R u65 Z854 65),Z1729,(R (R Z2618 u52 52) u179 179),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4001,(R u1 Z17 1),(R u1 Z17 1)⟩,Z894,Z1773,(R Z2699 u120 120)⟩,⟨⟨(R u7 Z306 7),Z4085,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1123 u94 94),Z2028,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z484,(R Z4162 u120 120),Z484,Z484⟩,(R u121 Z1280 121),(R u76 Z2258 76),Z3488⟩,⟨(R u71 Z739 71),(R u30 Z1526 30),Z2439,Z3904⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4018,(R u1 Z43 1),(R u1 Z43 1)⟩,Z914,Z1851,Z2767⟩,⟨⟨(R u7 Z340 7),Z4105,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1161 71),(R u121 Z2093 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u92 (R u76 Z584 76) 92),(R u92 (R u76 Z1432 76) 92),(R Z2299 u173 173),Z3613⟩,⟨Z787,Z1595,(R u57 Z2499 57),Z3925⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4050,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z971,(R u101 Z1891 101),Z2810⟩,⟨⟨(R u1 Z389 1),Z4127,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1195,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3322⟩,⟨Z635,Z1485,Z2345,Z3689⟩,⟨Z811,(R u37 (R u1 Z1677 1) 37),Z2579,Z3965⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4066,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1060,(R u101 Z1937 101),(R u57 Z2920 57)⟩,⟨⟨(R Z461 u12 12),Z4145,(R Z461 u12 12),(R Z461 u12 12)⟩,(R Z1233 u120 120),(R (R Z2193 u44 44) u171 171),Z3388⟩,⟨Z696,(R u30 Z1509 30),Z2372,Z3820⟩,⟨Z866,Z1737,Z2632,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4005,(R u65 Z22 65),(R u65 Z22 65)⟩,Z901,Z1799,(R u37 Z2712 37)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4089,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1128 u94 94),Z2034,Z3052⟩,⟨⟨Z493,(R Z4166 u63 63),Z493,Z493⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u76 Z2262 76),Z3500⟩,⟨(R Z754 u111 111),Z1556,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3910⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4022,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u27 Z922 27),Z1868,Z2771⟩,⟨⟨(R u7 Z344 7),Z4111,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1169 71),(R u121 Z2106 121),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨(R u92 (R u76 Z592 76) 92),(R u92 (R u76 Z1436 76) 92),(R (R Z2325 u111 111) u125 125),Z3641⟩,⟨Z794,(R u30 Z1608 30),(R u121 Z2523 121),Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4054,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),Z1905,Z2850⟩,⟨⟨(R u65 Z418 65),(R Z4131 u63 63),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1200,Z2152,Z3327⟩,⟨(R Z647 u69 69),(R (R Z1495 u94 94) u125 125),Z2356,Z3752⟩,⟨(R u1 Z828 1),(R u101 (R u65 Z1703 65) 101),(R Z2589 u122 122),Z3969⟩⟩,⟨⟨⟨Z264,Z4070,Z264,Z264⟩,Z1076,(R u101 Z1941 101),(R u57 Z2924 57)⟩,⟨⟨(R u76 Z469 76),Z4150,(R u76 Z469 76),(R u76 Z469 76)⟩,(R u57 Z1242 57),(R (R Z2219 u111 111) u123 123),Z3415⟩,⟨(R Z702 u94 94),(R u30 Z1513 30),Z2376,Z3825⟩,⟨Z876,Z1752,(R Z2644 u123 123),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4009,(R u65 Z31 65),(R u65 Z31 65)⟩,Z905,Z1819,Z2754⟩,⟨⟨(R u71 Z327 71),(R Z4095 u120 120),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1137 7),(R Z2060 u120 120),(R u57 Z3112 57)⟩,⟨(R Z515 u12 12),(R (R Z1339 u94 94) u122 122),(R u76 Z2267 76),Z3525⟩,⟨Z768,(R u27 Z1565 27),(R (R Z2484 u111 111) u128 128),Z3916⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4026,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u27 Z935 27),(R u37 Z1875 37),Z2797⟩,⟨⟨(R u71 Z364 71),Z4115,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1175 71),Z2122,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R Z621 u5 5),(R u92 (R u76 Z1440 76) 92),Z2333,Z3649⟩,⟨Z798,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2547,Z3935⟩⟩,⟨⟨⟨Z160,Z4058,Z160,Z160⟩,(R u92 Z1011 92),(R u37 Z1910 37),Z2862⟩,⟨⟨(R u65 Z431 65),(R Z4136 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1209,(R Z2166 u122 122),Z3353⟩,⟨(R u30 Z668 30),(R u30 Z1501 30),Z2362,Z3757⟩,⟨(R u65 Z845 65),Z1724,(R Z2593 u122 122),Z3973⟩⟩,⟨⟨⟨Z287,Z4074,Z287,Z287⟩,Z1103,(R u37 (R u7 Z1973 7) 37),(R u57 Z2928 57)⟩,⟨⟨Z476,(R Z4154 u120 120),Z476,Z476⟩,(R u57 (R u27 Z1250 27) 57),Z2250,Z3425⟩,⟨(R u7 Z710 7),(R u30 Z1517 30),Z2381,Z3870⟩,⟨Z880,Z1756,Z2676,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3997,(R u1 Z6 1),(R u1 Z6 1)⟩,Z889,Z1762,Z2689⟩,⟨⟨(R Z295 u69 69),Z4080,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1115,Z2011,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u76 Z481 76),Z4159,(R u76 Z481 76),(R u76 Z481 76)⟩,(R u121 Z1270 121),Z2255,Z3469⟩,⟨(R u7 Z723 7),(R u30 Z1522 30),(R Z2408 u63 63),Z3901⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4014,(R u1 Z37 1),(R u1 Z37 1)⟩,Z910,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2764⟩,⟨⟨Z334,(R Z4101 u63 63),Z334,Z334⟩,(R u7 Z1148 7),(R u57 Z2074 57),(R u30 Z3167 30)⟩,⟨(R u76 Z574 76),(R (R (R u27 Z1365 27) u28 28) u155 155),(R u37 Z2278 37),Z3603⟩,⟨(R Z779 u12 12),Z1588,(R u57 Z2490 57),Z3922⟩⟩,⟨⟨⟨Z88,Z4031,Z88,Z88⟩,(R Z964 u91 91),(R u37 (R Z1888 u5 5) 37),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R u71 Z370 71),(R Z4124 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1191,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3318⟩,⟨Z629,(R u30 Z1451 30),Z2342,Z3666⟩,⟨(R u76 Z803 76),Z1659,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3961⟩⟩,⟨⟨⟨Z179,Z4063,Z179,Z179⟩,Z1050,(R u101 Z1934 101),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨Z458,Z4141,Z458,Z458⟩,Z1225,Z2181,Z3384⟩,⟨Z682,(R u30 Z1506 30),Z2369,Z3814⟩,⟨Z859,Z1732,(R (R Z2619 u52 52) u179 179),(R Z3979 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4002,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z895,Z1787,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z314 7),Z4086,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1124 u94 94),Z2029,(R u57 Z3013 57)⟩,⟨⟨Z485,(R Z4163 u120 120),Z485,Z485⟩,(R Z1282 u91 91),(R u76 Z2259 76),Z3491⟩,⟨(R u71 Z742 71),Z1553,Z2444,Z3907⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4019,(R u1 Z44 1),(R u1 Z44 1)⟩,Z917,Z1863,Z2768⟩,⟨⟨(R u7 Z341 7),Z4107,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1163 71),(R u121 Z2096 121),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u92 (R u76 Z586 76) 92),(R u92 Z1433 92),(R u101 Z2307 101),Z3632⟩,⟨Z788,(R Z1600 u91 91),(R u57 Z2503 57),Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4051,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z982,(R u101 Z1895 101),Z2813⟩,⟨⟨(R u1 Z392 1),Z4128,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1197,Z2144,Z3323⟩,⟨Z637,Z1487,Z2346,Z3690⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1678 1) 37),Z2583,Z3966⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4067,(R u76 Z185 76),(R u76 Z185 76)⟩,(R (R Z1072 u69 69) u117 117),(R u101 Z1938 101),(R u57 Z2921 57)⟩,⟨⟨(R Z462 u12 12),(R Z4146 u63 63),(R Z462 u12 12),(R Z462 u12 12)⟩,(R Z1234 u120 120),(R (R Z2194 u44 44) u171 171),Z3390⟩,⟨(R Z699 u94 94),(R u30 Z1510 30),Z2373,Z3821⟩,⟨Z868,Z1749,Z2639,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4006,(R u65 Z23 65),(R u65 Z23 65)⟩,Z902,Z1813,(R u37 Z2714 37)⟩,⟨⟨(R u71 Z319 71),Z4090,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1129,Z2048,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u27 Z505 27),(R Z4167 u63 63),(R u27 Z505 27),(R u27 Z505 27)⟩,(R u92 Z1316 92),Z2263,Z3505⟩,⟨Z758,(R u27 Z1558 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3912⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4023,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u27 Z926 27),Z1869,Z2776⟩,⟨⟨(R Z360 u136 136),Z4112,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u71 Z1171 71),(R u121 Z2109 121),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R u76 Z594 76),(R u92 (R u76 Z1437 76) 92),Z2329,Z3644⟩,⟨(R u76 Z795 76),(R u30 Z1609 30),(R u121 Z2529 121),(R Z3931 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4055,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u37 Z1906 37),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R u65 Z421 65),Z4132,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1201,Z2154,Z3328⟩,⟨(R Z651 u69 69),(R (R Z1496 u94 94) u125 125),Z2358,Z3753⟩,⟨(R Z833 u145 145),(R u101 (R u65 Z1704 65) 101),Z2590,Z3970⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4071,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u30 Z1087 30),Z1957,(R u57 Z2925 57)⟩,⟨⟨(R u76 Z470 76),Z4151,(R u76 Z470 76),(R u76 Z470 76)⟩,(R u57 Z1244 57),(R Z2220 u123 123),Z3417⟩,⟨(R Z703 u94 94),(R u30 Z1514 30),Z2377,Z3854⟩,⟨Z877,Z1753,(R Z2645 u123 123),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4010,(R u65 Z32 65),(R u65 Z32 65)⟩,Z906,Z1822,Z2755⟩,⟨⟨(R u71 Z328 71),(R Z4096 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1139 7),(R Z2061 u120 120),(R u57 Z3123 57)⟩,⟨(R u76 Z520 76),(R u27 Z1358 27),(R u76 Z2268 76),Z3550⟩,⟨Z772,(R Z1577 u63 63),(R (R Z2485 u111 111) u128 128),Z3917⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4027,(R u65 Z69 65),(R u65 Z69 65)⟩,Z940,(R u37 Z1876 37),Z2798⟩,⟨⟨(R u71 Z366 71),Z4116,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1177,Z2124,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨(R Z623 u5 5),(R u92 (R Z1442 u91 91) 92),Z2335,Z3651⟩,⟨Z799,(R u92 Z1637 92),Z2551,Z3936⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4059,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u92 Z1014 92),(R u37 Z1911 37),Z2863⟩,⟨⟨Z436,Z4137,Z436,Z436⟩,Z1210,(R Z2167 u122 122),Z3357⟩,⟨(R u30 Z671 30),(R u30 Z1502 30),Z2365,Z3769⟩,⟨(R u65 Z847 65),Z1726,Z2594,Z3974⟩⟩,⟨⟨⟨Z288,(R Z4075 u120 120),Z288,Z288⟩,Z1105,(R u37 (R u7 Z1974 7) 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u76 Z477 76),Z4155,(R u76 Z477 76),(R u76 Z477 76)⟩,(R u57 (R u27 Z1251 27) 57),Z2251,Z3427⟩,⟨(R u7 Z713 7),(R u30 Z1518 30),Z2383,Z3897⟩,⟨Z882,Z1757,Z2677,Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3998 u63 63),(R u1 Z10 1),(R u1 Z10 1)⟩,Z891,Z1763,(R Z2696 u120 120)⟩,⟨⟨(R Z296 u69 69),Z4081,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1118,Z2022,(R u57 Z3001 57)⟩,⟨⟨(R u76 Z482 76),Z4160,(R u76 Z482 76),(R u76 Z482 76)⟩,(R u121 Z1271 121),(R u76 Z2256 76),Z3470⟩,⟨(R u7 Z725 7),(R u30 Z1524 30),Z2435,Z3902⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4015,(R u1 Z38 1),(R u1 Z38 1)⟩,Z911,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2765⟩,⟨⟨(R u7 Z338 7),(R Z4102 u63 63),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1149 7),(R u57 Z2076 57),(R u30 Z3168 30)⟩,⟨(R u92 (R u76 Z578 76) 92),(R (R (R u27 Z1366 27) u28 28) u155 155),(R u37 Z2287 37),Z3604⟩,⟨(R Z780 u12 12),Z1589,(R u57 Z2493 57),Z3923⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4032,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z968 u91 91),(R u101 Z1889 101),Z2806⟩,⟨⟨Z386,(R Z4125 u120 120),Z386,Z386⟩,Z1193,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3319⟩,⟨Z631,(R u30 Z1457 30),Z2343,Z3668⟩,⟨Z804,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3962⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4064 u63 63),(R u76 Z182 76),(R u76 Z182 76)⟩,Z1051,(R u101 Z1935 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z459,(R Z4143 u120 120),Z459,Z459⟩,(R Z1230 u120 120),Z2188,Z3385⟩,⟨Z685,(R u30 Z1507 30),Z2370,Z3817⟩,⟨Z864,Z1734,Z2621,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4003,(R u65 Z19 65),(R u65 Z19 65)⟩,Z897,Z1788,(R u37 Z2706 37)⟩,⟨⟨(R u7 Z315 7),Z4087,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1126 u94 94),Z2031,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z486,(R (R Z4164 u63 63) u120 120),Z486,Z486⟩,Z1288,Z2260,Z3495⟩,⟨(R u71 Z745 71),(R u27 Z1554 27),Z2450,Z3908⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4020,(R u1 Z45 1),(R u1 Z45 1)⟩,Z918,Z1866,Z2769⟩,⟨⟨(R u7 Z342 7),Z4108,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1165 71),(R u121 Z2100 121),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨(R u92 (R u76 Z588 76) 92),(R u92 (R u76 Z1434 76) 92),(R u101 Z2311 101),Z3633⟩,⟨(R u76 Z790 76),(R Z1604 u91 91),Z2511,Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4052,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1898 101),(R Z2830 u63 63)⟩,⟨⟨(R u1 Z395 1),Z4129,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1198,Z2145,Z3324⟩,⟨Z644,Z1490,Z2347,Z3691⟩,⟨(R u1 Z819 1),(R u101 (R u65 Z1692 65) 101),Z2586,Z3967⟩⟩,⟨⟨⟨Z186,Z4068,Z186,Z186⟩,(R (R Z1073 u69 69) u117 117),(R u101 Z1939 101),(R u57 Z2922 57)⟩,⟨⟨(R Z466 u12 12),Z4147,(R Z466 u12 12),(R Z466 u12 12)⟩,Z1235,(R (R Z2195 u44 44) u171 171),Z3412⟩,⟨Z700,(R u30 Z1511 30),Z2374,Z3823⟩,⟨Z873,Z1750,(R Z2641 u123 123),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4007,(R u65 Z25 65),(R u65 Z25 65)⟩,Z903,Z1817,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z320 71),Z4091,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1132 7),Z2052,(R u57 Z3110 57)⟩,⟨(R u27 Z509 27),(R u92 Z1317 92),(R u76 Z2264 76),Z3519⟩,⟨Z761,(R u27 Z1559 27),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3913⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4024,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u27 Z928 27),Z1870,Z2778⟩,⟨⟨(R u71 Z362 71),(R Z4113 u63 63),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1172 71),Z2112,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨Z599,(R u92 Z1438 92),Z2330,Z3645⟩,⟨(R u76 Z796 76),Z1614,(R Z2537 u117 117),(R Z3932 u120 120)⟩⟩,⟨⟨⟨Z141,Z4056,Z141,Z141⟩,(R u92 Z1001 92),(R u37 Z1907 37),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u65 Z424 65),Z4133,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1202,Z2161,Z3351⟩,⟨Z652,(R (R Z1497 u94 94) u125 125),Z2359,Z3754⟩,⟨(R u65 Z840 65),Z1712,(R Z2591 u122 122),Z3971⟩⟩,⟨⟨⟨Z284,Z4072,Z284,Z284⟩,(R u30 Z1091 30),(R u37 (R u7 Z1962 7) 37),(R u57 Z2926 57)⟩,⟨⟨Z472,(R Z4152 u63 63),Z472,Z472⟩,(R u57 Z1245 57),(R (R Z2221 u111 111) u123 123),Z3420⟩,⟨(R Z704 u94 94),(R u30 Z1515 30),Z2378,Z3866⟩,⟨Z878,Z1754,(R Z2646 u123 123),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4011,(R u65 Z33 65),(R u65 Z33 65)⟩,Z907,Z1825,Z2757⟩,⟨⟨(R u71 Z330 71),Z4098,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1143 7),Z2064,(R u57 Z3124 57)⟩,⟨(R u76 Z523 76),(R (R (R u27 Z1362 27) u28 28) u155 155),(R u76 Z2269 76),Z3599⟩,⟨Z773,Z1581,(R (R Z2486 u111 111) u128 128),Z3919⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4028,(R u65 Z70 65),(R u65 Z70 65)⟩,Z947,(R u37 Z1879 37),Z2799⟩,⟨⟨(R u71 Z367 71),Z4118,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1182,Z2126,(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨(R Z625 u5 5),Z1447,Z2336,Z3661⟩,⟨Z800,(R u92 Z1638 92),Z2560,(R Z3937 u63 63)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4060,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1019,(R u37 Z1913 37),Z2875⟩,⟨⟨Z440,Z4138,Z440,Z440⟩,Z1219,(R Z2168 u122 122),Z3359⟩,⟨(R Z674 u142 142),(R u30 Z1503 30),Z2366,Z3810⟩,⟨(R u65 Z849 65),Z1727,(R (R Z2615 u52 52) u179 179),(R Z3976 u120 120)⟩⟩,⟨⟨⟨Z290,Z4076,Z290,Z290⟩,Z1108,(R u101 (R u71 Z1988 71) 101),(R u121 Z2942 121)⟩,⟨⟨(R u76 Z478 76),Z4156,(R u76 Z478 76),(R u76 Z478 76)⟩,(R u57 Z1253 57),Z2252,Z3430⟩,⟨(R u7 Z714 7),(R u30 Z1519 30),Z2386,Z3898⟩,⟨Z884,Z1758,Z2681,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3999,(R u1 Z15 1),(R u1 Z15 1)⟩,Z892,Z1765,(R Z2698 u120 120)⟩,⟨⟨(R u7 Z305 7),Z4083,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1121,Z2025,(R u57 Z3002 57)⟩,⟨⟨Z483,(R Z4161 u63 63),Z483,Z483⟩,(R u121 Z1279 121),Z2257,Z3475⟩,⟨(R u71 Z733 71),(R u30 Z1525 30),Z2437,Z3903⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4016 u63 63),(R u1 Z39 1),(R u1 Z39 1)⟩,Z913,Z1845,Z2766⟩,⟨⟨(R u7 Z339 7),Z4103,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1158 71),(R u57 Z2080 57),(R u30 Z3178 30)⟩,⟨(R u92 (R u76 Z582 76) 92),(R u92 Z1431 92),(R u37 Z2290 37),Z3610⟩,⟨(R u76 Z785 76),Z1594,(R u57 Z2497 57),Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4033 u63 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z970,(R u101 Z1890 101),Z2807⟩,⟨⟨Z387,Z4126,Z387,Z387⟩,Z1194,(R (R Z2142 u58 58) u170 170),Z3321⟩,⟨Z632,(R Z1473 u157 157),Z2344,Z3670⟩,⟨Z808,(R u37 (R u1 Z1672 1) 37),Z2573,Z3964⟩⟩,⟨⟨⟨Z183,Z4065,Z183,Z183⟩,Z1054,(R u101 Z1936 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z460,Z4144,Z460,Z460⟩,(R Z1231 u120 120),(R (R Z2191 u44 44) u171 171),Z3386⟩,⟨Z687,(R u30 Z1508 30),Z2371,Z3818⟩,⟨Z865,Z1735,Z2626,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4004,(R u65 Z21 65),(R u65 Z21 65)⟩,Z899,Z1791,(R u37 Z2708 37)⟩,⟨⟨(R u7 Z316 7),Z4088,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1127 u94 94),Z2033,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z491,Z4165,Z491,Z491⟩,(R u30 Z1305 30),Z2261,Z3496⟩,⟨(R u71 Z748 71),Z1555,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3909⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4021,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u27 Z919 27),Z1867,Z2770⟩,⟨⟨(R u7 Z343 7),(R Z4110 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1167 71),(R u121 Z2102 121),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨(R u92 (R u76 Z591 76) 92),(R u92 Z1435 92),(R u101 Z2320 101),Z3635⟩,⟨(R u76 Z791 76),Z1606,(R u121 Z2516 121),Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4053,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R (R u101 (R Z1904 u69 69) 101) u117 117),(R Z2832 u63 63)⟩,⟨⟨(R Z410 u137 137),(R Z4130 u63 63),(R Z410 u137 137),(R Z410 u137 137)⟩,Z1199,Z2148,Z3325⟩,⟨(R Z646 u69 69),(R Z1494 u94 94),Z2348,Z3696⟩,⟨(R u1 Z827 1),(R u101 (R u65 Z1698 65) 101),(R Z2588 u122 122),Z3968⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4069,(R u76 Z187 76),(R u76 Z187 76)⟩,(R (R Z1075 u69 69) u117 117),(R u101 Z1940 101),(R u57 Z2923 57)⟩,⟨⟨(R u76 Z467 76),(R Z4149 u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,(R u57 (R u27 Z1239 27) 57),(R (R Z2217 u111 111) u123 123),Z3413⟩,⟨(R Z701 u94 94),(R u30 Z1512 30),Z2375,Z3824⟩,⟨Z875,Z1751,(R Z2642 u123 123),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4008,(R u65 Z26 65),(R u65 Z26 65)⟩,Z904,Z1818,Z2753⟩,⟨⟨(R u71 Z321 71),Z4092,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1135 7),Z2055,(R u57 Z3111 57)⟩,⟨(R u27 Z512 27),(R u92 Z1328 92),(R u76 Z2265 76),Z3524⟩,⟨Z762,(R u27 Z1564 27),(R (R Z2482 u111 111) u128 128),Z3914⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4025,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u27 Z932 27),(R u37 Z1873 37),Z2796⟩,⟨⟨(R u71 Z363 71),Z4114,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1174 71),Z2117,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨(R Z620 u5 5),(R u92 (R u76 Z1439 76) 92),Z2332,Z3647⟩,⟨(R u76 Z797 76),(R u30 Z1620 30),Z2541,Z3934⟩⟩,⟨⟨⟨Z157,Z4057,Z157,Z157⟩,(R u92 Z1004 92),(R u37 Z1908 37),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u65 Z430 65),Z4134,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1206,(R Z2164 u122 122),Z3352⟩,⟨(R u30 Z664 30),(R (R Z1498 u94 94) u125 125),Z2361,Z3756⟩,⟨(R u65 Z843 65),Z1723,(R Z2592 u122 122),Z3972⟩⟩,⟨⟨⟨Z285,Z4073,Z285,Z285⟩,(R u30 Z1094 30),(R u37 (R u7 Z1971 7) 37),(R u57 Z2927 57)⟩,⟨⟨Z473,Z4153,Z473,Z473⟩,(R u57 (R u27 Z1248 27) 57),(R (R Z2222 u111 111) u123 123),Z3424⟩,⟨Z705,(R u30 Z1516 30),Z2380,Z3868⟩,⟨Z879,Z1755,Z2675,Z3990⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4012,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z908,Z1831,Z2758⟩,⟨⟨(R u71 Z331 71),Z4099,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1145 7),(R u57 Z2067 57),(R Z3129 u63 63)⟩,⟨(R u76 Z526 76),(R (R (R u27 Z1363 27) u28 28) u155 155),Z2270,Z3601⟩,⟨Z774,Z1582,(R Z2487 u128 128),Z3920⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4029,(R u65 Z71 65),(R u65 Z71 65)⟩,Z950,(R u37 Z1880 37),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R u71 Z368 71),Z4120,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1183,Z2135,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨Z626,(R u30 Z1449 30),Z2340,Z3663⟩,⟨(R u76 Z801 76),(R u92 Z1649 92),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3938 u63 63)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4061 u120 120),(R Z165 u12 12),(R Z165 u12 12)⟩,(R Z1046 u5 5),(R u101 Z1932 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z447,(R Z4139 u63 63),Z447,Z447⟩,Z1220,(R Z2169 u122 122),Z3380⟩,⟨Z679,(R u30 Z1504 30),Z2367,Z3811⟩,⟨(R u65 Z851 65),Z1728,(R (R Z2616 u52 52) u179 179),Z3977⟩⟩,⟨⟨⟨Z291,Z4077,Z291,Z291⟩,Z1109,(R u101 (R u71 Z1997 71) 101),(R u121 Z2943 121)⟩,⟨⟨(R u76 Z479 76),(R Z4157 u63 63),(R u76 Z479 76),(R u76 Z479 76)⟩,(R u57 Z1254 57),(R u76 Z2253 76),Z3443⟩,⟨(R u7 Z716 7),(R u30 Z1520 30),Z2389,Z3899⟩,⟨Z885,Z1760,Z2683,(R Z3995 u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
