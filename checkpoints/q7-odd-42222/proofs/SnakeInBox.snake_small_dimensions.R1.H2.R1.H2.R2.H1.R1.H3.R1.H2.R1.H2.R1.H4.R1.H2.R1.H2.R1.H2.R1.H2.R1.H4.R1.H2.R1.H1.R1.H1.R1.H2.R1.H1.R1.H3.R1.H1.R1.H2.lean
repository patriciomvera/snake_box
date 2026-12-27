import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2482383 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15435874383) (lf 155653) (lf 155653)) (lf 92919941079177) (lf 663629) (lf 8523833435)) (node (lf 647199) (lf 855785096552431766) (lf 14698569883) (lf 3326235)) (node (lf 6715326495144419672198) (lf 106115691372703) (lf 55531981545509) (lf 1597575)) (node (lf 4362346521) (lf 56630687899719) (lf 1024109) (lf 105565330604086))) (node (node (node (lf 4630585349) (lf 138553766936676) (lf 4630585349) (lf 4630585349)) (lf 129205167055019) (lf 14698602707) (lf 69827243663423)) (node (lf 5435957257) (lf 864792845495894168) (lf 139103053766869) (lf 3195205)) (node (lf 32437673631771) (lf 35738289143840) (lf 61029808365607) (lf 17046683655)) (node (lf 11208532131) (lf 119310502125765) (lf 69826438324271) (lf 12482895930))) (node (node (lf 1630343) (lf 12819243183) (lf 47834326425623) (lf 141304359002305)) (node (lf 14161207443) (lf 68723570860061) (lf 69825364451359) (lf 3244381)) (node (lf 1302559) (lf 1597507) (lf 128108608659657) (lf 138548666662936)) (node (lf 15369281699) (lf 1925325) (lf 1007699) (lf 126456722931776))) (node (node (lf 110511187370117) (lf 3691405331) (lf 119311441764505) (lf 3227913)) (node (lf 47830433718291) (lf 34638576148527) (lf 6913040483) (lf 3187075)) (node (lf 14966579355) (lf 46734412128261) (lf 16040960235) (lf 139648446742556)) (node (lf 88859811120685952352403462) (lf 14027432133) (lf 8523800663) (lf 16912449603)))) (node (node (node (node (lf 1106053) (lf 17046683727) (lf 1106053) (lf 1106053)) (lf 8560118005452542083208) (lf 663569) (lf 2072701)) (node (lf 1433745) (lf 9076653869361651826838) (lf 8389369947) (lf 3309863)) (node (lf 2147688470) (lf 105015911309487) (lf 55531914428452) (lf 1105999)) (node (lf 106113677910169) (lf 127008023060679) (lf 8389501005) (lf 12214460470))) (node (node (node (lf 13221568645) (lf 139654889193596) (lf 13221568645) (lf 13221568645)) (lf 32988167700492) (lf 1744981) (lf 572024230805094462)) (node (lf 11879587985) (lf 67624193466427) (lf 121510330736797) (lf 3211591)) (node (lf 10404368998033204142098) (lf 4362584096) (lf 531481387455791142) (lf 100065759117336)) (node (lf 15235113123) (lf 128106595147913) (lf 1076488969238724782) (lf 125356808634426))) (node (node (lf 22541666164741) (lf 16040452267) (lf 531472590289027094) (lf 3162371)) (node (lf 1745043) (lf 8389107741) (lf 1004422578034032798) (lf 3244383)) (node (lf 2080595991) (lf 811075) (lf 128108541542600) (lf 102265050841116)) (node (lf 15369281669) (lf 1925315) (lf 679987) (lf 13423370312))) (node (node (lf 110512261177481) (lf 1507492) (lf 119311374647448) (lf 3162383)) (node (lf 30238650327059) (lf 69823216705567) (lf 6913024035) (lf 10469212167)) (node (lf 1318945) (lf 97926681115943859833552900) (lf 15772442795) (lf 11274838056)) (node (lf 127005875314855) (lf 15906611405) (lf 7986667575) (lf 13893173320)))) (node (node (node (node (lf 1335431) (lf 126458065109076) (lf 1335431) (lf 1335431)) (lf 3959808043) (lf 6107603027) (lf 68727664771132)) (node (lf 1695903) (lf 12416639129) (lf 8389369941) (lf 3195197)) (node (lf 12416393367) (lf 140200551866527) (lf 130307766132933) (lf 14362001415)) (node (lf 106113677861009) (lf 1646665) (lf 138554371817676) (lf 125356540198966))) (node (node (lf 1105927) (lf 486421747923714060) (lf 6174711876) (lf 141304358887615)) (node (lf 1204243) (lf 12752216234) (lf 995415378645057692) (lf 3162443)) (node (lf 120409073868947) (lf 141300197695665) (lf 131407143526567) (lf 13087473688)) (node (lf 55528088969251) (lf 8560262142083443769480) (lf 901228) (lf 12885450816))) (node (node (lf 40133852274697) (lf 106114751783081) (lf 122609976533143) (lf 3227907)) (node (lf 1745049) (lf 35738356244527) (lf 6376005665) (lf 3228003)) (node (lf 6375858207) (lf 1859779) (lf 1925227) (lf 109961632350236)) (node (lf 30239321546787) (lf 5436448837) (lf 1859795) (lf 14227767363))) (node (node (lf 1946296333) (lf 34638307581975) (lf 6241869907) (lf 3293455)) (node (lf 84023517546408279848181766) (lf 96114251527134608856825886) (lf 15772459235) (lf 12214255623)) (node (lf 2214846489) (lf 125908377215173) (lf 8389501035) (lf 13892911144)) (node (lf 6715398561535624495238) (lf 647239) (lf 16577781975) (lf 126457259802696)))) (node (node (node (node (lf 873787397950718084) (lf 126458199326806) (lf 873787397950718084) (lf 873787397950718084)) (lf 7181131819) (lf 102157552558725185994768402) (lf 17181941980)) (node (lf 1140957193) (lf 12953526441) (lf 8389369885) (lf 3277119)) (node (lf 12416393353) (lf 9371810785588483047582) (lf 1044961022799544484) (lf 15435874311)) (node (lf 2617548835) (lf 43985364631620) (lf 7449960495) (lf 105565599039546))) (node (node (lf 581639) (lf 7449468967) (lf 14832804037) (lf 1153061708850118846)) (node (lf 1237139) (lf 4362575931) (lf 6376087583) (lf 3293515)) (node (lf 414364153214640154) (lf 1153027620231119024) (lf 8781695141208057757862) (lf 116558433779736)) (node (lf 55528088969221) (lf 12175328519692063703106) (lf 974947) (lf 13893107776))) (node (node (lf 79791760533807327459983364) (lf 105564995960976) (lf 9076770979996205891734) (lf 3326211)) (node (lf 954848893111255172) (lf 35738356211743) (lf 6308986912) (lf 3285391)) (node (lf 12819112095) (lf 55531042054213) (lf 7449960547) (lf 117658213859356)) (node (lf 56628540153895) (lf 6241755205) (lf 974951) (lf 15301640259))) (node (node (lf 112160656171140) (lf 531454995955236886) (lf 14832853203) (lf 3277079)) (node (lf 100615985504407) (lf 106115691405487) (lf 15772442787) (lf 12885426183)) (node (lf 2214830105) (lf 125908377182341) (lf 8389501029) (lf 126455112319016)) (node (lf 2751774756) (lf 1827023) (lf 8389615723) (lf 14228774996))))) (node (node (node (node (node (lf 286725) (lf 15436734566) (lf 286725) (lf 286725)) (lf 6789194545579406164104) (lf 663625) (lf 8523833403)) (node (lf 9961593105864873607174) (lf 1107989974287311014) (lf 999920078253867162) (lf 3178785)) (node (lf 7895918115861830975622) (lf 140200686117047) (lf 59930162274341) (lf 13422362631)) (node (lf 4362346513) (lf 98530627489893313900199942) (lf 893005) (lf 12214362166))) (node (node (node (lf 4630814725) (lf 139653278580836) (lf 4630814725) (lf 4630814725)) (lf 129205167022243) (lf 14430134419) (lf 69826975227967)) (node (lf 5436088337) (lf 1531963) (lf 121510733455517) (lf 3227973)) (node (lf 32437539397651) (lf 4362584124) (lf 61029808136231) (lf 17046757502)) (node (lf 11476967587) (lf 110514274869385) (lf 69826438291503) (lf 13893058618))) (node (node (lf 1122313) (lf 16040468655) (lf 52232641372183) (lf 17249059068)) (node (lf 14161240211) (lf 4362575901) (lf 105785658223678075989245982) (lf 3277149)) (node (lf 2214846487) (lf 565315) (lf 128108608659625) (lf 139648178307096)) (node (lf 11342749829) (lf 1794255) (lf 1007667) (lf 138551351017536))) (node (node (lf 110512261111941) (lf 3959840803) (lf 119311441666201) (lf 3326217)) (node (lf 30238650343447) (lf 34638576148511) (lf 7181475939) (lf 3219847)) (node (lf 12819095703) (lf 55531042021381) (lf 15906726115) (lf 100066832859176)) (node (lf 100616656707747) (lf 14832771277) (lf 8523800631) (lf 16913031292)))) (node (node (node (node (lf 1204357) (lf 17047347326) (lf 1204357) (lf 1204357)) (lf 8560118009301034123400) (lf 114912724066449) (lf 68726792364093)) (node (lf 1302663) (lf 1107989974220062870) (lf 6241869853) (lf 3326247)) (node (lf 1677901832) (lf 105015911309471) (lf 59380406452260) (lf 1695879)) (node (lf 88521223381137) (lf 7896134315035445444742) (lf 139104127639781) (lf 13893025846))) (node (node (lf 1351813) (lf 59377654775844) (lf 50583239802948) (lf 572024230804963390)) (node (lf 14027071633) (lf 4501284810151336230954) (lf 139103053717661) (lf 3227975)) (node (lf 102815008792731) (lf 4362567712) (lf 531485236082032678) (lf 102264782405656)) (node (lf 1017906985415508131) (lf 7969930299079227113608) (lf 1144045712696787118) (lf 126456320278586))) (node (node (lf 40133852209157) (lf 12819226791) (lf 531476438915268630) (lf 3187075)) (node (lf 1286297) (lf 11658900736126696767516) (lf 1144036915530023070) (lf 3277151)) (node (lf 6375596059) (lf 1614019) (lf 128108541542568) (lf 105563585773596)) (node (lf 1026913085091496068) (lf 1925339) (lf 549504032302579762) (lf 1695811))) (node (node (lf 110512261243017) (lf 1499191) (lf 119311240331416) (lf 3211535)) (node (lf 47832446984211) (lf 69823216672815) (lf 7181459491) (lf 10470088732)) (node (lf 18144022470681) (lf 117111747322053) (lf 1071986469458690218) (lf 13087604776)) (node (lf 100617059360931) (lf 14832738445) (lf 17114783975) (lf 116561655005256)))) (node (node (node (node (lf 1335443) (lf 138552693194836) (lf 1335443) (lf 1335443)) (lf 7181033515) (lf 5704933395) (lf 563017030879117372)) (node (lf 1695919) (lf 106115288719529) (lf 6241820701) (lf 3277117)) (node (lf 14563877015) (lf 140200551833775) (lf 130307497435301) (lf 14362402902)) (node (lf 725166411895472272) (lf 44535120453701) (lf 1957999) (lf 126456051843126))) (node (node (lf 73735) (lf 59377654726668) (lf 14295916741) (lf 141304358756543)) (node (lf 1812127763) (lf 12752216218) (lf 1826911) (lf 3195211)) (node (lf 981871590655615122) (lf 141300197695649) (lf 127008828350631) (lf 109961363914776)) (node (lf 6778298403) (lf 8560262142083443753096) (lf 901200) (lf 13087801408))) (node (node (lf 40134926016521) (lf 106114751733905) (lf 9076798002144061571270) (lf 3252619)) (node (lf 1286277) (lf 35738356244511) (lf 6241787937) (lf 3162479)) (node (lf 3468267126628559306774) (lf 1613893) (lf 7449976939) (lf 10469629980)) (node (lf 56627600613411) (lf 6241787981) (lf 16510632146) (lf 14228676692))) (node (node (lf 1946263557) (lf 279253416822489110) (lf 8255152219) (lf 3326223)) (node (lf 84023517546408279781031942) (lf 96114251527134608588390430) (lf 15369789603) (lf 12214919222)) (node (lf 4362346527) (lf 117111478853765) (lf 893035) (lf 116559507521576)) (node (lf 8486285992611741450374) (lf 778319) (lf 16577781943) (lf 138551887888456)))) (node (node (node (node (lf 1089541) (lf 138552827412566) (lf 1089541) (lf 1089541)) (lf 58827831861283) (lf 14430150867) (lf 16980476124)) (node (lf 2214731789) (lf 12953526425) (lf 68725718556749) (lf 3309887)) (node (lf 14564139161) (lf 9371806279240076607646) (lf 1062975421309026468) (lf 15436144742)) (node (lf 6644080675) (lf 40136872591368) (lf 8523735143) (lf 12482797626))) (node (node (lf 1122439) (lf 7449600047) (lf 990910679573217476) (lf 1153061708849987774)) (node (lf 1269907) (lf 35738222026781) (lf 8523604055) (lf 3342667)) (node (lf 414364153214640140) (lf 1153027620231119008) (lf 9076843046387410583718) (lf 117657945423896)) (node (lf 6778298373) (lf 1695949) (lf 974931) (lf 116561118134336))) (node (node (lf 79791760605864921497911300) (lf 105564995911824) (lf 9076798002144061472918) (lf 3350935)) (node (lf 1237015) (lf 69823350956087) (lf 6308888608) (lf 3309935)) (node (lf 14966595743) (lf 46734143692805) (lf 7449960491) (lf 125354795368476)) (node (lf 56628540137507) (lf 7315497029) (lf 974935) (lf 15302418532))) (node (node (lf 253969) (lf 531458844581478422) (lf 14832853147) (lf 3195163)) (node (lf 118209782161559) (lf 106115691405471) (lf 8634112179769926238370) (lf 12886007872)) (node (lf 2214830097) (lf 7822338331541218279556) (lf 7315693645) (lf 138549740404776)) (node (lf 22542538801160) (lf 1958095) (lf 8389615707) (lf 14362001487))))) (node (node (node (node (node (lf 286739) (lf 16912449615) (lf 286739) (lf 286739)) (lf 8560118009301034123428) (lf 5436416017) (lf 8255266875)) (node (lf 1187975) (lf 1107989974287310998) (lf 1810525) (lf 3277089)) (node (lf 1253401) (lf 140200686117039) (lf 59380406698052) (lf 13422878792)) (node (lf 87045020344130017658339344) (lf 98531217785703672605851654) (lf 68726792429645) (lf 13087719478))) (node (node (node (lf 306264566675865605) (lf 138553901154406) (lf 306264566675865605) (lf 306264566675865605)) (lf 128654538793122) (lf 14698569875) (lf 69826438225983)) (node (lf 11879456905) (lf 34638710399027) (lf 139103053766813) (lf 3260741)) (node (lf 50031738724379) (lf 35738289143840) (lf 531485236082262086) (lf 85772107743256)) (node (lf 15235063971) (lf 119311039013063) (lf 110621361574202983892762670) (lf 116560715481146))) (node (node (lf 13745036271621) (lf 11745452199) (lf 531476438915366982) (lf 17249059008)) (node (lf 1253523) (lf 8389140541) (lf 140202699612375) (lf 3162463)) (node (lf 4228128799) (lf 581699) (lf 128108608430249) (lf 92369446043676)) (node (lf 15369314469) (lf 1925327) (lf 811091) (lf 139650862661696))) (node (node (lf 92919001391241) (lf 3959840787) (lf 119311307448473) (lf 3178765)) (node (lf 47830836387863) (lf 69823216705591) (lf 6778806307) (lf 10200743943)) (node (lf 14966579351) (lf 97926090784102505085681668) (lf 15906726059) (lf 102265856147496)) (node (lf 127004935774371) (lf 14832738501) (lf 7986798679) (lf 17046683715)))) (node (node (node (node (lf 1597573) (lf 117661971955796) (lf 1597573) (lf 1597573)) (lf 8560118009301034107016) (lf 1728595) (lf 68727664902236)) (node (lf 1433735) (lf 12953526455) (lf 68725718605909) (lf 3195179)) (node (lf 17593863946248) (lf 140200551866551) (lf 130307497681093) (lf 14227767303)) (node (lf 106113677893785) (lf 8486430125394151096454) (lf 139104127590605) (lf 116560447045686))) (node (node (lf 1613957) (lf 59376446767116) (lf 6174711890) (lf 572024230268092478)) (node (lf 14027202705) (lf 4501284810151336230938) (lf 139103053652125) (lf 3260743)) (node (lf 102814874558611) (lf 106115691389105) (lf 128108608643239) (lf 105563317338136)) (node (lf 1351717) (lf 8560226109437932765320) (lf 7449976913) (lf 138550948364346))) (node (node (lf 40134925950981) (lf 16040452263) (lf 122609976631495) (lf 3195139)) (node (lf 14295474329) (lf 1564735) (lf 6376104017) (lf 3318163)) (node (lf 4228112407) (lf 1630403) (lf 128108541313192) (lf 10469531676)) (node (lf 1368103) (lf 1053962173398220994) (lf 2023651) (lf 1597519))) (node (node (lf 7379382255801213173892) (lf 34638307680295) (lf 1794139) (lf 3244303)) (node (lf 47832447049751) (lf 69823216672799) (lf 106993846205060452603936802) (lf 11274616839)) (node (lf 2214846493) (lf 125907840344261) (lf 1941613) (lf 109962437656616)) (node (lf 127005875298467) (lf 1695823) (lf 17114783959) (lf 117661166649416)))) (node (node (node (node (lf 1597587) (lf 139652204838996) (lf 1597587) (lf 1597587)) (lf 3959775267) (lf 6107619411) (lf 68726725247036)) (node (lf 927837191354318982) (lf 106115288719513) (lf 8389369933) (lf 3326269)) (node (lf 12416458905) (lf 140200551833759) (lf 1062977070778040516) (lf 15301640199)) (node (lf 864779649745649808) (lf 40136939708425) (lf 7449960551) (lf 138550679928886))) (node (node (lf 188423) (lf 1433647) (lf 14832836821) (lf 140203773386943)) (node (lf 3422740499) (lf 12550750362) (lf 6376087639) (lf 3244363)) (node (lf 1286173) (lf 141300197630113) (lf 9076870068535266394310) (lf 10201194520)) (node (lf 2751766533) (lf 745549) (lf 884816) (lf 109964048269376))) (node (node (lf 40134926082057) (lf 105564995961000) (lf 8191327264458147414166) (lf 3285391)) (node (lf 1745053) (lf 69823350956091) (lf 6308986960) (lf 3211631)) (node (lf 10805829787) (lf 46734412161093) (lf 7315742819) (lf 13892812828)) (node (lf 30239724216359) (lf 7315529805) (lf 2023543) (lf 14362001475))) (node (node (lf 9887797112474236461060) (lf 531458844581576742) (lf 4501428942933745877018) (lf 3211543)) (node (lf 100615582834835) (lf 96114251522628260181950494) (lf 15772475619) (lf 12482723847)) (node (lf 18143888220177) (lf 125907571875973) (lf 68726792478821) (lf 117659019165736)) (node (lf 1384489) (lf 909391) (lf 16577650871) (lf 139651399532616)))) (node (node (node (node (lf 872488965) (lf 139652339056726) (lf 872488965) (lf 872488965)) (lf 10994736881380318601250) (lf 14698586323) (lf 2089087)) (node (lf 5435957261) (lf 12416524441) (lf 68725718556701) (lf 3350935)) (node (lf 7969822190145161576584) (lf 1581121) (lf 1892455) (lf 16912449543)) (node (lf 2886000675) (lf 43985364631560) (lf 7449927727) (lf 13087752250))) (node (node (lf 1237127) (lf 11879702699) (lf 1761367) (lf 1153061708313116862)) (node (lf 1728659) (lf 4094124061) (lf 6376054815) (lf 3227987)) (node (lf 14832345243) (lf 1153027620231053472) (lf 9076870068535266164902) (lf 125354526933016)) (node (lf 11342749859) (lf 1679555) (lf 974899) (lf 117660629778496))) (node (node (lf 110510650499205) (lf 3959873587) (lf 9076798001593970114710) (lf 3178761)) (node (lf 17044108140563) (lf 69823350956079) (lf 6174670880) (lf 3342703)) (node (lf 10671579287) (lf 55530236715013) (lf 7181459499) (lf 126454307012636)) (node (lf 56628540203047) (lf 7315628109) (lf 974903) (lf 15435874371))) (node (node (lf 253959) (lf 105015777091735) (lf 14967070931) (lf 3244315)) (node (lf 118209782145171) (lf 140200686117051) (lf 1876069) (lf 1597447)) (node (lf 4362346525) (lf 8412670172895966150788) (lf 893029) (lf 139649252048936)) (node (lf 2751774728) (lf 1712209) (lf 8389615675) (lf 14362992726))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16913129596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560081976655523119240) (lf 5436416017) (lf 8255135803)) (node (lf 1302673) (lf 1107986675685179542) (lf 6241869909) (lf 3227943)) (node (lf 18143619768329) (lf 140200686117023) (lf 59380406698020) (lf 1695751)) (node (lf 106113677910173) (lf 98531217821735768159698950) (lf 8389501029) (lf 109963377180726))) (node (node (node (lf 11074084997) (lf 139653412798566) (lf 11074084997) (lf 11074084997)) (lf 7315365925) (lf 8043744303020015894674) (lf 572024230805094494)) (node (lf 14026940553) (lf 34638710399003) (lf 139103053717709) (lf 3293509)) (node (lf 10404224882845128286226) (lf 35738289143840) (lf 531485236082262054) (lf 92369177608216)) (node (lf 11476983971) (lf 128107668906183) (lf 140203773485287) (lf 117660227125306))) (node (node (lf 22541129293829) (lf 12819226795) (lf 531476438915366934) (lf 17249042624)) (node (lf 1286291) (lf 68723839311901) (lf 140202699579551) (lf 3211615)) (node (lf 6375612447) (lf 680003) (lf 128108474212521) (lf 100066027552796)) (node (lf 125905424130181) (lf 1794243) (lf 811059) (lf 13422362691))) (node (node (lf 110511187435657) (lf 1515685) (lf 119311374647496) (lf 3195149)) (node (lf 47832447000599) (lf 69823216705583) (lf 7181492323) (lf 10201653272)) (node (lf 14966841503) (lf 97926681079912863791333380) (lf 16040943787) (lf 105564391079976)) (node (lf 100617059377319) (lf 15906480325) (lf 7986798647) (lf 17047249022)))) (node (node (node (node (lf 1204359) (lf 125358553464916) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 5839167571) (lf 68727664902204)) (node (lf 1433759) (lf 12416639145) (lf 6241820749) (lf 3309867)) (node (lf 2147688456) (lf 140200551866543) (lf 130307497681061) (lf 14228185172)) (node (lf 106113677893777) (lf 8486466157489704943750) (lf 130307833233612) (lf 117659958689846))) (node (node (lf 13221798021) (lf 59377654775820) (lf 5704925252) (lf 572022031244836926)) (node (lf 7674638256168252833928) (lf 4501284809600976371738) (lf 1135028616763703500) (lf 3342663)) (node (lf 120409073885339) (lf 141300197744825) (lf 131407143526599) (lf 10201096216)) (node (lf 2751766563) (lf 8560262138234951729288) (lf 7382859856) (lf 139650460008506))) (node (node (lf 22541666230281) (lf 16040583343) (lf 122609976631447) (lf 3219847)) (node (lf 1253509) (lf 35738356244535) (lf 6376103969) (lf 3342687)) (node (lf 6375596055) (lf 1728707) (lf 128108407095464) (lf 13087506460)) (node (lf 25841275035683) (lf 1679437) (lf 2023635) (lf 1695939))) (node (node (lf 1155085) (lf 34638307680279) (lf 6376104027) (lf 3260687)) (node (lf 84023517438318590189256710) (lf 96111964126363120197550110) (lf 15504023779) (lf 11275395112)) (node (lf 35736342749209) (lf 112713432342661) (lf 7315742821) (lf 11274936360)) (node (lf 127005875364007) (lf 663631) (lf 17114783927) (lf 125357748158536)))) (node (node (node (node (lf 1597603) (lf 125358687682646) (lf 1597603) (lf 1597603)) (lf 7181000739) (lf 5839151123) (lf 17181941996)) (node (lf 1187857) (lf 101717107875993) (lf 6241755165) (lf 3211583)) (node (lf 14563942553) (lf 9371810785588751483038) (lf 1062977070778040484) (lf 15301927012)) (node (lf 1335331) (lf 44535120437257) (lf 8523735147) (lf 139650191573046))) (node (node (lf 319495) (lf 4228243495) (lf 14564368581) (lf 1153061708850118878)) (node (lf 369322658980085779) (lf 104466155389082) (lf 8523604059) (lf 3260747)) (node (lf 33537319477275) (lf 869299194036617376) (lf 9076870068535266394278) (lf 13892780056)) (node (lf 6778331173) (lf 876635) (lf 1007735) (lf 12885549120))) (node (node (lf 79790579942186610048679940) (lf 97318457376912) (lf 9076798002144061571222) (lf 3293443)) (node (lf 1745029) (lf 35738356211759) (lf 51683221176352) (lf 3244399)) (node (lf 10805829783) (lf 55530505183301) (lf 7315742763) (lf 116558702215196)) (node (lf 56628003282983) (lf 5436448781) (lf 1040503) (lf 14362894422))) (node (node (lf 112710479126669) (lf 531458844581576726) (lf 14967087323) (lf 3227927)) (node (lf 118207768879251) (lf 106115691405495) (lf 15504007331) (lf 12483354682)) (node (lf 35736342732825) (lf 125908377247941) (lf 8389501035) (lf 125355600674856)) (node (lf 22542605918217) (lf 1695943) (lf 8523849851) (lf 14227767375)))) (node (node (node (node (lf 2483101701) (lf 126459138850916) (lf 2483101701) (lf 2483101701)) (lf 102816082649251) (lf 14295916691) (lf 69827243663455)) (node (lf 2214731785) (lf 106115288604825) (lf 105181121517887267174711324) (lf 3178821)) (node (lf 1269787) (lf 35738356260897) (lf 61029808365639) (lf 16912539772)) (node (lf 3615787041520735256611) (lf 43985364615176) (lf 8523735087) (lf 109963645616186))) (node (node (lf 1368199) (lf 11879702695) (lf 52232641470487) (lf 1148553160883421374)) (node (lf 10403111059) (lf 8389107771) (lf 8523603999) (lf 3277139)) (node (lf 14832378013) (lf 1153027619828400288) (lf 9076870067985174806694) (lf 126454038577176)) (node (lf 125905424130211) (lf 1794253) (lf 1007715) (lf 125357211287616))) (node (node (lf 92919001325701) (lf 3691405347) (lf 119311441764553) (lf 3211529)) (node (lf 30238247673875) (lf 69823350956063) (lf 1859683) (lf 3252619)) (node (lf 12819095707) (lf 55531042086981) (lf 4501501009324950700074) (lf 138548935098396)) (node (lf 88859811084653856798556166) (lf 6241755149) (lf 8523800679) (lf 15436636262))) (node (node (lf 385055) (lf 105015642742935) (lf 14967070875) (lf 3277083)) (node (lf 118209782210711) (lf 106115691372719) (lf 59930162520133) (lf 1105987)) (node (lf 2214797329) (lf 1630279) (lf 8389501005) (lf 102266795671606)) (node (lf 2751758344) (lf 5436448841) (lf 8523833451) (lf 15302516836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x31406781bd0031 0xdc421d482b84d2 0x122c25a84d8905b 0x100424b84dc905f) (w 0x111c2e482769063 0x7742ce85269067 0x20de0738448906b 0x171c13a48398bd2)) (q (w 0x6241dc1d90a4e 0x68c11283c98792 0x194436f86b4907b 0x117241fc0070772) (w 0x194c32848418842 0x19aa329c0070ca3 0x1c041864d0dc6 0x1cc09181211087))) (q (q (w 0x13ea09cc13b0272 0x4c0e54845834a 0x174a424c00b108f 0xd4c2174425884a) (w 0x213624c84d89097 0x196e041865b0ce5 0x171c13c46738d5e 0x1972427c5e70a4e)) (q (w 0x20c02d86690dc2 0x214e20d845290a3 0x16aa42ac1d90a4d 0x14ec29e84f5049e) (w 0x186a42bc1e90506 0x5dc19548598956 0x21762cd85b090b7 0x217e0ae80bf0201)))) (q (q (q (w 0x218627785430a6d 0x124c431c17d09b1 0x219e20d845890cb 0x40a434c4ab0c31) (w 0x21ae141828702c6 0xee433586e30d65 0x16742ca886d8106 0x21c6172862a90df)) (q (w 0x822439c1610265 0x21d62a3829d038a 0x21de14d829d0ecd 0x1e763ce86f70031) (w 0x21e638787f90129 0x1a3243dc7d30031 0x3443dd468d8dc6 0x21fe2be850a90fb))) (q (q (w 0x19d433dc6e30cf5 0x220e24984309103 0x10ba442c3890a75 0xf841be4887881e) (w 0x18ea1bec3b1075e 0x71413443e185fa 0x222e17e82b29113 0x20aa446c1bd04d1)) (q (w 0x94404a482b853a 0x22462c085b4911f 0x252449c2ff0501 0xbec04a489582b2) (w 0xd2c1a683ae912f 0x18e244dc0191133 0x190444ec3030bde 0x22860f18286913f))))) (q (q (q (q (w 0x9a2451c3710a31 0x161c30748a58532 0x1162454c5f7114f 0xc82455c3890be2) (w 0x1b643564321859e 0x22b60f482088d5b 0x22be2f783150509 0x822458c2c30655)) (q (w 0x91c04a48b3837e 0x22de0f38094916b 0x22e618283070129 0x1f4e3e9870f1055) (w 0x87245dc2cd064d 0x22f611482330aae 0x22fe16285870c29 0x23060f383090501))) (q (q (w 0xacc15a81591169 0x12ec31548b582aa 0x225e17c88969187 0x10c2462c2cd0565) (w 0xc4404a48c78922 0x1574157430f861e 0x157615c87ac8623 0x20ae3d986fb1055)) (q (w 0x145a359c6b30771 0xb143a048c989e6 0x23361c4845c9197 0xa12467c6410c2d) (w 0x166c2d748d18bea 0x23561b8851491a7 0x235e095830b0565 0x23662f182e504ed)))) (q (q (q (w 0x236e2de85c30c55 0x18b246ec6030555 0x111a316c62f0b6e 0x11fc265462f881e) (w 0x156428248df82c2 0x27c19448e18aa6 0x23962fb860e91c7 0x239e159847f0c7d)) (q (w 0x23a61c785450715 0x1932475c4090b69 0x138428348ed8dc6 0x166c25d862c91df) (w 0x192c35883b891e3 0x2a412180948c97 0x1841b983ae91e7 0xdce278851480c3))) (q (q (w 0x146247ac0f90129 0x146247bc1c706f2 0x13bc1b888f98a82 0x23f6054809491f7) (w 0x71c10448ff82b6 0x19bc36c86989203 0xbd604182f50d33 0x4ca481c29b04d1)) (q (w 0xaca482c0bb08f6 0x1b84332490785ee 0x10241dc80750d62 0x7640fc46b18802) (w 0x141c2df860e9213 0xd401b82789217 0x243e2a18204921b 0x24462f381d904e9)))))) (q (q (q (q (q (w 0x17c41c485410a75 0x3ec143491389de 0x245e201839c922b 0x14641f3802906f5) (w 0x23dc0e382090a2e 0x24662df85068053 0x42a48dc3750a31 0xb8413a491d80aa)) (q (w 0x19ac04182e183aa 0x1774003864d0c9e 0x193e12e80df01c6 0x19561dc86550d6d) (w 0x7fa35bc2b90645 0x78c141491f836a 0x248e2a185169243 0x43a492c5d9104d))) (q (q (w 0xd4c218492780aa 0x24ae0bc89269253 0xa12496c2cd0505 0xd64218492f81f6) (w 0x14242e2842e9263 0x24d62be85069267 0x124c498493789c2 0x24ee0c081089273)) (q (w 0x7e249ec04303fd 0xd64285493f839a 0x250e26781089283 0x14124a2c0fb08b1) (w 0x5dc192494789c2 0x1ad635a83b89293 0x25224a5c5dd0f2d 0x3f414349498576)))) (q (q (q (w 0x253e20184dc929b 0x254612e82cf1221 0x1ada4a9c05503fd 0x7144524955859e) (w 0x2566207842c92af 0x211c06c495b903a 0x13c32748478056 0xcaa327c10f0212)) (q (w 0x7a4141495d82fa 0x25860e6827492bf 0xcf24b1c28f04d1 0x3543b0496584ae) (w 0x25a6068881492cf 0x20a4b5c4e10a49 0x39c084466b8cd6 0x13724b7c17912db))) (q (q (w 0x17a413b497182f2 0x78c435497381ce 0x25de0e681fc92eb 0xe7a4bcc4b308b9) (w 0x25f602a897b8806 0x210a4a3c359128d 0x10b24bfc0e301be 0x10c4bb49818b82)) (q (w 0x260e248842c92ef 0x261627384e9107d 0x14fa4c3c06b075d 0x92c44a49898ba2) (w 0xe7244ac287050a 0x15b430d498b880a 0xade11282b6931b 0x184235dc6bb0771))))) (q (q (q (q (w 0x26462fe898f8932 0x264e41385e70f2d 0x116422d84210995 0x17ac27b85d2932b) (w 0x198636f8660932f 0x1a8a4ccc0e70215 0x192400346a38dbe 0x17dc31546498dc2)) (q (w 0x105425a84449337 0x267e034820a933b 0x174a4d0c5670449 0x12cc22b49a38bea) (w 0x1bdc04a49a581b6 0x269e2fb86108def 0x16d2031c0631201 0x103c22449018806))) (q (q (w 0x26ae2e0842a9353 0x2524d6c0fb0239 0x223a189c313062a 0xbfc04a488f84a6) (w 0x88c15a49af8602 0x24962eb89249363 0x26ce23c847708a5 0xb344dac5930c51)) (q (w 0xa0c07c88b6936f 0x103c21548b7850a 0x26ee23d82b29373 0x19ba4a5c5d71295) (w 0x1a64041466f8db2 0x116a4dec2f10d33 0x10b24dfc5f10712 0x173c22d49c18b8a)))) (q (q (q (w 0x169c31c445588aa 0x224043831a88b7 0x19a437086829387 0x14fa341c083030a) (w 0x18fa4e2c4ef0be2 0x12cc22a49c78bda 0xe4c22249c98e26 0x159415849cb89aa)) (q (w 0x273e2fb860c939b 0xa2a37bc7a30ded 0xf401f87230bde 0x274e23b863a93a3) (w 0x3fe2fa80ff0509 0x4a400386510cf9 0x19f607e82848ca3 0x18324eac4f30355))) (q (q (w 0x12cc31f49d78922 0x7ee0ec81fa93b3 0xbba326c64d000d 0x17bc31f42ef8d32) (w 0x1c47686748d33 0x19be337808291db 0x261a4edc5530c4d 0x39c22349878712)) (q (w 0xe2429a49dd881e 0x138429349df8be2 0x217a4f1c59b13c3 0xfe446f485f807a) (w 0x241609e890491bf 0xe324d0c2491341 0xd341c5438d869a 0xe3e1a6838e8717))))))) (q (q (q (q (q (q (w 0x13ea264c3f90991 0xd4442244fb86a2 0x16ae1fd85aa908b 0x132a213c34f084d) (w 0xfc0f844cb87f2 0x16a61fd85a883e3 0x4020f9c03f03e5 0xf40814101807a)) (q (w 0x1b601d806c8207 0x23fa1bdc34b06f5 0xfec47948ff87f2 0x2796186869891e7) (w 0x3c2077c03501dd 0xd407940f1806a 0xe0e01c838281e7 0xe1a1c2c0390709))) (q (q (w 0xcc02b43878072 0x166019805880af 0xd9202dc03300b5 0xd0c1b443658686) (w 0x130e1f984c286d3 0xd9a2d2c3f50b49 0xd2427643678686 0x10661a3841889db)) (q (w 0x7820efc03703bd 0x1ac43a41e1806e 0x236612e88d890eb 0x182474c34d11d1) (w 0x179c41a406188ca 0x21460198850906b 0x22d21bec89906f9 0xb0c4ae48998122)))) (q (q (q (w 0x26161a48984916b 0x1ac2014c00d0051 0xd44bf46b187de 0x22de14b88b692ff) (w 0x4e242bc28f10ad 0x19640034139857a 0x1e32b80068cb3 0x20a32bc66d0105)) (q (w 0x19c404146698cd2 0xee635c83b88107 0x1062336c6bf0831 0x1b4427644198d7a) (w 0x19c637086c489db 0x19a235cc6e10da5 0x1b8c33346698dc2 0x1a4637186908ccf))) (q (q (w 0x1932350c6e30d41 0x1b8c359464d8dc6 0x1aae36f86aa8d67 0x1a1a33bc6df0ced) (w 0x1b7c20c46878dbe 0x13b636f84ec8833 0x1a9a352c6d90d49 0x1b3400346a78d9a)) (q (w 0x20e3668082800f 0x198a1dcc6cd0771 0x1a7434046638d3a 0x1a2e34e868a8d03) (w 0x196234ac69d0d29 0xd4400c46598d3a 0xd2e1a5801886a3 0x621dec3bd0031))))) (q (q (q (q (w 0xd0400c434f869e 0xd361a680188683 0x621e3c3c70031 0x1f3400c469d8dfa) (w 0x1afe3e780188d7b 0x62362c7c90031 0x1f9c00c46cd8ed6 0x1b4e3ed80188da3)) (q (w 0x6236cc74f0031 0x1f5c00c46df8fbe 0x1b8e3d980188dc3 0x6237ec7850031) (w 0x1f8c00c47318e62 0x5600a83cc8033 0xf32006c00d0799 0x1c041e64017802e))) (q (q (w 0xe0e1a28382879b 0xe1a1c2c3450709 0xfc41c14387868a 0xe161f883848707) (w 0x1afa1c3c3f1070d 0xfdc1c646bf8e16 0xe2e1fb838a871b 0xd021c7c3f7071d)) (q (w 0x1041a643418dfe 0x1a76018869c869b 0xf3235ec7090d79 0xfdc47443cd8e16) (w 0x1b1638286c48e03 0x1b42366c6ef0d99 0x1c5c36946d18e46 0x1b6637586d88da7)))) (q (q (q (w 0x1b8236fc71b0dbd 0x1c3c43d46e18e26 0x1b8e37d86e28dd7 0x1cc237ec6f30df9) (w 0x1c7c00c470b8dce 0x1c3e2f489dc8033 0x215a398c08b1131 0x54375474f8be6)) (q (w 0x1e1609883c68ed7 0x14e629c85cd0a79 0x172a3d9c47b0569 0x19b432c87c989ca) (w 0x12dc25d86bb0caa 0x1f3618682b08cdb 0x174a3c2c7850565 0x17c41c647cf89e2))) (q (q (w 0x210a3ebc45508ae 0x1b3a35ec3410d7a 0x1da442147db8cb6 0x169c29a47df8ede) (w 0x178c13a45a78bd6 0x1f9e04382568fc7 0x1d2242bc57d0b69 0xe1a43dc2c30572)) (q (w 0x7f244cc3f10ce6 0x7444bf48e983aa 0x6d401249dd83aa 0x96039835b009a) (w 0x245a3b5c0170ed5 0x5436c491780aa 0x543ce49e7802e 0x277413a49e9802e)))))) (q (q (q (q (q (w 0xb942f1825d11b2 0x27b62b685b493d7 0x3ba4f7c5d108a5 0x220605981291102) (w 0x21b24f8c1ad04d1 0x15f44a049f38802 0x178c0ea827493eb 0x5400686e293ef)) (q (w 0x104c21649f9802e 0x1c6038823293f7 0x27f620980df016d 0x27fe10a84e9033d) (w 0x43c084804f12fd 0x26264c4845c9403 0x280e027817f021d 0x281625b84bf10d9))) (q (q (w 0x14a24f4c00d13d1 0x1aac1c24a0789c2 0x166c3144a098cae 0x5f426e4a0b8bbe) (w 0x17844614a0d8926 0x283e1bf83989187 0x164c28a853506a6 0x13bc2da85b30ada)) (q (w 0x284e2cb86b29423 0x285620283ff1409 0x285e243848f0d75 0x145a50cc2430b51) (w 0x16ac0f885610342 0x13bc4898535049a 0x9342d54a1b8712 0x1e3a50ec5350a76)))) (q (q (q (w 0x180c5054a1f9186 0x288e30188c29443 0x10b2512c24b03e5 0x6840f94a278926) (w 0x5437e4a298496 0x28ae3c58017001a 0xa1c0b180b90205 0x15842d44a2d8506)) (q (w 0xa1c06d810a945f 0x141a518c1fd039a 0xb7c32b4a33836e 0xcc0854a3585ba) (w 0x344f34a37806a 0x28e62078a2693cf 0x20624fcc7b913f1 0x343b54a3b9472))) (q (q (w 0x28f62c5861a8ed7 0x7e426f81cd0a6d 0x150428a4a3f8a0e 0xba4315436d86da) (w 0x165c2b785b09483 0x16cc268862c9487 0x1044243842c948b 0x15bc2718506948f)) (q (w 0x166c2ef86269493 0x293616686289497 0x3400b80150d99 0x29462bd86b4949f) (w 0x293a529c5930a6d 0x123c1b34a4f8ee2 0x104c216842f14ab 0x29661af86b294af))))) (q (q (q (q (w 0x10ba52dca490a16 0x193420985cb0a02 0x24ca52ec1b10372 0x297452cca4914b2) (w 0x10bc1b1864c94bb 0x1724131826514bf 0x167c3144a5d94ba 0x298e30182e714c3)) (q (w 0x16d42d884011425 0x15cc2c186b29427 0x6bc0ff4a659426 0x180c25f8a4094cf) (w 0x19e452b80f294d3 0x19ac33786a114ba 0x43c5238a030092 0xd242e54a6b8212))) (q (q (w 0xfcc3134a6d868e 0x139c3594a6f87ea 0x5140a3862a94e3 0x1a7c52b864c94e7) (w 0x290252bc6690cd6 0x3ca520c603029e 0x12dc23a48ed91da 0x297253ac411090e)) (q (w 0x11bc2164a5d948e 0x29040844a778822 0x172a53cc60314e6 0x3841aa838714e2) (w 0x100c1cf839d0826 0x19343558055123a 0x28dc335865714ae 0xc8a538ca4714da)))) (q (q (q (w 0x3cc0854a7b85a2 0x19e41b380010092 0x28dc334866f0d3e 0x16d44ed86b294fb) (w 0x123c26984cf0686 0x291c537842d085e 0x17c42a08a1a93b7 0x276c1a38a649437)) (q (w 0x180c5378a630cd6 0x175c5238a3714f2 0x256452a888693b7 0x175c52e89eb14d6) (w 0x19a434f866b0c06 0x43c0248927146e 0xd1c1a1842e94ab 0x276e4ed8a5494ff))) (q (q (w 0x29fc53c860314de 0x282a52ac5d714c6 0x1240ff4a81859a 0x10bc3268a838046) (w 0x2a1e2218524950b 0x172c1af84e30d65 0x142098a57085e 0x1372544c66b14fe)) (q (w 0x4a4247888307a2 0x3cc33a867b0d66 0x2a2e5238a7f0166 0x2952546c1b50c99) (w 0x18743224a559406 0x10b41ec842e951f 0x2a4e18e8a8e9523 0x14000826514e1)))))))) (q (q (q (q (q (q (q (w 0x15642aa85b094e3 0x172c54886b30aab 0x135254aca4714fe 0xbca54bc401091e) (w 0x6bc157819f03a2 0xd9c441419f8252 0x193410d819f1256 0x19ec51b8a4714fe)) (q (w 0xabc13881fc833f 0x3cc0bc81290432 0x67c024810b021e 0x103c2618a970d66) (w 0x19ec5238a950b8a 0x67e51b8a7f14ba 0x67c2e482631509 0x1a7c53f8a5d14e2))) (q (q (w 0x19ac041869b0cd2 0x28dc33786790d96 0x181454886b2833f 0x29fc335819f0b82) (w 0x1eda0cfca37148e 0x7e210dc8090c82 0x167411c84ed0a02 0x100c27f836685e7)) (q (w 0x1a7c17985b30b62 0xbce2aa864b0d6a 0x1400082650b96 0x73c0cd81f889db) (w 0x15bc1b3419b85e6 0x16642d985b10806 0x194c32486b50d3e 0x2a0c0cd85cb04c6)))) (q (q (q (w 0x29fc2178a9109da 0x7e20cdca37148e 0x19640e782f3835e 0x75407941cf94fe) (w 0x1aea276c10b03fa 0x73e5238a7f039e 0x13fe2cc85730b61 0x13b454b8049039d)) (q (w 0x66c20784130986 0x1b1c33a8a37148e 0x73e0db81f88337 0x10bc54183670472) (w 0x29fc548864b0d3e 0x15f42d844ed948e 0x2a0c1b384ed0a03 0x2a44325869f085e))) (q (q (w 0x16ca276ca4714fe 0x15420181fd0472 0x66c2e084ec8aab 0xf6c218419b8aaa) (w 0x13b6200848f0b6a 0x67c27f819b0d66 0x1a6e5238a7f0436 0x1a7c52e8367110d)) (q (w 0x1004334866b14d6 0x15b42d885b507ea 0xca416782a90c36 0x249c51b8a7f0656) (w 0x20260c0810f0092 0x29ae1f783f309b5 0x2024538c2d10651 0xd9a34dc69b0302))))) (q (q (q (q (w 0x196434f82630f92 0x172a404c6bb0c96 0x6dc52443118622 0x192434f8367150b) (w 0x10bc404831104c6 0x85432c431194fe 0x202410c86ba9013 0x29fc18885c9055e)) (q (w 0xd9c0d889348623 0x1aec32586590d3e 0x16fc2e08605085e 0x13642478a7f0622) (w 0x53c06e81490092 0x249c084810f029a 0x28dc34d808102e2 0x140c0fc4081948e))) (q (q (w 0xc462d985b50472 0x8ec0fc85030b61 0x844157469b846e 0x134c0848a8b0d36) (w 0x1a7c2aa83670622 0x29fc359864b0cd6 0xd9a188ca37148e 0x226434f8a85122e)) (q (w 0xc4427f8a370cd2 0x176c2db85bd1506 0x10bc21685d90bba 0xc4604085bb1522) (w 0x1a6e1a783510ba5 0x136a545c2b90655 0x6045454a958986 0x2a660c08a6a9517)))) (q (q (q (w 0x156c2d8421b8436 0x186c404856d0d76 0x524157810f0092 0x5c4084814d01ba) (w 0x16ec548831100fa 0x291c04085bd0b6e 0x169203ec21b14fe 0x26342d840818db6)) (q (w 0xb4c0b783288437 0xfbc1fa85b282df 0x2954501807c8623 0x202625c84d880fb) (w 0x295601a80330219 0x136254dc4e90a51 0x9743c14a9d890e 0xb5435b4a9f94da))) (q (q (w 0x176c33c80f09543 0xa9c544866f016e 0xb3c16882a905a6 0x10b426983290656) (w 0x291c00082650826 0x2de2da840311d6 0x3c616981730651 0x1cd4372898d016d)) (q (w 0x19ac2cc86b4816f 0x1c2a132c64d0ca6 0x65c2ccc0c701a6 0x2a8e15d895c9513) (w 0x2a960fc801f03f9 0x78412e82cf055d 0x4a430285950ab6 0x195c33d86b30d0e)))))) (q (q (q (q (q (w 0x99455282390cd6 0x23ac2da85b10802 0x2dc30d856d1512 0x1cd4372872f148e) (w 0x1cb4551872501e2 0xc9205bc7430c82 0x19aa078c2bb02fa 0x19ee2da8a130812)) (q (w 0x1372509c1ad03f1 0x263433d4a8982f6 0x1cd4372872f154f 0x175c5238a6914c6) (w 0xbca03ec07d016e 0x12417a8a0113ba 0x8ec084810f029a 0x186c2b688eb0b62))) (q (q (w 0xca43d0879b0dea 0x254a05bc72b0302 0x5dc45842f3835a 0x2de54980b68e6b) (w 0x2aa60b8814d0211 0x2aae06380d30f39 0x1e6c37a8a650cd5 0x1e6432087af0f42)) (q (w 0x2ab6146826894cb 0x7e43bf8aaf835a 0x1ebc532823705d6 0x280c55487990c82) (w 0x1bd45534a65948e 0x141a558c7a10f36 0x1a8c1b38ab38362 0x374024842f0cb2)))) (q (q (q (w 0x17042d686bb0d6a 0x249c084810f0b7e 0x5c431584db152e 0x165c2cf8ab1097e) (w 0x1e843cd86f50436 0x1ebc53285d7148e 0x1cac05b87990c82 0xbb4175866a816f)) (q (w 0x12fc0b8815294cb 0x2ac6532897f0cd6 0xcaa03ec07d016d 0x176c31740b78302) (w 0x2ade11c81f8956b 0xb9e30182e70c52 0x5d60278175021d 0x1eea03ec07d0c31))) (q (q (w 0x1daa55cc6411516 0x2ab43c6476b8ff2 0xd9435186569577 0x254c54184010812) (w 0xb9c2858a690b6a 0x175c3fb870d036e 0xb9e2b68ab9102a 0x11b45318a690cf5)) (q (w 0x203c51e858d0ed6 0x1f44386856d05ce 0x2ae440a85d70fee 0x18aa173c7a50c36) (w 0xb9c30c47f78966 0x6203ec07d0e72 0x201c00b800d002a 0x296c11c866a85cf))))) (q (q (q (q (w 0x104c2174a5b8b62 0x15bc28186bb0cb2 0xc0c14245038af6 0x36c2f78ab9851a) (w 0x134c32781090f2a 0x10041328413085a 0x1f8438e85b10b6a 0x140c2da8409100a)) (q (w 0x1f8438e81b90362 0xc0c141464f900a 0x2afe2f78abd851a 0x1acc33581d50f2a) (w 0x7340278a5b0af6 0x193c52481f903fe 0x193e40287e10e3a 0x206c3ca85ed1571))) (q (q (w 0x296e06d80e501c6 0x42255cc2e304ed 0x29e2560c17114b6 0x29e656088290bae) (w 0x10bc53e8899122d 0x176c2ee85d91522 0x67e501819f0b76 0x20941a984ef11f1)) (q (w 0x23e62dd85d9085e 0x1d20cdc6b30335 0x29f6115822f036a 0x19aa560ca8b0e81) (w 0x13c2dc85bf14ba 0x7e40ff85070472 0x29762be81b70b62 0x20940d6893f1225)))) (q (q (q (w 0x176c2ec88f91036 0x66e27f819a91f3 0x291c2aa87f311f2 0x2974410861d033e) (w 0x13b438e87e1100a 0x2b043e18a790c86 0x1f43a088130f5a 0x15560c08a7089ff)) (q (w 0x18143038a910d75 0x2a2c3d648f98b82 0x13cc28d4a5d8e82 0x29e61c1852894e3) (w 0xcea52ec07d14b9 0x17743ca8ac1851a 0x2b0e2ee87950606 0x1c74327819b033d))) (q (q (w 0x20a43e188050fc2 0x2b020cdca4709da 0x2b0c0cd419f8606 0x204c3a087c31052) (w 0x51412e82768337 0x296c0cf81090f2a 0x1f0c4148ac30336 0x1f844ed419b8e82)) (q (w 0x175c53188051406 0x204c0cd85d714d2 0x277413b419b8e82 0x7440fc44ed84ea) (w 0x12448f464f835e 0x276e3278653123f 0x1f43d68a5d0335 0x1b2c54a407d89fe))))))) (q (q (q (q (q (q (w 0x84428866f072e 0x186c2b688eb02de 0x1dbc2dd85db085e 0x6040878a470dda) (w 0x221c079419b8aaa 0x214433b80010042 0x263447540018cae 0x296e2ca852489ff)) (q (w 0x171424781df0d66 0x10bc21882750706 0x8412e82cf01ce 0x291c42880010006) (w 0x195c34386ab0cd6 0x98c27585ca8003 0x1acc20780e10fbe 0x253c26d848f0986))) (q (q (w 0x23e4000804b0806 0x19ac337865b0d96 0x291c3b486ed0ede 0x15540c0810f1276) (w 0x2a3c0cd84ff02de 0x6393831d0ef6 0x2a9a0b7c5f11199 0x298c3b486ed0ede)) (q (w 0x1dec52385d714d2 0x43b386410efa 0x1dea000c7730ef6 0x174a000c0010c32) (w 0x43b2419b8842 0x29fc436400180fa 0x160430744eb946e 0x13bc2a0851689ff)))) (q (q (q (w 0x182c494851a8aab 0x1394559460b8ada 0x10c402483668fbf 0x1bc2466c927021e) (w 0x2a0c1b348f9921a 0xd1c1a1842a9253 0x2a5605185b494bb 0xab2553c57f0c19)) (q (w 0xafc27f4ab38292 0x165c3144ac18bfa 0xe6e02a839a9587 0x2b160b880e30219) (w 0x18a2563cac10001 0xb9415745a18b42 0x2b261728628855f 0x2b2e1b181b91265))) (q (q (w 0x17cc27b81ed0a6d 0x2b3e4c0860c959b 0x284c1344ad18922 0x2b4e24886149427) (w 0x21b256ac58115a1 0x29863598a6514c2 0x2b1c3d28ad50001 0x17f415f860e958f)) (q (w 0x1ad4272865295af 0x7e40e6828295b3 0x2b762e2852895b7 0x2ae612e80e31571) (w 0x1412170c25d05c1 0x98c3e44adf89c6 0x34c06386ea8f93 0x50c0a784d895c3))))) (q (q (q (q (w 0x2b962c089d695c7 0x1b7a573c58115a5 0x1842574c75d018e 0xb944884aeb8922) (w 0xb945114aed84ba 0x1024200886e95df 0x1b12437c5b50b62 0x1bf2578c75101a6)) (q (w 0x2ba2579c74701a6 0x1aea574c75d01a6 0xab42ab81290d02 0x4a615680b30556) (w 0x155e28285c50855 0x28ca340c24d03e1 0x12ec3134af58b0e 0x39c13d4af78bc2))) (q (q (w 0xd94350865e95f3 0x97c130864c95f7 0x2bfe0db890895fb 0x2c0620a8417107d) (w 0x23d2581c291050d 0x26bc141828503de 0x170c31448f5852a 0x2c1e024810e960b)) (q (w 0x1362339c6730705 0x19ca4d2c109134a 0x19ce293852503ae 0xe0c584c6ab0d69) (w 0x2c3601580d89617 0xaca587c1a70449 0x914587412d825a 0x2c463548382961f)))) (q (q (q (w 0x104c2948b138c9a 0xc9258ac5bb081e 0x2c6616c8b1782e6 0x27a258dc4ef0a75) (w 0x2c763d1858b0b1a 0x25d258fc1790211 0x20d44bf4b21851e 0x63c129833e9647)) (q (w 0x2c9e2e08af6964b 0xca2594c3050b51 0x128430c4b2b8302 0x2cbe20185b2965b) (w 0x39c4b985c9088d 0x27ce20489f29663 0x174a599c6010c4d 0xd5c1cc4b3589ea))) (q (q (w 0x2ce6300886c966f 0x282c31685ff1409 0x106c21d4b3b8b36 0x29462b78a50967b) (w 0x2ce259fc40f0889 0x199403a4b398bfe 0xb3431640758cd2 0x59c07f46658506)) (q (w 0x13525a0c455132a 0x21b433d89f307ba 0x60c2cf85970c02 0xca431688c302e6) (w 0x2d1605c81009687 0x2d1e22c845302ca 0xa2a5a4c40309b5 0xc8a5a5c5f303da)))))) (q (q (q (q (q (w 0x16fc3064b4d858a 0x177c2cd896a969f 0x2d461c0839c92d7 0x21325a9c4851349) (w 0x100c4694b5582f2 0x167c2cb886c96af 0x15c42fc860e96b3 0x2d765a7850496b7)) (q (w 0x14125afc1570509 0x36c1434b618b7e 0x12f425a886c96c7 0x2d9e0c1832a96cb) (w 0x184624485fb0c21 0x21b25b4c553107d 0x101c4364b6b87a2 0x2db657e866a880f))) (q (q (w 0x9e25b7c49109b1 0x39c1c084490b92 0x6b428c4b718bce 0x2dd60b2810096e7) (w 0x210a0fbc1f70215 0x2aaa421c1d503a2 0x11125bbc269037a 0x27c26d4b7995ba)) (q (w 0x2d843074b7b8142 0x2df6010836896c3 0x11dc4e98b290c6d 0xce45af88f29653) (w 0x2dfe18185ef0676 0x277a5c0c0a10b69 0x2e0e27789130d02 0x2e160c781870129)))) (q (q (q (w 0x81a343c6870cad 0xa5c4564207839a 0x192434f8364915b 0x23d62f988f48c93) (w 0x13525c3c4b51395 0xa225c4c48b096e 0x9444d7809501f2 0x2b62144c29f04a6)) (q (w 0x100c26a429f89c6 0x122c25b84d895b3 0x2e362e385069717 0x2e3e21785c50a09) (w 0x2e462fc85750c1d 0xd3401e85ed1081 0x1cfa420c3c70dc2 0xab25c9c91112e6))) (q (q (w 0x7041344b95857a 0x66e2f6819a972f 0x10342e087f70905 0x17043058aea9733) (w 0x182e2488983159e 0x17c42a283890a79 0x5560aa88fc8a7b 0x23f62eb82db0c55)) (q (w 0x12ec29285bf0c4d 0x279a5cdc3810bc2 0xd3429d49e78eaa 0x2e7627781c7037e) (w 0x8225cfc5f7131d 0x2562052c205014a 0x7b41434ba1893a 0x14dc1d3853e9747))))) (q (q (q (q (w 0x5760ae8102974b 0x8325d3c181124d 0xfe431b420d80d2 0x177c4f14ba987f6) (w 0x19ac25f862a93c7 0x23ba5d5c5e314ca 0x15941124bad8af2 0x2ec617b8338975f)) (q (w 0x2ece01d803f0415 0xd2a5dac2470449 0x28825dbc43b0192 0x17844f04bb985ca) (w 0x7343324bbb8b36 0x2eee25d8bbb0b36 0x1862454c2c51151 0x6f45794bbd890a))) (q (q (w 0x2efe3a380c704d2 0x2f0636980c70eb5 0x1b425e1c3cb0961 0x26ba5e2c1bd0386) (w 0x2ecc141820b00d2 0x2fe05f815c9767 0xa1a0aec58111c9 0x2b742244bc783d2)) (q (w 0x814052825895bb 0xf401f8286840b 0x18fc13f845c84b3 0x2f0e1e08bc29793) (w 0x2f2e2ca82190abd 0x2f025e6c30d0c71 0x189a5e0c75b01a6 0xb41bd4bcf8bee)))) (q (q (q (w 0xa1c0b1828286f7 0x230c2e0844482c7 0x101426d4bd18976 0x108c07e845c97a7) (w 0x25d6009897497ab 0x2f5e27b81e50a6d 0x2e125cdc59b1735 0x2f6619c833b04a2)) (q (w 0xc260f383090505 0x1b6052806d0411 0x3fe4d780ff0129 0x21aa1c5c0410715) (w 0x15e4306486b84b2 0x162c30b4bdb8bee 0x2c6e2a18b1a97bb 0x2f7e5ec8b25135d))) (q (q (w 0xdce1b8854706e5 0x17340f485451765 0x18e2a380629767 0x2c2e25d84b71615) (w 0x7a42a28bb31109 0x11741d38456910b 0x94c12880fe874f 0x2fa442c5f3110a)) (q (w 0xbdc1414bb38bea 0x836129820c97c3 0x2f8e0f485f31635 0xf2c3c28bb50569) (w 0x2e09880130016 0xad4098c1a30449 0x11f4265478585f2 0x2e6c40b447d82ce))))))))) (q (q (q (q (q (q (q (q (w 0x543684bb58fde 0x24125f2c80b002e 0x100c1cc4be782be 0x13c0248b6c97d3) (w 0x1aec1c18a5a96db 0x69c0f94a5b8d5e 0x104c32c8a5a97d7 0x345f24a5b8822)) (q (w 0x60c32b4be59016 0x2fb6191832b05a2 0x2fbe096883d0561 0xe3a1c6c0410719) (w 0x104380438f8082 0x27a63d189e88e03 0x16622d3c4f50b4d 0x35457045998196))) (q (q (w 0x2f562fa8bd495c3 0x1cc24a6c5f51299 0xe444c4731810e 0xdb6277836c9133) (w 0x251253ac60114e9 0x9844fe49458bea 0x27fe13189fe93fb 0x2d7a5c1c5411705)) (q (w 0xb044c84315862a 0x25d600889748583 0xa24c8c5431739 0x96444a402980c6) (w 0x22561a38b0080c7 0x1922580c0131641 0xa4c5ef46498686 0x2c2e1f98b0a9643)))) (q (q (q (w 0x2812442c2931109 0x1a7435e4a0587e6 0x2be62f48af88d7b 0x2cc241dc5e71075) (w 0xdc4214b318bd2 0x20ce2f488329087 0x27ca5afc3f316c9 0xfd45ac43ef87de)) (q (w 0x2ca61e58b2893e7 0x28525acc5e117a1 0x16ec5cc4a1587e6 0x2db60198b6c96cb) (w 0x9925c3c415170d 0x171458a426587ea 0x21be188886e962b 0x295a530ca6f14c1))) (q (q (w 0x12ec5a14a5794fe 0x19b61f9866c94df 0x95612a808904b5 0x14e212dc491134d) (w 0x2a5a1c3f707f6 0x17bc18a400b801e 0x2c060088b00862b 0x262a585c3451615)) (q (w 0x6dc43f4b9980a2 0x2c561a38b1490ff 0x19b2530c5e314c1 0x4bc241466d94da) (w 0x294e0e68a528907 0xa12536c8db1221 0x91c18b4b9d852a 0x6ae0b182830356))))) (q (q (q (q (w 0x3ca123c0550219 0x13225e8c66f0cf2 0xaca5efc63d0bda 0x8841584bf1825e) (w 0x13c086422185f2 0x8ec3134bf382fe 0xd645c74bf58c56 0x2fe61ac887e97ef)) (q (w 0x1d2358c6b10459 0x8cc2da809d07ae 0x2fee2eb8a6314d2 0x12445fecb4f15e9) (w 0x2fec3cb86410f2a 0x15f43bf87890de2 0x29d4153862a97f7 0x29a42da83ef096e))) (q (q (w 0x252c3018a4914c6 0xafc3ca86410f2e 0x1dfc378878317f6 0xd8c49942a78afa) (w 0xa9e09a82a717f7 0x15f42fe84910c25 0x10342164613857e 0x1e3c2f685d317ff)) (q (w 0x184c3ca8bbd12b2 0x95c4e182a70efe 0x69419f833b0482 0x2bcc5cb8791054e) (w 0x9a40d68bbf0ec6 0x1112120c135018e 0x270e20784bb0bc2 0x4fc30986190f29)))) (q (q (q (w 0x6b43bf82a70482 0x1e445df876304d2 0x4d40638af3172e 0x164c4a58628827f) (w 0x282c3c983890a7e 0x16fc51942418f2e 0x174c1208426854f 0x9042f88a1e8483)) (q (w 0x4bc1538a0b0f26 0x1e1c15882cd056a 0x15f4214879717f2 0xbf415842418f22) (w 0x68409f8241054f 0x1d8c0d18b97034a 0x31c1348bbf15e6 0x3543c6413f826a))) (q (q (w 0x16b426a413f827e 0x90630084b70c4e 0x137426a817f1409 0x28aa309c5ad0b3e) (w 0x1f8a50fc4a1094e 0x14c4c547e385ca 0x185c1f486189317 0x300e2fb88c29803)) (q (w 0x2ba602c3871315 0x2914194493d927a 0x301e12185aa948b 0x30262e385b904e9) (w 0xa0a41bc40f106d 0x17cc0f68b4b0222 0x9ec2de82728223 0x9ee08381fc84e7)))))) (q (q (q (q (q (w 0x16f60b183090129 0x2d2e592889717b1 0x22325dacbb5103d 0x19045d44c0b8532) (w 0x303e60587b8981b 0xbf4608c6410c79 0x12b425280169827 0x26262f88988982b)) (q (w 0x9e260bc5eb1751 0x1afa60cc26101be 0x27943c54c1b81ae 0x2ea62f78ba8983b) (w 0x202a60fc2cd0c7d 0x17f42fb89e913ca 0xf141fc83bb07f6 0xac35f49e58786))) (q (q (w 0x202c5d4878a9843 0x2ab25d4c5d70bba 0x36c4c44b0d961a 0x9d413b8803039a) (w 0xfdc1fc83fb1222 0x309622085289847 0xbac1768b6d0215 0x1f2c1f6827904e6)) (q (w 0x1f8e12e87e2984f 0xa64064888d1835 0x30a60ec82729837 0xc8a615c1830cb5) (w 0x27bc29f4c2d859a 0x24448282b293df 0x32c06884b0985f 0x24be2fa892e9863)))) (q (q (q (w 0x307a619c0cb13cd 0x269a60fc3f907f6 0x30d624c89a78592 0x1ff261bc0db0895) (w 0x7c261ccc2312e6 0x198402c4c3b834e 0x30fe3ef81e0987b 0x292a620c40d088d)) (q (w 0x23141944c438b82 0x3144f3813302fa 0x24413482a10196 0x27a4135831d03ea) (w 0xf141e183bb04ba 0x8428487fe988b 0x5cc29f884309de 0x200c19488e30bd6))) (q (q (w 0x7fc0e681d904da 0x98462281ad03f2 0xfdc1f683fb0b8e 0x6e449a4c458f96) (w 0x137c27788430ffe 0x3ac194853f0306 0x7343fe85eb01da 0x9dc13a8c231006)) (q (w 0xfdc1f683fb1222 0x24d62ee8c450f96 0x1cdc06580c50265 0x231413c80e7188f) (w 0x27a440187fd03b2 0x307c16785eb0bda 0xf141dd8c45126a 0x23162ee83c30122))))) (q (q (q (q (w 0x279c49ac17d0651 0xf0c1e283bb10d2 0x10ac1b08a04988b 0x12142e488db15fa) (w 0x1ff430c866b1846 0x2914537859f0b2e 0x1fe4194818302e6 0x1f2c38383ed188a)) (q (w 0x202c32282db0bba 0x231618e8807118a 0x27a4622cc2f0c31 0x3126405864505aa) (w 0xc741e183c50776 0x1a6439b8b2b059a 0xfec39b8b2b059a 0xfec34c4c4b87f2))) (q (q (w 0xb34624869987f2 0xc741e183c50776 0xca40be8c329893 0xf141dd8c4b1892) (w 0x1a1c0f04c498786 0x2314624878a8d0f 0x4c11248c5900e 0x4c45564c498266)) (q (w 0xbdc1588093078a 0x31360bc84d89897 0x18ba627c4850976 0x15b41164c518976) (w 0xa0c5d9828098a7 0x231462587b89767 0x291c52c87fe9897 0x29a450181c10cd6)))) (q (q (q (w 0x35406387f90d7e 0x298c3e5870707da 0x6b462587a30bae 0x23143dc8aad0056) (w 0x27cc526828498ab 0x2e2c084883101b6 0x1f2c3838a6902f2 0x31544f381750c06)) (q (w 0xf0c1e283bb051a 0x202c2eb8c4b0f46 0x201c46287b9181a 0x31562428958949b) (w 0x12c40e0858f0c35 0x31401580d10d7e 0xf141dd8135155a 0x201c46287b90786))) (q (q (w 0x1cdc6198a4d0e6e 0xf0c1e283bb149a 0x166c3018af6949b 0x1ff462587a31867) (w 0x202c2f988030bea 0x2632526ca4d0bde 0x30444054c4b890a 0xfe41fd82cd05ca)) (q (w 0x202c3208c1698af 0x308c40187fd1446 0x177412e8c571222 0x23143dc8a4d0f16) (w 0xeec6184a23900e 0x167c33d4c178786 0x236c31484bf096e 0x1c1c1f68c390b86))))))) (q (q (q (q (q (q (w 0x29343c585dd0f96 0xfec1fc8c131016 0x305c39b86170ada 0xeec51189e90c32) (w 0x1ee440383c50786 0xb346224c17918a 0x288c4f48807182e 0x305e1e283c30776)) (q (w 0x1774136826f184d 0x304c4058a4d0f16 0xf0c1dd8a2313d2 0x201c1fd83f9078a) (w 0x2622136c8c50f72 0x26261fb83f907f6 0x139c611c3ef0b65 0x166c5258527096e))) (q (q (w 0x39c3fe89891006 0x17743e58707184e 0x304c40582eb05da 0x23143dc83fb07f2) (w 0x7d41588c3b0f16 0xacc082885f0126 0x288c4f48807059a 0x29341e283c30776)) (q (w 0x112c48e8384984f 0x195c3fe86ab0976 0x9c44018bf31312 0x177438383ed03b2) (w 0x304c40582eb05da 0x23143dc83fb07f2 0x7d41588c3b0f16 0xacc082885f0126)))) (q (q (q (w 0x288c4f48807059a 0x29341e283c30776 0x149c4c488029863 0x39c2df86210ffa) (w 0x9b46188279184e 0x1e2c2ee810510be 0xfec1fc8c131016 0x30ec15988c50f72)) (q (w 0x27a440382cd0562 0xf141e183bb1446 0x311c04981f5149a 0x27a404882cd0566) (w 0xf141e183bb1446 0x309e3c282b284db 0x31406582690266 0xf0c04883c50536))) (q (q (w 0x30ec5a289889863 0x30c40498091056a 0x31161978268968b 0x7c461d81a10562) (w 0x1ff45a2885f1312 0x170c50588c31006 0x9b461887371872 0x27a4609880b182e)) (q (w 0x29343c585dd1446 0xfec40388c50f72 0x24c1e283f90776 0x7f20f8c1f50786) (w 0x73413980e316da 0x30e43e583ed1312 0x167c50588030f16 0x9b60f885f70c52))))) (q (q (q (q (w 0x7c41368c030ff9 0xbf44a5880b059a 0x1cdc17b885f05ee 0x1ee45a681f084db) (w 0x2da136c2cd04da 0xb1c42d48c5858a 0x24c1e2813090b7 0x35456a87f88263)) (q (w 0xac462481f11447 0xf0c0498091078a 0x2d1605d8132949b 0x7c2136c26d1499) (w 0x9b4526c7a31582 0x3074405426d8196 0xfe41fd85d70bba 0x30762bc89d6982f))) (q (q (w 0xf0c048826d1689 0x241c15f87a284db 0x13fa5a2c26d03e2 0x30c60f889e593ca) (w 0xb146184b45968a 0x2d160f88b450f72 0x1fe2618cc450565 0xb244f380d513ae)) (q (w 0x202c2fb85810c1e 0x7c4526826d1116 0x9b61dd83c3078a 0xf4c05185fb10d9) (w 0x2d6c30782d705b2 0x2d3430a85b50656 0x1c1c1f68581058a 0x7c45a2878b0f96)))) (q (q (q (w 0x2d0a0f8c26d0f72 0xe04222426d8a86 0x2d0e04f839e949b 0x17dc4058c1f0645) (w 0x17f445344ff89fe 0x7c60f88770968b 0x101a27fc2c509fd 0x16d441a814507a6)) (q (w 0x17ec5a6832b0c2a 0x200c3f485bf0bf2 0x145c2a185470c1e 0x1e2c0e285910b02) (w 0xfb41e283bb13ca 0x18240f887cb0e0e 0x101e16284ff0b9a 0xb644368a950655))) (q (q (w 0xc8c30a83d905ae 0x16fc2fc85fb0a0a 0x1f2c38383ed0c1e 0x1e2c20387ff0af2) (w 0x7c21f6c2c513ca 0xfb43dc840792ae 0x15c62b88a6089ff 0x1afa383c49d134d)) (q (w 0x1dc606380d3111a 0x18343fc849d0eaa 0xa642bc85f71836 0x1ffc1f687b903e2) (w 0x17f457244ff89fe 0x9a409882a68f97 0x1d5416087a30532 0x202c1f687b903e2)))))) (q (q (q (q (q (w 0x7c2098ca2309fe 0xa4c14143ed92be 0x101c3ff44ff83e2 0x166c27f81cd13c2) (w 0x7c414983ed1006 0x9d21f6c6991016 0x4c4403825d18ae 0x1e8c58782b0880f)) (q (w 0x7343c583c5080e 0x33c35f440787da 0x13fe0f88c0b018a 0x200c31f8a211015) (w 0x9dc3fe80db1312 0x315c27f873712e6 0x201c1fc83fb04ba 0x101c1f6878b0262))) (q (q (w 0xac4607822487db 0x7c418e8093078a 0x30421f6c3ed0f46 0x4c440383f907f6) (w 0x1fa606d8280880f 0xf141dd89570b1d 0x6b449b47f983e2 0x255c13487ff1313)) (q (w 0x7c42f888030532 0x31c3aa43ed87da 0x70c30d86bf189e 0xa6460582690ff2) (w 0x1fe6098880703e2 0x13fc39b83ed0ffa 0x1cda1f6c4071016 0x1fe439b440789fe)))) (q (q (q (w 0x308455644ff89fe 0x302c1fb83f917aa 0x2ec35f43f783e2 0xc6c13481c30f0a) (w 0xf1414c8c0b07ee 0x1ff40f880930122 0xc6e1f6861d09fe 0x101a1fbc4091511)) (q (w 0x17b412e87fd12e6 0xc0c60687a30f16 0xb3418d880b1826 0x201c1fc83fb07da) (w 0x1a64405431b8262 0x271a1f6c2cd05aa 0xeb21fcc3f907f6 0xb0c45d43fb86a6))) (q (q (w 0xfb43c54407985e 0xaec190c321064e 0x5f420387550f46 0x201c3dc84ab0eaa) (w 0x32c39b43278262 0xb0c1f6c7550302 0x30bc16683230652 0xb3c19144078f72)) (q (w 0xa3c3b884b089ff 0x1e8c15c84ff0f16 0xf0c1dd8327080e 0xc9e18d87b903e2) (w 0xae4190817d07d9 0x7142c743218f72 0xa3c30d83c384d2 0x201c0f883c50776))))) (q (q (q (q (w 0xeec1e143ed8262 0x7c21e1c1f1078a 0x2174401426d84da 0xc641588b0f04da) (w 0x24c04883c50c3a 0x39c1fc87fc8123 0x6041948109059a 0xf142c780911016)) (q (w 0x15b41dd87b90f16 0x7c41e1829d0e6e 0xfb409888070c36 0x2444aa87a28123) (w 0x1ee419383ed0f16 0x190419040918636 0x2ea42eb87a31016 0x2440988807182e))) (q (q (w 0x128425389e68123 0x128c17340938956 0x4c6409875f0952 0x7c626c83d309b5) (w 0x9b61e584a10261 0xb9e2dc857d1465 0x16aa18cc45f1059 0x2b4105431b8492)) (q (w 0xa403640a7814e 0x10ea014c4ef1322 0x150c01440ad805a 0x25604880948053) (w 0x225a190c0910e9d 0x2444ca43278122 0x18e04880628777 0x22e21e1c091116d)))) (q (q (q (w 0x24418743c58122 0xc4e0488312861f 0x5a1e9c091135d 0x24400a40178122) (w 0x36048800c802b 0x2e121f6c09111e9 0x2445a043f98122 0x12a60488b20880f)) (q (w 0x2f6207fc09101fd 0x24414445b98122 0x55604881548513 0x221234cc091111d) (w 0x2442de46bf8122 0x1cde0488b4a8b7b 0xc62048c0911829 0x11bc26143198836))) (q (q (w 0x2dd4229474f89ba 0x1dc625389f88eab 0xa023c2c2cd13b1 0x1e8e0e6878b859a) (w 0xa023dcc4a50ed5 0x22723fcc03d007e 0xe3422947fd96fe 0xf402084588fff)) (q (w 0x201e00b86c49007 0x174a405c1ed10d5 0x1904434482d89e6 0x5c00686de910b) (w 0x5c1a5488f802a 0xddc44bc3cd002a 0x106c2e948b786f2 0x5400b86e09173)))))))) (q (q (q (q (q (q (q (w 0x108c2e948bb801a 0x129c2508be491eb 0x10a40498130932b 0x269e186828a8263) (w 0x20624d7c4ef0ba5 0x146a4f2c5d90bb6 0x19043fe4a238b16 0x14fc38085368ffb)) (q (w 0x2a2614b8bc68e03 0x2a562ef85e30f25 0x132431f49939326 0x2d0603380949643) (w 0x1b6a0f1c1e31165 0x1b4a003c5a5000e 0x22ce0068015002e 0x1c2a5a5c2d70645))) (q (q (w 0x131431b4b75802a 0x6440c4809496ff 0xa260f482888323 0x1a1a07cc0f9115d) (w 0x5c5ba4687806e 0x2dd625388af801a 0x2e1606480d70d35 0xeb2405c0131015)) (q (w 0x6aa013c027005e 0xa3c0f484f7037a 0x4a655981288357 0x1362559c1ad03fd) (w 0x7b434d4ba982e6 0x2f662f9828704b2 0x2c225d1c5f31745 0x17fc300838507a2)))) (q (q (q (w 0x230c5ac89b909aa 0x26a43884b098976 0x1f52606c0350072 0x28225acc34516b2) (w 0x12ec59f4a0987e2 0x7c424386b2981f 0x5ec5e94c1189b2 0x17cc49688c297a7)) (q (w 0x2d8c223492d83d2 0x7a42f9892d0b82 0x1eba5b1c7bd0976 0x33c34d4c138d6e) (w 0xa4412c8c15818a 0xa442f98ba3182f 0x204a60fc1131837 0x2ad2610c81b18a2))) (q (q (w 0x33c3714c2f8976 0x30d43e14c39818a 0xd441278700988b 0xac412281f2988f) (w 0x69c1584c498516 0xec5a041a78516 0x313e32286189683 0x314601a80390895)) (q (w 0x315e3ae83810ea1 0x2f92624c1a71891 0x12ec2224c59895a 0xd1e1a283470faa) (w 0x136262dcb7b03fd 0x317e4cd8c5d863e 0xa0c5f5c24517d5 0x28941424c618562))))) (q (q (q (q (w 0x124462f4a25850e 0x68460b4c5f84b6 0xb0c3ac4c639606 0x2c0c514828498cb) (w 0x9a40898c650bea 0x318a514c0cb0522 0x318e14882690226 0x318c2fa895d0eb1)) (q (w 0x1e2a514c0cb1452 0x1d7436c88f10342 0x9a406280cf10ca 0x36c25d80cb0522) (w 0x28a425d8ab50f17 0x6841344a29983e 0x2c0c142824b03e6 0x31a61488c6781f6))) (q (q (w 0x31ae06882c30ead 0x31b606580d10ead 0x31ae0658c6b12ba 0x31a660f85f518d1) (w 0x318a514ca2918d5 0x3443b94c638bea 0x31c65ff845c98df 0x318c639c9590f79)) (q (w 0x28a4065874b0926 0x1d82514ca2910fa 0x31d620780cb144e 0x28a46348c77903a) (w 0x1172514ca2912d2 0x1fde20685c10fee 0x14a2634c59b0c59 0x17042e2862b0f46)))) (q (q (q (w 0x34423347a3888a 0x1baa63dcc6318f3 0x31406786d910ca 0x1d7a63ec297111a) (w 0x31f262fc86518be 0x31fe2328c7d8196 0x223406280cf0dc1 0x31fc25d8c81852e)) (q (w 0x318e63d8a2918c6 0x31ee0de81c30dd5 0x1d2c24987f70859 0x1eec1c682cd0196) (w 0x17d42308463050a 0x1fde60f8a29052e 0x103c0658a270e95 0x1ef463c84650f76))) (q (q (w 0x1b8a3fbcc630fee 0x1fda631c1bd0386 0x33c36847f78226 0x21942598bd518ff) (w 0x20541c680cb0ec2 0x3ec23084631142 0x2052641c2970bea 0x207463c846518ea)) (q (w 0x307c51487c51906 0x12dc54e47f78fee 0x307e2428c4e9453 0x96a63ac0930ead) (w 0x17d46334c79858a 0x1d64632895c98cf 0x12ec3c5862e9907 0x319c065851d1906)))))) (q (q (q (q (q (w 0x1e2e635851d0522 0x31ae0f8882f10d9 0x21f424989c10a51 0x2d0408e818b0e96) (w 0x7340f5830b012a 0x14741438a25050a 0x62e07d85f50df6 0x59c0f5cbff08ad)) (q (w 0x1eec1258493062e 0x34458182850e96 0xdfc1c6818b0196 0x1fdc2fa80fb080e) (w 0x59e3c582910a3a 0x3443a58a390f75 0x59c0c5c7bd0196 0x11f415941678f16))) (q (q (w 0x219425d88188497 0xc5e3ae881118ce 0x320c2e984bb1881 0x305c06d80fb09ee) (w 0xa4418b85f317b2 0x31406580cf01a2 0x1204213431782ce 0x1e2e5bd81fc88fb)) (q (w 0xd324e0c14d088d 0x2e8c0628a25819e 0xa442f980fb080e 0x111c06d8c1a9683) (w 0x1dc25ecc40f0976 0x2f6443e47718942 0xc5c3e08b410f7a 0x101a0b3c1670fee)))) (q (q (q (w 0x2e6c3a8431781f6 0x30dc3d144078eba 0x47405580628f47 0xebc1ba889b01ea) (w 0xa5c2a381e30762 0x315c3d140ab80d6 0x150c4c888ac8f47 0x24b24c8c1e90be6)) (q (w 0x24b625d84470b82 0x1d625eccc43088d 0x1fb460bc0cb1272 0xa5c4444c1b901a) (w 0x3106065875c986f 0x1fc420184d50926 0x306c25d8bbb1022 0xe3418b8c37176a))) (q (q (w 0x2ed63fb8167052e 0x1fac43280cb0f45 0x28343ac47a38976 0x20343f684030196) (w 0xa5c5cd87a2941b 0x20444328c408f47 0x283425d87a31777 0x59c5da85f50f47)) (q (w 0xc5c4508a24941b 0x296a18bc29701f6 0x10b426e83d106c6 0x124c3708431032e) (w 0x32c3ac80cf02fa 0x2064406881709c2 0x3143fd87110faa 0x16fc52547fb8722))))) (q (q (q (q (w 0x19940e68a258a4e 0x199625d82970b36 0x292e3fd84bb1776 0x292a5dac59b0a01) (w 0x96418b838f0156 0x1fdc0b38297018a 0xfc1a540ab941a 0xa5c43a81e306ea)) (q (w 0x78e06283af06fa 0x151c3fd84bb18f9 0x17d41c780cf03c6 0x1fdc0b38a0d0156) (w 0x1fb460b881683c7 0x2644068892d101a 0x2d0458180db018a 0xdd614b85f303d2))) (q (q (w 0x22b40de81c30699 0x78c1ba85450642 0x59c3fb80c501a2 0xc86249894e83c7) (w 0xdd62fa806b0f45 0x2aa1c7c88d0dbd 0x2ae0b381e306ea 0x3d404a81ab188d)) (q (w 0xf0c58181630b7a 0x2ac2f98b4103d2 0xec02f806501a2 0x59c14b87f703c6) (w 0xc5c33287bc80bf 0x59c062805f0f82 0x17d40c540ab8fee 0x2d8a055c05f0156)))) (q (q (q (w 0xa5c3fb80ab1682 0x7aa02fc05f02ce 0x12cc63b85f501f6 0x32c3b0849310ca) (w 0x205402f87c50fee 0x2bf202fc0d100be 0x12fc0778675154a 0x98446d8035068a)) (q (w 0x24446148c090a52 0xb543bf40ab83b2 0x72437e416385b6 0x7240e086cc82cf) (w 0x1e3412d87948317 0x2ae16d80aa8357 0x78e2e586210a4d 0x14220f5c2db14dd))) (q (q (w 0x123c359431786c6 0x17fc3008b090d52 0x303c46183f1070a 0x19321bac43d16b2) (w 0x53c0778675154a 0x29b4614825f04c2 0xf0e16d81d91222 0x14ec29a81a10d01)) (q (w 0x26e41ee850a87e3 0x23c41ba450986be 0x16f663c877a86eb 0x1d1a0b3c1c102cd) (w 0x3002332c05f116a 0x10843d1c4b10c8a 0x1d6c62784ef0ba6 0x1d742f8875717f2))))))) (q (q (q (q (q (q (w 0xf0c23187f78ea2 0x199408286e90e9a 0xd401b82728787 0xb6c49a83c28ff7) (w 0x24d43ac43c38cca 0x32c33282db0786 0x5f416d83288787 0x119c1c883750eae)) (q (w 0x199416d83c3087a 0xb6c5a643758196 0x6aa1e1c7470ebe 0x24d416d8795058e) (w 0x32c02f83750786 0xb1e0b98c2a8357 0x1d8c16d82c30649 0x17c0d5874502fa))) (q (q (w 0xc843da41ab8196 0x160c4f943218f76 0x1be43d88b2f0b6a 0x13443da8ad9096e) (w 0xc840bd816d15b2 0x1eec3a584930f6a 0xc842318c728643 0x6ac3dd874b0926)) (q (w 0x7ac3ac41ab8196 0x1d1c37487530e9a 0x6ac23080cb116a 0x121456c41eb80be) (w 0x31143de8c4f0976 0x32c0f5874b0f6a 0x6ae0d5846108ca 0x7ae02f80cb0e8d)))) (q (q (q (w 0x26fc45588df0495 0x12cc2c989ee8497 0x7342e188db0c52 0xc962f8827304ee) (w 0x1b7a1bac23904e9 0xc921e1c1c10392 0xc961c489bf01b6 0xc5a332caa500b1)) (q (w 0xbc1d741b98372 0xdfc294402f86fa 0x1aea18bc0db08aa 0x136421583d1058e) (w 0x313c11c848509aa 0x17042ff860104ea 0xb6c31588db0c5a 0xb6c3fd862d07ea))) (q (q (w 0x17c50d87f686fb 0x1d1421e80ab0eba 0xebe065810503d6 0x92c3a9cbf90ea1) (w 0x180c13b874901b6 0x1d7416d88fd11b6 0x12cc19287528497 0x1d741d7875b0496)) (q (w 0xb6c082843d0156 0x7ac06587450eae 0x12ec1be40ab8356 0x1d340f580ab0eb2) (w 0x1d7a055c0cb0eae 0xb6c06580ab169a 0x9d2055c8b503d6 0x32c3a541eb960a))))) (q (q (q (q (w 0x7644f0424b8156 0x10ac0ea8b6a86fb 0x180413a817b02da 0x136426a85c10bfe) (w 0xebe249862b11b6 0x7646148c09062d 0x1f041928320862f 0x12cc25d87bd062e)) (q (w 0x1be43d887b7075e 0x1eec09a805f0f02 0x313c23d87a28643 0xb3409a8c450566) (w 0x1e0419082e50f32 0x2ac3b3824b00be 0x57c09940ab8356 0xac415a842102bf))) (q (q (w 0x9a40d281a30ba6 0x104c07741ab982a 0x2ce4314424b881e 0x4c60a432193e6) (w 0x166c51241ab8356 0x2ae06880aa864b 0x57e158815f0569 0x2b621d7c41508e9)) (q (w 0xe045bc44758976 0x33c06286fc8f47 0x2ac14e888d0fef 0xfcc316405f80be) (w 0x8e433743f387ea 0x170412586290cf2 0x1b621fac3f3085a 0x2234062842d0926)))) (q (q (q (w 0x21d614e80cf0b92 0x2ea2456c1830651 0xfd413b48f1897e 0x32c43a43f584ea) (w 0x23c445683f490eb 0x9a21fac2db0ff6 0x223406586d90386 0x124c47ec29d018a)) (q (w 0x2ac082887507ea 0x17e055882b00be 0x17e02f87d30155 0x17a055c57d1201) (w 0x101c3ac405f81a2 0x101e2a1851887eb 0x288a43acb4309b5 0x14c421492d89e2))) (q (q (w 0x27860628c7e937f 0x27be06588b50ec1 0x278202fc05f0f8a 0x31fa506c29d111a) (w 0xb3456d4a23972e 0x12dc62e862a944b 0x12dc3154a4b8c02 0x12944574a6d8c02)) (q (w 0x12fc4f94a6f895a 0x123c20084dc95b7 0x2c261af8430960b 0x186460089bb0961) (w 0x221c0f883669683 0x295c00280f30976 0x2d0e5bd810c800b 0x18aa5a6c40104c9)))))) (q (q (q (q (q (w 0x186a56dc62915b6 0x8dc2934b598b1a 0x15fe2bf89f28a4f 0x8e42cb8a4b07dd) (w 0x7e452283230b6a 0x15144ef48f191e2 0x23c439984ef0e4e 0xd7c1ed83550e7a)) (q (w 0x2b6c39d85930e7e 0x170420786291416 0x22b4523842d0862 0x22ba456c6e50e5e) (w 0x1864600847b139a 0xb5439582b30c2e 0x2ef445648f1859a 0x22b602f864511e2))) (q (q (w 0x6a42cc88b50e49 0x103c39d85f50ba6 0x1c2a478c42d081a 0x1662522c1bd0386) (w 0x3cc0844a4b911a 0x12ec2048a350cee 0x60426c84dd13f6 0x22b256dc2df05b6)) (q (w 0x3cc49d4b639656 0xb7c16d8a350cee 0x136425d8a6b13f6 0x2840874b6b8302) (w 0x60452a84dd16d6 0x314a5b5c8ad16c6 0x2de6158861b041e 0x125d4c01d00e9)))) (q (q (q (w 0x29ac54289270092 0x2dda5ddc109021e 0x2eec5bbc765051e 0x2ea45bc816310f6) (w 0x1a8c33b810f09d6 0xb5416d82cd146a 0x124c24282dd05be 0xcac5358487091e)) (q (w 0x2ddc43d4bbb8302 0x43c04c8b7902c6 0x6041958bbb1406 0x2dac24282d5059a) (w 0x2d8c456818114aa 0x2d8e57e84ec915b 0xd025b5c569161d 0x2dde3a680c701a6))) (q (q (w 0x13b45b185c31755 0x12b45ac4b6387e6 0x2de663c874096b3 0x17c4568bbb9656) (w 0x15cc027886c977b 0x28a433d8b0503fe 0xb7416f87e1100a 0x16f463c818114aa)) (q (w 0x17c4568bbd16f2 0x201606980188b7b 0x17d414280db1275 0xac5f74a29851e) (w 0x36c62f88c104d2 0x28a440d8c210976 0x1c7c3ca87ad051e 0xb6c16a8b7918f2))))) (q (q (q (q (w 0x22b42de8bbb059a 0x3f422b45bd80be 0xd45e844578846 0xc7421485bc915b) (w 0x307c47845bd8c3a 0x17c3a087290562 0x6dc00248c1863a 0x280c51a86a30cee)) (q (w 0xb7416d89271276 0x29ac0c08b0705be 0x60452a80058302 0x31e416682db1182) (w 0x1dea16ec61d0b7a 0x2b6a478c795051e 0xc743b7893b983e 0x1dbe0c08a550c3a))) (q (q (w 0x1dbc14787891275 0x60452a82dd11e2 0x27c416d82cd1182 0xc7430e85bd18f2) (w 0xa3c002876485bb 0xb7439581630dea 0xc7402f82d513e2 0x1d7a002c5bd0c3a)) (q (w 0x31c4468163900a 0x26c404842dd8ebe 0x2463a08c4f027a 0x1caa2dec0050d6d) (w 0x1c942cc85bd0122 0x17c63c8005126a 0x14595831d0c3a 0x2460e088c8800b)))) (q (q (q (w 0x16f63f18a530c51 0x257a3b7c13d1361 0x138451948058be6 0x62e0e2818a9183) (w 0x23263a281c30db1 0xd3a478c1b7126d 0x174c13480bd0056 0xd141a485249277)) (q (w 0x576162815c92bf 0xad2514c1bd0031 0x294e2e9815f0902 0x2b6e019803703f9) (w 0x14125bcc05503f9 0x77a5ddc3430692 0x171c2764bbd833a 0x1d7c063816297a3))) (q (q (w 0x54006880682c7 0xad405d815e900f 0x13ea5f7c58f0aca 0x17d448a44fb8ac6) (w 0x126c2c2860c922b 0x303e2f982828b0b 0x305e06780c50031 0x16c260dcafd04ed)) (q (w 0x27cc2d94c1f8ada 0x4cc047883c9843 0x9a406781a3078e 0xa4415880c50ff2) (w 0x292a615c0cb0566 0x91461d4c37851e 0x9b6214826c9877 0x269a22dc5eb08b5)))))))))) (q (q (q (q (q (w 0x17b45bf49a78bde 0x115e2fa845696ff 0x2822621c5ef0ba5 0x13bc2034a098072) (w 0x261e2318986880f 0x9a2144c5f30511 0x7d45634c458522 0x18163028bca958f)) (q (w 0xa7a4d7c5f3135d 0x2645d4429f8692 0xc962ef83248133 0x1e8a4fbc2eb13ed) (w 0x29ac60847a38bca 0x184e2cb86129753 0x31aa190c3f30641 0x16ec52d43f394d6))) (q (q (w 0x261e2a289868b77 0xdf2405c5f31015 0x15cc302437d8bce 0x18162f98a888bcf) (w 0x16ea019c0330131 0x236c13b4099881e 0x7aa0a4c14b0292 0x10c22ddc59f03aa)) (q (w 0x170c13b436186c2 0x221a52dc14314e6 0x175c0024a8986a6 0x2f2e2bc8bf6800b) (w 0x304600680170d35 0xa02061c0c308f9 0x234223ec28f161e 0x2ec1e448d1851e)))) (q (q (q (w 0x9a444687f90056 0xac4159828f08fa 0x3f4015869a88fb 0x17d4134888d0ff2) (w 0x2f1a623c28f11a2 0x20125e3c28f0be6 0x1a2c36e4c53851e 0xe401b852898af)) (q (w 0x28a60e18a2898bb 0x317e06b80c90e15 0x1b7a4dfc04d137d 0x1b62633c0d70192) (w 0x2b45db4c6b81ae 0x31ce0e689e2976f 0x14922dec5e30b79 0x15dc35d4c7989ce))) (q (q (w 0x162c3b54c7d8b12 0x320e2b282b498ff 0x48425f88db1729 0x13dc5db41218c06) (w 0xdac44b4b958ba2 0x2cc2056c0ad0876 0x13cc5c2436b8976 0x151c0e285190b9a)) (q (w 0x76c4bf443b86e2 0x173613a827703ba 0x1e3244bc291125d 0x1439c87a51856) (w 0x2cc616682d505b6 0x321600780090e15 0x24d2643c8c904d1 0x32c39c4b319662))))) (q (q (w 0x2cc4645c7571913 0xb142ae4b31800a 0x98c10a88dc8abb 0x98e2c08614842b) (w 0x2c3a46ec23b0b61 0x6a42e94c8d8ace 0xac42138c8f9342 0x109e5f8812d0c72)) (q (w 0x2744648c0d30d35 0x11fc43949d195e6 0x2cfe2ed8b3e90e7 0x1e7a649c0fd11a1) (w 0xe4c1bf80430756 0x26e441c810d06a6 0x11a43d3840f01ce 0xe4e1fe8429020a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336053757865033852),(2,8523522113),(3,20937592543552548705730212672303054852),(5,14698373267),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,1134996176338190460),(18,382846103252606981),(19,8560226109437932511365),(20,4990044760014843469300282594361490),(23,574473094970082794893888233608),(25,23576857594766550171230217),(43,9740061028098951421956),(44,9740205143287027277828),(45,9740205152083120300036),(47,139650862882934),(48,8560248627436069265541),(49,9076626847212655263888),(54,574464631308560197744541761668),(56,486421747521003537),(58,1582216129874555527191914881269764),(62,66498742336049359281422377),(64,14905536726140376105006),(65,14942214005766452543494),(72,129757943210147),(73,1139539363417989148),(74,95668115996806),(76,140212619938585350100124480939458646032388),(82,8560118005452542083217),(83,8560230603689764896913),(85,827465),(86,70730277996751719241498825),(91,4362567705),(95,117658147291287),(97,117661972979867),(119,10256777031044749778962),(120,35738289135645),(121,10256777044239291965458),(124,1148519072331456665),(127,64986884076261718455615622),(128,819742003801809042),(129,963857191877664914),(136,1040435979809480857),(144,571991241496191005),(148,1360493835177742709519972781489244339184042007),(150,104466155282579),(152,1053963823134769180),(156,15287704142901535907449955908577263622),(159,869295895367360566),(164,4686004453566807531547),(170,797232802361991302),(174,8523849793),(175,981887534513750162),(177,138549337751580),(179,1031424381300129846),(183,8523395679382683590806),(186,22541934731281),(197,125905155538984),(200,869290396399902854),(205,140202900938967),(207,1153061705292898464),(211,9076653871010919243926),(213,74356870848525685209899142),(220,454917444138770437),(231,6778331174),(239,10847144907794660253730),(240,10847144912193109418018),(241,314472437090635898416886333478),(245,4686004479955556556838),(248,6308864032),(249,1035923583082487970),(251,184669027682164758),(253,463901000940683272),(258,70124781916130796891324580),(259,8560081976655388672039),(262,70125113998062017867710609),(266,571991241563529251),(269,16980344942),(272,129205569806511),(288,572022031177711707),(291,328785314934104086),(293,10256772556582583205911),(298,12886352040),(300,135252279746695),(301,69827377668156),(305,8389361724),(306,18444864046566870888793636277804122116),(310,995415928467324956),(313,34088551759894),(317,184668477657915415),(324,69822587350213336656715910),(335,250093812170447533423001124868),(339,140200686084266),(343,38387896044061079367925786),(347,8633932013241286017178),(352,8389091357),(355,15089787968802563301382),(366,1135008272509534236),(368,531457195314110505),(371,7986782249),(375,1582186424452580546205703156662278),(377,90714608574489),(378,2555776747748960717202868393869318),(388,9076640358562769789097),(391,1148522920890466438),(392,79),(393,1148522920622030982),(394,1148519072331473055),(395,549710667369599465110792233001),(396,1031445275377049801),(397,139654017663147),(400,21103887980270949476648556491102617606),(402,69825901346854),(403,869299743993495686),(416,89070240825411),(419,117656267964483),(421,887298196832829572),(422,109412279795844),(423,950348591616016516),(424,1022406185653944452),(432,50583239761925),(434,11953868503918762827780),(435,11953940561512800755716),(436,11953940565911115702276),(437,572004985593061401),(438,1062976521022054601),(441,8707921674611717644457),(442,4353931535042644164655),(445,116561924391109),(446,495452590638030889),(449,179226167279687),(450,179227241021511),(451,179227241136199),(453,14362935495),(454,15436677319),(455,8486331029156361437286),(457,4340896196684501794639435236900889),(461,328801260268757017),(467,74357535088955371766227094),(471,4501428942933745917978),(476,14942340130748496445506),(477,76775866316508947994099862),(478,923326993851793540),(481,1035953819450753126),(482,1148524020670529670),(483,986377388634980484),(484,1058434982672908420),(486,128657491853447),(489,869299743725060230),(496,9445881518899099869371),(502,8523265057397478129798),(503,32039854998548797636984838),(504,609136625549358428175966994597),(505,17614177706074394381919690268141027334),(506,8486466154188283830300),(507,6174253073),(508,869290396399935622),(509,8560226109437932273733),(515,1040457421158686884),(524,14647120165776485146642),(530,135255098613907),(531,633902378211877104504580563101),(541,1031441426146467974),(554,999917878962077846),(555,999917878961954963),(557,1153061708111863998),(570,69825163092041),(574,855786745819898006),(577,8191345281055680061597),(596,9445602261084029558918),(609,12913288357382577635358),(612,122610177982622),(613,139652943790238),(629,2150158272886700134573121592303632),(630,19607695129203419520865495694713159684),(637,1067479570826682530),(639,35738154917943),(640,901221),(641,18112780188794347210051783637847818244),(644,454911396825112612),(659,4353927053985890951215),(668,1071984270166769830),(670,8781690628810659405990),(682,1062976521022021796),(683,486444291267928132),(686,138550947881021),(696,172884214057994748527611570878322070126598),(703,2576175538225296778784306335186950),(706,563017030409297997),(716,10872922136),(720,4686022498755132506159),(722,13503584176538450182190),(723,1148547113166889158),(724,131407344877742),(725,139654017663150),(732,77378373754333814680952966),(733,4686004453566807662633),(734,4990047236500343923828955613192247),(742,19608202219155280939571775580621897732),(755,58830785101883),(770,1040432130579177622),(773,1031448570488660053),(776,8389353532),(777,314470321691785476804247232518),(790,69826371108926),(791,531476438915391510),(804,207996898847158477818741964804),(805,14352044320389790793794),(806,14499438098204019703812),(807,3691323427),(808,1825580282690812405835944039596036),(809,14647012050793696116740),(810,14794766178158820032578),(811,14610172612439680614406),(812,15089733908562725355524),(813,15089787958356128956422),(816,3252489),(817,3350793),(818,79791760610380616759902217),(819,3219725),(820,14351918195407746891782),(821,14462598659850004201478),(822,1416263397510015110795787462775658622694244356),(823,14794640053176776130566),(824,3187039),(825,160631556160955848766570368327061680029702),(827,3252503),(829,314469414296381435137719779334),(830,9076766462650938220691),(832,1076460377775333538),(833,1582186419313723367543556622385158),(835,252563344060155608334577418256),(837,3350823),(838,3219755),(840,3219773),(842,3350845),(844,869292046204256390),(845,1107974578573983876),(846,89070240825351),(848,3219781),(849,3252549),(850,3285317),(851,3318085),(853,3252551),(854,3285319),(856,2190762707686528517534346698260484),(857,14499618272979467206722),(858,14610298737421724516418),(859,4362584123),(860,3187055),(861,15053020595190753755202),(862,3286111874179291240596150509764612),(863,69823399088026170202333318),(866,900808995714924616),(870,756693807639068712),(872,1144003375592931454),(873,1026909785281298532),(876,729668911339962396),(879,1035916984536039526),(880,963859390498111574),(881,864780198695960640),(885,954852191243370580),(891,837765198806908986),(894,819744202422255670),(896,74357719596934553090203814),(899,69827377668125),(901,729666712316706840),(903,423386199433338905),(920,12550676639),(922,4362313753),(923,77378373740823015798841478),(935,105785658223675876562960414),(937,7379400246556732235804),(938,4990007617582793537179848369430674),(949,1053962173800874068),(951,1058467421017628829),(952,9335106465120168443968),(962,1148553160882380863),(965,51679798280209),(974,837758600931737658),(977,463922444504735782),(985,121510733242538),(988,76473192162263870943240276),(996,4501537034272000925731),(997,8389304379),(998,140200283398314),(999,135255702675666),(1001,116559575195732),(1003,67103352950441143751065734),(1005,12949965645805820968966),(1007,59380406231075),(1009,69822948237350),(1011,97318457376927),(1012,855785096552431639),(1019,100066431017014),(1020,104465954168967),(1021,4161200135),(1022,9408978994412817670278),(1023,74357424408491479600349384),(1025,1108004270019068039),(1026,1040435979876753577),(1027,1053962173263970376),(1028,50583642046495),(1029,8523359633541422145688),(1045,105564458917952),(1046,135255299866787),(1047,50033617797149),(1048,5167644701),(1049,423386197889835030),(1050,56631425949743),(1051,4353823461296977666073),(1052,391858252256043033),(1053,495452588020785193),(1054,6420237143906712600708),(1055,2150158270771006118228631549427716),(1056,77077212341178725563400278),(1057,1582191373794258791636246970105860),(1058,1053968771944571045),(1059,8412670153102609055896),(1060,125355601207443),(1061,13221142610),(1062,68725785231389),(1063,495452587550883862),(1064,193140408490553001469529890820),(1065,9076798002144061595846),(1066,4353927053985890885673),(1067,827472),(1068,139104060350621),(1069,68723839049753),(1070,8523710567),(1071,100065961246871),(1072,9076870067985375895718),(1073,51683221053469),(1074,51682751291421),(1075,9076770979996407218326),(1076,140754468642973),(1077,74356833941526189823950994),(1078,2150158270771006118235229424582662),(1079,3984960640165334990854),(1080,4686022498754260066359),(1081,122606016749714),(1082,423382350337441809),(1083,101715093749800),(1084,954858789118541908),(1085,102265050898493),(1086,105563384610880),(1087,6778552361),(1088,27204003916433218269806615),(1089,5704810525),(1090,1148557007496159389),(1091,5839167556),(1092,15369437353),(1093,140200686084250),(1094,12349415587),(1095,1053968771273293926),(1096,1024080),(1097,7121271975400382447766),(1098,262469585527588075253608267780),(1099,118210252169369),(1100,3763523139640452431888),(1101,574469467638996418572978274436),(1102,1153061708312879287),(1103,1148557009173881015),(1104,9076626847213192241302),(1105,8560320698775009566884),(1106,12953395364),(1107,68727664844860),(1108,69827377799233),(1109,8523368657784919367830),(1110,212949262803023434589264822288),(1111,1053962173263577112),(1112,4362338333),(1113,1053967671761666148),(1114,532509),(1115,1053968221517553861),(1116,135255098581205),(1117,1053962173935091798),(1118,90067187431812788232929292),(1119,68726255484993),(1120,59380540940329),(1121,69827176357950),(1122,8389140505),(1123,8389304388),(1124,6088155213235491242012),(1125,1134990673343651864),(1126,802215371997000541179077722137),(1127,140204713017537),(1128,968378385771602070),(1129,69826236964944),(1130,8707908163813708046537),(1131,102816619421853),(1132,69822948237334),(1133,69825297104947),(1134,7248273455),(1135,17047478427),(1136,61030076817476),(1137,35738288791561),(1138,69827377856572),(1139,9408947493956786569403),(1140,30239724216328),(1141,884753),(1142,1744450650320982405170890815881220),(1143,59380540940324),(1144,6913040425),(1145,1076457628526428294),(1146,135255098581139),(1147,8560320698775009304709),(1148,100063477383175),(1149,1040457422299799716),(1150,11342651420),(1151,1004400035360940166),(1152,884809),(1153,12953354393),(1154,14832353435),(1155,106115422937242),(1156,56628540153892),(1157,563009333827698724),(1158,64874877435911),(1159,69823915520289693616095396),(1160,463904850171019305),(1161,1040457422434017446),(1162,968375087236694169),(1163,40136872370201),(1164,67627213692964),(1165,8560320698774203957381),(1166,40134926082070),(1167,2751668229),(1168,9076653869361651851427),(1169,8707903660214080315556),(1170,17047535735),(1171,40134926139417),(1172,97926681079912863791128601),(1173,40134926114841),(1174,1139539913710534820),(1175,968378385838825625),(1176,55531511914569),(1177,55531042013220),(1178,4362584093),(1179,6913040420),(1180,55531042054173),(1181,1108009765496438918),(1182,62870636594530327214759972),(1183,11207516196),(1184,486444290798067748),(1185,52233043648534),(1186,7969961829224420925593),(1187,486445391383535689),(1188,292768064599203865),(1189,17047142519),(1190,968375087236694163),(1191,6174613536),(1192,463906499706937385),(1193,40134926172185),(1194,4362559543),(1195,15369511081),(1196,6174728277),(1197,1144031961552748629),(1198,4362567709),(1199,64878568857667),(1200,752166013118111794),(1201,12282306724),(1202,77378373754328317055729808),(1203,139652271947804),(1204,139648245416020),(1205,69825901404230),(1206,47832447057945),(1207,47832447033369),(1208,50582903824409),(1209,391847256133091353),(1210,74356833941526190025367704),(1211,11208302633),(1212,9076766473646993752159),(1213,4899504136),(1214,40136738152473),(1215,1582191373794443236556237485244420),(1216,8255144021),(1217,8389304402),(1218,255045572327589054522597621764),(1219,8523364146487770816665),(1220,11073806437),(1221,40136872370193),(1222,16980344941),(1223,68727664508957),(1224,69823915515782244624121992),(1225,139653413257335),(1226,9372085528807870210174),(1227,140203236409507),(1228,47832447000584),(1229,572025880072405054),(1230,64877293658182),(1231,70125113957525223174881425),(1232,16040419490),(1233,124259244064951),(1234,74356907868128911550578713),(1235,1148520721598955670),(1236,531472590490353686),(1237,67626139820100),(1238,65289927187904618030112904),(1239,127008962658487),(1240,129205166956698),(1241,9076793500193768792262),(1242,1076430138118160446),(1243,1076465322825826422),(1245,121510733267131),(1246,2555776748051376657561661292544006),(1247,1582208708279871308746537518120969),(1248,4353854987594686259231),(1249,69824827531334),(1250,8781690636508180562086),(1251,1148548761763111102),(1252,7969885235041178214486),(1253,35666780080896418026954821),(1254,130307900031163),(1255,69827377856604),(1256,609123929282291015432364539932),(1257,9445881518899032973502),(1258,1031417784297619619),(1259,68727664902229),(1260,1148553160883159135),(1261,119988322814690196422017030),(1262,1582191373794258791633498526580740),(1263,8781695141208057897161),(1264,139648849617022),(1265,69825901404198),(1266,15436791927),(1267,1053962173263609884),(1268,1053962173263855674),(1269,2576059158259343650326785458044932),(1270,1941584),(1271,139648245416001),(1272,1507365),(1273,314470320990737138909272211462),(1274,55531042054180),(1275,571987392601645097),(1276,1053962173263904832),(1277,6174711827),(1278,382836206641291283),(1279,463903199762612259),(1280,1582191373794443268086383283216388),(1281,2751668241),(1282,314468810017930061360973086726),(1283,531481387657117734),(1284,3763460089245669244944),(1285,69827176489022),(1286,139649319379070),(1287,109406776270916),(1288,9076843046387610943561),(1289,12348366886),(1290,314468810017952583208743059462),(1291,15053020596840490975298),(1292,131407344877745),(1293,76775312972733532064891048),(1294,76775866397583089350754502),(1295,9335106465120168362038),(1296,69825901084731),(1297,9371977414924458672254),(1298,9076626847206077702180),(1299,5704925213),(1300,1135000025904070780),(1301,1053962173263822902),(1302,9076761955752708718744),(1303,131407546204334),(1304,9076626847204601176072),(1305,59380406698025),(1306,119688341966159519812812806),(1307,204807),(1308,5839167517),(1309,1035945568885186589),(1310,139103993372892),(1311,609138438975003806781824901156),(1312,572022027821768727),(1313,8523702373),(1314,761199056936648728),(1315,745557),(1316,7181475876),(1317,101166412439576),(1318,4353895523839958990921),(1319,1053962173263708200),(1320,14610312254268725903426),(1321,9076816000596632109202),(1322,2147688455),(1323,16617074145268167293809603641629261828),(1324,118780688424810906686865444),(1325,4686004453566807547935),(1326,6174711875),(1327,973051399391569989443606691846),(1328,21103969149527676949783973099494047750),(1329,69826907693103),(1330,118479416146543790589607942),(1331,2751750152),(1332,69826907693087),(1333,647200),(1334,69826907955262),(1335,9335106465116410019864),(1336,1062975419295498403),(1337,572024230804463647),(1338,69825095966746),(1339,6376087637),(1340,98531808194118316653608998),(1341,35738154917935),(1342,663568504858268760607637602320),(1343,696387),(1344,105011884277863),(1345,37935902826501),(1346,7181475881),(1347,35667370426252420820164631),(1348,13221158997),(1349,4362559513),(1350,118779396932022974044848134),(1351,17248551039),(1352,5704925261),(1353,17248018497),(1354,126456052047991),(1355,6308929613),(1356,5302132761),(1357,531481385576480803),(1358,51683154108448),(1359,819722210310119483),(1360,8523358267),(1361,4362559517),(1362,2751774725),(1363,68727664771149),(1364,4228112409),(1365,102265454305338),(1366,12953510052),(1367,12953509925),(1368,4371118935315709706604519169612856371684884484),(1369,11073298440),(1370,51682885672982),(1371,61026049794084),(1372,531457195313979417),(1373,954869234881167414),(1374,1148553157863202982),(1375,140200686051494),(1376,1024059),(1377,572024230805069886),(1378,30238650343432),(1379,8117522257818525302825),(1380,4686022498755333808183),(1381,55531041792005),(1382,1071984270166646947),(1383,68726725247061),(1384,8389492821),(1385,68726725189692),(1386,1024085),(1387,8389492795),(1388,6308986953),(1389,335879),(1390,4353895519990527082518),(1391,59380809375812),(1392,10872922196),(1393,6174269463),(1394,8389607509),(1395,8389304380),(1396,126454709665820),(1397,68727664713788),(1398,572013781484757033),(1399,69824827318327),(1400,900808995714433052),(1401,819744202421616668),(1402,68726255534121),(1403,69827176546391),(1404,391847256132993049),(1405,9777152703221035737092),(1406,14499438109751106387972),(1407,56631627276329),(1408,9076761955202013356184),(1409,1107986124788408470),(1410,5704884256),(1411,22542136057861),(1412,55531511914573),(1413,4685950428514630565959),(1414,7822288782596716560530),(1415,15704875175),(1416,215510050996295),(1417,212947450041573385342862540804),(1418,255041340828938943801141018628),(1419,35738289143839),(1420,35738154885151),(1421,9076838541686392299686),(1422,9335119980317432561722),(1423,1946361878),(1424,77078097870493447431372958),(1425,17115798315010545161176011238201753604),(1426,9445602261633785372817),(1427,69826371051603),(1428,77380661402825826055708865),(1429,4362584089),(1430,140754468692181),(1431,901193),(1432,116556755902488),(1433,572022031244836955),(1434,135255702692050),(1435,454907547997511750),(1436,2576170576490284032236265043787782),(1437,2576121058888712617034066245582854),(1438,990910679707459780),(1439,51682885673030),(1440,9445872493005999923356),(1441,423355958836772881),(1442,68726255222843),(1443,74356907868128918665347224),(1444,6308831264),(1445,35738154885167),(1446,18444864058946271281647439026795364356),(1447,68726725304412),(1448,463918595744276488),(1449,74357092340076004971380761),(1450,68725785206809),(1451,69826236964937),(1452,139103590523037),(1453,8389484604),(1454,563009333827960900),(1455,262472003526792244405626601478),(1456,563009333827764284),(1457,172883049847567121978828571681345585070084),(1458,8117553765421515694142),(1459,4362567697),(1460,18445249447015289697669823434693066756),(1461,15235113127),(1462,1582191373794627758048966672064521),(1463,68725785665568),(1464,3800421132487614578713),(1465,1044961022799544357),(1466,76473192162267170082062360),(1467,10872184860),(1468,40134926188569),(1469,6308372489),(1470,11953940565911115702281),(1471,1153061708313092311),(1472,7247896585),(1473,69823915659915026832359586),(1474,135254225731718),(1475,4353845982594790400069),(1476,69825095925789),(1477,69825095532573),(1478,59380406312996),(1479,59380406591556),(1480,68726658211900),(1481,69518842829886841382387753),(1482,8523418200130002264198),(1483,15369437347),(1484,40136872239121),(1485,69825901289545),(1486,9076667383459068715158),(1487,69827377463325),(1488,68725315903517),(1489,1040432681274597526),(1490,74357719596934553291792550),(1491,40136536825881),(1492,14499618275178960142368),(1493,970583378695867764992932708358),(1494,68726389776420),(1495,130303806234786),(1496,9445602263284059660464),(1497,7010591510957521068184),(1498,8523669605),(1499,8117540287063797284998),(1500,69825901060151),(1501,7248584771),(1502,10847144907794861588519),(1503,828762398336139292),(1504,125355198021660),(1505,129207449059484),(1506,1144007225158811774),(1507,127005875314838),(1508,5172623587369781955030344277614759),(1509,68726255427657),(1510,9445881518900173562039),(1511,572025880072536158),(1512,19608121089516866332890074843814428676),(1513,51681945690129),(1514,999917328065290387),(1515,9076870068535265927331),(1516,4686004476109413605398),(1517,69827377799260),(1518,140754468823269),(1519,77380661407333823528026270),(1520,9076667381809868628134),(1521,1040457421293019305),(1522,1144042962843959422),(1523,14832623771),(1524,4899520580),(1525,126455314186407),(1526,119686534126690752073547782),(1527,8744783631513827106972),(1528,120409275457693),(1529,22541666271249),(1530,572024230804963375),(1531,59380406591561),(1532,55531042054185),(1533,55531041751045),(1534,563009333827960873),(1535,14160724053),(1536,17181941965),(1537,69827377684542),(1538,12027736550504518721553),(1539,139654017663153),(1540,54429986775078),(1541,12953395363),(1542,117655663714311),(1543,1040435979876753574),(1544,9076852046438362923142),(1545,1144016568389738558),(1546,135250803105926),(1547,138549337989244),(1548,531454995149824019),(1549,973056536625236998775969464324),(1550,68727664844885),(1551,1941614),(1552,314463973761249280631913971718),(1553,33249371154506182163677190),(1554,35667112149311342629928983),(1555,1053948428227485850),(1556,463904850170945558),(1557,104466155495577),(1558,12818325564),(1559,69824827531286),(1560,1157531219656999066),(1561,69825901289531),(1562,8523849757),(1563,100616656625688),(1564,105563989155904),(1565,100067035119783),(1566,14647039066893768007684),(1567,727941387860523880917416353831),(1568,126454105686044),(1569,140202900865207),(1570,12282265753),(1571,118210252169385),(1572,74357424264360346458062998),(1573,16979435613),(1574,51683220758553),(1575,139654957072576),(1576,64877494984711),(1577,127006345191593),(1578,14831771733),(1579,3006759),(1580,76776124651994073097543806),(1581,51679798263825),(1582,64878099054599),(1583,117108861239320),(1584,74357424264360346525294760),(1585,864784048261840960),(1586,963856087936147517),(1587,126458132709478),(1588,69825901346878),(1589,959355791541944348),(1590,10268344348),(1591,92369245077544),(1592,74357129229051202888237141),(1593,91817744588901),(1594,9335106465116342353948),(1595,1144031963364966485),(1596,531485236350738502),(1597,954856040809250900),(1598,15053106174029839581250),(1599,76473302878760409291653204),(1600,963870936913879126),(1601,130307900006554),(1602,89070643503128),(1603,6789131488036454203420),(1604,116558769324056),(1605,116553869918232),(1606,16040419495),(1607,135255970955435),(1608,1107974579312279686),(1609,968378385771602067)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2482383,get4 s2482383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2482383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ad21d5c5810b61 0x29524dcc14d02a2 0x74c4ff4c958302 0x5460849ff835e) (w 0x30044e984b0992f 0x10442164c998bda 0xf361e68c969937 0x325e2b382490b51)) (q (w 0x323a64ec1a90449 0x323e15982b10186 0x2ea264fc5610799 0x327c30b4ca196be) (w 0x18644e98c9f9802 0x8421749d38c72 0x15544104ca3821e 0x26842d485010346))) (q (q (w 0x164c15885670492 0x1fcc2d8856d0aba 0x17b431c8593165e 0x329616688c51036) (w 0x2da651cca30c99 0xc743234ca5994a 0x1f6c2614ca5994a 0x23144b687948fb7)) (q (w 0xa2c5b58c42994f 0xac415980bf0186 0x414653855d0bde 0x10f418f82cd0852) (w 0x8b22aecca5016e 0x424019897f0376 0x21bc40f4b6b821e 0x6cc5b54ca58fb2)))) (q (q (q (w 0x2eec5d484e30a0e 0x174c226853f194a 0x12cc26c848703e2 0x234648444d8cd6) (w 0x43a5b5c1a9044a 0x2c3c5b5844d16f6 0x15b44e683cd16b2 0x12cc26c84850c36)) (q (w 0x2fc409681350c7e 0x328a226c2b1041e 0x103404b866b14fe 0x440cb8997012a) (w 0x159c12485a91342 0x47c4fe844d0493 0x132415882b30256 0x2a644fe82490c7e))) (q (q (w 0xc7c16b82d9192a 0x47c05b8bf10562 0x157416682b30256 0x2aa446e82f48493) (w 0x87c4c68095012e 0xac409a8af3027a 0x1bcc16682b30256 0x924226c6f10f12)) (q (w 0x14166855d025a 0xf345ac87a88f13 0x13ac00f85511492 0x23763d0879b12fe) (w 0x23ac0228b690b65 0x13cc3d440458812 0x237400f8a490336 0x37c022897f09d6))))) (q (q (q (q (w 0x4240878a47032e 0x1bd43d0879b1556 0x1372022c77f160a 0x1e6e20488eb1896) (w 0x291c42884c31691 0xb6402248dd821e 0x1e243d3877f05ae 0x11605b855d063e)) (q (w 0x4f4523898d10dd 0x1e3c40c82b305b2 0x17ac38887d50f4e 0xb342ae80450bda) (w 0x42406d81a6808b 0x17bc135813513a2 0x114002831f025a 0x2c8209ec2cd016e))) (q (q (w 0x89c0fc4789991e 0x8ec11b89d18b62 0x1e6c53fcaa905ea 0x1e8437a8c470eca) (w 0x114135813d0f4e 0xb3405b855d063e 0x11605b82b9000a 0x2ec46e801b01b1)) (q (w 0x196c3678429020a 0x1e6c32b89db14aa 0x1d3416b82d913fa 0x47c00282c30e8e) (w 0xacc188831f14aa 0x2dc2ae82cd008a 0x21943cd87da8037 0x1dfc16b82d9148e)))) (q (q (q (w 0x6c3a487a10dea 0x1405b855d063e 0xb3c3a3401b808a 0x11405b801b0576) (w 0x4f62068a268037 0x1ba4535826b14fd 0x1e6c1668c470e8a 0x2dc18f855d000a)) (q (w 0x6c05b80450586 0x2dc63280b70572 0x164c4ec401b808a 0x1b3e2d984db008b) (w 0xe4a37acbf10f11 0x92438786cf099a 0x2dc21e831f059a 0x4ac37a42498036))) (q (q (w 0x9243bf43938566 0x186a124c0b70572 0x8ec2d8856d18aa 0x30344dc879b05ea) (w 0x10f42ed831f14d6 0xe4c12482b904d6 0x14166843d0852 0x92605b855d0036)) (q (w 0xb34096896d0899 0xc7c00d855d000a 0xbd612485ef016e 0xc7c17a896d0efd) (w 0x9242f780b70036 0x1e6c650866a85eb 0x2a7c2e5879309ce 0xaa415282d1059e)))))) (q (q (q (q (q (w 0x9242f785eb05ea 0x26e46068a6b160a 0x103c21e831f0bb6 0x92605b855d0036) (w 0x892152c96d0e8d 0x310c0d382450ad2 0x30c15285ef134e 0x1d2415982b1017e)) (q (w 0x289c21e8429020a 0xae4166831f081e 0x6e00d80b70492 0x300430b89cd17c9) (w 0x9161598b41025e 0xb341228a8b0f5d 0x6c46288290852 0x6c3224245800a))) (q (q (w 0x9a200dc245063a 0xfea122c0c7178a 0x28a413442498086 0xaa61868282854b) (w 0xb3e028804b0b99 0xbd61738bd11465 0x2ba1c9c48f1611 0xb3c08743fb87fa)) (q (w 0x11741d3838c859f 0x113623587fe874f 0x9262188249021d 0xca2247c40d0ba5) (w 0x11f200dc1810036 0x2fe1598c47017e 0x11f606980c70da1 0x28f45f8812d1821)))) (q (q (q (w 0x15762f7830d16b2 0xd141a18be90f8d 0x17364bc8b488ad3 0xa0a37acc8d0561) (w 0xe042944789851a 0x64402f479b8bb6 0x1e9e0d082828f43 0x242a3edc2bf1689)) (q (w 0xd3a3ffc1b70b0e 0x282246ec1c90382 0x25b6223844501da 0x54a4dcc0c918c5) (w 0x1304174816b01ba 0x1ae432586690b4a 0x19241b281230d3e 0x16c42ad850b07a2))) (q (q (w 0x8ac119821100e6 0x23bc4a985b500e2 0x1be43db87b101bb 0xaf42be87670e5a) (w 0xaf42be80dc8423 0x1efc214821081bb 0x32437181970382 0x26e406a874b0056)) (q (w 0x242a108c1ad01a2 0x8ae2be874b0592 0x13061df83cb0b1d 0x8ac3e1861b02be) (w 0x1efc06a82110f32 0x1b8c0d681c10346 0x57a108c02b0192 0x3743cc422b8f66))))) (q (q (q (q (w 0x68c3df82110456 0x1d2c3b381970382 0x3544dc872d0dc6 0x1edc3d880d10192) (w 0xac0d684290df2 0x8ae11182b08423 0x141a3d9c58d115d 0x31e23dbc42d0b8a)) (q (w 0x354392490b8b2a 0x27662508b749373 0xba4156814b0c55 0xaa62f782a88297) (w 0x317a514c0050e71 0x12ec2254a6b972e 0x22e62f888b894ff 0x18e254ccae10ead))) (q (q (w 0x183254fc2b1192e 0x18522bac5f90aea 0xaca555c5810592 0x18842e54af38176) (w 0x5445f98a089613 0x9e44b981d903aa 0x39c20784490e1e 0x2b263018ac892e7)) (q (w 0x14aa590c05303f9 0x2f625a0c59d03ae 0x1a9c3444b458bc2 0x2b25b4c1e106ca) (w 0x3ba056c5d109f2 0x13e613c8275029a 0xffc326804d0739 0x1364c5886d0cd6)))) (q (q (q (w 0x225a5b5c4991555 0x3dc22c4b758606 0x6d441f40f78846 0x13bc4914ba9835e) (w 0x1ac2a282089247 0x2f465a78506978b 0x9e411d80eb0099 0x171c27484e71812)) (q (w 0x1e6c4ce852b097a 0x176c0ec83810f46 0x1e6e0d081ca809b 0x1b5a3d1c04f03fd) (w 0x89c4a94bd9987a 0x30462c087c297e7 0x1f0c06a8ad10f75 0x101426a4c119822))) (q (q (w 0x311e26985b49887 0x2042625c5810c2a 0x33c36f4c5581aa 0x31e61868c2a98cb) (w 0x323606781bd0dbd 0x482647c56d0a15 0xf0c40f412185d2 0x22d43ae42e98ffe)) (q (w 0x1d723ffc81101aa 0x6c3ff4c9181aa 0x22c43ae47ff8e7e 0x323413448b18196) (w 0x22c2650c291192b 0x1ffc065875d02fa 0x3241c7417d8f82 0x161c5b0438f81ae))))))) (q (q (q (q (q (q (w 0x32341e1879a8f83 0xa1c0628269019e 0x5f414685f501f6 0x9a40d285d28f37) (w 0x5f420d85f5051a 0x1ffe06b80c90dbe 0x18a45398a7713e5 0x180c1af81090c56)) (q (w 0x249404b80db1266 0xc0c1e98287104e 0x1e9c0d0881f059a 0x1c641348b97035a) (w 0x5f414687dd0e36 0x1cfc3ff88110bea 0x167c09c48b18f36 0x1f7438c82150c52))) (q (q (w 0x209c30189251002 0x25c0b48493057a 0x2bc037813a8273 0x113422b8bd5074a) (w 0x124c0bc862b0966 0x108c39f88110bea 0xaf409c8925104e 0x7cc30186990402)) (q (w 0xc0c1e982ff104e 0x19f44a682cd0602 0xa3438d802b0dbe 0x1ffc40885f502fa) (w 0x2ab44588ae90f36 0x1e9c36f406f82fa 0xbdc134867d0056 0x5f4146806f0f56)))) (q (q (q (w 0x2e843ae406f8bea 0xba406480c71022 0x207a09cc06f1032 0x4ee0be89570b0e) (w 0x183c09d81390ef1 0x5f209cc5fd057e 0x204209cc139155a 0x32c068875d1472)) (q (w 0x224a09dc06f1032 0x2c3436f83f90342 0xa34134802b0e36 0x28ec574420182fa) (w 0x36c1008013042b 0x121403e81690212 0x1bc40c877912b2 0x4ec39f81390546))) (q (q (w 0x302c10a42019022 0x5f403788110402 0x29a45fa83f28403 0x5d454284bb02f2) (w 0x1b7c40f81bd0ef2 0x354064875d0786 0x1c6409d873f0402 0x1bc4f288190fba)) (q (w 0x209c30182690056 0xa34412871b0ffa 0x2eca037c13902fa 0xacc15880bf17d6) (w 0xac36f41399856 0xa0413480b90346 0xbdc158828d17d6 0x4ee03787ab02fa))))) (q (q (q (q (w 0xa045d980f51941 0x1eac48382f7051a 0x80609d817d00de 0x9a40e180bb1079) (w 0x8040f38215851a 0x1c6c48382b10276 0x5f403787ab05ee 0x4ee11e822480df)) (q (w 0x20043ee871901b9 0x806249897081bb 0x31c1e18857103d 0xba6100875d04d2) (w 0x297c52c848713f5 0x1714272859f1756 0x15f428385b10b7e 0x31c0d683c3103e))) (q (q (w 0x1f7438c875d04d2 0xe9603787931002 0x214446681b103f1 0xbac13886a10c9a) (w 0x38c4f9862914ca 0x291c08781090042 0x5e444189fb1302 0x102420083a50926)) (q (w 0x1f7438c82e90806 0xba603787931002 0x28141d2c16d09b1 0x1f7438c8a4310da) (w 0xfce20084091002 0x2812226cb9718c9 0x135426e857b02f6 0x1c641f98a430b6a)))) (q (q (q (w 0x167c28043f38fba 0x124c52383f288af 0x207c22b8c4107e7 0xba439f80c5089a) (w 0x1bc32088271326 0x15e45fe87788f37 0x1eac159812b0d32 0x1c6c2488c1d0bfa)) (q (w 0x1e6c41288110eba 0x1ffe408833b066e 0x1ffc41ec49d1555 0x204419d879b104a) (w 0x1e6c41e88248fff 0x9a406383c29127 0x224c458c81f0eba 0x1ffe19d88110ffe))) (q (q (w 0x1cfc15880dd0f55 0x3440d681a30eba 0x2e5c13480d5103e 0xe3c3bc8c67032e) (w 0x1ffe3ff80dd8852 0x1ffc0c68a270eb9 0x3744088819081e 0x264e2f6863892e3)) (q (w 0x90c4c983f3104d 0x8d44b888930672 0x1c6c0c8818d0eba 0xfce3ff80dd1022) (w 0x1e6c412849117a1 0x1c3a4b8c0dd1022 0x264c31e88190966 0x2a541744a43904e)))))) (q (q (q (q (q (w 0x2a412b82431486 0x1ffc2be89710672 0x1cfc0db80dd1022 0x1de4037879307e6) (w 0x25c616488e48487 0x31c04780890325 0x1ffc0e181bd0dbe 0x290e13483f30486)) (q (w 0x290c1fc88930eb9 0x20443ff871b0672 0xba4413489381ba 0x2b3c41286191932) (w 0x1bc3c985dd1476 0x124c1f9873f0afa 0x16e43ae80dd1022 0x1c6c3ff8893066a))) (q (q (w 0xbac2d042438486 0x19c4334864b0986 0x841e883670d3e 0x8041cb80a101c6) (w 0x220c523898109b2 0x124c2ee810f0212 0x1c6451d843d05d3 0x1bc3c988010fba)) (q (w 0x37440887ff02d2 0x113206ec2431162 0x37439f8335818a 0x207a06ec243103e) (w 0x27ec41f4243866a 0x2b2c3ae835f0926 0x65c0658a471266 0x6dc54280cf0dbe)))) (q (q (q (w 0x204440087dd0e32 0x32543bc824301a2 0x209a121c73f018a 0x17f42fb87ab05fa) (w 0x7442ba883e866b 0x9d440087dd0e32 0xd9e2ee82cd0b92 0x1a431983a70415)) (q (w 0x17b41e28699164a 0x1de45ed8827060e 0x1fc406d81cd06ce 0xd641b1827704ea) (w 0x10342e4841106be 0x256421684311032 0x17744fd82cd0e36 0x1e4c41e875d01ba))) (q (q (w 0x183a034c49100de 0x3242105c587066a 0x1a4408820b0592 0x6dc3db406981ba) (w 0x24146418c268417 0x163a17dc26905f6 0x209430b8c0109fa 0x2c1c17a436780d2)) (q (w 0x13741c784090ef2 0x1f7409a81790962 0x1bc3c984851002 0x6b43db8810871f) (w 0xe3c3ae82690956 0x30042b683670796 0x209406e82cd0c2e 0xd9e242824300d2))))) (q (q (q (q (w 0x10241c7c9f30a01 0x20c426e8b8b097e 0x20421cbc17909b2 0xe5c3ae84ab0f36) (w 0x12141b38641104e 0x1a441287dd0e32 0x12dc33d43678486 0x115c2df80e30c56)) (q (w 0x15f45c6850704ee 0x1f7438c8641104e 0x177406e82cd1002 0x90c412806f0f26) (w 0x18640348269035a 0x1a61b38069104a 0x207a06ec91f05e9 0x280217ac06912ae))) (q (q (w 0x7e40ea884302d6 0xf0c058864f123e 0x5d440087dd035a 0x1de4134806f0f26) (w 0x22c440f824305ea 0x5ac084406980d2 0x48c4fe416b81c6 0x48e17086570ca6)) (q (w 0x177417087df1401 0x10240914175960e 0x128432784dd1022 0x1f7438c858b111e) (w 0x177455c84851002 0x207a091c179160e 0x20043ee812302ea 0xba2091c1790ada)))) (q (q (q (w 0x223c250881112de 0x1f7438c881f0b16 0x163a0bac1791002 0x5d427e82439786) (w 0x186430b8c010eba 0x1bc3c9829b0e7e 0x12845f742f580d2 0x13f409187ab05ea)) (q (w 0xa643bc875d02ea 0x1cfc30c86171802 0x1bc3c980690536 0x1b5c5d585a48247) (w 0x16c40ea87a314be 0x1f7c4ed85bf0b8a 0x207c0db8a33039e 0x223c4fd85510b16))) (q (q (w 0x48c43484a51022 0x185c60084850ada 0x20043ee87190c32 0x1bc3c982990ef2) (w 0x48e034829b0e7e 0x17f419a8bf10f55 0xbd6097888a82eb 0xa9c17e8c970c79)) (q (w 0x10242b843678966 0x30d441343978bee 0xb045aa87ab06ce 0x48c41283678eba) (w 0xe9e034829b0e7e 0x2b9440843c381aa 0x209c2fb83c307e7 0x2f7a1e1c123104a)))))))) (q (q (q (q (q (q (q (w 0x222c54f8c970256 0x1eaa226c2a705fa 0x209422684579582 0xf0c1d383bf0246) (w 0x48c22b8824874f 0x223c1118ae8877f 0x1a41968bf10562 0xcb61d383bf026a)) (q (w 0x15fc5308495139d 0x266c31484b7097e 0xbf41938827012e 0xfe419e82cd066a) (w 0x1c6c38c85510442 0x177409188250fba 0xcb41df806f0f26 0x120c25183f28443))) (q (q (w 0x300c25988190842 0x2fc441382cd1336 0x884447817505ea 0x17740918825077e) (w 0x5d61d3806f0f26 0x20940ba83670e7d 0x48e034829b0246 0x187409186090c85)) (q (w 0x886301887082eb 0x121426c817915d1 0xac44e682230c36 0x1e4c2ee82210f56) (w 0x5d4412832f00de 0x48c034829b0e7e 0xcd617585ba865b 0x19ec2d985830c25)))) (q (q (q (w 0x20044e6861b090a 0x1cfc19a83ef065e 0xa643bc85dd0536 0x1c64037879300d2) (w 0x48c0ba8825096e 0xcb425f85510fba 0x5fc48f89ea86cf 0x12144f6861a874f)) (q (w 0x1eac1d384dd077f 0x12fc19a83ef06ce 0x5d4412832d096e 0x1de440087dd0e32) (w 0x1bc3c985dd0532 0x1544034829b0e7e 0x1904448882482eb 0xcb60918175104e))) (q (q (w 0xac41118b6b15d1 0x1de419782e10f56 0x209c32088250532 0x1a42ee812302ea) (w 0x196a1b3c06f0f26 0x1b5436e8c1b1552 0x16c448f85a512fe 0xd9c1e1c5810c9e)) (q (w 0x1904412832d0812 0x1c642a88175104e 0xa643bc88010fba 0x1cfc03787930bba) (w 0x5d603481230536 0xcb62fd84890c19 0x17e4276823b0785 0x247c2c085b10b86))))) (q (q (q (q (w 0x31521b3c8910812 0x16043ae836713ae 0x1824321861d16d6 0x177440087dd0e32) (w 0xa643bc806f0f26 0x48c034829b0e7e 0x2e2c1658a7c86cf 0x1a3434886b3043a)) (q (w 0x165c4f58bab0cce 0x16c4204840109a6 0x1c64327891f0b6a 0xcd418e88010fba) (w 0xd9c4128641104e 0x1774091829b0e7e 0x1e4c03482990ef2 0x102455843c380de))) (q (q (w 0x2c1c359864f0b6a 0x1f7438c81791062 0xa6c39f83351002 0x1e4c14c87790bba) (w 0x47c30085ff00de 0xf0c30187ab0566 0xd9c4128641104e 0xfce0348123065e)) (q (w 0x223c519858d103d 0x1eac1f9875d17e2 0xf0c2df86030c36 0x1de40ba832f090a) (w 0x190441380690532 0xf0e0918367104a 0x1a4410782cb045d 0x2994158817900ea)))) (q (q (q (w 0x2d8c3d584d905da 0x10042cb89eb140a 0x247c2da85b10812 0xc7440087dd0e32) (w 0x19044138335065e 0xa6c39f8367104a 0xa643bc85dd0246 0xf0c037879300d2)) (q (w 0xf74583883e80eb 0x154c2d683a709ba 0x18a406f81d1096e 0xb9446c87e30442) (w 0x1f7438c87ab0c06 0x209432088271002 0x13aa117c5dd0e7e 0xba4501816b0ade))) (q (q (w 0x1d74408817912de 0x223c1e784ad094e 0x186c24289bb0482 0xcd403a856d045e) (w 0xd9c4128641104e 0x1de440087dd0e32 0x1bc3c985dd0532 0x48c197829b0e7e)) (q (w 0xcaa034c17500d2 0x198c36e406f9896 0x1a6034817c80eb 0x16c2091c4631359) (w 0x5f654b817593e6 0x3082117c4930749 0x125c26d8bd302da 0x100c5c484750976)))))) (q (q (q (q (q (w 0xd9e17b82b0865f 0x17bc18186410c75 0x4c43982b2874b 0xe9c4d082b0874f) (w 0x16921d3c6390c76 0x31a439143c398ae 0xf3e2f885ed00d2 0x1b9a1f9c28d0de5)) (q (w 0x1b62226c7f90522 0x2400784578e6a 0x6c43c80d50022 0x44004800f0dc6) (w 0x1134046808b010a 0x113637987f9051a 0x2400780050dd5 0x5dc19444838022))) (q (q (w 0x4424180d1190a 0x4400780090dc6 0x35424141778e46 0x2437181770db2) (w 0xbdc3918011001e 0x1bdc4d3844d059a 0xfc0458085011a 0x1b620bbc6f3007a)) (q (w 0xfc581444d81aa 0x1b62241c6f3007a 0xa2c16680d51292 0x120c642801b10f2) (w 0x44004803d001e 0x2340458085007e 0x962241c1770de6 0x120c37d86f3051a)))) (q (q (q (w 0x17cc505806884b3 0x9642f787230c06 0xfc14082cd02ee 0xfce1f986f3007a) (w 0x3c0048aa10dc5 0x17bc1f987230022 0x5de379817704b2 0x12cc4ac84550e25)) (q (w 0x32c36c88650926 0x1bac020803d0dc6 0x44007800901a2 0x25644e484d884b3) (w 0x1b642498041007a 0xa6c08e8169031a 0x1bac01d803d04b2 0x44007800901a2))) (q (q (w 0x38c0b88108831b 0x1c3c073894284b3 0x120e320861887e7 0x10401e85cf0776) (w 0x2b8436c43bb8116 0x3c4b783f30947 0xfce0bb80110012 0x2d9415bc2cd056d)) (q (w 0x88437b83cb0022 0x21404681770bba 0x4415b44ed8116 0xf2c37b83cf011a) (w 0x1c8c26588df0442 0x21443382b78bda 0x12cc0bb808d0116 0xf3e020803d08aa))))) (q (q (q (q (w 0x1c7c1dd82b71005 0x1bac00d84910df6 0x2340458085079e 0x44004800f02ee) (w 0xf422a84b3090a 0x190436842b78082 0xadc1f987128777 0x1774008818d190a)) (q (w 0x256425142b782ee 0x44004800f12de 0x2ffc37543cf82ee 0xf40078867168e) (w 0x9ac02080110012 0x11dc27643f382ee 0x1c8c46f84cb085a 0xfcc36c85ed15c2))) (q (q (w 0x115425984d902f2 0x10401e83cf0e26 0x3214004800f0116 0x63615b8011031a) (w 0xade47780230a09 0x128a1e7c17f1685 0x10f4234842912de 0x32140c68009001e)) (q (w 0x31f21f9c1770022 0x26f409389cf14ea 0x196c0bc81810dfe 0xc411b866f0cfe) (w 0x27ec0b8870902fe 0x95a093c7cb0922 0xcec04680850532 0x23643688641067a)))) (q (q (q (w 0x44007800902ee 0x7c00e88bc88ab 0x210a00ec05b0006 0x5dc37f801d0092) (w 0x20c34786690cba 0x27f408587090062 0x1bdc16582b3023e 0x1bac093871f08aa)) (q (w 0x22c042839108be 0x1c4c0bb818d011a 0x60437d816907e6 0x19bc34982cd02f2) (w 0x5fc0188171046e 0x44004800f190a 0x10a4570401d8e12 0x440bc86d90022))) (q (q (w 0x742358009001e 0x17740c6827704f2 0x760088c8502ee 0x21ba00fc32d10dd) (w 0x151c03487170afa 0x47e37f80310a8a 0x16d41e88363053d 0x1c5c2be89330a0e)) (q (w 0x47c10481ad038a 0xa6452387090062 0x7f201dc03b007e 0x7f208fc17703b2) (w 0x244c38b8acb1086 0xec377811f0e36 0x1bfc384845f0dd6 0xfcc389818d007e))))))) (q (q (q (q (q (q (w 0x60437d817102fe 0x5dc06f8009001e 0x44642801d020e 0x63406a846a803b) (w 0x2400781790db2 0x7600e8011190a 0x7ea083c5f10b99 0x10d40c6411f80aa)) (q (w 0x161c30d871e824f 0x62c38b88ef0ada 0x3c2f88069023e 0xf42e681ad02ee) (w 0x117c382841b0082 0x32141f98713031a 0x41a08fc1270022 0x41e20d8041007a))) (q (q (w 0x9a414c89270ddd 0x740088c85023e 0x1c4c0c6845f0e0a 0xb6c167411f87e6) (w 0x1bfc38485ed0e46 0x41c03485cd02ee 0x321420d8041007a 0x1c1400e81770bba)) (q (w 0xfcc389818d08be 0x4400780090dc6 0x17b422e4107823e 0x5bc3398068823f) (w 0x10b4377840d0b8a 0x10242d681278076 0x13744fd84bf0966 0x233c242872309b2)))) (q (q (q (w 0xc401e856d0c36 0x1bec1c887130e12 0x7ee0bb85dd0036 0x1c24018803d024d) (w 0xe4438981770bba 0xc425b84bf13e6 0x27ec00d86fb0dfe 0x19041f041278966)) (q (w 0x2c1409342378bda 0x12cc11b87230812 0xfcc38984d909ba 0x1bec0c6846b003a) (w 0x321408386eb0036 0x49e0088009001e 0x9da11bc4cd0b69 0x10240be80e305da))) (q (q (w 0x120c391823709b6 0x7ec0938485090e 0x741f986ff0062 0x6c37d818d08d6) (w 0x5dc2ee81070dd6 0x44004800f190a 0x3c24186d0824f 0x18da0bec0110012)) (q (w 0x17b43208841193e 0x44004800f0da2 0x166c03441fb8e26 0x2b245ff823782de) (w 0xf426c84b303f6 0x6c37d871302ee 0x8de01e823683f7 0x2e942e5852100d1))))) (q (q (q (q (w 0x8dc2e8840d0b9e 0x2b2411085930966 0x12140be87e30c06 0xfc093879d03f6) (w 0x11ac00e83f30e26 0x1bac00d86fb031a 0x32140bb85dd020e 0xfe0088009001e)) (q (w 0x12dc25f83d5072d 0x5dc37f8031139e 0x17b463841278922 0x137425981270da2) (w 0xfc38f849116de 0xfcc3898041007a 0x3c08386eb003a 0x280200ec0110012))) (q (q (w 0x1bbc2678b07066a 0x1bfc384803b085a 0x1bec0bb85dd097e 0x634214846b0036) (w 0x98412f85c9190a 0xee0088177003a 0x14431485a30d79 0x424087826f0096)) (q (w 0x170c0088009001e 0xfe0bb826104be 0x1a401f81790899 0x117c22e87050be2) (w 0x12fc01d88790836 0x3c020803d0966 0x44642818d0012 0x741f987130bba)))) (q (q (q (w 0x22c042808d02ee 0x10bc22f88788077 0x42c02580210e0a 0x1af4046808b010a) (w 0x18ac176826f079e 0x24007803b17ea 0x17740088c85031a 0x17242e183f30e26)) (q (w 0x5dc00e826104be 0x12140be871e8077 0x6c21689830df6 0x222c4428872807f) (w 0x1b8c0c08b48820f 0x44004800f020e 0x2d5422641078966 0x117c38281070e3e))) (q (q (w 0x106c22e84b3031a 0x1c4c36885ed007a 0xfc43c804107e6 0x3c64285c90076) (w 0x97437b80110012 0x2140468177003a 0xee068801d8116 0x4436c80cb0039)) (q (w 0x220c01fc009001e 0x3c004803b0dd6 0x47c38940858022 0x10401e840d081e) (w 0x17c43284b3085a 0x740bb85dd0dc6 0xec375803f0926 0xf6008800f0012)))))) (q (q (q (q (q (w 0x20fc33c81d109f1 0x1bfc38480310caa 0xb34561403182ee 0x89415387230562) (w 0x240c0c580310aa2 0x24e41aa835b0e2e 0x172420984630e0a 0x256421689810e26)) (q (w 0x4140c6808d148e 0x1bac01f8493003a 0x177401e80850076 0x44004800f02ee) (w 0xb941dd833a8083 0x86415e82ab059a 0xd6c38b818b0062 0x118c382893906aa))) (q (q (w 0x10b44c087130826 0x9a408b8a4712b2 0x1e7412e82c10e3e 0x124c082818d0082) (w 0x21401d86eb007e 0x177401e801d0536 0x44004800f02ee 0x3e09a80d88013)) (q (w 0x264a008c48d1935 0x14742a6401d85fa 0xee28e838c8063 0x152a01ec51d0a91) (w 0x13bc034403f8a3a 0x21627a80688083 0x1a2045c51d1089 0x14c4034408d8a5a)))) (q (q (q (w 0x45e2998068820f 0x1a208fc53500d1 0x14dc03441278a76 0x5f629c806882ef) (w 0x16a20c6c53f00d1 0x14740f941fb8a3a 0x8662a0806883e7 0x1a2112c5f300d1)) (q (w 0x150c03442378a8a 0xa9e2f88068853f 0x1a2155c5eb00d1 0x13dc03441e983d2) (w 0xe362978068859f 0x1a21c4c38900d1 0x79403441ed83da 0x7be0f7806883cb))) (q (q (w 0x1a21cbc8ab00d1 0x243c03443bb9226 0xfce47d806887c3 0x1a221ac9c500d1) (w 0x2844034444d9436 0x12362d3806888ab 0x1a2251ca3f00d1 0x155403444cd959a)) (q (w 0xdb61b68068899f 0x1a21f6c3ed00d1 0x287403444ed9706 0x13d64ef806889df) (w 0x2e4a27bc51d1651 0x2c6c03444f98a3a 0x14b629e80688a43 0x1a20b7c16f00d1))))) (q (q (q (q (w 0xa4034452f8d7e 0x14c64cb80688053 0x1a2088c11100d1 0x181403445338e02) (w 0x14de4c380688a6b 0x1a229cc9af00d1 0x1474492445b88b6 0x14f643080688a77)) (q (w 0x1a229fc51d13c9 0xa2403445419016 0x150e59a80688513 0x1a22a2cba300d1) (w 0x147462443f187e2 0x152e4c880688a93 0xfd22a6c51d18c1 0x101c03443f58a3a))) (q (q (w 0x15565f18068880f 0x1a22b8c80500d1 0x2f1c034457f98a6 0x13ee28e84fa8b43) (w 0x1a22d1cbd700d1 0x16f403445a7972a 0x16e628e8a2e8b53 0x2a7a2ddcbc500d1)) (q (w 0x22e403445bd8a3a 0x17ae49180688b9b 0x325a034cc0f00d1 0x147409c45f18a3a) (w 0x147628e8a188273 0x11622f9c299067d 0x2434d45f98eaa 0x6c57084568c0b)))) (q (q (q (w 0x175c30e805e88af 0x17e18e84570e16 0x2437e85ef0d35 0x114e22f84528c1f) (w 0x184e25f8a7309b1 0x5f2319c03511d9 0xe0c54d466783ca 0x185624c86148ce3)) (q (w 0x25233fc5f10555 0x2419340958012 0x1a3600488fe864f 0xf12349c00911e5) (w 0x2418743c58012 0xc4e0048312861f 0x1f5a1e9c00907a5 0x241de469b8012))) (q (q (w 0xd3e004834e877b 0x226a1e4c0090791 0x241e346bd8012 0xd460048350878f) (w 0xfb21a5c0090695 0x241fc43ed8012 0x12a600484a887f3 0x55207fc00901fd)) (q (w 0x2434c41558012 0x14be004852e8d33 0x2e1235fc0090e6d 0x240c846d58012) (w 0xa2600482888323 0x305236fc0090ff9 0x240d546e78012 0x1bbe004893a8357))))))))) (q (q (q (q (q (q (q (q (w 0x169a379c009176d 0x2421d45a78012 0x1576004855c8877 0x1e8237bc00911b9) (w 0x2410a46fb8012 0x85615385d28013 0x25237fc2250515 0xcec11f81570152)) (q (w 0x1c064db828282af 0x552382c2270b61 0xc9c1594155847a 0x1c4e2f78bcc8e13) (w 0xb3c38bc2250ba5 0xdce2c583728e33 0xe5a38dc45f1679 0xb5c194471f88be))) (q (q (w 0x1cde51286b68e47 0x174a39fc38901ed 0x13cc1a847558082 0x1de611183c88ebb) (w 0x1ba3c9c5471235 0x164c0c6406f858a 0xaac0f68abc8f37 0x7f402786568f3b)) (q (w 0x8945f047a193b6 0xc342f785bc8f57 0xa9c1c48b468b7b 0x16a617285a88f6f) (w 0x1f5e1538389024d 0x1bea1b6c58d06d9 0x178c11046fb8112 0x1f762f18ac88443)))) (q (q (q (w 0x29fa39fc4630e7d 0x178c0a445e18bc2 0x2fe61580be8293 0x296a19ac5e30669) (w 0x180c0a54145828a 0x1fc62f4896c8297 0xba2213c427074d 0xe2422942e982f2)) (q (w 0x1fe62eb862688a7 0x1ff610c804111a9 0x1040e2829f0a2d 0xf4c0f387888fff) (w 0x16e431e40ff81fe 0xce419d82510d1a 0x94614c8641119e 0x1aac35983831215))) (q (q (w 0x16e618886c90d8e 0x12042e9468d8986 0x5c006805e8903 0x1f9a02fc9f9002a) (w 0x14c44c47e7811e 0x29a42018399073e 0x7343c4480194c6 0x201649f87889007)) (q (w 0xe2a29ec1e90a79 0x202e2aa81e9129a 0x7ce17f81a103e5 0xbfe14a8287173a) (w 0x25fa408c31110a1 0xc444c248198622 0x20961888a00903f 0x1ad232bc3110cad))))) (q (q (q (q (w 0xc444ee46b58622 0x19a61888668904f 0x19aa041c3110105 0xc44337466b8622) (w 0x196e188865a8cdf 0x1aca35dc3110d75 0xc4432a46b38622 0x192e188864a8cab)) (q (w 0x13aa1dcc3110771 0xc4452c44eb8622 0x2116188886c9083 0x28d2428c31114c9) (w 0xc4452b48618622 0x19ee188867a90cf 0x19ca281c3110a05 0xc4459146738622))) (q (q (w 0x21c618889bc90db 0x4a2439c3111129 0xc4442141298622 0x21e61888b3a9087) (w 0x285a442c3111755 0xc445f6488f8622 0x22561888b6c9127 0x1a0a04cc3110131)) (q (w 0xc4417746838622 0xb1e18882c685df 0xca44dc3111671 0xc4445640338622) (w 0x22b618889be9157 0x2ea241fc311107d 0xc4452848b18622 0x1a1e18886869173)))) (q (q (q (w 0x372026c3110099 0xc4417440dd8622 0xc4618887a085d3 0x195a3d0c593023d) (w 0x105c25e88bd8ca6 0x2d44224844b0096 0x2b82224c3810806 0x23763b588d58ede)) (q (w 0x8cc2da83d70065 0x29ec19182d303fe 0x169c2e640338572 0xd4c247842a87af) (w 0x169e57d805a891f 0xd94476c6a30d69 0xa9c20d845291e7 0x320c6138c3088a7))) (q (q (w 0x57c0478bae91f7 0x7bc3c441338266 0x19c1e9892e91ff 0x14f6112853c80cf) (w 0x1baa3bcc7790ed5 0x3140678905972e 0x7645bc490f8536 0x424073880c9227)) (q (w 0x32c59587389247 0x2d643b54925859a 0x24945f8492f947a 0x186c1b28c8e9267) (w 0x247c4a988610d46 0x2cc40db8c5b0c56 0x175c386892f101e 0xed42368813090a)))))) (q (q (q (q (q (w 0x2f42430c46f0c02 0x19fc31e492f8af2 0x26ca33fc63b0562 0x153a49cc2a70712) (w 0xb4c58b493b8712 0x298c5c5867a9287 0x90a4a4c57d14d2 0x120c467896d9802)) (q (w 0x204c4a4881512ff 0x203c38687d11582 0x2a40c94949826a 0x67c18183150672) (w 0x177440a878d051a 0x5e43dd89490bae 0xc5639c8135116a 0x67c18188ff07f1))) (q (q (w 0x17642ee88150f1a 0x17ca1fcc5d50bae 0xc1c06e87730d32 0x17ce2be87d1059a) (w 0x264c12887e70991 0x17cc22d833d0c7a 0x1e34252858f0ac2 0x67c24188cf1802)) (q (w 0x5fc0b4880f102a 0x230461f81ce833f 0x15f43c684a90ee6 0x77c20c87c8867b) (w 0x9d406e84b701be 0x88457788d91416 0x1a2419e825d05ca 0x180c53180830cae)))) (q (q (q (w 0x1f440b8817f033e 0x2b04409857d0e1a 0x1ce454587bb07f2 0x37640783150eae) (w 0x15f411084b70cf5 0x20a0cfca6314d2 0x12a434487731406 0x298c0cf878d067a)) (q (w 0xfe438687d114d2 0x17ca0cfca8b0f76 0x18f43c683c5031e 0x15842598409113a) (w 0x12142c784d909ba 0x205424188cf1802 0x2b0440980dd033e 0xc543ab8a8b0f76))) (q (q (w 0x204a06ec80f0e72 0x32c560881512fe 0x49433d419f81ba 0xb944fb814b055a) (w 0x175c301857d04ba 0x230c4064125857a 0xcec0f682cd122a 0xfb401586fb0396)) (q (w 0x23c4092878d155a 0x1c343e887d30ee6 0x180c30e829b101e 0x32c3ab41258bae) (w 0x49606e819f024a 0x1f4c3b981b70065 0x4943dd88b50afa 0x31ea019c80f01ba))))) (q (q (q (q (w 0x15fa06ec269018e 0x31ea092c30d0b7a 0x166c13485a10172 0xa3c09288150b62) (w 0xcc3d2880f0afa 0x5d443084d8824b 0x100431282df0eae 0x2cac45a88eb0302)) (q (w 0x1c4c40a8b311152 0x1dcc2da85b10b26 0x1c343e887bb024a 0xcc3d2880f0afa) (w 0x8fc4788068824b 0x2a434c82570ee6 0xa345d8833b0e62 0x1e94407812505ee))) (q (q (w 0x1a8444240698066 0x102401085bf06ca 0x28cc28584030802 0x15f419a85b503fe) (w 0x1a9c36d4125836e 0x100401085a506ca 0x2adc542850b0806 0x15f42da85b103fe)) (q (w 0x4940a5caff036e 0x111a11fc70d033f 0x24943ab425790e6 0xab616683230586) (w 0x2fc40b089930991 0x1d5c33f82b30b26 0xab645a82ad0b62 0x19fc19c81610d31)))) (q (q (q (w 0x1eec44582fd0532 0x8fc3b9857d055a 0x1cc434c42ad8f1a 0xb7e14c83390676) (w 0x204c30b82fb0c31 0x1d5c16f897105f7 0x2cc218ac2990d7e 0xc543dd82db1656)) (q (w 0x8fc3b982ad102a 0xcc3d280690f1a 0x632019c80f0afa 0x218a034c1cd06fe) (w 0x137c0c6423f8966 0x3140f286ea855b 0x71414e87930b76 0xc9c15843158082))) (q (q (w 0xfe65cb8ae0867b 0x13d43d282cd0de9 0x2a2c59582190776 0x32c39c846b08d2) (w 0x106602088b50eae 0x16c40d6856d099d 0x13d40e6859303f2 0x10423582190776)) (q (w 0x1eec48784688953 0x204a2ddc0330832 0x16d4448856d0c2e 0x12a423187eb0806) (w 0x1daa254c0330b76 0x47c2b084ef0336 0xa7c28c83e7054e 0x1dcc0e285eb0082))))))) (q (q (q (q (q (q (w 0x119a0cdc0330952 0x1dcc0cd8469062a 0x1baa0cdc0330952 0x14640e081c9018a) (w 0xe2c23482190742 0x243c3dd43a18082 0xe24235841908cf 0x66e019819b0742)) (q (w 0x7142f5856d1201 0x1edc0bc89228743 0x2b8405e87570833 0x7a40f2878d0dd6) (w 0x301c1f044698e72 0x14840be82ab0ac2 0x17ac23482090746 0x1e4c18a829f0a32))) (q (q (w 0x31fa104c1c50082 0x204c3d287571266 0x1eec4628a8b116a 0xc5439c82090532) (w 0x14641f383a10fd6 0x7142f58041053e 0xc5625286188413 0x1e3439c84790831)) (q (w 0xcc0cd82088743 0xf8606389048413 0x1e3432788731071 0xe1440683e1051a) (w 0x34c10c86a909ea 0x10042c987eb0d66 0x16d42d887570806 0x1eec48f8b6b065a)))) (q (q (q (w 0x1c343e88739118a 0x116a1f0c5810082 0xb144728815185a 0xcc1f084670b02) (w 0x10662a882090ee6 0xcc20c8bdd1025 0x5f44bb83b08833 0xe8c5b981fe88b7)) (q (w 0x240c1d043a38086 0x116c1d183b30a26 0x16d42d883fd0b26 0x11e438b856d0432) (w 0x24043f543a18082 0x1d5c45a87bb0742 0x185c3b5856d062a 0x66c01986191802))) (q (q (w 0x66e20c82090ee6 0xfe21d0c5811201 0xbf421343a3851a 0x164c40a84f50556) (w 0x243c1f085b10b2e 0x16040208ad70f4a 0x204c1d087eb0432 0xcc10487730336)) (q (w 0xb1405b8c888413 0x66c40982090f76 0x8245b587568413 0x42a0cdc19b1026) (w 0x19fa104c0551032 0xbf417a801d0992 0x164c2cd8141102a 0xcb42d8875710de))))) (q (q (q (q (w 0x1f4456087a516d6 0x762c0819b0e1a 0x22745bf89230f19 0x243c39c817905eb) (w 0x30043b583150eae 0x185c2c5819b0a3a 0xece00e88130066 0xecc1f0ca211029)) (q (w 0xbec3d282cd0336 0xb341f043b3803a 0x2240fd82f50f4a 0xecc19f81590326) (w 0x1ce40bc819b05f6 0x1dac18a8757121e 0x204c30b858b1802 0x1f9a0acc033003a))) (q (q (w 0xcec054819312ae 0x1dac18a81590672 0x243c60086170b16 0x566019801d1026) (w 0x21bc571815104e5 0x1dcc3c681d909b2 0x5e40ac8299051a 0xc543ab890f0e72)) (q (w 0x15b42c5876b08da 0x18646008617090a 0x1c343e8801d1026 0x1d5a00ec19b0066) (w 0x162c3b58315116a 0x1eec0198c010c2e 0x1bc4094033803a 0x743dd803302b3)))) (q (q (q (w 0x14d407a854a8067 0x11e02381fe8327 0x12dc502857b0cf5 0x1bec031419b897e) (w 0x912031c12301f6 0x6c3e281238532 0x1d82122ca0d0e86 0xeb2122c2451106)) (q (w 0x1a341c48043046e 0x207408784d907fa 0x5e4100816b148e 0x48c3b0896f0926) (w 0x1f143cb87e51296 0xd4c50687430036 0x9141ac87f506be 0x9164f888ee8403))) (q (q (w 0xa6410088891045 0x28343a1801b0f8a 0x283439a87428403 0x57e111815e85eb) (w 0x20544b382f50f89 0x35c36842238402 0xa6417ac0c9111a 0x80440a822305f7)) (q (w 0x3fe2fa80fe8403 0x186a111cac10f5d 0x174c27d808b1786 0x168451c881d0bea) (w 0x205458680bd0172 0xbec4ab8aad1816 0x1d843e28201141a 0x2ecc0f380088117)))))) (q (q (q (q (q (w 0xbdc506890706ce 0x20a41118201051e 0x1f1409187c50116 0x205414782f48013) (w 0x2450687430036 0x151c45140098402 0x48e2528c588117 0x2a44523825909d5)) (q (w 0x12e441f41e78826 0x5c444784d9160a 0x7440f388430cb2 0x7dc52441e783aa) (w 0x79e565882703ce 0x16c2027c04f03f9 0x291c28185b5169a 0x7e40d88c19009e))) (q (q (w 0x11f20d8c5dd1596 0x1aac33841f7972e 0x39c07186571032 0xa4c0f487aa8403) (w 0x4fe09f87468447 0x1d1417ac1e90f11 0xbec40189e285f7 0x7343f48ab485f7)) (q (w 0x8943ac89e30976 0x1b7c3b082fb0bea 0x1d4217dc7450526 0x22641f7852d166e) (w 0x7a453185970642 0x29a4374874d1416 0x18ac25b86290b26 0x180c2eb88c30eb2)))) (q (q (q (w 0xece25d878a862b 0xecc1f0c6831691 0x1ba425d80e704e2 0xece16d82eb05da) (w 0x2b644f983d9073d 0x22b437483f98806 0x165c41f44198e9a 0xe7c0ff83d90046)) (q (w 0x22b420c84051886 0x105413c8af703a2 0x111c2e485c1082e 0x12ec2ee82ed0766) (w 0x11a1d9c6e90e9a 0xf6444d883f0046 0x22b41f784d5073e 0x3ac13a823903a2))) (q (q (w 0x236c30085ff01da 0xecc46188330c5a 0x12ec2ee86e90e9a 0x1acc1ee85b48047) (w 0xfbc1c284d50d52 0x170430085ff088a 0x12ec21e83471186 0x28c26a404780f6)) (q (w 0x26c04e84da80f7 0x6741658228813b 0x127c1ad86530332 0x195435a86950d86) (w 0x26c1cf83d90d76 0x11c5bd817b0306 0x136c0758c0315de 0x111429183ef09aa))))) (q (q (q (q (w 0x236c13a82390b82 0x18b42ff883301da 0x18043fd843d068e 0x11e25d85dd1186) (w 0x22b402b800303bd 0x197434483d9073e 0x19a404187f11136 0x148c1f784d5008e)) (q (w 0x17fc13a84450472 0x3b407585c10c02 0x20cc461862d11b6 0x10f42ee87fb068e) (w 0x1dea001c36b0976 0x302c3934047854a 0x34406b870b0e5a 0x28e3e987388137))) (q (q (w 0x3b647e8a4b0e49 0x12ec5a282710649 0x147c57b419d8006 0x30940f142298b7e) (w 0x1714114844483c7 0x78c13c42718976 0x1724137844683c7 0xf7c165823084df)) (q (w 0x11d419789f307ba 0xb6c0ef8bbd0332 0x10f41a3860905ca 0x21443488a09082a) (w 0x31441e780830d12 0x170457b82eb05da 0x9bc13c819d088e 0x39c2ee844b0006)))) (q (q (q (w 0x1541fc42318976 0x10545048af70462 0x111c22583cf0b82 0x1774073834718a2) (w 0xbac17684bb087a 0x127a118c19d0006 0xa9626a84db02f6 0x10f41a3832f07c1)) (q (w 0x1a0a165c4bb18a2 0xfbc0f884d5092e 0x2c9c0f8c59713e6 0xb2c50487f1133a) (w 0x12ec628843d068e 0x1ee03d84d88597 0x1c9a197c99d03e1 0x9a443b872d0532))) (q (q (w 0xefa1b5c1ad06b7 0x12ec165807b0812 0xc17582ed05b6 0x6762ee8231033a) (w 0x103c21589cb0fe1 0x5c099423180f6 0x2b645044133802a 0xb2e25d844500f6)) (q (w 0x154c1ff83af1089 0x2f4c4e784d5026e 0x12ec24c884d173e 0x35401941378bee) (w 0x247c12b43af8922 0x15453380e707ba 0xa6c3bd87410b6a 0xebc3e182df0676)))))))) (q (q (q (q (q (q (w 0x67400182db059a 0x5a42ee8c510806 0x1d1212bc4bb1692 0x95c3a5802305be) (w 0x8e00182db059a 0x1254395817f14c1 0x1eb419d829b0912 0xb6c16680230f32)) (q (w 0x67400182ed05ca 0x1774628843d068e 0x165c25d8b4902d2 0x190c001862108ea) (w 0x8e597861d033a 0x95e3a280d50ee5 0x3240fa8c35008d 0x4de09b8bce808f))) (q (q (w 0x10f42ee834718a2 0xc17582ed0976 0x24ac3a042df8046 0x11c16f877b01a2) (w 0x72023c023033a 0x187402387bb0c86 0x11e0ce800305b6 0x314421e8347026d)) (q (w 0x5e412341378976 0xa643a0877b01ce 0x177409b87c30536 0xc17582ed05b6) (w 0x11d209bc023033a 0x4dc01180470926 0xf4444d85ca8047 0x10ac03d84d50452)))) (q (q (q (w 0x103c2498b3f0462 0x10f41a382eb05da 0x12ec001826f18a2 0x148c0f140478bba) (w 0xbac1768a0904e2 0xcbc09bc4bb04de 0x10f41a3802305b6 0xbac03d84d902f2)) (q (w 0xbb425d85dd18a2 0x34440941e38006 0x78c5e787410463 0x67425d84d902f2) (w 0x1d020f1c0470bba 0x126440980d112de 0x11e0ce804703c6 0x78e3af80d51025))) (q (q (w 0x8b40cc8a8d03bd 0x1acc345855b0aa6 0x148c1c286a90d5e 0x31442238279082e) (w 0x77e35586b48333 0x172c1148559070a 0x12240cc84410453 0x4dc03d809d092a)) (q (w 0xd1c2fb802305d6 0x2f3c001826f087a 0x1ce2001c5dd0976 0x30443a540239372) (w 0x34c0e0870a813b 0x39c00185e0826f 0x6740f18c6d0046 0x32c3a04199808e))))) (q (q (q (q (w 0x2cfc001822d8ebe 0x6643878047033a 0x188411440038976 0x1aa42ff86b2808f) (w 0x11e023838515ee 0x66603d868309b1 0x7442728b0904e9 0x302c06786d88453)) (q (w 0x1f5a123c0c50e8a 0x2fc2138c2cf03ca 0x107c1a742df861a 0xd442d58532865f) (w 0x70c48a83030792 0x2242bf80c5037a 0x7a4112829707da 0x80c03283ec8113))) (q (q (w 0xa5c0f482890112 0x22623b84c880cb 0x80e1c085d915b9 0x2ab2144c3f50ec1) (w 0x70c55643af837a 0xf3e0e682028767 0x7d40c589890da5 0x3140328aad0766)) (q (w 0x228461c8065875e 0x320414b85f501f6 0x2284062834c875f 0x320414b85f501f6) (w 0x3dc1a743b3819e 0x228406783b3128a 0xa5c64085f501f6 0x108c067860481ef)))) (q (q (q (w 0xa5c2fa80fb1142 0x8fc22e434f9902 0x320407d85f5069e 0x1b6211fc493075e) (w 0x33c375823f0196 0x3dc23082971142 0x31464080fb0bea 0xec0f48b02847f)) (q (w 0x17d407b8463047e 0x304a07bcc8101f6 0xa4407c82cd0616 0x8fc44b8c76847f) (w 0x3e44b4829101f2 0x34459840f98522 0x3e607c823f820a 0x1aa214bc1ad13e9))) (q (q (w 0xfc3f283851082 0x26a425a837f005e 0x207402185db156a 0x10a406d80fb1566) (w 0xa5c3fa81ad09fa 0x1bec0ca402f8efa 0x2aca08ec11d0196 0xc7429d811d0086)) (q (w 0x3e63be80f90522 0xbc07c854513c1 0x186c414402f8522 0x2304242849d0ada) (w 0x151448a881d12b2 0x32c4f087610342 0x1df401781130522 0x7044f0402f988a)))))) (q (q (q (q (q (w 0x25a40178823188a 0x16342c58014805f 0xf4c34c899e81f3 0x207a089c2930602) (w 0x2b744ce852901d6 0x11426a411d8bd2 0x132a022c403165e 0xe241cb885302ca)) (q (w 0x22e279808a832b 0x2a1a138c23704e1 0xa5e314862d0b7e 0x1b52180c30d0a91) (w 0x173c14780d112ea 0x1904600430b8836 0x15c46398282869f 0xf6c1ea839e872f))) (q (q (w 0x106c22f8194875f 0x7a411b8112832b 0x133449d818c8227 0x241c0aa83668767) (w 0x55e0ab833882ab 0x16921eec5dd10a9 0xf7e2828adf09c2 0x144428687a10b5d)) (q (w 0x148c44c43e18ada 0x28541cf839900a2 0x4221f6c23911c2 0xfd60c088eb1032) (w 0x25921fcc1711011 0x159c0c643c5878a 0x101600d8b3087ff 0x10561b28021021d)))) (q (q (q (w 0x38c0a484bf02a5 0x106633281fc882f 0x20d40ee82d71811 0x102418786ce884f) (w 0x20fa0c1c0970306 0x2d7c3f844419216 0x5cc16c83288897 0xdd616b837488b7)) (q (w 0xc144c980890c79 0x56c1e2408f811e 0x94431e8089010e 0x21e241808f1326) (w 0x11fc0adc1610991 0x94620d87b682c3 0x9be57c826f04f1 0x105a1e2c179129d))) (q (q (w 0xc6a20bc17105da 0x30042c7431b8ace 0x132222ec0850c2e 0x118631b8639060e) (w 0x1eec233c29901b9 0x2d645ee87b888d3 0x2ac407447f8c32 0x28143558c04893b)) (q (w 0x90423a8ad90d6a 0x15b42c1861b090a 0x16d42cb859f0b36 0x205420185d7165e) (w 0x1dcc24e847f0c82 0x1eec3e8870d08d2 0xe8c3c6446981aa 0x23743d2447f8006))))) (w 0xe8c3c6844d15da 0x190440a847f101a 0x186c252877316b2 0x1d1c5b10ada)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66498742336053757865033852),(1,8523538487),(2,8523522113),(3,20937592543552548705730212672303054852),(4,17047036030),(5,14698373267),(6,128657491853445),(7,954846693685231645),(8,8389353557),(10,128657491853459),(11,128657491853475),(12,1134996176338190460),(13,5704785945),(14,140751717015636),(15,4612172463816422178822),(17,83568521084952),(18,382846103252606981),(19,8560226109437932511365),(20,4990039799489383772207118158020710),(23,9371770240545506443329),(24,128106527785063),(25,17181605972),(29,13423403111),(30,128108407095399),(31,128108406833255),(32,15369789542),(34,1148553157661130825),(35,1416257950333363830990631472177239166059798578),(38,31133049917344587083751430),(39,22542538711057),(43,9740061028098951421956),(44,9740205143287027277828),(45,9740205152083120300036),(47,1053962173263904895),(48,8560248627436069265541),(49,5152341170814031918944748594856054),(50,106115154387097),(51,64987179264699844814643337),(52,9076870065228073197607),(54,574464631308560197744541761668),(55,1024065),(56,486421747521003537),(58,3006729),(61,6308986897),(62,66498742336049359281422377),(64,14905536726140376105006),(65,1823983139865886726),(66,15772442726),(67,77380661434355419614527591),(68,122610379309214),(69,8449568162991865888931),(70,128108339716198),(71,9445881514500986249391),(72,129757943210147),(73,1139539363417989148),(74,11678236816),(76,17115798332346844420839107683149725700),(77,959346989274038296),(78,138551350525980),(81,116559574630424),(82,8560118005452542083217),(83,8560230603689764896913),(85,827465),(86,68614657812426118185689251),(91,4362567705),(95,104466155495593),(97,117661972979867),(110,954864287414984788),(118,101166411382808),(119,10256777031044749778962),(120,35738289135645),(121,10256777044239291965458),(123,100616656592982),(124,1139541013222342803),(127,7932969247590541762704),(128,819742003801809042),(129,963857191877664914),(131,131406874599526),(136,855784545454334054),(137,7416460417374965014630),(139,124807925784678),(142,255041945033585336230657179652),(143,9076870068534930620518),(144,69822948040733),(145,9372085528807869751422),(146,4685927904467770220550),(147,9076843043636752203878),(148,166075907614465590813080528909874447482903),(150,104466155282579),(152,1053963823134769180),(153,71637488870290156174934171),(155,8449351966019355295768),(156,855786745887121511),(157,128654740119714),(158,14160666653),(159,869295895366516764),(162,572022027553349663),(164,571991241227755547),(165,567509084023480361),(170,869297544702075041),(171,9445602264933326971031),(172,138552692867137),(173,122610177982619),(174,8523849793),(175,8670951602177533247634),(176,14967029915),(177,138549337751580),(179,1031424381300129846),(181,30238650376217),(183,8191322758109136601190),(186,314469414296372427937391181830),(187,9076870068534930358374),(190,1071984267951915110),(193,1148553157459582993),(197,125905155538984),(198,9076870065234516426854),(200,106114550341785),(201,8449433037409784758374),(202,76775866325516148255826022),(204,232760535040893051664288907270),(205,314468810239376558638407745542),(206,139096744452151),(207,454909745544110086),(211,9076653871010919243926),(213,9076766461001670557849),(216,2048733839724802577623372120924166),(220,454917444138770437),(231,6778331174),(239,1472735358306844738),(240,10847144912193109418018),(241,138546787287068),(242,92919941062758),(243,2048733839724802577623921541120006),(244,100616656707686),(245,4686004479955556556838),(246,100616522457190),(247,100617059360870),(248,172881887341047607047096643263716453908486),(249,58337718276893116722356327),(251,1144040211782803582),(253,131407344418919),(256,1315884175012868929282946525189309990944423940),(257,463918595274227734),(258,70124781916130796891324580),(259,8560081976655388672039),(260,1480779325776184915966646556950532),(261,486444291267928105),(262,70125113998062017867710609),(264,117110874611776),(266,124259244064870),(268,128108474212454),(269,16980344942),(272,69825297080375),(273,869297544702009446),(274,16577388646),(276,2576158207064451599520435404087331),(277,129205368479907),(278,138546786828312),(279,51682751012893),(280,138548733771860),(283,128106594902118),(287,10268696641),(288,572022031177711707),(289,8744783633163631558812),(290,101162318356581),(291,869280500257456156),(292,574467049787519289210976862233),(293,10256772556582583205911),(296,65289927318518904304894054),(298,12886352040),(299,92364614205468),(300,3691241497),(301,69827377668156),(305,8389361724),(306,18444864046566870888793636277804122116),(310,995415928467324956),(311,35666780058360824750874646),(312,968384432145981542),(313,34088551759894),(317,184668477657915415),(324,9371909869726342111260),(331,38387748699818461449666583),(335,128108473950310),(338,861643747511425980842923098129),(339,16577650790),(340,1148520721666203814),(341,17114783846),(342,9076870049839205630051),(343,38387896044061079367925786),(347,486445391383642117),(352,8389091357),(355,1842007984809713670),(357,314472437053715391421757112350),(359,15235047526),(366,1135008272509534236),(367,1148538314053574813),(368,531457195314110505),(371,7986782249),(372,247614002898441529851627380742),(375,158475367750253137817556353030),(377,90714608574489),(378,9076667383459068846182),(381,5131927532009765416687702043328540),(383,609124836751468527543121002599),(384,77078097640790621894656103),(388,9076640358562769789097),(389,117112149827753),(391,140200551866512),(392,1338775221149491369546317373259782),(393,140200551833744),(394,3712099428354327038978174113513488),(395,549710667369599465110792233001),(396,1031445275377049801),(397,17047609515),(400,21103887980270949476648556491102617606),(402,69825901346854),(403,106115691405456),(406,8389492827),(407,117112149655684),(410,69822679736361),(414,106115422830736),(416,89070240825411),(419,117656267964483),(421,108312768168068),(422,109412279795844),(423,140204712763585),(424,124805442584708),(429,90164248772632),(432,50583239761925),(434,11953868503918762827780),(435,106115422937258),(436,11953940565911115702276),(437,35187056746520),(438,1139536613565079654),(441,9335110973117842399401),(442,4353931536691911606319),(445,116561924391109),(446,495452590638030889),(449,179226167279687),(450,179227241021511),(451,179227241136199),(452,118210990497894),(453,14362935495),(454,131406874861670),(455,314467298676188102336335446022),(457,6778691661),(459,74355948497810651966595173),(461,328801260268757017),(464,1024073),(465,42706581381260764767256206444975734868),(466,1148557008100139191),(467,9445881518896952336540),(469,1024110),(471,59928551694344),(473,40878588648440802345218801248832348262),(476,1824016129241743426),(477,1031442525658071142),(478,112710814679172),(479,16979304528),(481,10884146518071693852718),(482,50582434062361),(483,120407396073604),(484,129203489095812),(486,135255635476684),(487,752157768458772502),(489,106115691372688),(491,990910679707459686),(494,495452590436704297),(495,110621361574204083337199662),(496,74357682694423812112171088),(502,1416248422261037954809957815087537093110603782),(503,32039854998548797636984838),(504,609136625364764877852272533606),(505,1031441426146426982),(506,267414998159990233612389916676),(507,6174253073),(508,50583642038297),(509,6493974569610130817105),(511,74357608893936716647546982),(514,116556756066369),(515,1031432078150107238),(522,97926090784102505085403161),(523,69822679605273),(524,9740205152634352631824),(530,135255098613907),(531,56629211357231),(538,8781681621611203313766),(541,125908377215145),(544,19608202248868864492167374729828679684),(548,160630392761879080258980720859537203134470),(549,144296672996196846842235687431966172512262),(550,76775239122699144586920038),(553,999917329072070758),(554,9076843045279576490057),(555,729663412841750553),(557,4362526751),(558,1153060608130441318),(560,77380661402830223900852417),(563,954869235217309780),(564,1139497023025258560),(570,69825163092041),(574,139648849649790),(575,69218825461705821370638420),(576,135255098613915),(577,140204712886465),(582,1148547113166618726),(583,1108009766368280661),(593,609138438974449860729123446820),(608,15906668763),(609,12913288357382577635358),(612,122610177982622),(613,139652943790238),(615,1062975419631042662),(630,69218936178212807294337126),(631,76775866397583089014980710),(634,8781695138458540515430),(635,77380661402820878118953063),(636,45942981566482348939558953),(639,35738154917943),(640,901221),(644,454911396825112612),(659,4353927053985890951215),(662,8781618563517892575334),(663,7933005281335363051622),(664,140201826738278),(667,7933005282983690838118),(668,125908175741030),(670,1071982617677865062),(671,14362271847),(672,7896035226495378194534),(673,135255702519910),(674,828762947690086502),(678,74355948511322001544380519),(682,1031433178601300070),(683,486444291267928132),(686,77078356084379180418392221),(692,1638467),(696,855785096552456294),(698,68726658211932),(703,104465886945382),(706,563017030409297997),(716,10872922136),(720,100616656568422),(721,9076870068531105128550),(722,13503584176538450182190),(723,207996898847158481117142654980),(724,609136625364445089288950341687),(725,139654017663150),(732,869069574690450234974570872898),(742,124259244089446),(755,58830785101883),(757,1062975417483559014),(760,16040419431),(764,609131789255712101706524459154),(770,135250803048580),(773,1031448570488660053),(775,1148506975220301878),(776,8389353532),(777,572024230804946975),(778,68726724984861),(790,69826371108926),(791,531476438915391510),(793,212945636025510547506212257796),(804,207996898847158477818741964804),(805,1751958535203815490),(806,14499438098204019703812),(807,3691323427),(808,1825580282690812405835944039596036),(809,14647012050793696116740),(810,1806001730732261442),(811,1783450743219552262),(812,15089733908562725355524),(813,1841997538375368710),(816,3252489),(817,3350793),(819,8781695123062290407526),(820,1751925545827958790),(821,1765436344710070278),(822,1416263397510015110795787462775658622694244356),(823,1805968741356404742),(825,19608344257929180757610945773991755782),(827,3252503),(829,38387379674844650994384902),(830,9076766462650938220691),(832,1076460377775333538),(833,158470228893074475671022075910),(835,30829600855720030204313616),(841,131403519107230),(844,106114751733918),(845,8191327264458147430550),(846,89070240825351),(849,3252549),(850,3285317),(853,3252551),(854,3285319),(856,2190762707686528517534346698260484),(857,1769972933713297474),(858,1783483732595408962),(859,4362584123),(860,3187055),(861,1837526928123854914),(862,70125667436400930001584260),(866,900808995714924616),(870,756693807639068712),(872,1144003375592931454),(873,1026909785281298532),(874,16510525602),(876,729668911339962396),(879,1148557006153908407),(880,963859390498111574),(881,864780198695960640),(883,16510107801),(885,954852191243370580),(887,135255098327202),(889,990910679573217442),(891,125908242702482),(894,819744202422255670),(895,855784545655636070),(896,609138739435355138468470538358),(898,7382474789),(899,69827377668125),(900,106115422699664),(901,729666712316706840),(903,423386199433338905),(907,124258908299366),(908,115461003173990),(909,990910129817329860),(911,7933059333877948137574),(913,35737819275296),(920,12550676639),(922,4362313753),(923,74355727132313289255886884),(927,9076766468696171503718),(935,105785658223675876562960414),(937,7379400246556732235804),(938,135255299866726),(942,125909316288644),(949,1053962173800874068),(951,1058467421017628829),(952,9335106465120168443968),(956,539805937723979224424136081492),(962,1148553160882380863),(964,1107991623957405862),(973,9076816006643677257830),(974,1148524020133814374),(977,22542404493329),(979,9076653869361651818659),(981,7121285486749557244006),(985,76473302901284455144685592),(992,68726255288380),(997,8389304379),(998,140200283398314),(999,135255702675666),(1001,116559575195732),(1003,8560307181928007909478),(1005,8389435451),(1006,69826370822199),(1007,59380406231075),(1009,69822948237350),(1019,100066431017014),(1020,69827176546398),(1021,4161200135),(1022,1062975420436652134),(1023,129757741391974),(1024,314472437053688362126472077353),(1025,1107991623957405735),(1026,9076667383459067797540),(1027,1053962173263970376),(1029,69218382699329952165290086),(1032,21762362033678585266511876),(1036,163424709612943488351884935172),(1042,163424709612975018497682907140),(1043,163424709428498565612926271492),(1045,105564458917952),(1046,135255299866787),(1047,50033617797149),(1048,5167644701),(1050,56631425949743),(1051,4353823461296977666073),(1053,495452588020785193),(1054,8389304349),(1055,262470491963644302907209203716),(1056,14499595754981800034340),(1057,163424709428498568361369796612),(1058,262470491963644309505084358662),(1059,8412670153102609055896),(1060,125355601207443),(1061,13221142610),(1063,495452587550883862),(1067,827472),(1068,139104060350621),(1069,68723839049753),(1070,8523710567),(1071,100065961246871),(1074,51682751291421),(1075,2028451431934207563698445481984004),(1076,140754468642973),(1077,74356833941526189823950994),(1078,2089330845373127306826069313716228),(1079,3984960640165334990854),(1080,311980235037580650697946431494),(1082,423382350337441809),(1084,314467902622544037392832135174),(1085,102265050898493),(1086,105563384610880),(1087,6778552361),(1088,27204003916433218269806615),(1090,118479416344697775543418886),(1091,5839167556),(1094,12349415587),(1095,1837526928325255234),(1096,1024080),(1097,14610114073343052464134),(1098,163424709797464981081071755273),(1099,118210252169369),(1100,3763523139640452431888),(1101,314473947251642101741538902022),(1103,1148557009173881015),(1104,9076626847213192241302),(1105,8560320698775009566884),(1106,12953395364),(1107,68727664844860),(1109,25993897577256564964868112),(1111,1053962173263577112),(1112,262470491963644306756775067654),(1113,1053967671761666148),(1114,532509),(1115,1053968221517553861),(1116,1783485382601162818),(1117,1053962173935091798),(1118,163421989087109479419942584324),(1119,68726255484993),(1120,59380540940329),(1121,69827176357950),(1122,8389140505),(1123,8389304388),(1124,6088155213235491242012),(1125,1134990673343651864),(1126,802215371997000541179077722137),(1127,140204713017537),(1128,968378385771602070),(1129,69826236964944),(1130,1058467421017579604),(1131,102816619421853),(1132,69822948237334),(1133,69825297104947),(1135,17047478427),(1137,35738288791561),(1139,9408947493956786569403),(1140,30239724216328),(1141,884753),(1142,1463728159052103746),(1143,59380540940324),(1144,6913040425),(1145,262470492258837264976979705860),(1146,135255098581139),(1147,8560320698775009304709),(1148,100063477383175),(1149,1157555409315651738),(1150,11342651420),(1151,9076667383459068895334),(1152,884809),(1153,12953354393),(1155,106115422937242),(1156,56628540153892),(1158,64874877435911),(1159,1031440875853652052),(1160,463904850171019305),(1161,463910897484898329),(1162,968375087236694169),(1163,40136872370201),(1164,67627213692964),(1165,8560320698774203957381),(1166,40134926082070),(1167,2751668229),(1168,9076653869361651851427),(1171,40134926139417),(1172,97926681079912863791128601),(1173,40134926114841),(1174,1139539913710534820),(1175,68726255484964),(1176,55531511914569),(1177,8080628770220660129857),(1178,4362584093),(1179,6913040420),(1180,8154447287659701805158),(1181,8597209677274547552358),(1182,62870636594530327214759972),(1183,11207516196),(1184,486444290798067748),(1185,35738154917919),(1187,486445391383535689),(1189,17047142519),(1190,968375087236694163),(1191,6174613536),(1192,463906499706937385),(1193,40134926172185),(1194,4362559543),(1195,15369511081),(1196,6174728277),(1197,1144031961552748629),(1198,4362567709),(1199,64878568857667),(1200,752166013118111794),(1201,12282306724),(1204,139648245416020),(1205,69825901404230),(1206,77380587575316035059482780),(1207,47832447033369),(1209,292180146544197145004463169561),(1212,9076766473646993752159),(1213,4899504136),(1214,40136738152473),(1216,8255144021),(1217,8389304402),(1221,40136872370193),(1222,16980344941),(1223,68727664508957),(1226,9372085528807870210174),(1228,47832447000584),(1232,16040419490),(1233,124259244064951),(1234,74356907868128911550578713),(1235,1148520721598955670),(1236,531472590490353686),(1237,67626139820100),(1240,129205166956698),(1242,1076430138118160446),(1244,117108189134872),(1245,121510733267131),(1248,4353854987594686259231),(1249,69824827531334),(1251,1148548761763111102),(1254,130307900031163),(1256,60477233504294),(1257,1153061709319946430),(1258,1031417784297619619),(1259,68727664902229),(1260,9335106465120168116248),(1264,139648849617022),(1267,1053962173263609884),(1268,1053962173263855674),(1270,1941584),(1271,139648245416001),(1272,1507365),(1273,314470320990737138909272211462),(1274,55531042054180),(1275,571987392601645097),(1276,1053962173263904832),(1277,6174711827),(1279,56628808589347),(1281,2751668241),(1282,314468810017930061360973086726),(1283,531481387657117734),(1284,3763460089245669244944),(1285,69827176489022),(1287,109406776270916),(1289,12348366886),(1295,9335106465120168362038),(1297,9371977414924458672254),(1299,5704925213),(1300,954846692409614360),(1301,1053962173263822902),(1302,9076761955752708718744),(1304,9076626847204601176072),(1305,59380406698025),(1307,204807),(1308,5839167517),(1310,139103993372892),(1312,572022027821768727),(1314,761199056936648728),(1315,745557),(1316,7181475876),(1318,4353895523839958990921),(1319,1053962173263708200),(1321,9076816000596632109202),(1322,2147688455),(1326,6174711875),(1328,21103969149527676949783973099494047750),(1329,69826907693103),(1332,69826907693087),(1333,1031441425005477912),(1334,69826907955262),(1335,9335106465116410019864),(1336,1062975419295498403),(1340,98531808194118316653608998),(1341,35738154917935),(1344,105011884277863),(1345,37935902826501),(1346,7181475881),(1348,13221158997),(1349,4362559513),(1351,17248551039),(1352,5704925261),(1353,17248018497),(1355,6308929613),(1356,116559104868380),(1358,51683154108448),(1361,4362559517),(1362,2751774725),(1363,68727664771149),(1364,4228112409),(1365,8389361693),(1366,12953510052),(1367,12953509925),(1371,61026049794084),(1372,531457195313979417),(1373,954869234881167414),(1375,140200686051494),(1376,1024059),(1377,572024230805069886),(1378,30238650343432),(1379,8117522257818525302825),(1383,68726725247061),(1384,8389492821),(1385,68726725189692),(1386,1024085),(1387,8389492795),(1388,6308986953),(1389,335879),(1393,6174269463),(1394,8389607509),(1395,8389304380),(1397,68727664713788),(1398,572013781484757033),(1400,900808995714433052),(1401,12752216211),(1402,68726255534121),(1403,69827176546391),(1406,14499438109751106387972),(1407,56631627276329),(1408,9076761955202013356184),(1410,5704884256),(1411,22542136057861),(1413,4685950428514630565959),(1414,7822288782596716560530),(1415,15704875175),(1416,215510050996295),(1417,212947450041573385342862540804),(1418,255041340828938943801141018628),(1420,35738154885151),(1422,9335119980317432561722),(1423,1946361878),(1424,40134926188561),(1429,4362584089),(1430,140754468692181),(1431,901193),(1433,572022031244836955),(1435,454907547997511750),(1440,531481385576554537),(1442,572013783833829398),(1443,74356907868128918665347224),(1444,6308831264),(1445,35738154885167),(1447,68726725304412),(1449,74357092340076004971380761),(1451,69826236964937),(1452,139103590523037),(1453,8389484604),(1454,563009333827960900),(1459,4362567697),(1460,16949360856853033301863918540675104772),(1461,1024029),(1464,3800421132487614578713),(1466,1148536115432972441),(1467,10872184860),(1468,40134926188569),(1469,6308372489),(1470,11953940565911115702281),(1472,7247896585),(1475,4353845982594790400069),(1476,69825095925789),(1478,59380406312996),(1479,59380406591556),(1480,68726658211900),(1483,15369437347),(1484,40136872239121),(1485,69825901289545),(1486,9076667383459068715158),(1491,40136536825881),(1494,68726389776420),(1496,9445602263284059660464),(1498,8523669605),(1500,69825901060151),(1501,7248584771),(1503,828762398336139292),(1504,125355198021660),(1508,5172623587369781955030344277614759),(1509,68726255427657),(1512,563009333827960868),(1516,13540234422471194910724),(1518,140754468823269),(1520,9076667381809868628134),(1522,1144042962843959422),(1523,14832623771),(1524,4899520580),(1527,8744783631513827106972),(1529,490932495651774489),(1531,59380406591561),(1532,55531042054185),(1533,55531041751045),(1536,17181941965),(1540,54429986775078),(1541,12953395363),(1542,117655663714311),(1547,138549337989244),(1548,531454995149824019),(1549,973056536625236998775969464324),(1551,1941614),(1553,33249371154506182163677190),(1555,1053948428227485850),(1556,463904850170945558),(1557,104466155495577),(1558,12818325564),(1559,69824827531286),(1561,69825901289531),(1562,8523849757),(1563,100616656625688),(1564,105563989155904),(1565,100067035119783),(1566,14647039066893768007684),(1571,7248519201),(1574,51683220758553),(1575,139654957072576),(1582,64878099054599),(1583,117108861239320),(1585,864784048261840960),(1589,959355791541944348),(1590,10268344348),(1591,92369245077544),(1594,9335106465116342353948),(1596,140200283398297),(1603,6789131488036454203420),(1605,116553869918232),(1609,968378385771602067),(1613,6174761045),(1614,128658095587499),(1615,1153060609338499290)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2482383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10427a847f1019 0xe8c2c9859b0432 0x1e321d1c641102a 0x1eea23fc80d0006) (w 0x2ccc35a43a38746 0x16c42b985831616 0x12762cd83830d56 0x1eec3f584670745)) (q (w 0x10040108b688747 0x16d40ff850b0b3e 0x4940e787df0b62 0x1c342338773036e) (w 0x119e32088150afa 0x23040d688a50ee5 0x203c2be846711de 0x11a400e87bb0746))) (q (q (w 0x1cea00ec0d50f76 0x119e3a183a38006 0x2752234c14b0ef9 0xe2c01881ed07fe) (w 0x22dc1b883790792 0x107437b85170a36 0x17442e7841b083e 0xde611d85268063)) (q (w 0x10ac2098411107d 0x104623784da87ff 0x137220fc4b71665 0x23b41b444118822) (w 0x4e411143698686 0x22254c29305ee 0x22e2266c2930dbe 0x25c18a44eb8d56)))) (q (q (q (w 0x1d5c17d82cd07a6 0x232436f80c90ec2 0x7d41498c0b155a 0xd741ab866c85f7) (w 0x14b43a883ed06b2 0x37c0e685930b2e 0x236413a82210fba 0x1d343748a0b082e)) (q (w 0xb94301825d0bba 0x1c9218ac0030eb2 0x1d1c0fa8315048e 0x324635424785f6) (w 0x233c600824305f7 0x1d843208c0b0906 0x1d7a121c75b048e 0x90e3ad82430fb6))) (q (q (w 0x13841ac835f0131 0x91e44682fa8133 0xe1424b848b03bd 0x167c2cd84450596) (w 0xb2e31286230b2e 0xc5635d81970cb1 0x1fb21f6c3c90b1d 0xc4c14144fb929e)) (q (w 0xf7e1ef85b08627 0x1122281c5791201 0x2dc407381db03ba 0x76e1c08b990bca) (w 0x2cba0eec2fd0c71 0x7a401443818b26 0x3940ba40299016 0x74c3568a7882eb))))) (q (q (q (q (w 0x3cc319867909d2 0x112624a8aa681e7 0x90624482410659 0x170c2e080470889) (w 0x12ec57b841f0c5a 0x122620485b2808f 0x1c02286c4bd1381 0x144629e822503d2)) (q (w 0x12ba289c4e70bcd 0x1fca1dec3bd078e 0x2032257c7eb0922 0xd4228ec73b0036) (w 0x6c39e4351859e 0x3400a834c8a43 0x117c1284015802e 0x12fc4c5865a8a47))) (q (q (w 0x210c1b088448a4f 0xdc0b58c9b13f6 0x24ec0bb403783aa 0x2141538561031a) (w 0x5240a2815282d7 0xd8625f82ed15c6 0x1aa402983af0d65 0xe62029c3871132)) (q (w 0x2d021d7c39d16fa 0x19cc2738a051616 0x102420084bb097e 0x2c42273c59b0806) (w 0x226c29286b30a1a 0x75c2df85c10bfe 0x139c192862d0c4e 0x100c2048401083e)))) (q (q (q (w 0xaac3aa43258b36 0x84610882688a4b 0x186415984a10265 0xbf4320834f139a) (w 0x57c62f4133919e 0x216425089d90192 0x5743a08a290c36 0x27341668934869f)) (q (w 0x186443489d90e4a 0x1d04514834f1526 0xb54078415d82ba 0x28a44dc815d0e56) (w 0x5763b78a6e81e3 0x14c42068c470859 0x5cc0ae898d10de 0x1d0c372872f0652))) (q (q (w 0x1ce4523859901e2 0xb14573415d81aa 0x35439c815d0e82 0xd7c4d5858482bb) (w 0x1adc0ae872a82e7 0x9c385415d8e4a 0xc4c053894d014a 0xa3c0f48271046e)) (q (w 0xb9c39e40278712 0x1cec01387270776 0x17642eb87430bb6 0xb9c39340a58baa) (w 0x17642eb8743004e 0x29e2ed873b0baa 0x1040f688f50e15 0x1754053873d0776)))))) (q (q (q (q (q (w 0x29e2ec85db0e76 0x246a16ac40b0759 0x1cf2173c1c90432 0x9c39382e7039e) (w 0x1d0c05380a5039a 0x176c39d85d50bae 0x9fc31f40278bb2 0xdbc16a427f82de)) (q (w 0x131404a800d00ba 0x41c046827f098e 0x7bc01385d1010a 0x17541c480a7014a) (w 0x1cec2eb87430bb2 0x2fe439c40278bb6 0x9c39980410e7a 0x35c2ec81e90e4e))) (q (q (w 0x1164064846a80bb 0x45c02e835101fa 0x1cec2e880270baa 0x57202ec5d90bb6) (w 0xb34046c3230576 0x269c37f80a58e56 0x1cec2ec80fd014f 0x1d0c55f872d0bb6)) (q (w 0x176405341ef8bae 0x175c3a18abf0e5a 0x153c1c0817c814f 0x9c39985d9051e) (w 0x153c522826884ff 0x9fc141863502fa 0x1740f780a708a2 0x1cec2eb87430baa)))) (q (q (q (w 0x176402080270bb6 0xa0c15480a480bb 0x1d0c55f872d0baa 0xe3431f40a58bae) (w 0x29c052827d04fe 0x1042eb87430baa 0x2f22052c05d0bb2 0x2942e88117020e)) (q (w 0x1d0c2ec85d500ba 0x1762ed873b0bae 0x1cca052c3ab0e81 0x175431f80270702) (w 0x1cb2083c5d70e86 0xc34181872b011a 0x175c3a18107059a 0x21940698724811b))) (q (q (w 0x1cb414686de820f 0x29c0f6870b020e 0x173438b8739089e 0x1742ec85d511ea) (w 0x176c39d808d0966 0x2b9202ec5d70e86 0x126426a40a78b6e 0x29c39c80d50e4a)) (q (w 0x12cc201805d0e82 0x9e0138733011a 0xeca02ec1130ae1 0x1cac30186290b26) (w 0x8943c48be1059a 0x23c41a8854103da 0x1cf42eb88490396 0x2fa046c727051a))))) (q (q (q (q (w 0x2a8c39240a7861a 0x1d0c053872b186e 0x169428040a781e2 0x4dc49640bf91e2) (w 0x13c43e7848f0182 0x73414580bf0e7a 0x29bc02285510832 0x198400086dd090a)) (q (w 0x2d9c4498169058e 0x182437282b90656 0xa8c16680a70e4e 0x1ce40ae82d105a6) (w 0x1c94078874301aa 0x2fe11585988003 0x28cc060c3890559 0x40c2c9873311e2))) (q (q (w 0x269c2d889010e7a 0x29bc587898d0aba 0x1f3446b812d017e 0x57416680010e56) (w 0x1c9c07887430e4a 0x26a000c8b5014e 0x26e00081f50192 0x226432d8b370d75)) (q (w 0x2d245c48184814f 0x19bc50288450d0a 0xa3453540bf8806 0x1cf2081c0010e5a) (w 0x41e39981030156 0x184c089c5c50595 0x246431388c31466 0x23c40ca873b0976)))) (q (q (q (w 0x1cbc46787430afa 0x128424281b70722 0x4840898a32822f 0x1cec25d86271186) (w 0x1cac49b8603032a 0x159444f83670e86 0x128408b856d0ac2 0x1cb4013872f13b2)) (q (w 0x7439281070722 0x1c9c0db84290002 0x143416541138136 0x6540cd873b0c56) (w 0x1b94397861d0b3e 0x227c3a141178722 0x17142048593022e 0x28cc42b85b10b7e))) (q (q (w 0x1cb40138a491182 0x400e8725020e 0x26c39381b70852 0x186c2b684fd0982) (w 0x40c39e409b8226 0x2343a1409b8136 0x2ab4146802b0dbe 0x1d52046c0010e5a)) (q (w 0x2f4142828703e6 0x2e5c0e4870b0172 0x1cb40468aad051a 0x2abc396408d8002) (w 0x144c61141038002 0x298c534859b083e 0x1cac01386e50e5e 0x4396808d0952))))))) (q (q (q (q (q (q (w 0x190418189d2820f 0x1cb408387430227 0x44c39641078002 0x210433541138002) (w 0xb341e98a6d012e 0x29a4288873d05ea 0x44c3a1860314c6 0x12a43958103020e)) (q (w 0x26c39c808d0526 0x1cbc01380010e5a 0xc3409c40018dca 0x236078872c804f) (w 0x1f8c31481cd0f35 0xb9457683890137 0x29a4536867a8207 0x317a083c57d14c6))) (q (q (w 0x45e39381139816 0x178c0834137833e 0x1ca4372872f05ca 0x44c39c41078002) (w 0x2e02089c72706b2 0xe7c1c3889909d6 0x12fc2cf81130732 0x674397862b0c52)) (q (w 0x1ca42f18a6d0806 0xa9402b839c8227 0x1aa432f86c3070e 0xd641ae86b30caa) (w 0x13ac1c3405786ae 0x187c02b83990a0a 0x44c2df85ff0b66 0x674304872f14da)))) (q (q (q (w 0x44e39485e30806 0x189402b887503e1 0x15e20185b30b2e 0x135439284870039) (w 0xbac02b84b71712 0x1b94397811305da 0x100c0ce831d0c12 0x7340be40578e52)) (q (w 0x164c4c58b2106fe 0xed41db841f017e 0x262c02985b4817f 0x100c05380538806) (w 0x29c2b785b4814f 0x136a05fc403017e 0x153c05f84bf028a 0x1cbc02b81f5066a))) (q (q (w 0x67427e831d0dca 0x1ca42f187330806 0x15c2be8b5680af 0x12744b540578e66) (w 0x67439780bf8bc6 0x6e441f41138e52 0x17042ff822901d2 0x18b446d81530b7e)) (q (w 0x12fc0a481450c56 0xe4c53683350642 0x3a61668327012e 0x5bc2e8831b0319) (w 0xac442f88df1876 0x148c39c80e90566 0xa9c1c481070e56 0x1b94397872908ce))))) (q (q (q (q (w 0x3c439685d70c3a 0x89400040e983ea 0x13d42b384ee8293 0x217c46f816f0ba2) (w 0xe2415382b30562 0x7342c981ea82a7 0xe24153812709ea 0x36c4bc88da82bb)) (q (w 0x5f40e6827304ea 0x5742e880850b56 0xa9c30e82cd05f2 0x1cb430e81530712) (w 0x41c395872901e2 0x119c39382a7046e 0x18740a4872901d2 0xde417740858bae))) (q (q (w 0x2d1414b814d0912 0x17d439d84bb1866 0x1384089826b0002 0x3c42eb80850b36) (w 0x18fa042c3910dca 0xac42f888e702b6 0x300425840e98566 0x13dc29241138c32)) (q (w 0x30045ee88af08f2 0x11e43aa41538c32 0x18646008bdd115e 0xc94613835a82b7) (w 0x166c3ee88d30e56 0x11ec0a9874302b6 0x1b943978bdd115e 0x15b46008619063a)))) (q (q (q (w 0x439485dd0c2e 0x44c214813682a7 0x439486e50b32 0x190408387428227) (w 0x7e40e6816a826f 0x302c39381b715fe 0x41c3a184610226 0x185c2b080010e52)) (q (w 0x1cac09b8c01115e 0x21402b41078e7a 0x327c0ee80578e86 0x190402b40858002) (w 0x1cf40008107010a 0x42418056810b 0xad417c8c9c80af 0x11e41e589bb0ba6))) (q (q (w 0x54c260410788f6 0x282c3aa41138c2e 0x1d0c39e860305ca 0x1cac0898641026e) (w 0x43948479020e 0x1c9c2cd83dc820f 0x255c3aa84df0227 0x1cf423384210ba6)) (q (w 0x41c24180570e86 0x1eca083c0010e52 0x186c02b873d0b16 0x212c39c4057820e) (w 0x103437b841b125a 0x233c23388f50ba6 0x13c400087290b16 0x41c4578107010a)))))) (q (q (q (q (q (w 0x7040e4870a826f 0x44a0a9c51b11ea 0x54c26f804112ae 0xf94467874308ce) (w 0x15c04281370b1a 0x15e0008729020e 0x1b9439783250b65 0x233a042c0570baa)) (q (w 0x2160428743183e 0xbf427c825d0e55 0x17b4043873b059a 0x1d0a043c0570c82) (w 0x2142c980870b36 0x284a043c0a5010b 0x9ac04382a103b2 0x2a94589408783ea))) (q (q (w 0x14ac274803916f2 0x177460c895f07ba 0x213a052c08703b2 0x21c05281d901ce) (w 0x624349808e810f 0xa6c19d83390322 0x22ca047c6410906 0x300430b89bb139a)) (q (w 0x46c1d840a58c32 0x6b402183fd04d2 0x7e40fe85b30fde 0x21c0fa803f165e) (w 0x764295837f06fa 0x344487403f8bba 0x1824575898f013a 0x16cc19289e0820f)))) (q (q (q (w 0x23c14d8b9712be 0x44c06780188227 0x177414d80c5172e 0x7644278035010e) (w 0x44e01f883b059a 0xd4c06884310f75 0x121461c81c114e2 0x44c3e18c1f0c36)) (q (w 0xf742df8087020e 0x198c20c4107807e 0x16cc1c184090d5e 0x27440834113965e) (w 0x1d3c26d410783b2 0x21c08281128237 0x44e0ec85dd0a56 0x7f43298b7b0cad))) (q (q (w 0x44c0758443154a 0x534274810705ae 0xf74295883b006a 0x7642ee884f12be) (w 0x1c940738758806b 0x2114201841081d7 0x165402788310402 0x5e4583817903b2)) (q (w 0xd43a187e5020f 0x76413c87e305c2 0x2444171826b11f2 0x120a089c5dd04ba) (w 0x2140bc84d9090a 0x164c320863d0966 0x97448882cd006a 0x1f8408341138226))))) (q (q (q (q (w 0xb8401a81130e82 0x9ac47c81d904f2 0xb0412e891105c6 0x1ec408341138bba) (w 0x254401a81130e5a 0x23e40ec827905c2 0x244417185dd04d6 0x2a94100410784ba)) (q (w 0x7640278b490227 0x5360ec827a826f 0x54e1a283490a51 0x9e4170814d026d) (w 0x54c12e826b11f2 0x46a0a6c5dd03b2 0xcb42d6815b84f6 0x19bc22486b30d96))) (q (q (w 0x165402785fd0cd6 0x271c3de86411036 0xd42c9814d0966 0x23e43f182e112a2) (w 0x244417182cd04d6 0x97413c80e702a6 0x4da0a6c5dd03b2 0x12cc13d81d902a6)) (q (w 0xd42c9814d0c7a 0x9ac47c827905c2 0x76412e8911059a 0x27c0fe41378bba) (w 0x16b426e409f8d06 0x26e439c849113ae 0x2143a0414d8bfa 0x4dc396809f029a)))) (q (q (q (w 0x23e41708951006a 0x97448882e304d6 0x21608385dd03b2 0x13c0a984030225) (w 0x19bc365815b03b2 0x9ac47c82e1009e 0x9e4073891105c6 0x2143a185dd04ba)) (q (w 0xfba027c1d90fc6 0x110c2e584db0c0e 0x472042c5950a3e 0x9e41708085154a) (w 0x2444171826b11f2 0x2160ec815304ba 0x1ea083c0cb009d 0x19dc33786c90986))) (q (q (w 0x291c216824b0cf2 0xb8403dc49312b2 0x177413588f904f2 0x2444027810505c6) (w 0x1f8c083876104ba 0x1f8c4b4410783b2 0x41e027810703b2 0x23a089c2c10461)) (q (w 0x13c12e8911059a 0x44c4a8887d020e 0x1f8c170807b009e 0xb8c13588f904f2) (w 0x17740ec825d1222 0x1d2a03dc04f020a 0x254403d809d003a 0x121c2ca83ee8227)))))))) (q (q (q (q (q (q (q (w 0xd40cc84db0226 0x13c082809f02a6 0x9ac47c891105c6 0x7642ee82e104ba) (w 0x1eea089c07b12a2 0x10fc04280cd160a 0x12cc31f85ed0f7a 0x9e401a85930226)) (q (w 0x13c082809f059a 0x9ac47c891105c6 0x7642ee82e104ba 0x41c03d89510e96) (w 0x13c03d8c6c810b 0x32c3e5875e813f 0x1ec042808f013e 0x2444166804f020e))) (q (q (w 0x17fc561404f84ba 0x2162cd803480f7 0x8dc13880610d79 0xa9c39f838900d6) (w 0x23e35286ca80c3 0x193204fc24f03f5 0xe1435489990092 0x25cc4d4825f04c2)) (q (w 0x54417840cd81ce 0x14a41c1870f0c4a 0x1aa400d85c704ba 0xc42083c23b0d2e) (w 0x8ec083827901c6 0x76460c81b50c9a 0x39c1c140e3835e 0x38c60482730a52)))) (q (q (q (w 0x6d40d7864d0d52 0x244c0fc81d91832 0x38e2ee81d9006a 0x1ef2083c2f70a99) (w 0x14843df41138712 0x4de0688c5e823b 0x2620a6c4570e15 0x6c394409986c6)) (q (w 0x3ca0a8c7810f1a 0x42458380f395c6 0x27ec4ac892b02f2 0x1c6436a41538bb2) (w 0x1d420adc2250616 0x1fcc257849901aa 0x1ccc00d87ea82bb 0x1d0400d881282fb))) (q (q (w 0x6264238268830b 0x4220c8c4370a31 0x53c26140e181c2 0x656478875a829f) (w 0x1d1449b81ad1149 0x255c0cac75b032a 0x1d8404287468333 0x279c4dd82fd05ee)) (q (w 0x66e30c8bdd1802 0x1d1c17b828d0271 0x66c3208761010a 0x4e60ca81990e8a) (w 0x17d444b867d1619 0xb341728747051a 0x30cc30187591416 0x1d2421486410ec2))))) (q (q (q (q (w 0x21743b041998272 0x255c3a2419b874a 0x11dc0cd8747009e 0x185c60089e70ada) (w 0x6540cc861917ba 0x1d7a09cc1390e92 0x1d7c2c0813915a2 0x271c3b041398272)) (q (w 0x176418b82cd05b6 0x19aa0cac0350b26 0x250c3748b6714f6 0x73410188668333) (w 0xa14141875901b6 0x6dc0da81af112e 0x1ba435b8737059a 0x1d2c00d87250522))) (q (q (w 0x1d145b38a7b0272 0x9c3a489430bde 0x1d8400d87250522 0x4e43a58747000a) (w 0x291c28986b28337 0x66c07b840f1522 0x9c3a4874d0332 0x1d8400d87250522)) (q (w 0x1d1c09c874b000a 0x1c9414e80ec804f 0x4e43a580ed8036 0x1142f687588333) (w 0x1064166888f009a 0xd40ec83230b2a 0x143b0801b0e9a 0x2d9c32b86610cb6)))) (q (q (q (w 0x9c58c8b4b0dd2 0x1d12013c1390e96 0x2a72013c0270332 0x89c437419b896a) (w 0x1d442318194833b 0x13644a787590966 0x6c39284870336 0x4e43a58027063e)) (q (w 0x1ba416c81f9033a 0x1d2c0ec80270e9a 0x13407741958272 0xca4471814300b2) (w 0x197c1308c290036 0x7f44888afd0cea 0x1ba40ca81d9154a 0x4e43a587450e9a))) (q (q (w 0x16643d874a809b 0xc3418080fb01d1 0x16400287610bde 0x1d2c00d8725004e) (w 0x66402687470272 0x183c6168110804f 0x1c943a380c5019e 0x9c00287610036)) (q (w 0x13643d874912aa 0x18dc02cc593183d 0xaac21484b108ee 0x186460080270c82) (w 0x16a2074c641119e 0x1d141218041053e 0xc3ac82a70c06 0x20041aa86ba8223)))))) (q (q (q (q (q (w 0x10d43a8837f0a4e 0x9c3a686e9089a 0x7d43ac87610bae 0x5bc2e881028273) (w 0x4e43ad80a70ea2 0x73406d84b30b26 0x290453687dd00f6 0x27dc13a82770442)) (q (w 0xc3ac82a70222 0x1ba413582e504ba 0x180c2eb80270e9a 0xf4c40140a78ec2) (w 0x1ba4335809703f2 0x21040138747044a 0x1d1c3a68aaf148e 0x40e2eb8a6914c6))) (q (q (w 0x2ab438b80bd0ded 0x40c3ad81398082 0x3a405387470ec2 0x1740144103804e) (w 0x1d1414980650486 0x29c3a382250206 0x1d2c3a480e9004e 0xa9c3ac404d809a)) (q (w 0x309c3b085430006 0x2bcc05e80bb05fa 0x229414c8c0b190e 0x2fa43a840a78e8a) (w 0x162c277837f0712 0xa9c20385eb06a6 0x1d5205ec29f0082 0x71c0df86d90846)))) (q (q (q (w 0x1d2a05ec2a7017a 0x3b40268027014e 0xbf41d340a78e8a 0xfec2da40e98c82) (w 0x9a408a8119061e 0x11e437b82b3131a 0x279c03c84250902 0x24f203cc0cf0ba6)) (q (w 0x146c0b4830f035a 0xf941f184dd008a 0x186c201848507d6 0xaac1b6858d0ea2) (w 0x11602680270082 0x1e41e584b11479 0x95400d8725008a 0x13421480e90e96))) (q (q (w 0xaac02080a703ea 0x20c0404045804e 0x116022875a80f3 0x20644c89170d05) (w 0x2040298597165d 0x17745238361129e 0x100c1df8335000a 0xc3ac844d0ea2)) (q (w 0x1ba43ad80450ec2 0x7d413580270e9a 0x29c3a98045814e 0x3b614d81aa81d3) (w 0x105c0d88a0303cd 0x1d6415380ed0e4a 0x1ba432087610006 0x11402680270e9a))))) (q (q (q (q (w 0x164c15640ed814e 0x73c2808507039a 0x40e1c4857d036e 0x14042848ab70895) (w 0x1d6420781b7150a 0x191415581830206 0x3a41c880ed0e96 0x134013874d0dd2)) (q (w 0x185a053c0a7008a 0x10a4053861912da 0x1d62022c04509fa 0xaac15387610006) (w 0xa346158188814f 0x31e43b040e985ee 0x10a400d84050e4a 0x3b60228747009a))) (q (q (w 0x3b43a5822301d1 0x1143a3804d0852 0x2e5c373404d804e 0x1d2c00d87250522) (w 0x1d1c112804d0272 0x2d3a013c027008a 0x1af2022caf50b0e 0x8dc03582710e7e)) (q (w 0x16042fb89d6809b 0x9c56a875e81d3 0x9c1238756804f 0x40e20d871e81db) (w 0x67c3a3822514a5 0xd445cb81a30eb6 0x9a439280d708ae 0x1d5c37480d10192)))) (q (q (q (w 0x7b436a4115804e 0x1d1c16682250506 0x9c3ab89550d6e 0x317a08ac1150e92) (w 0x34406480d708ae 0x1d1408a874a8233 0x2dc39240ed81da 0x45627f87470522)) (q (w 0x1d5a0a1c5d714c5 0x5a616780270b9a 0x1d1a08ac2b90229 0xb3406d80eb034e) (w 0x191419481090556 0x1c940b486190302 0x1d24013875701a2 0x3ae3a580ed022a))) (q (q (w 0x3ac63a826d02bd 0x1d2401387570ebe 0x3b4009874b022a 0x1d1a009c74b00de) (w 0x1d5438b80a7814e 0x4c08c40eb8082 0x4e01387570e96 0xfd2053c225014d)) (q (w 0xfba076c1810e46 0x279c2ce859508da 0x162c2c685b10b6a 0x4563a686e90ada) (w 0x146a0afc59b0435 0x2aa43a88371022a 0x23145958ba70ebe 0x4640e084f30026))))))) (q (q (q (q (q (q (w 0x1d5c06887250e96 0x17d41444115804e 0xa3c04588a10bde 0x42406d81150e8a) (w 0x46439281c10302 0x4c013875701a2 0x109c40c41698e96 0x4243a8804b00a2)) (q (w 0x1d140c0808b021e 0x45439281970382 0x1d5c3a680d10232 0x1d1c3a58013004e) (w 0x6cc324404b82d2 0x15f428385050376 0x1d645268447016a 0x11bc1da80270dd2))) (q (q (w 0x1d6c27085d90b96 0x11c423980130096 0x117c05686f280a3 0x17b42e980ab0ea2) (w 0x11b424280510836 0x9c3ab804b0eb6 0x12c2be875a80a3 0x34458081188117)) (q (w 0xb145ad40ad8bde 0x23cc35186c1093e 0x14140dd83d906ca 0x9c3a680ab0a0e) (w 0x1d6c00984e10e96 0x146028808b0096 0x1d3406880ed0e49 0x6cc0dd80270eae)))) (q (q (q (w 0x1d6c00984e10a0e 0x1d1a045c74b0096 0x9c3ab808b015a 0x1d6c00988c10e8a) (w 0x1d4438d874b0096 0xd4c01387570156 0x1d6c00984e10a0a 0x6044d2408b8096)) (q (w 0x106c2f680d10e4a 0x23ca056c0270eae 0x137426c83d1096a 0x6040688724816b) (w 0x2b2076c0270eae 0x3b405a875908be 0x6ec04581310aa2 0x13843a685070a0a))) (q (q (w 0x22fc00980ab0ea2 0x1d2c025875b00a2 0x1d6c2be80270eae 0x2ed400940518096) (w 0x12c3ad80510ec2 0x9c17d87568027 0x1461468b970097 0x8640bb408b8026)) (q (w 0x7340ec80a70082 0x22c42ca83f2815b 0x2b40fc8c19035a 0x9c3ab874d0dd2) (w 0x1443a340b58b26 0x24042008751016a 0x1604448832d0b62 0x255c06887450e4a))))) (q (q (q (q (w 0x14601387570026 0x1d843a3879d0095 0x4c2eb85d90bba 0x22c3a3404b80a2) (w 0x1ff43a2803500a3 0x164c013875706e6 0x12c3af858b0ad6 0x2cbc3a840b589e2)) (q (w 0x13c42b58593016a 0x2d6025875f0b16 0x2f43a280530101 0x2b643ac8147096e) (w 0x11d42cf859b129e 0x4cc51e8761090a 0x4c18e874d0dd2 0x12c3af8551165e))) (q (q (w 0x2202029c0270eae 0x12dc05986511506 0x1f8c15781d11002 0x444110825d11b2) (w 0x11d453486030b36 0x1d843a3894b090a 0x1d24467808b147a 0x1d343748b2f00a6)) (q (w 0x4c025875f0b16 0x142029c0b5041e 0x1d140d681f9015a 0x1d441b88373125a) (w 0x1d5c05a856700a6 0x146025875f004e 0x1d842d8859b01d5 0x279c20e856d0266)))) (q (q (q (w 0x24c009861b0b1a 0x1d5c028804b0ebe 0x11b433d4053804e 0x175c5348a630117) (w 0x15b42c6876113ce 0x1ba430c861b0c82 0x14404980130e9a 0x12c3af80270eae)) (q (w 0xf82025c0530e92 0x91a028c353141e 0x4c01387570532 0x24e01581ca80a7) (w 0x1d4406883891459 0x100c26f828d031a 0x7343a380a70b26 0x23c428088571466))) (q (q (w 0x14c3a281cf024a 0x9c3ab80130dd2 0x29e025875b0afa 0x4c55f81cd039d) (w 0x29c3b0804b0eb6 0x4c0cf87468027 0x12c3ad80530e8a 0x30f2009c6e9004e)) (q (w 0x73c0ff86d7006e 0x8cc55b85a500e6 0x52c4fa85b100e2 0x1ebc15e8aff036e) (w 0xf043f2801317de 0x15b430c84850aa2 0x2f7441180090efa 0x82c40a40278c2e)))))) (q (q (q (q (q (w 0x1864242802710d2 0x185c004877d0ada 0x782013cbdd1046 0x2adc54287df0786) (w 0xde2be81b7039e 0x12e0db88ef0b62 0x124402240538afa 0x67c02940459052)) (q (w 0x243be87210852 0x16941b18bd880e3 0x15f4280850b1702 0x75454281b70036) (w 0xe440fc890903fe 0x6c3a1802f0f2e 0x1df40db8071102a 0x9a038c8230012))) (q (q (w 0x9e09184a50c8a 0x169401081e717b1 0x7fc542850b0812 0x7e40ea88570a02) (w 0x1c8400e857d15fe 0x1df43cb81b70fca 0x1df41c880450012 0x24234401d8012)) (q (w 0x208c3cb801d008b 0x9ac029401d80e2 0x208c004877d003a 0x68448a895a803b) (w 0x212424981cb01b2 0x241468aad0056 0x7400980710f8a 0x27ec00340718852)))) (q (q (q (w 0x7541b184930b62 0x73c3278a850a16 0x1c43cb857d15fe 0x208c0db87e50e42) (w 0x7400980090efa 0x1df40228052800f 0x1c00ec8230012 0x2443f877c800f)) (q (w 0x1c3fa801d06b2 0x54c0b740079046 0x1fd406d881d05d2 0x5e44a7810912b2) (w 0x4c40a847908ee 0x1214091899517ca 0x1c8430c8c0117ba 0x1df400384fd0fca))) (q (q (w 0x1cd4009401d8012 0x6c40a804581aa 0x743a140538f8a 0x14e0298742803b) (w 0x1b44072819704c9 0x38441780c90212 0x16d440e80d70812 0x186c4c68319183e)) (q (w 0x20c448f87e50e42 0x1d0c004877d02f2 0x1c600380d50026 0x7040e480c90da1) (w 0xdc40388995125a 0x154c1b44071800e 0x2cbc4bd848b0b6a 0x1fd402a894f0806))))) (q (q (q (q (w 0x247c0bc883100e2 0x13f440a80d50026 0x243be8743000e 0x186c09788fa80e3) (w 0x24b40918be500fa 0x7dc5ac833304ce 0x24ac4bd801306a6 0x14c003860900aa)) (q (w 0x74004877d0e86 0x207200ec0710852 0x1f94390844d019a 0x243be8743000e) (w 0x1e5c00e87f500e2 0xa343cb80e31296 0x1df43f2872103ee 0x14c3a180070012))) (q (q (w 0x23c0a7401d80e2 0x291c0848959119a 0x124c0bc84d91062 0x1d0c038801d0026) (w 0x1c27e80090efa 0xa6c0628a22803b 0x1c600e8053800e 0x1f1401780270f2d)) (q (w 0x7600e800900e2 0x313c00e88b50025 0x182a00ec0710f8a 0x1d0a013c81509e6) (w 0x7441489ef118a 0xbc02987c4805f 0x7dc5b5801280a7 0x1c600e8829000e)))) (q (q (q (w 0x1134043859d0401 0x4243fa881d104e 0x5e4495896f160e 0x280c00387e50e42) (w 0x14c3a180090efa 0x1c4146894b0f2e 0x11f2004c02f0f8a 0x2400980d5004e)) (q (w 0x20a4003807104ce 0xa9c0264007803a 0x2044085400988c6 0x9e11e8094803b) (w 0x168a017c06700c5 0xc3ba404d8b26 0x18e1d4818c80a7 0x32c4ac84930025))) (q (q (w 0x2dd42fa802e80cf 0x1c606a8012805f 0x4c06a8ad50ee5 0x1e32039c77b16d6) (w 0x19ea03ec781000a 0x14743de4087866a 0x29e0be87b4811f 0x2b63b3801b0ee5)) (q (w 0x2ce0f4822510d5 0x1b8205ac1850f85 0x3fa05ec0c901ae 0x180c04d40cd8526) (w 0x1c5a04dc5cf0ba2 0x129400940d9883a 0x206c001879481cb 0x13cc0e088a281d7))))))))) (q (q (q (q (q (q (q (q (w 0x35606a880e81db 0x4c06a80cb0239 0x205c0d0891481ab 0x31406780670da6) (w 0x1b4a07fc295155a 0x44606780c51816 0xca030c46500c1 0x45630e831d0c8a)) (q (w 0x4761e883d50a15 0x454386819f0095 0xf7a025c80f0afa 0x20c34f86db082a) (w 0x100422d87230cd2 0x16d43c684030812 0x1c3406e8181051e 0x1dcc407857d022a))) (q (q (w 0x28c45a80130096 0x1692025c04b0ee6 0x8e42a9869f0d72 0x100c5978901075e) (w 0x13f40e6818d06fe 0x10408a80070556 0x1e1426a40838096 0x186c11384850646)) (q (w 0x191c2c1808303f2 0x100c480856d0066 0x45400382ab063a 0x1152041c7eb0702) (w 0x20c3b9829f0806 0x45400382ab0096 0x108441640838fd6 0x23d424686eb0ed6)))) (q (q (q (w 0xb9c10c82ab0712 0x32c00940a38082 0x2dc45a8c8a8197 0x3763d282b9016f) (w 0x2c3c61d858b0ffd 0xad4318830d02ee 0xdb405180c30566 0x10415585d30432)) (q (w 0x20c01980dd02b2 0x20e08a80070096 0x1de2051ca8b0e71 0xb7c0968b5901a6) (w 0x204c009830d0f9a 0xae416282c30f4a 0x2dc0258115000e 0x37646a8a3c816f))) (q (q (w 0x2d6406e89330ed5 0x191c02588b50026 0x28a025c31d0066 0x1e9402787730fa6) (w 0x2dc3c680830096 0x160c20085b48097 0x1e240ab82848107 0x16043f940a3851a)) (q (w 0x2de2d985b10806 0x3dc2aa843d0715 0x3de073826e81bb 0x12a08ac04b0f75) (w 0x68c09d4123800a 0x4b64878114824b 0x172098c04105cd 0x17dc314405d8526))))) (q (q (q (q (w 0x8601085a68267 0x23ca017c291005d 0x178c0a2413b8686 0x51e03282fe828b) (w 0x5ca014c0dd0051 0x162c0b541538936 0x5663fd8c1a82af 0xada07bc5e901ed)) (q (w 0x177c273416989c2 0x5ce2ef832482d7 0xffa0c1c5e912e5 0x178c1b0418994ba) (w 0x6662f78006832b 0x1a0cdc5ed000d 0x1904003419d8556 0x69e18680068347))) (q (q (w 0x1a0d5c303000d 0xc1400341af85fa 0x6e618380068363 0x1a0dfc63d000d) (w 0x18ec00341c78c72 0x77631b800683a3 0x16aa003c63f000d 0x187426541e18c3a)) (q (w 0x7ae30e864283cf 0x4a095c12b0025 0x12b4009412f825e 0x1de03b801283df) (w 0x4a063c0c70025 0x63c00941f18956 0x34e0698012831f 0x12c2009c1870025)))) (q (q (q (w 0x20dc3de4135826a 0x27e20c3c37f0712 0x27c0e841f381ca 0x31c371409f83ba) (w 0x2e42d041f781a6 0x7ee01581cb0dc6 0x30e2e980c30565 0x79a0f9c1ef03e5)) (q (w 0x12cc0ee416582ca 0x150c3b841e78b26 0x1e0d3800683ff 0x69c00385f10561) (w 0x12cc06d816e800f 0x80e523867a8403 0x175c534857d14c6 0x229c1648070841f))) (q (q (w 0x40c0b284528437 0x2124015800e82cb 0x11e434d422384d2 0x252113c0150716) (w 0x1e520d8c1b90362 0x293a114c77b006a 0x6bc4e64233806a 0x12e00d804a847b)) (q (w 0x1d02121c43906f5 0x114091424781a2 0x592078c23f01e2 0x8fe22f83d71272) (w 0x942125ca8f0c31 0x4ea030c45f00c2 0x25bc174425187a2 0x97e01b850084ab)))))) (q (q (q (q (q (w 0x32a130c5610b1d 0x2574065426d8586 0x15f45fb426d84da 0x35618e80d484df) (w 0x9c60e181bd0da5 0x4d206ac8b501a9 0x55419d42758982 0x1ea20aac2f71762)) (q (w 0x664051427b9582 0x162409440a38356 0xb0456b861104ee 0x1ea415f85fd04ba) (w 0x1efc3ec82cd035e 0xcf2094c5dd01aa 0x2b043d48731004e 0x4a419c833b0152))) (q (q (w 0x3543df80a30f22 0x8d4120867a804f 0x4c20b80950b02 0x1c540aa8791186a) (w 0x2a401385d70fb2 0x3543df83390676 0x11244f940a984f6 0x25c20b8a6d0266)) (q (w 0x1ea417b83270f22 0x175c05482cd1582 0x1f6438a80270bee 0x252013c0d50f7e) (w 0x203a04bc7090256 0x25bc36982e90192 0x1f6438a8bc10056 0x247c41f40a984d2)))) (q (q (q (w 0x27ec56783db0aee 0x203c24888c70022 0x6f43bb8b6b00e2 0x1c54054819704d2) (w 0x63c19b40118fb2 0x36c58f8bc08153 0x3543df81ab050a 0x55600887910332)) (q (w 0x1244078b151305 0x4240bc810b00e2 0x24840f68777123a 0x36c38a8155032e) (w 0x6643c481cd050a 0x1e4406a87bf0356 0x9c30481eb0022 0x9e2cd83aa8023))) (q (q (w 0x21bc0ce806302ed 0x1dc0578043158a 0x87c0d488b3012e 0x4bc61d8bc10456) (w 0x164c3f782b30562 0xe8419687a907fa 0x2dac56b88910b62 0xcc419981eb0b02)) (q (w 0x1e4430487d90e2a 0x1efc0088299051a 0x66c0b0404981aa 0x21a031c1bf038e) (w 0x164c1968063082e 0x2b5c3d482b30b62 0x1e443ec87150b02 0x4414c8777051a))))) (q (q (q (q (w 0x12602480d50f7e 0x27ca03bc453102d 0x4cc53684491406 0x1f6438a85f7082e) (w 0xb342ee82990eee 0x4414687910092 0x1e4409480d50f7e 0x3543df8011051a)) (q (w 0x32c39e40118092 0x20f440740498022 0x124008873d01a2 0x1265b580ca8023) (w 0xb340d581d710f1 0x1e44043c2810a8a 0x24c08480db104e 0x2c1c0fc87a3039a))) (q (q (w 0x1ddc068873d02f2 0x32413481ad04e2 0x3543df87d90e2a 0x24e249880f092e) (w 0x205c132803f0205 0x9643f780db01be 0x249c501810912de 0x5e458387d90e2a)) (q (w 0x1cf43c887770c9e 0x24c14d828d0532 0x124c24b848b101e 0x1da01fc0d50f7e) (w 0x16c41328595097a 0x1f6438a883f0ae6 0x2d0422940778966 0x20bc32b88170706)))) (q (q (q (w 0x1934354807707f2 0xfdc3ec87150ca6 0x136425987ef1062 0x37c084407782f2) (w 0x1774583864f00ee 0x1e443bb8179078a 0xa6c14682990e7a 0x1de01f80d50f7e)) (q (w 0x1f6432781d51049 0x21a049c179160e 0xac08486d301b6 0x7e40e680930f22) (w 0x1c540bc87a31062 0x9c43bb81ad0fb2 0x3543df80c904d2 0x21c068873c810f))) (q (q (w 0x76410a407780ee 0x9a40d681f9034a 0x10b43698817081a 0x1e443bb80cf00ce) (w 0xa6c06280ff0222 0x1dc40780d50f7e 0x2a042664087807e 0x88c007852f1926)) (q (w 0x1e441468aad0056 0x26043f7881705d2 0x1cf40bc894f12b2 0xfc03b880f010e) (w 0x4441087d90e2a 0x16ca01fc0d50f7e 0x21e2cd807782e6 0x1ea2049c7d90e2a))))))) (q (q (q (q (q (q (w 0x1304459804f047a 0x28c30b8c010f22 0x4441080930346 0x292049c0d50f7e) (w 0x3543df81a3035e 0x4600888210f52 0x3543df8c0b1781 0x2be1048866814b)) (q (w 0x177419a82e10021 0x4601f80a50eee 0x280c008891f015d 0x1cf4407819704b2) (w 0x1c5406580711782 0xfc05287770fb2 0x175c53486868023 0x1e9c3d481ab0286))) (q (q (w 0x7e404982250f56 0x68439e81971406 0x2ab40658bc1035a 0x1ddc0088791051a) (w 0x3543df803f014a 0xfe0d781c68023 0x24e2b1856109e9 0x532003c161000d)) (q (w 0x17ec41f40a581a6 0x15d430683630366 0x161c4fd855717a2 0x300413040af82a6) (w 0x164c28040d58c2e 0x138c476841481bf 0x2f442858507092a 0x9445ae40ff865a)))) (q (q (q (w 0x42e19684dd0aea 0x164c22581130319 0x14040e681d50812 0x1ec437c81cf10ae) (w 0x137c2e287b5150a 0x27d4519811d033a 0x67c2be885711e2 0x29606380a48223)) (q (w 0x1e2089c1990001 0x243422d83751492 0x14045c680370bba 0x15f447581b711de) (w 0x185c13a861880f3 0x1c159411d9802 0x16c40888036800f 0x1e4478857d0df2))) (q (q (w 0x1d9a03cc011036e 0x44603c872704da 0x1d9c05688b500e1 0x16ba03cc0790222) (w 0x4462018b4903ce 0x4a657184bd0c5d 0x2ba097c8fd00f1 0x4408a80af8922)) (q (w 0x1f0c03887b10df2 0xb1456981148267 0xcac0c089b88287 0x50e2be8143058a) (w 0x4cc0a180710309 0x16a099c011025e 0x21ba03ac3df00ea 0x168c0524143948e))))) (q (q (q (q (w 0x164c0a1819d046e 0x16d4201817d0a02 0x1cbc372872908b6 0x15f408a801b0226) (w 0x44099807900e2 0xfe43354133825e 0x27ec2a8883f0c9a 0x1ec437c848503e6)) (q (w 0x7612c801c8287 0x1e040a6c83510da 0x6cc0dd88eb12c6 0x13842838947035a) (w 0x15f439687b103ea 0x164c33381f682a7 0x720aac2370a02 0x61c0aa401d9032))) (q (q (w 0x9bc0aac5dd0f6a 0x258c44681fa82c3 0x54c0b08781051e 0x4bc39680790022) (w 0x1c408a412f8266 0x4ce45a812f825e 0x16c26180a109ad 0x185202dc65f0d8e)) (q (w 0x289a050c5870592 0x8408740998132 0x141441888eb0132 0x15f40bc88ef0366) (w 0x20ac396409989c2 0x1ec437c81f50132 0x4f40b741538722 0x4243de84b301b6)))) (q (q (q (w 0x124c0bc8a39189a 0x20ac396815302c3 0x117c0ff83d682df 0x25bc3c041778836) (w 0x4540bb87bd02b6 0x674415872d02de 0x2dac3e1415382a6 0x4bc03c801102a6)) (q (w 0x2ac3da40798266 0x1e6008813300f2 0x33c08e80c907d9 0x185c30c8c0b07d2) (w 0x1102055c0790346 0x8bc09484b90706 0xfdc32686a90cd6 0x155c41a89fb06be))) (q (q (w 0x6ec38e87e10f2a 0x124c47780a10366 0x4be2ec857d09c2 0x4bc099c0a10461) (w 0x1e403280cb0156 0x1862055c3910022 0x34408e412f83e2 0x54e03c81a30196)) (q (w 0x1dec0b7c0a10195 0x230400880ab02a6 0x1fca055c0110afa 0x440a980ab02de) (w 0x251c09980ca8157 0x440a9857d0156 0x7c44fd80328157 0x19ac3268619090a)))))) (q (q (q (q (q (w 0x5a427088351572 0x193402d41338bb2 0x13845e5814c80b7 0x43424a8020829b) (w 0x564335410b8216 0x81c503415390e2 0x10c1c88395007a 0x5c456286990216)) (q (w 0x21b40a681530282 0x176403c831d106a 0xf600884e10a0a 0x4ac04b86990151) (w 0x6641498309120e 0x34c1e44043835e 0x2a66058097818e 0x4ca085c18f0361))) (q (q (w 0x1d9447781b311d6 0x1da437687270ec6 0x8f4051856d0152 0x262095c1a30c2e) (w 0x5e462e8bbb129e 0x1384095811d022e 0x176430c84850ada 0x185c00880ab0b1e)) (q (w 0x230403c81a31802 0x440d186170ada 0x42c19f409980f2 0x4c19d410b8672) (w 0x42c12986990362 0xa6416e410b8532 0x2b4401141178ef6 0x53401e82568047)))) (q (q (q (w 0x8c5dd84e118ba 0x1e9201ec0110bb2 0x2b4409f80710086 0x2b4412b40438532) (w 0x6ec475803d0086 0x2eb43ed81ad0366 0x2ac04c857d022e 0x91201ec01100f2)) (q (w 0x2842be877b0532 0x4404c8079007a 0x1e3201ec01111e2 0x3022021c77300ca) (w 0x7428082390476 0x25042838bfb09ca 0x3fa00ec57d11d6 0x4ea04ccbd109a6))) (q (q (w 0x6ec38287c11722 0xcb42d784010132 0x2642da40ab8b0e 0x1d204cc0af0b0e) (w 0x20640a98ac50042 0x992010c5b50802 0x8403f82391832 0x6cc0dd85b50802)) (q (w 0xcb456080ab0132 0x86057858711d6 0x12442d8814b006d 0xde0db8587125e) (w 0x55c2ee825d12c1 0x1d605487630eca 0x22403a85cd0239 0xfc0ee82cd0372))))) (q (q (q (q (w 0x28c06a858f038e 0x185c30c83e908ba 0xf40ce80790346 0x58c0268500807f) (w 0x6ac2bf404d846e 0x1345fb87f280eb 0x1c32026c1e30afa 0x140c010409980e2)) (q (w 0x2b440118bbb0132 0x32c09f85dd009a 0xfc0ce831d0afa 0xf403a82990022) (w 0x19c40d402180f2 0x155c3f983530a6e 0x8e2be84931262 0x2dac01180d10fa5))) (q (q (w 0x8401e8011007e 0x6cc0dd805a8047 0x745238259021e 0x5e4249895913f6) (w 0x39c081881a803b 0x74409810901b6 0x5e43f0871d0722 0x13648087f2803b)) (q (w 0x1d43a08795003a 0xf40118b6b0afa 0x4401f802100f2 0x2b440508256803b) (w 0xfc00e877b0b0e 0x24fc0ab401d8022 0x71c0ee81b90992 0x300406a84c10b1e)))) (q (q (q (w 0x7d401e819d0c2e 0x1e400e8011036e 0x6e42e680888043 0x35430c81c703ba) (w 0xf40ce807908ba 0x206c06085068047 0x7e40c181cd01be 0x204c3a08795171a)) (q (w 0xe442be81b7033a 0x1e40d18020807f 0xfc135825e8043 0x7401e80cb0042) (w 0x2fe43f940218022 0x68c06a84a2807f 0x6dc01e819d00f2 0x7d42a780110afa))) (q (q (w 0xfc409405b803a 0x74008802100b6 0x68c08e402180e2 0x124c105403f80f2) (w 0x442be803f1026 0x8a010c021003a 0x2012011c0790346 0x52c01187950356)) (q (w 0x67403c80210852 0x7400881b7007a 0x4401e801d006e 0x860688042803b) (w 0x17e2011c29900e5 0xe2422f81650016 0x802005c41b054e 0xb9411088d90136)))))))) (q (q (q (q (q (w 0xf607e86c4806f 0x1ec461c8a470629 0x9340f0403f8df2 0x10e27a80930fae) (w 0x302c06480d70d89 0x84c10b88bc80b7 0x298403f888480e7 0xe4c48c8a491082)) (q (w 0x745dd8a4711d6 0x2203ac0110afa 0x42016c537005a 0x2f9c1154079926e) (w 0x1434504407f9362 0x22647585c5088a 0x440db8075033d 0x87411786b08133))) (q (q (w 0x1a3c2cf89f3140a 0x16c4475885706c6 0x1f7c542850b0772 0x15f45238393041e) (w 0x26e00881b7003a 0x167c46180890a0d 0x15f425d89190ff2 0x7447881b70bae)) (q (w 0x5840aa40898022 0x23405f8061022a 0x1ed43b387bd1056 0x9ac07880110f62) (w 0x1e2030c01d0006 0x1b14370800906d6 0xc0788c0b019e 0x1840628105003a)))) (q (q (q (w 0x31bc1b580748013 0x3c408280090dda 0x28dc3724009803a 0x2844f880748143) (w 0x1d603082990012 0xa9c28384df0ddd 0xa6460580110afa 0x1e614c89f100f2)) (q (w 0x1d403c80bd1019 0x18400e80031816 0x291c1c9838e80c3 0xdc3b2800b0ee6) (w 0x2fc20b838911d6 0x1da437687750e4e 0x15f400480610eda 0xc13585d70022))) (q (q (w 0x93c1024009803a 0x7a407e852d18c6 0xe0c4b582370b42 0xb3403d86b50d56) (w 0x4421e85f5072e 0x3c43da87b10bae 0x30ba005c28f003a 0xe4c00587bd02ea)) (q (w 0x3c437c87b1148e 0x442be801d11d6 0x2c10881148017 0x1e04147882b011a) (w 0x2400e80f10ece 0xde03287f68017 0x18602b85f50e51 0x6cc41f80730abd))))) (q (q (q (q (w 0x184c283836313e6 0x17042e28413171e 0x23ac1c98a270926 0x742eb8bbb148e) (w 0x1b12032c0110afa 0x70c06388ef0a5e 0x1945df8aad035a 0x302c14c80110afa)) (q (w 0x31c47780b280e7 0x1945df8aad035a 0x302c01b829900e6 0x172032c0110afa) (w 0xe4378870312d6 0xe600e801100ca 0x1e3406480d70df9 0x14bc01e405d9816))) (q (q (w 0x6b460588ef0b42 0x2ca01ecaad0386 0xf447785a10172 0xe402e8aad035a) (w 0x15f46058299006e 0x19c3ba40378022 0x863b1802f0042 0xe2416689b50319)) (q (w 0x246411285410f4e 0x6940d0802111de 0x6b4424802b0d9a 0x1db43b1828d155a) (w 0x442be800b006e 0x26004801d0bae 0x1ef404d823f0229 0x3c43d886f90f6a)))) (q (q (w 0x224008801d11e2 0x2b6c04c400b8012 0x26c068878c8043 0xde01086f10f06) (w 0x1c4440687d50135 0xac0e581a1122a 0xa6c01b8aad01a2 0x1e3201bc08903ea)) (w 0x1e0c3c7809b0a46 0x4447887870de2 0x10c0210112 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139545957937119256),(1,8523538487),(2,8523522113),(3,74356833968549987752067175),(4,15301410856),(5,15302393928),(6,128657491853445),(7,954846693685231645),(8,1867876),(9,106113677910044),(10,128657491853511),(11,128657491853475),(12,1134996176338190460),(13,5704785945),(14,1867902),(15,4612172463816422178822),(16,1026920780799737897),(17,138551418626088),(18,382846103252606981),(19,8523849831),(20,74357387415906546045231206),(22,968384432145899622),(23,7933005281335362920566),(24,8707894644217726034088),(25,17181605972),(26,60480052191273),(27,1026926828180799529),(29,13423403111),(31,475415220409278876507684618244),(32,15369789542),(33,71637415119348706608930918),(34,14294720537),(35,314472437348908332596981203010),(36,1253501),(37,14227611673),(38,138551887888492),(39,56628808704041),(40,74357682694423255980834889),(41,963862687757295656),(43,1139545958608207896),(44,1958125),(45,959376684746088520),(47,1053962173263904895),(48,9335020881329990844440),(49,1153052359242506366),(51,10268368981),(52,9076870065228073197607),(54,574464631308560197744541761668),(55,1024065),(56,1744924),(59,4685968447310515216390),(62,954868686333665334),(63,129207448854691),(64,138849496385471952234450732598957824933894),(65,77),(66,69825901027369),(67,572013781954404358),(68,125350164627497),(69,66193374583320716268257286),(70,105563317854232),(71,963886881375977558),(72,129757943210147),(73,8744815164408538407014),(74,11678236816),(75,15771910172),(77,1026867448714174470),(78,138551350525980),(79,9445840979905383219303),(81,140750441865342),(82,89070642929692),(83,954873085051469896),(86,954868685393428505),(90,1135023667216056444),(91,16913072238),(94,117662039687254),(97,9076816015442857935035),(99,1204252),(101,1253404),(102,968380035039043728),(105,1089564),(108,1017933926604660838),(110,8449509606301105332326),(112,47830903496723),(113,31132976098837046600343558),(114,139103053766684),(116,8523849813),(117,1135024766056390780),(118,1044961021927170211),(119,10256777031044749778962),(121,160630392863323316532387182132101688475652),(123,423386197419933721),(124,1139541013222342803),(128,819742003801809042),(131,74356059191786443801690215),(133,1153027618821357596),(136,9445840920524104474656),(137,1139511321240256536),(138,14228652116),(140,14295515201),(141,12913288352434103779358),(143,9076870068534930620518),(144,69822948040733),(145,14228119617),(146,128654740119717),(147,9076843043636752203878),(148,531475339403763743),(150,125908309712980),(151,140754468642844),(152,125907571351654),(154,995415378645057565),(155,14295515160),(156,125907034890342),(158,14160666653),(159,869295895366516764),(161,2821345109129678028846491808065620791605198852),(162,69822679621663),(163,74356059173761597918330983),(164,1139511321240059928),(167,12913288357382577635351),(168,954868686333870134),(173,117110270664806),(174,138551887634504),(175,139102985904231),(177,138549337751580),(179,1031424381300129846),(181,38387195229930159715196934),(185,4685936910018495717382),(196,262471096758640558237613604868),(197,125905155538984),(199,106113677795356),(200,8560320698775278100644),(201,8449433037409784758374),(202,69825162829855),(204,16577388670),(205,16577650814),(206,16576921702),(209,141304224292990),(211,105015911309438),(213,106115691372670),(215,106115691405438),(220,106115691176062),(232,1153056759436787838),(237,31133049917344587083620358),(239,1472735358306844738),(242,92919941062758),(244,100616656707686),(245,17249042559),(246,100616522457190),(247,139103053651996),(248,139103053717532),(249,9335106465118758109212),(251,105563988426780),(257,38387379652326652857532422),(262,70125113998062017867710609),(264,117110874767424),(268,128108474212454),(269,117106377965669),(274,16577388646),(275,579423041922980350834729607318),(276,9297978760649094578279),(278,138546786828312),(281,70730204146698634427949111),(287,968391031362936934),(289,121509726716101),(291,138552760303640),(292,574467049787519289210976862233),(293,139102986436735),(298,30226281734126073914007558),(300,3691241497),(301,69827377668156),(305,8389361724),(313,34088551759894),(335,128108473950310),(339,16577650790),(372,247614002898441529851627380742),(377,90714608574489),(389,117112149827753),(392,1338775221149491369546317373259782),(396,1031445275377049801),(406,8389492827),(407,117112149655684),(410,69822679736361),(416,89070240825411),(419,117656267964483),(421,108312768168068),(422,109412279795844),(429,90164248772632),(438,1139536613565079654),(450,179227241021511),(451,179227241136199),(452,118210990497894),(461,328801260268757017),(464,1024073),(465,963853891664273432),(477,1031442525658071142),(478,9298154425226368270468),(482,50582434062361),(483,120407396073604),(484,129203489095812),(486,135255635476684),(487,752157768458772502),(489,106115691372688),(503,32039854998548797636984838),(504,609136625364764877852272533606),(505,1031441426146426982),(507,6174253073),(515,1031432078150107238),(523,69822679605273),(530,135255098613907),(541,125908377215145),(557,4362526751),(575,963886880704684116),(615,1062975419631042662),(630,69218936178212807294337126),(634,8781695138458540515430),(637,963880277594783776),(649,7181492283),(657,7933059328928870760550),(659,1012673339035424004607387705350),(668,125908175741030),(671,14362271847),(674,828762947690086502),(678,74355948511322001544380519),(692,1638467),(732,869069574690450234974570872898),(742,124259244089446),(757,1062975417483559014),(770,135250803048580),(805,1751958535203815490),(806,14499438098204019703812),(807,3691323427),(809,14647012050793696116740),(811,1783450743219552262),(812,15089733908562725355524),(821,1765436344710070278),(829,38387379674844650994384902),(832,1076460377775333538),(846,89070240825351),(853,3252551),(857,1769972933713297474),(858,1783483732595408962),(861,1837526928123854914),(866,900808995714924616),(870,756693807639068712),(874,16510525602),(880,963859390498111574),(881,864780198695960640),(883,16510107801),(887,135255098327202),(889,990910679573217442),(891,125908242702482),(894,819744202422255670),(899,69827377668125),(901,729666712316706840),(922,4362313753),(938,135255299866726),(942,125909316288644),(949,1053962173800874068),(964,1107991623957405862),(977,22542404493329),(979,9076653869361651818659),(1027,1053962173263970376),(1045,105564458917952),(1046,135255299866787),(1047,50033617797149),(1048,5167644701),(1054,8389304349),(1055,262470491963644302907209203716),(1057,163424709428498568361369796612),(1061,13221142610),(1067,827472),(1069,68723839049753),(1079,3984960640165334990854),(1091,5839167556),(1094,12349415587),(1096,1024080),(1098,163424709797464981081071755273),(1099,118210252169369),(1100,3763523139640452431888),(1109,25993897577256564964868112),(1111,1053962173263577112),(1112,262470491963644306756775067654),(1114,532509),(1115,1053968221517553861),(1117,1053962173935091798),(1122,8389140505),(1125,1134990673343651864),(1128,968378385771602070),(1140,30239724216328),(1144,6913040425),(1146,135255098581139),(1147,8560320698775009304709),(1151,9076667383459068895334),(1152,884809),(1153,12953354393),(1155,106115422937242),(1163,40136872370201),(1164,67627213692964),(1166,40134926082070),(1167,2751668229),(1172,97926681079912863791128601),(1173,40134926114841),(1174,1139539913710534820),(1191,6174613536),(1193,40134926172185),(1195,15369511081),(1196,6174728277),(1199,64878568857667),(1201,12282306724),(1214,40136738152473),(1216,8255144021),(1221,40136872370193),(1222,16980344941),(1223,68727664508957),(1228,47832447000584),(1232,16040419490),(1233,124259244064951),(1236,531472590490353686),(1245,121510733267131),(1249,69824827531334),(1259,68727664902229),(1268,1053962173263855674),(1270,1941584),(1277,6174711827),(1279,56628808589347),(1285,69827176489022),(1295,9335106465120168362038),(1301,1053962173263822902),(1302,9076761955752708718744),(1304,9076626847204601176072),(1308,5839167517),(1310,139103993372892),(1315,745557),(1319,1053962173263708200),(1322,2147688455),(1326,6174711875),(1329,69826907693103),(1336,1062975419295498403),(1348,13221158997),(1351,17248551039),(1352,5704925261),(1355,6308929613),(1356,116559104868380),(1365,8389361693),(1366,12953510052),(1373,954869234881167414),(1376,1024059),(1378,30238650343432),(1379,8117522257818525302825),(1386,1024085),(1387,8389492795),(1394,8389607509),(1395,8389304380),(1400,900808995714433052),(1410,5704884256),(1411,22542136057861),(1422,9335119980317432561722),(1430,140754468692181),(1431,901193),(1443,74356907868128918665347224),(1444,6308831264),(1449,74357092340076004971380761),(1461,1024029),(1467,10872184860),(1468,40134926188569),(1475,4353845982594790400069),(1483,15369437347),(1485,69825901289545),(1486,9076667383459068715158),(1500,69825901060151),(1518,140754468823269),(1529,490932495651774489),(1536,17181941965),(1541,12953395363),(1542,117655663714311),(1547,138549337989244),(1548,531454995149824019),(1551,1941614),(1561,69825901289531),(1562,8523849757),(1564,105563989155904),(1574,51683220758553)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2482383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x215c31584d10211 0x15143d380db059a 0x52401581cb1232 0x841468aad044a) (w 0x7d42eb857d006e 0x4400e88f1036e 0x26c11f80328043 0x1f843f981eb1036)) (q (w 0x22400580210e3a 0x74008800911e2 0x26008857d1202 0x275c005c1eb0065) (w 0x15f42fb86090043 0xae00e80090022 0x242fb821b0021 0x332004c02b003a))) (q (q (w 0x4643714011841a 0xae619873a803b 0xde09f82990ec5 0x63c1e988ff0129) (w 0x22009c2250026 0x2dac038403989fa 0x5fc364811a807b 0x1761c388990d56)) (q (w 0x19610c80ed09d9 0x1ed2039c8c50139 0x216c0bc8499129e 0x164c03481fc80eb) (w 0x1fcc05b8055122e 0x1bca034c0090082 0x6440f284330486 0x14641f9806d06ee)))) (q (q (q (w 0xa7c47b81c50532 0x22036c0090082 0x206c153806900ca 0x1b43bd87950006) (w 0xcbc2e94065820a 0x1a410c80ed0262 0x194004819d0082 0x196082806d0ef6)) (q (w 0xf403280450f85 0x1b64ab800880cb 0x1cb203cc3a10f0d 0xf4123406f80de) (w 0x3240c5406580ca 0x2203dcaad0012 0xdc400440898a8e 0x2660e28008812b))) (q (q (w 0x2204dc4f30011 0x146c00440a18a1e 0x2ae28b80088153 0x22057c5150011) (w 0x70400440b38b1a 0x3060e48008817f 0x22066c5190011 0x23dc00440d58b16)) (q (w 0x3c601c892881bf 0x2207eca3d0011 0x2e5c00440ff963a 0x43e18c80088207) (w 0x2208bc8b70011 0x59c0044119925a 0x24604880088237 0x2208ec18b0011))))) (q (q (q (q (w 0x29c4004412b8876 0x4ee37b80088267 0x220a0c4070011 0x13b400441498776) (w 0x5361f980088297 0xba20a9c2190011 0x133c00441558072 0x106020800882af)) (q (w 0x220acc5eb0011 0xdb40044161853e 0x59e0c9800882cb 0x22096c12d0011) (w 0x2f7400440318062 0x5be3aa800882d3 0x220bac82d0011 0x4c400440f981f2))) (q (q (w 0xa601480088263 0x2209cc1390011 0x3b4004405180a2 0x37606e800881db) (w 0x2201cc03904a9 0x1d7400441778a72 0x4c419781768013 0x4c4064801882fb)) (q (w 0x28c20c0c15301da 0x1fcc123818380aa 0x1ec14682250302 0x5f201ec065007a) (w 0x720bec15301da 0x1d4039401d8192 0xa3c014407382fa 0x1cc0374029844a)))) (q (q (q (w 0x1143a0406f81a2 0xf403780d10f86 0x5d41a5403d80ca 0x56402880cc80cb) (w 0xa9c034877b02c2 0x10400184031036 0x100c028406f8fe6 0x302c064834a80a3)) (q (w 0x45c25080df0496 0x58402080ab01aa 0x1ca2039c03d0282 0x26403940758746) (w 0x5f64f680a880e7 0x60602085cd0fd9 0x61602085cd0ee9 0x100c4be835302f9))) (q (q (w 0xc0c0818502fb 0x1e1a0c2c14d0082 0x1040c2876302fa 0x15a0a6c073029a) (w 0x234001873b054e 0xf40a681858e52 0xc064811a829b 0x2f629180bf017a)) (q (w 0x23d40c3c9530239 0x62e0d68041054e 0x6040c589530ee9 0x1e1a0c0c1ad0006) (w 0x6b40c0876312a6 0x1cc0a68185017a 0xcbc0b74073807a 0x54c09880ed017b)))))) (q (q (q (q (q (w 0x1074212806481db 0x5640a080d5022e 0x1040b080df0132 0x5e4088880680cb) (w 0x5a46008b2d0ada 0x37e0d18617025e 0x37c3b3817d0f69 0x30405e40df808a)) (q (w 0x3b403280df017e 0x2632032c19d0082 0x100c45a85b503e2 0x3b402b87330e5a) (w 0x1cc01e8065033a 0x56c018817680cb 0x3641e6403180ca 0x10401880b301aa))) (q (q (w 0xe6c3e34031844a 0xf2039c343068a 0xc606880650062 0x1040938681023d) (w 0x14e0298762807b 0x17e05980d500bd 0x186c07e80b30799 0xe241f8815680cb)) (q (w 0x2f6153804102a6 0x10e02081530085 0x17dc57280310015 0x36603680bc8017) (w 0x1bc03480990ef5 0x1be3ca82a701b2 0x562016c02d0179 0x5145a440d98132)))) (q (q (q (w 0xe1c4c585270cd6 0x1ad435d86b30d56 0x16cc2da85970b06 0x1dec2018335148e) (w 0x1d0401687f301b2 0x1c743f0879500de 0x10f4018800b1026 0xc42fb80208017)) (q (w 0x132010c00b0ada 0x2c2b680210086 0x11fc07480ea8017 0x1b32005c00b0062) (w 0x8608180c5019e 0x96c61a82c50139 0x1f0a016c031022a 0xc4005802d0246))) (q (q (w 0x1360bf80808017 0x11c1c2859703bd 0x253c1e2804c808f 0x186c05e84850fd6) (w 0x13601887730e1a 0x2cc06a808b0ed5 0xcd420b804d0ada 0x1c3423f87390ee6)) (q (w 0x13600180310fa2 0x193c41f85830cf5 0xcd448f8a470aa2 0x105c3b68703100e) (w 0x2a40d6818680df 0x186c242843106a6 0x3940f7806e8103 0x27ec04087030072))))) (q (q (q (q (w 0x186c05e848514ba 0x10415388f500da 0x1f1c19a820280df 0x10c480876d0e06) (w 0x15c20b806f0ada 0xc74036804d054e 0x247c421831080df 0x15441f784dd02fe)) (q (w 0x3940f789fb1176 0x2066068155090a 0x291c040898d0cf5 0xd1c0298417066a) (w 0x1340378075181a 0x1b418e85d70006 0x1e1c02180bc809b 0xa9c47a811b02fa))) (q (q (w 0x5f2037c7630082 0x4fc54b804704ce 0x1e3c51c84bb1386 0x1e0c3948a4700de) (w 0x10402687630f1a 0x2c03680310bae 0x40c15386e6808f 0x1bf408180030dc2)) (q (w 0xa6c0628103019e 0x5a40f94047808e 0x10c02887b4809b 0xc00287bd054e) (w 0x26406c80cd00fa 0xc408a804102c2 0x11b40ca867a8007 0x15b402f8485066a)))) (q (q (q (w 0x18643d886f90ece 0x45454780050c2e 0xc4023800b0006 0xe018804700fa) (w 0x245c56288e900b9 0x2f2002c40300aa 0x54c02084f500b2 0x5400b803c8017)) (q (w 0x54c0b4861901ca 0x13d4061401582ca 0x1e9401ec593035e 0x204c2c08ad70b62) (w 0xc40a9819d0082 0x221c049881a8087 0x3341a983e70b22 0x11e0a980410156))) (q (q (w 0x26a406280e70e81 0x52c00c837f1036 0x2b5402380bf07e2 0x1040a981310086) (w 0x12021c5dd033a 0x4b439c80551332 0x1601887730fd6 0x2b543bd80690459)) (q (w 0x10e0ce8043000a 0x2b042d8803d0efd 0x67402081530b02 0x1e401ec0310f2a) (w 0x1b400180430f2a 0xc45b588128087 0x40c1a683f080a3 0x54c0208047018a))))))) (q (q (q (q (q (q (w 0xe43a0829b0262 0x124c52e8aab0e3a 0x9ca023c19d00a2 0x62411d8b8701de) (w 0x15cc32b86750d76 0x193432c88430b06 0x27ec05b85b50ca6 0x5b40bd80250c9e)) (q (w 0x1fcc4958403129e 0x20f438e87e10ef6 0x177402380050926 0x240c062811a800b) (w 0xf43c3892b0e52 0x1b402180050ec6 0x240440340058006 0x13ea00ac01501ca))) (q (q (w 0x89c22c81791472 0x33c080805708d6 0x7441e381b90262 0x109423c847702ea) (w 0x15b42428015026a 0x185c30c81691802 0x140d1806d0066 0xc0ce80310082)) (q (w 0x174c206842e800b 0x5840668353022a 0x5601880410132 0x32c15081030ddd) (w 0xc0ce80150082 0x10340b74015800a 0xc408a84930856 0xf604c814106a6)))) (q (q (q (w 0x1cb400580670f79 0x1ec401881150072 0x2e0ce803d0df2 0x16d42c18573007d) (w 0xf14396802513f6 0x1d9c00587b50806 0xf401881150926 0x1e02005c8b5033a)) (q (w 0xc00a800b116a 0x31c08e4003800a 0x1b144a9870a800b 0xa6c0818c168017) (w 0x9605281f6802b 0x3e201ec2a10206 0x2b43934043884a 0x3740358166808f))) (q (q (w 0x31c069860480a3 0x156112828d0206 0xc02a802d0169 0x524516402d8062) (w 0x8940f48029051e 0xb6065802c8053 0x4741de82b1158d 0x3040638097024a)) (q (w 0x6ac5568103066e 0x4e018828d0026 0x27400d88cb15cd 0x4c01880b5022a) (w 0x4e0658003005a 0xff40a983890491 0x256426e87f31036 0x204c24981791256))))) (q (q (q (q (w 0x1d04014877b0062 0x20f408a401b986a 0x1565b58012805b 0xa1409880b90031) (w 0x6ac146828303da 0x24743f94057844a 0x6ac14280db00ae 0x2d43a0877b051a)) (q (w 0xc4014801b00aa 0x6e0098003044a 0x15638380310259 0x2e740f680f50c09) (w 0x5402a81ab0f12 0xc401680cf044a 0x3140818018805b 0x6c01680cf0522))) (q (q (w 0xa2009c0030026 0x13430c401b80a2 0x334021813a8053 0x10bc08a402d815e) (w 0x54c01683530062 0x103409c82250082 0xb6001801302ee 0x29c02082f302f9)) (q (w 0x8940658001008e 0x600d80310272 0x4e408a813d02ed 0x4c01680010062) (w 0x160400f80018006 0x2aec38687d104b2 0x1ce44098a99017e 0x1a74071400380e2)))) (q (q (q (w 0xa3408181628027 0x1b43bd80e30f2a 0x2b5438e87e10e82 0xe06580030002) (w 0x200dcbb90001 0x14556401f804e 0x1c740718794800b 0x2dac00140278fc2)) (q (w 0x32400489a2805b 0x42018c41b01ae 0x4614680890132 0x1e5409581551025) (w 0x1c7421e80030022 0x66c0ba40118fc2 0x3243ca8019010a 0x420d803101ae))) (q (q (w 0x204c013877a8033 0x9ac07940278002 0x42458389fb004e 0x1dec00c88130926) (w 0x1d042ec81790022 0xe4421e802d0fc2 0x136a008c0010006 0x1f8438e84bb02e6)) (q (w 0x268403140198002 0x9e0d782b10566 0x206c0958a391025 0xc6001802d0022) (w 0x12f4086859d1129 0x5e43f080f704f2 0x407381d90006 0x1dec40d87950452)))))) (q (q (q (q (q (w 0x5e400c40418002 0xa1406d81088033 0xa3400c81990356 0x5e4018877b0082) (w 0x14fc01687411036 0xe00080030022 0xe001802d0029 0x1e3401a806d0ee5)) (q (w 0x287a008c0010b36 0x425384a10466 0x137452a816a8033 0xb60008179189a) (w 0x2d4a018c48500c9 0x106c087819b08be 0x11e0af80008083 0x166c3788077006d))) (q (q (w 0x1fc04b40378002 0x21400d8a4f0eca 0x11c07281ef006e 0x166c2ec806d12be) (w 0x1da00dc0010006 0x31c5bb80d30d3a 0x6c14680050206 0xf2200dc0010b36)) (q (w 0x640648119017e 0x6604a810f01ae 0x5e44af8a5500ed 0xde000859b0bb2) (w 0x166c00c805300ea 0xdc09b40198002 0x64146807b0206 0x6600d80030256)))) (q (q (q (w 0xb452a81550ec5 0x166c4af81791472 0x124c03680010bb2 0x1c9a008c01b0022) (w 0x1ca4042802d80da 0x22aa008c0010022 0x28e40908a6307ee 0x17643b987650926)) (q (w 0x5e408480370002 0x184015872a808f 0x2c405d8907008e 0x1b455680c1001e) (w 0x6c00c801104d6 0x27a2007c0010006 0x293c00b804f004e 0x18640958b2d143e))) (q (q (w 0x68c0b48c010146 0x4a008c0010006 0x3e44578017001a 0x42c0728a2b149e) (w 0x300405186190c2e 0x3600081a302d2 0x4e01c8a390f1d 0x4c39d812910dd)) (q (w 0x11dc04f819b181a 0x2974006813508da 0x15b424280110066 0x18640518c0102d2) (w 0x176400781a30c2e 0x2007c0010006 0x4741ad4011810e 0x1b401040118022))))) (q (q (q (q (w 0x9c07f804f0027 0x1bf400881a30c2e 0x1a741a08105063a 0x33c14d8103078e) (w 0xe0008003018a 0xc01780670dc1 0x31409681030bb2 0x3c068829b019e)) (q (w 0x166c59740038002 0xd43b6800f8002 0x1532008c0010b36 0x5e00081990356) (w 0x2bc200cc0730e5d 0xc14c888d018e 0x31c08e82688037 0x86304802316d6))) (q (q (w 0x6e001801b0ed9 0x1dea011c06d0ec5 0x1b4008402b80da 0x3c3c340118006) (w 0x4a008c0030022 0x40c37e40138536 0x22c2017c0cf018a 0x224419681f90802)) (q (w 0x1c0c3998c190b02 0x6401a859503b2 0x400185d90042 0x6600180790742) (w 0x6c02d80390fd5 0x1f1c381876d0e66 0x64015401b8006 0x4bc08587728043)))) (q (q (q (w 0x186424283c5001a 0x442b480210346 0x36016801b0006 0xc3f98b790e81) (w 0x201c0d789ba8037 0x15b42da84030f3e 0x185c30c81691802 0x764027801b0346)) (q (w 0x640088003001a 0x24ac011400d8002 0x5a46008a2b01ca 0x1ca43ca81a30c32) (w 0xc00c800d0f0e 0x4e009800d8022 0x3200cc0490019 0x3fa00ac019002a))) (q (q (w 0x40c1e38027009e 0x68c0678617018a 0x3414d8011002a 0xa6c01780010026) (w 0x40c370400d801a 0x4614d80cf018a 0x1b145738bf313ad 0x40c0608a990e16)) (q (w 0x1c400280c7155a 0x4e006828d0006 0x40c0d680c10015 0xc00280c7155a) (w 0x11a002c00d051a 0x41c36a86050162 0x1b413580610bea 0x2ab4060828d0206)))))))) (q (q (q (q (q (w 0x1cca005c001001a 0x14001876d006e 0x664a9873a802b 0x17dc00982c9131d) (w 0x1d04495877a8027 0x1dd200dc015000a 0x2ab400581ad0032 0x1b400a8b9b0036)) (q (w 0x40068013000a 0x31408186c4800b 0x34067828d0006 0x3ec0a38aac8017) (w 0x4e000800d0bea 0x2c0098b9b0021 0x1e7a002c001000a 0x98c15f806d002e))) (q (q (w 0x34146800302ba 0x4e1d08609000a 0xac006828d0305 0xc0d187410fe6) (w 0x28c002800d0332 0xe0028013001a 0xa1406d83cf0f11 0x440058199051a)) (q (w 0x3400281ab112e 0xa2001c0010006 0xc00f87c3151e 0x14022804a800b) (w 0x1ed2002c003011a 0x2e001812b001e 0x36c50582cd11a1 0x4244c08781011e)))) (q (q (q (w 0x5e424980391472 0x45400286f90f62 0xc000808d0016 0x2c01b87668017) (w 0x1cd40018005011a 0x16001808d000a 0x106c06b81750039 0x1e040ed87bd0336)) (q (w 0x4ac3da86f90f62 0x174a005c0010006 0x35c18580c90012 0x842004c00b0332) (w 0x20fa005c0030542 0x36000851313fe 0x343cc81a7000d 0x1ec43de882f01c2))) (q (q (w 0x5e458388310df2 0x1e00180010332 0x1c020892b0f69 0x5e400487670016) (w 0xc396800500e2 0x334206884a800f 0x264012809b02ea 0x260018007022a)) (q (w 0x66c0668a89011d 0x22401280090136 0x1400381150132 0xc421640098006) (w 0x66c5a3840d0842 0xec23581db011e 0x258c3c08009014e 0x1404c8ad50f86))))) (q (q (q (q (w 0x45439686f90f62 0x260008003000e 0x1a7c60f85950c95 0x2a4424280f10c36) (w 0x5f4206842d085e 0x94523809b02ea 0x27407187810332 0x243b386f90e5a)) (q (w 0x143d88007022a 0x10a005c0030002 0x2c140a1861b0142 0x2c4326866b02e2) (w 0x7e437181d703a6 0x6b405f80c10f46 0x38c3c081990016 0x243b3809d123e))) (q (q (w 0x1cb437c87b1000a 0x40018007022a 0x16e40a78c4c8013 0x124c4a78a470212) (w 0x240bc8a391062 0x1ec40028007022a 0xc00085d90e5a 0x2603888b5000f)) (q (w 0x18244658ae70229 0xc00380090096 0x7bc04482428017 0x15b44c680910266) (w 0x2640528a4710de 0x116c01e8001000e 0x44c0a886e50e5e 0x12c0058005016a)))) (q (q (q (w 0xc0048115000e 0x344002c007116a 0x14001882a800f 0x1c00181148013) (w 0x2e1488004800f 0x1d9a006c0030f01 0x764000400f8006 0x4e2ca80008023)) (q (w 0x30e200ac493000d 0x200bc0050006 0x27ec0034001806a 0x6e06580048033) (w 0x1c001803f0009 0x16004800e8007 0x6d400c80830005 0x4400d801503f2))) (q (w 0x600280010026 0x340058103002d 0x22d400d40018002 0x2) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h24 h28 h44 h48 h52 h56 h58 h60 h64 h74 h89 h90 h94 h122 h125 h188
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482383 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4122,(R u1 Z5 1),(R u1 Z5 1)⟩,Z999,(R u56 (R u48 Z2025 48) 56),(R u57 Z3117 57)⟩,⟨(R u7 Z315 7),(R Z1388 u89 89),(R u101 Z2320 101),Z3449⟩,⟨Z540,Z1585,Z2551,Z3914⟩,⟨(R u48 Z777 48),Z1773,(R u56 (R u22 Z2768 22) 56),Z4035⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4156,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1064,(R u121 Z2102 121),Z3226⟩,⟨(R u7 Z341 7),(R Z1445 u124 124),Z2361,Z3633⟩,⟨Z602,(R (R (R Z1627 u24 24) u28 28) u160 160),Z2607,Z3937⟩,⟨(R u65 Z840 65),Z1846,Z2821,Z4054⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1163 71),Z2185,Z3294⟩,⟨(R u65 Z428 65),Z1510,Z2398,Z3745⟩,⟨Z705,Z1659,Z2676,Z3958⟩,⟨(R u90 Z899 90),(R u101 Z1892 101),(R u57 Z2924 57),Z4074⟩⟩,⟨⟨Z182,(R u57 Z1251 57),Z2253,Z3353⟩,⟨Z497,Z1564,(R u57 Z2490 57),Z3866⟩,⟨(R u71 Z746 71),Z1730,(R u101 Z2729 101),Z3979⟩,⟨Z943,(R u101 Z1932 101),(R u57 Z3011 57),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4130,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1020,(R u56 (R u48 Z2031 48) 56),Z3158⟩,⟨(R u71 Z321 71),Z1392,(R u48 Z2332 48),Z3505⟩,⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z1590,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3919⟩,⟨Z790,Z1799,(R u22 Z2773 22),Z4039⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4167,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R u22 Z1097 22) u24 24) u150 150),Z2117,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u71 Z368 71),Z1451,Z2373,Z3644⟩,⟨(R Z621 u5 5),(R (R (R (R Z1631 u24 24) u28 28) u64 64) u160 160),(R (R Z2618 u52 52) u179 179),Z3943⟩,⟨(R u65 Z856 65),Z1854,(R Z2855 u120 120),Z4059⟩⟩,⟨⟨Z155,(R u71 Z1171 71),(R (R Z2194 u44 44) u171 171),Z3317⟩,⟨(R u90 (R u74 Z476 74) 90),(R u22 Z1520 22),(R Z2430 u112 112),Z3753⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1678 1) 37),(R (R Z2694 u120 120) u124 124),Z3964⟩,⟨(R u90 Z910 90),(R u101 Z1899 101),(R u57 Z2928 57),Z4080⟩⟩,⟨⟨Z186,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R Z2272 u112 112) u124 124),Z3382⟩,⟨Z505,Z1569,(R u57 Z2503 57),Z3897⟩,⟨Z758,Z1737,(R u101 Z2745 101),Z3985⟩,⟨Z952,(R u101 Z1939 101),(R u57 Z3015 57),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4135,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u22 Z1025 22),(R u57 Z2070 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z331 71),(R u90 Z1423 90),(R u48 Z2341 48),Z3599⟩,⟨(R u74 Z575 74),Z1595,Z2579,Z3923⟩,⟨Z801,Z1818,(R (R Z2803 u86 86) u120 120),Z4044⟩⟩,⟨⟨Z88,(R (R u22 Z1101 22) u150 150),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3246⟩,⟨Z387,(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z2377 u112 112),Z3661⟩,⟨Z644,Z1650,Z2633,Z3947⟩,⟨Z868,Z1869,(R (R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64) u184 184),Z4065⟩⟩,⟨⟨Z159,Z1213,Z2214,Z3321⟩,⟨(R u90 (R u74 Z482 74) 90),Z1555,(R u48 Z2444 48),Z3769⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1704 65) 101),Z2700,Z3968⟩,⟨Z919,(R u37 Z1906 37),(R u121 Z2942 121),Z4085⟩⟩,⟨⟨(R u22 Z261 22),Z1358,(R u37 Z2281 37),Z3388⟩,⟨Z518,Z1577,(R u121 Z2519 121),Z3905⟩,⟨(R u48 Z765 48),Z1752,(R u56 Z2755 56),Z3989⟩,⟨Z964,(R u37 (R u7 Z1971 7) 37),(R u121 Z3039 121),Z4109⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4142,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u22 Z1032 22),Z2086,(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨(R u7 Z335 7),(R u90 Z1431 90),(R u48 Z2345 48),Z3610⟩,⟨(R u74 Z586 74),Z1604,(R Z2591 u122 122),Z3929⟩,⟨(R u1 Z814 1),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u56 Z2810 56),Z4050⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1148 7),(R u74 Z2161 74),(R Z3259 u125 125)⟩,⟨(R u74 (R u65 Z415 65) 74),(R u22 Z1502 22),(R u48 Z2386 48),Z3668⟩,⟨(R (R Z675 u10 10) u142 142),(R Z1654 u94 94),Z2643,Z3951⟩,⟨Z880,(R u37 (R Z1888 u5 5) 37),(R u57 Z2920 57),Z4069⟩⟩,⟨⟨Z163,(R (R Z1232 u86 86) u120 120),Z2220,Z3327⟩,⟨(R u74 Z488 74),Z1559,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3823⟩,⟨(R u71 Z739 71),Z1726,(R u37 Z2712 37),Z3972⟩,⟨Z926,(R u37 Z1910 37),(R u60 (R u57 Z3001 57) 60),Z4091⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R (R Z1365 u28 28) u155 155),(R u101 Z2307 101),Z3427⟩,⟨Z525,Z1581,(R u121 Z2532 121),Z3909⟩,⟨(R u48 Z771 48),Z1758,(R u56 Z2764 56),Z3994⟩,⟨(R (R (R (R Z992 u24 24) u28 28) u52 52) u148 148),(R u101 (R u71 Z1999 71) 101),(R u57 Z3110 57),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4123,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1017,(R u56 (R u48 Z2028 48) 56),(R u57 Z3118 57)⟩,⟨(R u7 (R Z317 u5 5) 7),(R Z1389 u89 89),(R Z2325 u125 125),Z3469⟩,⟨Z541,Z1586,Z2560,Z3915⟩,⟨(R u48 Z778 48),Z1787,(R u56 (R u22 Z2769 22) 56),Z4036⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4157,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1067,(R u121 Z2106 121),Z3229⟩,⟨(R u7 Z343 7),Z1447,Z2362,Z3635⟩,⟨Z605,(R (R (R (R Z1628 u24 24) u28 28) u64 64) u160 160),Z2613,Z3938⟩,⟨(R u65 Z843 65),Z1848,Z2824,Z4055⟩⟩,⟨⟨Z141,(R u71 Z1165 71),Z2188,(R (R (R Z3311 u112 112) u120 120) u124 124)⟩,⟨(R u65 Z431 65),(R u22 Z1514 22),Z2408,Z3746⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1666 1) 37),Z2677,Z3959⟩,⟨(R u90 Z904 90),(R u101 Z1895 101),(R u57 Z2925 57),Z4077⟩⟩,⟨⟨Z183,(R u57 Z1253 57),Z2258,Z3359⟩,⟨Z499,Z1565,(R u57 Z2493 57),Z3868⟩,⟨(R u71 Z748 71),Z1732,(R u101 Z2732 101),Z3982⟩,⟨Z945,(R u101 Z1933 101),(R u57 Z3012 57),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4131,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1021,Z2050,Z3178⟩,⟨(R u71 Z327 71),(R Z1393 u89 89),(R u48 Z2333 48),Z3506⟩,⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z1591,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3920⟩,⟨Z795,Z1813,Z2784,Z4040⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R (R (R u22 Z1098 22) u24 24) u150 150),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u71 Z369 71),(R Z1469 u157 157),Z2374,Z3645⟩,⟨Z628,(R (R (R (R Z1632 u24 24) u28 28) u64 64) u160 160),(R (R Z2619 u52 52) u179 179),Z3944⟩,⟨(R Z859 u89 89),Z1866,(R Z2856 u120 120),Z4060⟩⟩,⟨⟨Z156,(R u71 Z1172 71),(R (R Z2195 u44 44) u171 171),Z3318⟩,⟨(R u90 (R u74 Z478 74) 90),(R Z1523 u26 26),(R Z2432 u112 112),Z3754⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1692 65) 101),(R (R Z2695 u120 120) u124 124),Z3965⟩,⟨(R Z913 u86 86),(R u101 Z1901 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4082⟩⟩,⟨⟨Z187,Z1341,(R (R Z2275 u112 112) u124 124),Z3384⟩,⟨Z509,Z1571,(R u57 Z2506 57),Z3898⟩,⟨Z759,Z1749,(R Z2748 u125 125),Z3986⟩,⟨Z954,(R u101 Z1940 101),(R u121 Z3036 121),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4138,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u22 Z1027 22),(R u57 Z2074 57),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u71 Z332 71),Z1425,(R u48 Z2342 48),Z3602⟩,⟨(R u74 Z576 74),Z1597,Z2586,Z3924⟩,⟨(R Z806 u112 112),Z1819,Z2806,Z4045⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R u22 Z1102 22) u24 24) u150 150),(R u74 Z2152 74),Z3247⟩,⟨(R u1 Z398 1),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2382,Z3663⟩,⟨(R Z647 u69 69),Z1651,Z2636,Z3948⟩,⟨(R u22 Z871 22),Z1870,(R (R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64) u184 184),Z4066⟩⟩,⟨⟨Z160,Z1225,Z2217,Z3322⟩,⟨(R u90 (R u74 Z483 74) 90),Z1556,(R u48 Z2450 48),Z3818⟩,⟨(R Z728 u143 143),Z1712,(R u37 Z2703 37),Z3969⟩,⟨Z921,(R u37 Z1907 37),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),Z4086⟩⟩,⟨⟨(R u22 Z264 22),(R (R Z1362 u28 28) u155 155),(R u37 Z2284 37),Z3390⟩,⟨Z519,Z1578,(R u121 Z2523 121),Z3906⟩,⟨(R u48 Z768 48),Z1753,(R u56 (R u22 Z2757 22) 56),Z3990⟩,⟨Z966,(R u37 (R u7 Z1973 7) 37),(R u121 Z3040 121),Z4112⟩⟩⟩,⟨⟨⟨⟨Z35,Z4145,Z35,Z35⟩,Z1041,(R u121 Z2093 121),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R u7 Z336 7),(R u90 Z1432 90),Z2346,Z3611⟩,⟨(R u74 Z588 74),Z1605,(R Z2592 u122 122),Z3930⟩,⟨(R u1 Z821 1),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u56 Z2811 56),Z4051⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1149 7),(R Z2164 u122 122),(R Z3260 u125 125)⟩,⟨(R u74 (R u65 Z418 65) 74),Z1503,(R u48 Z2388 48),Z3670⟩,⟨(R (R Z678 u10 10) u142 142),(R Z1655 u94 94),Z2644,Z3952⟩,⟨(R u22 Z883 22),(R u101 Z1889 101),(R u57 Z2921 57),Z4070⟩⟩,⟨⟨Z164,(R (R Z1234 u86 86) u120 120),Z2221,Z3328⟩,⟨Z493,Z1560,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3824⟩,⟨(R u71 Z740 71),Z1727,(R u37 Z2716 37),Z3974⟩,⟨Z932,(R u37 Z1911 37),(R u60 (R u57 Z3002 57) 60),Z4092⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1366 u28 28) u155 155),(R u101 Z2311 101),Z3443⟩,⟨Z529,Z1582,Z2537,Z3910⟩,⟨(R u48 Z773 48),Z1760,(R u56 Z2765 56),Z3997⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 (R u71 Z2000 71) 101),(R u57 Z3111 57),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4128,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1018,(R u48 Z2029 48),(R u57 Z3123 57)⟩,⟨(R u71 Z319 71),(R Z1390 u89 89),Z2329,Z3472⟩,⟨Z546,Z1588,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3916⟩,⟨Z779,Z1788,Z2770,Z4037⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),Z4160,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,(R (R Z1072 u69 69) u86 86),(R u121 Z2109 121),Z3231⟩,⟨(R u71 Z366 71),Z1448,Z2365,Z3637⟩,⟨Z609,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2615 u52 52) u179 179),Z3939⟩,⟨(R u65 Z847 65),Z1849,Z2832,Z4056⟩⟩,⟨⟨Z152,(R u71 Z1167 71),(R (R Z2191 u44 44) u171 171),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨(R u90 (R u74 Z469 74) 90),(R u22 Z1515 22),Z2420,Z3750⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1672 1) 37),Z2683,Z3960⟩,⟨(R u90 Z905 90),(R u101 Z1896 101),(R u57 Z2926 57),Z4078⟩⟩,⟨⟨Z184,(R u57 Z1254 57),Z2264,Z3372⟩,⟨Z500,Z1566,(R u57 Z2497 57),Z3895⟩,⟨(R u71 Z749 71),Z1734,(R u101 Z2736 101),Z3983⟩,⟨Z947,(R u101 Z1936 101),(R u57 Z3013 57),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4132,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1022,Z2064,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z328 71),(R u90 Z1421 90),Z2335,Z3519⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1592,Z2573,Z3921⟩,⟨Z796,Z1814,Z2796,Z4041⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R (R (R u22 Z1099 22) u24 24) u150 150),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u71 Z370 71),(R Z1470 u157 157),Z2375,Z3647⟩,⟨Z631,Z1637,Z2624,Z3945⟩,⟨Z864,Z1867,(R u56 Z2862 56),Z4063⟩⟩,⟨⟨Z157,(R u71 Z1174 71),Z2207,Z3319⟩,⟨(R u74 Z479 74),Z1553,(R u48 Z2437 48),Z3756⟩,⟨(R u7 Z722 7),(R u101 (R u65 Z1698 65) 101),(R (R Z2698 u120 120) u124 124),Z3966⟩,⟨Z917,(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121),Z4083⟩⟩,⟨⟨Z189,Z1352,Z2276,Z3385⟩,⟨Z512,Z1572,Z2511,Z3899⟩,⟨(R u48 Z762 48),Z1750,Z2753,Z3987⟩,⟨Z958,Z1958,(R u121 Z3037 121),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4139,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u22 Z1028 22),(R u57 Z2076 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1426,(R u48 Z2343 48),Z3604⟩,⟨(R u74 Z584 74),Z1598,(R Z2588 u122 122),Z3927⟩,⟨(R Z808 u112 112),Z1822,(R u56 Z2807 56),Z4048⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1129,(R u74 Z2156 74),Z3257⟩,⟨(R u1 Z401 1),(R (R (R Z1498 u89 89) u94 94) u125 125),(R u48 Z2383 48),Z3665⟩,⟨Z652,Z1652,Z2641,Z3949⟩,⟨(R u22 Z876 22),(R u37 Z1875 37),(R (R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64) u184 184),Z4067⟩⟩,⟨⟨Z161,(R (R Z1230 u86 86) u120 120),Z2218,Z3324⟩,⟨(R u90 (R u74 Z485 74) 90),Z1557,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3820⟩,⟨(R u71 Z733 71),Z1723,(R u37 Z2706 37),Z3970⟩,⟨Z922,(R u37 Z1908 37),Z2999,Z4087⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1363 u28 28) u155 155),(R Z2299 u173 173),Z3424⟩,⟨Z522,Z1579,(R u121 Z2525 121),Z3907⟩,⟨Z769,Z1754,Z2758,Z3991⟩,⟨Z970,(R u37 (R u7 Z1974 7) 37),(R u121 Z3041 121),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4146,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1049 u5 5),(R u121 Z2096 121),Z3211⟩,⟨(R u7 Z338 7),(R u90 Z1434 90),Z2348,Z3613⟩,⟨Z597,Z1606,Z2594,Z3935⟩,⟨(R u1 Z823 1),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u56 Z2813 56),Z4052⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1158 71),Z2170,(R Z3261 u125 125)⟩,⟨(R u74 (R u65 Z422 65) 74),(R u22 Z1508 22),(R u48 Z2389 48),Z3701⟩,⟨(R u74 Z685 74),(R Z1656 u94 94),Z2645,Z3954⟩,⟨(R u90 Z892 90),(R u101 Z1890 101),(R u57 Z2922 57),Z4071⟩⟩,⟨⟨Z180,(R u57 Z1248 57),Z2222,Z3351⟩,⟨Z494,Z1562,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3825⟩,⟨(R u71 Z742 71),Z1728,(R u37 Z2719 37),Z3975⟩,⟨Z935,(R u37 Z1913 37),(R u60 (R u57 Z3003 57) 60),Z4093⟩⟩,⟨⟨(R u7 Z311 7),Z1373,(R u101 Z2313 101),Z3445⟩,⟨Z535,Z1583,Z2541,Z3912⟩,⟨(R u48 Z774 48),Z1763,(R u56 (R u22 Z2766 22) 56),Z3998⟩,⟨(R (R (R (R Z995 u24 24) u28 28) u52 52) u148 148),Z2011,(R u57 Z3112 57),Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4129,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1019,(R u56 Z2030 56),(R u57 Z3124 57)⟩,⟨(R u71 Z320 71),(R Z1391 u89 89),(R u48 Z2330 48),Z3501⟩,⟨Z551,Z1589,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3918⟩,⟨Z787,Z1791,(R u22 Z2771 22),Z4038⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4161,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u22 Z1094 22),Z2112,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u71 Z367 71),Z1450,Z2372,Z3639⟩,⟨(R Z620 u5 5),(R (R (R Z1630 u24 24) u64 64) u160 160),(R (R Z2616 u52 52) u179 179),Z3940⟩,⟨(R u65 Z849 65),Z1852,Z2843,Z4057⟩⟩,⟨⟨Z153,(R u71 Z1169 71),(R (R Z2193 u44 44) u171 171),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩,⟨(R u90 (R u74 Z472 74) 90),Z1516,Z2427,Z3752⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1677 1) 37),Z2689,Z3963⟩,⟨Z906,(R u101 Z1898 101),(R u57 Z2927 57),Z4079⟩⟩,⟨⟨Z185,(R u90 (R u74 Z1328 74) 90),(R (R Z2270 u112 112) u124 124),Z3373⟩,⟨Z503,Z1568,(R u57 Z2499 57),Z3896⟩,⟨(R u71 Z751 71),Z1735,(R u101 Z2742 101),Z3984⟩,⟨Z948,(R u101 Z1937 101),(R u57 Z3014 57),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R u57 Z2067 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z330 71),(R u90 Z1422 90),(R u48 Z2340 48),Z3524⟩,⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z1594,Z2574,Z3922⟩,⟨Z798,Z1817,(R (R Z2802 u86 86) u120 120),Z4042⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R u22 Z1100 22) u24 24) u150 150),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R Z3236 u64 64) u191 191)⟩,⟨Z386,(R Z1473 u157 157),(R Z2376 u112 112),Z3651⟩,⟨Z635,Z1639,Z2632,Z3946⟩,⟨(R u22 Z865 22),Z1868,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4064⟩⟩,⟨⟨Z158,(R u71 Z1175 71),Z2209,Z3320⟩,⟨(R u90 (R u74 Z480 74) 90),Z1554,(R u48 Z2439 48),Z3757⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1703 65) 101),(R (R Z2699 u120 120) u124 124),Z3967⟩,⟨Z918,Z1905,(R u121 Z2937 121),Z4084⟩⟩,⟨⟨Z247,Z1353,(R u37 Z2278 37),Z3386⟩,⟨Z515,Z1574,(R u121 Z2516 121),Z3900⟩,⟨Z764,Z1751,(R u56 Z2754 56),Z3988⟩,⟨Z961,(R u37 (R u7 Z1962 7) 37),(R u121 Z3038 121),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4141,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u22 Z1030 22),(R u57 Z2080 57),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨Z334,Z1428,(R u48 Z2344 48),Z3608⟩,⟨(R u74 Z585 74),Z1603,(R Z2589 u122 122),Z3928⟩,⟨Z811,Z1831,(R u56 Z2808 56),Z4049⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1146 7),(R u74 Z2158 74),(R Z3258 u125 125)⟩,⟨(R (R Z410 u10 10) u137 137),(R (R Z1499 u89 89) u125 125),(R u48 Z2385 48),Z3666⟩,⟨Z655,(R Z1653 u94 94),Z2642,Z3950⟩,⟨(R u22 Z877 22),(R u37 Z1885 37),(R u57 Z2919 57),Z4068⟩⟩,⟨⟨Z162,(R (R Z1231 u86 86) u120 120),Z2219,Z3325⟩,⟨(R u90 (R u74 Z486 74) 90),Z1558,(R (R u48 (R Z2457 u44 44) 48) u176 176),Z3821⟩,⟨(R u71 Z736 71),Z1724,(R u37 Z2710 37),Z3971⟩,⟨Z924,(R u37 Z1909 37),(R u60 (R u57 Z3000 57) 60),Z4088⟩⟩,⟨⟨Z288,(R (R Z1364 u28 28) u155 155),(R u101 Z2304 101),Z3425⟩,⟨Z523,Z1580,(R u121 Z2529 121),Z3908⟩,⟨Z770,Z1755,(R u22 Z2762 22),Z3993⟩,⟨Z973,(R u101 (R u71 Z1997 71) 101),(R u57 Z3106 57),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4153,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1060,(R u121 Z2100 121),Z3225⟩,⟨(R u7 Z339 7),Z1437,Z2354,Z3632⟩,⟨Z599,Z1609,Z2606,Z3936⟩,⟨(R Z833 u145 145),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u56 Z2815 56),Z4053⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1161 71),Z2183,(R Z3263 u125 125)⟩,⟨(R u65 Z424 65),(R u22 Z1509 22),(R u48 Z2392 48),Z3703⟩,⟨(R u74 Z691 74),(R Z1658 u94 94),Z2646,Z3955⟩,⟨Z894,(R u101 Z1891 101),(R u57 Z2923 57),Z4073⟩⟩,⟨⟨Z181,(R u57 Z1250 57),Z2251,Z3352⟩,⟨Z496,Z1563,Z2488,Z3854⟩,⟨(R u71 Z745 71),Z1729,(R Z2722 u181 181),Z3978⟩,⟨Z940,(R u37 Z1914 37),(R u57 Z3010 57),Z4094⟩⟩,⟨⟨(R u7 Z314 7),Z1384,(R u101 Z2317 101),Z3446⟩,⟨Z538,Z1584,Z2547,Z3913⟩,⟨(R u48 Z776 48),Z1765,(R u56 Z2767 56),Z4034⟩,⟨(R (R (R (R Z996 u24 24) u28 28) u52 52) u148 148),(R u48 Z2022 48),(R u57 Z3116 57),Z4121⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
