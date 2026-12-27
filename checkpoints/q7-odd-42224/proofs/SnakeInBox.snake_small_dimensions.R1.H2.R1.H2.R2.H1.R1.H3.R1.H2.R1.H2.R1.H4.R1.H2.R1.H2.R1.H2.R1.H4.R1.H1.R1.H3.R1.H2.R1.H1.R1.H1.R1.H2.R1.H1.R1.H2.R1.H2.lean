import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13893058618) (lf 155653) (lf 155653)) (lf 10994736881380318601250) (lf 12544200348022960848916) (lf 3277083)) (node (node (lf 1543675923) (lf 123159664394326) (lf 1543675923) (lf 1543675923)) (lf 103916265447573) (lf 69825498701855) (lf 3424597)) (node (lf 1286173) (lf 139101174472861) (lf 7449960491) (lf 12080701492)) (node (lf 1368227) (lf 125358017413317) (lf 208915598770268) (lf 98967321215016))) (node (node (node (lf 319495) (lf 125357211287616) (lf 319495) (lf 319495)) (lf 8707709974640019669132) (lf 122060220711062) (lf 3195179)) (node (node (lf 46732801187861) (lf 138553901154406) (lf 46732801187861) (lf 46732801187861)) (lf 104465954168982) (lf 15101304993) (lf 3457381)) (node (lf 2214846491) (lf 69823350956063) (lf 139104396091621) (lf 15033491552)) (node (lf 95119098552483) (lf 1044949476249747592) (lf 2089201) (lf 98967589650476))) (node (node (node (lf 110512261243017) (lf 13893173320) (lf 110512261243017) (lf 110512261243017)) (lf 35737416622121) (lf 6376087635) (lf 3424567)) (node (lf 47832447049751) (lf 12953526453) (lf 128108474179749) (lf 3391859)) (node (lf 14966579351) (lf 140200551866543) (lf 13503584176538449985582) (lf 105563317338136)) (node (lf 56628540153895) (lf 5167947789) (lf 3252619) (lf 102266661453876))) (node (node (node (lf 1433759) (lf 15302516836) (lf 1433759) (lf 1433759)) (lf 132504104607913) (lf 68725718556749) (lf 3178821)) (node (lf 101715094446217) (lf 855787295844155546) (lf 57731139051561) (lf 3359103)) (node (lf 88521223381137) (lf 12953559201) (lf 7986667575) (lf 100066027552796)) (node (lf 26940786663433) (lf 1827023) (lf 3211535) (lf 12214362166)))) (node (node (node (node (lf 1335431) (lf 125356808634426) (lf 1335431) (lf 1335431)) (lf 129205167038635) (lf 14295793812) (lf 3490077)) (node (node (lf 3422773267) (lf 138552827412566) (lf 3422773267) (lf 3422773267)) (lf 101167217803412) (lf 123710025195735) (lf 3359067)) (node (lf 10478164982626875768844) (lf 139100905906333) (lf 1941613) (lf 12483354682)) (node (lf 55528088969251) (lf 127008023060679) (lf 69827243663423) (lf 11274838056))) (node (node (node (lf 1368199) (lf 139650862661696) (lf 1368199) (lf 1368199)) (lf 4228259887) (lf 6510272585) (lf 3391789)) (node (node (lf 117108525703317) (lf 139654889193596) (lf 117108525703317) (lf 117108525703317)) (lf 106115288719541) (lf 1876131) (lf 3424615)) (node (lf 2080595991) (lf 69823216705583) (lf 139104396091565) (lf 1966087)) (node (lf 125906229436579) (lf 1695949) (lf 2072801) (lf 109962706092076))) (node (node (node (lf 24740957888517) (lf 125357748158536) (lf 24740957888517) (lf 24740957888517)) (lf 11215841098488869093392) (lf 14832853147) (lf 3391803)) (node (lf 118208171548823) (lf 106115288604825) (lf 13208400242012188368934) (lf 3252619)) (node (lf 35736342749209) (lf 9371810785588751483038) (lf 1007735) (lf 13892780056)) (node (lf 100616656707747) (lf 14832738501) (lf 3350935) (lf 12080242740))) (node (node (node (lf 3288473613) (lf 1966287) (lf 3288473613) (lf 3288473613)) (lf 3557187619) (lf 123709890978005) (lf 3342663)) (node (lf 828746454143238280) (lf 106115557187757) (lf 15638257865) (lf 3473791)) (node (lf 106113677861009) (lf 581699) (lf 8523849851) (lf 109961632350236)) (node (lf 10920940888539839889416) (lf 123709085524113) (lf 3326223) (lf 116560447045686)))) (node (node (node (node (lf 4630585349) (lf 139650460008506) (lf 4630585349) (lf 4630585349)) (lf 11068262641749675245580) (lf 52232641470487) (lf 3211559)) (node (node (lf 29139004465171) (lf 16107962464) (lf 29139004465171) (lf 29139004465171)) (lf 11437512784544503578662) (lf 1843297) (lf 3318163)) (node (lf 121506572181645) (lf 35738356244535) (lf 68726792429613) (lf 1695751)) (node (lf 55528357437477) (lf 40136939708425) (lf 14093884496544902529086) (lf 116559507521576))) (node (node (node (lf 22541666230281) (lf 14362001475) (lf 22541666230281) (lf 22541666230281)) (lf 7449600047) (lf 6510256153) (lf 3375413)) (node (lf 116558702772373) (lf 106115288719529) (lf 128658297356450) (lf 3195245)) (node (lf 6375596055) (lf 106115691405487) (lf 139104127393965) (lf 17046683655)) (node (lf 125906229502117) (lf 1925327) (lf 1974497) (lf 117659287601196))) (node (node (node (lf 112711552966797) (lf 139651399532616) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783081) (lf 68725987057755) (lf 3350935)) (node (lf 963857191877664902) (lf 7084382990303170461848) (lf 128108608413863) (lf 3219847)) (node (lf 53330676293661) (lf 1441187619047604256) (lf 1007667) (lf 125354526933016)) (node (lf 127005875298467) (lf 14832738445) (lf 3514795) (lf 123157382692916))) (node (node (node (lf 10805715085) (lf 17047347326) (lf 10805715085) (lf 10805715085)) (lf 3691405331) (lf 123709890928797) (lf 3260747)) (node (lf 50031738724379) (lf 139100906021045) (lf 15638241449) (lf 10201653272)) (node (lf 1335331) (lf 55531042054213) (lf 8523833451) (lf 117658213859356)) (node (lf 6789194545579406164104) (lf 5704933395) (lf 3227927) (lf 126456051843126)))) (node (node (node (node (lf 2483200005) (lf 13893107776) (lf 2483200005) (lf 2483200005)) (lf 6936768500368374268044) (lf 14899929286) (lf 3408169)) (node (node (lf 46731190542357) (lf 16107995236) (lf 46731190542357) (lf 46731190542357)) (lf 93696104730988573316399126) (lf 6510338081) (lf 3539297)) (node (lf 8117414157133615939732) (lf 35738356211759) (lf 132507057873125) (lf 14228185172)) (node (lf 29140078338053) (lf 128106595147913) (lf 17114587327) (lf 126455112319016))) (node (node (node (lf 79791760533807327459983364) (lf 1966147) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819226791) (lf 1794139) (lf 3506485)) (node (lf 30238247673875) (lf 12416639145) (lf 1603338648727093284) (lf 3309935)) (node (lf 10671579287) (lf 106115691372703) (lf 1957999) (lf 94568200896536)) (node (lf 30239321546787) (lf 5436448837) (lf 3162371) (lf 16107536428))) (node (node (node (lf 1302673) (lf 14362992726) (lf 1302673) (lf 1302673)) (lf 106114751766673) (lf 53332555767837) (lf 3473729)) (node (lf 2214797335) (lf 94905178124557991190806554) (lf 1908841) (lf 3441021)) (node (lf 53330676293649) (lf 1441187619047604256) (lf 8523800663) (lf 139648178307096)) (node (lf 8486322024707295297670) (lf 778319) (lf 3195149) (lf 138550545711156))) (node (node (node (lf 14026940553) (lf 126458065109076) (lf 14026940553) (lf 14026940553)) (lf 169328347856916) (lf 9298167940976811278492) (lf 3244369)) (node (lf 102815008792731) (lf 106115557138605) (lf 8855486620552901755048) (lf 11275395112)) (node (lf 11208532131) (lf 97926090784102505085681668) (lf 1711436586065690716) (lf 16107405340)) (node (lf 8560118009301034123400) (lf 1744981) (lf 3490073) (lf 105565599039546))))) (node (node (node (node (node (lf 286725) (lf 116560715481146) (lf 286725) (lf 286725)) (lf 102816082665643) (lf 14765695172) (lf 3326235)) (node (node (lf 3422724115) (lf 125358687682646) (lf 3422724115) (lf 3422724115)) (lf 846777897163456660) (lf 69825364451415) (lf 3490133)) (node (lf 51129505521691) (lf 103915996946589) (lf 1941739) (lf 12214255623)) (node (lf 1400995) (lf 1630279) (lf 16980353213) (lf 100066832859176))) (node (node (node (lf 581639) (lf 126456722931776) (lf 581639) (lf 581639)) (lf 8707709976289488437388) (lf 6510272597) (lf 3260715)) (node (node (lf 46732801122309) (lf 139653412798566) (lf 46732801122309) (lf 46732801122309)) (lf 101167352037526) (lf 1013431976714698912) (lf 3539301)) (node (lf 2214846487) (lf 34638576148527) (lf 132507057823949) (lf 15301640199)) (node (lf 99517145063587) (lf 1044949476249731208) (lf 2089185) (lf 100067101294636))) (node (node (node (lf 756688309946753158) (lf 116561655005256) (lf 756688309946753158) (lf 756688309946753158)) (lf 35737416605737) (lf 6376087579) (lf 3473719)) (node (lf 84023517438318590189256710) (lf 101716973658265) (lf 1062977070777794724) (lf 3424627)) (node (lf 14966841503) (lf 140200551866527) (lf 9372026984762366017742) (lf 10201096216)) (node (lf 56628540137507) (lf 7315628109) (lf 3285391) (lf 105565196386356))) (node (node (node (lf 1695919) (lf 15435874383) (lf 1695919) (lf 1695919)) (lf 8855301943827497287824) (lf 68725718556701) (lf 3227973)) (node (lf 6789122479188201341064) (lf 103366643761306) (lf 15638257893) (lf 3383707)) (node (lf 106113677893785) (lf 12953526433) (lf 13798732086115580952630) (lf 102265050841116)) (node (lf 26940786647049) (lf 1958095) (lf 3244303) (lf 109963377180726)))) (node (node (node (node (lf 1327238) (lf 126456320278586) (lf 1327238) (lf 1327238)) (lf 129205167022243) (lf 120960574849172) (lf 3522845)) (node (node (lf 5570256915) (lf 139652339056726) (lf 5570256915) (lf 5570256915)) (lf 103366241058964) (lf 140202699612375) (lf 3277149)) (node (lf 88521223397517) (lf 9298023808194401632412) (lf 68726792478821) (lf 12885426183)) (node (lf 29140078338083) (lf 1035941177416278150) (lf 69826975096895) (lf 109962437656616))) (node (node (node (lf 1630343) (lf 13422362691) (lf 1630343) (lf 1630343)) (lf 7449485359) (lf 6510272537) (lf 3457325)) (node (lf 117110136316053) (lf 101717107974313) (lf 1925351) (lf 3457383)) (node (lf 4228112411) (lf 69823216705567) (lf 132507057627309) (lf 1966215)) (node (lf 99517413531813) (lf 1794253) (lf 2072769) (lf 11543371820))) (node (node (node (lf 9887797121270329483268) (lf 126457259802696) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318524526761) (lf 14967070875) (lf 3440955)) (node (lf 118209782161559) (lf 12953526441) (lf 13208400238713586106406) (lf 3277175)) (node (lf 53330676293663) (lf 9371810785588483047582) (lf 974931) (lf 116558433779736)) (node (lf 100617059377319) (lf 15906480325) (lf 3416479) (lf 13893009460))) (node (node (node (lf 3288473609) (lf 16912449615) (lf 3288473609) (lf 3288473609)) (lf 3557187603) (lf 139103053766869) (lf 3162443)) (node (lf 828750302635278472) (lf 106115557187741) (lf 15638257833) (lf 3506559)) (node (lf 123705863905425) (lf 680003) (lf 8389615723) (lf 10469629980)) (node (lf 10920940892388331929608) (lf 8855446076609906966672) (lf 3457297) (lf 117659958689846)))) (node (node (node (node (lf 1409392645) (lf 12885450816) (lf 1409392645) (lf 1409392645)) (lf 11068532859376786292772) (lf 47834326425623) (lf 3227943)) (node (node (lf 46732801122323) (lf 138553498501216) (lf 46732801122323) (lf 46732801122323)) (lf 11437512784544503578646) (lf 6510338141) (lf 3342687)) (node (lf 121508719730837) (lf 35738356244527) (lf 68726792233005) (lf 1105999)) (node (lf 29139809902597) (lf 114912455614661) (lf 14093884496544902398014) (lf 117659019165736))) (node (node (node (lf 40133852274697) (lf 15033172035) (lf 40133852274697) (lf 40133852274697)) (lf 12819243183) (lf 5704851481) (lf 3391797)) (node (lf 116560313385109) (lf 106115288719513) (lf 1876069) (lf 3309933)) (node (lf 10805829783) (lf 106115691405471) (lf 9298240007368016167116) (lf 17046757502)) (node (lf 1026915284316102818) (lf 1925339) (lf 1974465) (lf 123156845821996))) (node (node (node (lf 112161729937549) (lf 14227767375) (lf 112161729937549) (lf 112161729937549)) (lf 106114751766697) (lf 68725718605909) (lf 3375425)) (node (lf 963870386419851398) (lf 11585104751532957909034) (lf 16040911047) (lf 3375485)) (node (lf 35736342700049) (lf 175926223028272) (lf 679987) (lf 126454038577176)) (node (lf 127005875364007) (lf 1695823) (lf 3547567) (lf 125356405981236))) (node (node (node (lf 11879456909) (lf 117661971955796) (lf 11879456909) (lf 11879456909)) (lf 3959840787) (lf 139103053717709) (lf 3293515)) (node (lf 10404224882845128286226) (lf 103916399599773) (lf 16175145161) (lf 10469212167)) (node (lf 2617548835) (lf 55530236715013) (lf 8523833435) (lf 123155772080156)) (node (lf 8560118009301034123428) (lf 6107619411) (lf 3277079) (lf 16107618358)))) (node (node (node (node (lf 4630683653) (lf 116561118134336) (lf 4630683653) (lf 4630683653)) (lf 8707709976289488486564) (lf 122060220711062) (lf 3424553)) (node (node (lf 29138736029701) (lf 138553766936676) (lf 29138736029701) (lf 29138736029701)) (lf 105015777091735) (lf 6510321697) (lf 3375461)) (node (lf 8117414157133615939724) (lf 35738356211743) (lf 132507057873069) (lf 14362001415)) (node (lf 55528894341157) (lf 1044949476249747652) (lf 140203706269886) (lf 16107503656))) (node (node (node (lf 79791760605864921497911300) (lf 16912449603) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8781505959783715651750) (lf 6376104027) (lf 3522869)) (node (lf 30238650343447) (lf 12416639129) (lf 1603340847750348836) (lf 3342703)) (node (lf 12819095707) (lf 105015911309487) (lf 69826438324327) (lf 98966247473176)) (node (lf 56627600613411) (lf 7315529805) (lf 3187075) (lf 138550008840236))) (node (node (node (lf 1433745) (lf 15033172047) (lf 1433745) (lf 1433745)) (lf 132504104607917) (lf 68725987057741) (lf 3506497)) (node (lf 2214797333) (lf 855787295844155546) (lf 57731273498697) (lf 3473789)) (node (lf 87046200935750735069642768) (lf 175926222913568) (lf 8523800631) (lf 92369446043676)) (node (lf 1384489) (lf 909391) (lf 3244301) (lf 139650057355316))) (node (node (node (lf 11879587985) (lf 16107864148) (lf 11879587985) (lf 11879587985)) (lf 1387137825643986964) (lf 1826911) (lf 3342673)) (node (lf 120409073885339) (lf 106115557138589) (lf 1925227) (lf 11543085063)) (node (lf 11476967587) (lf 117111747322053) (lf 208915598884972) (lf 138548935098396)) (node (lf 8560118009301034107016) (lf 51132995624981) (lf 3522841) (lf 12482797626))))) (node (node (node (node (node (lf 286739) (lf 117660227125306) (lf 286739) (lf 286739)) (lf 102815948431523) (lf 120960574849172) (lf 3391773)) (node (node (lf 1812127763) (lf 126458199326806) (lf 1812127763) (lf 1812127763)) (lf 103366442524836) (lf 69825364418591) (lf 3490135)) (node (lf 10478164982626875818004) (lf 139100905971885) (lf 16040943787) (lf 12214919222)) (node (lf 1351717) (lf 56630687899719) (lf 139104060407996) (lf 102265856147496))) (node (node (node (lf 1122439) (lf 16107700288) (lf 1122439) (lf 1122439)) (lf 3288719403) (lf 5839167561) (lf 3309867)) (node (node (lf 83418980732527781374738436) (lf 16913399932) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 855785096552431766) (lf 1892581) (lf 3359079)) (node (lf 4228128799) (lf 34638576148511) (lf 132507057823917) (lf 15435874311)) (node (lf 99517413499043) (lf 876635) (lf 2089153) (lf 105564659515436))) (node (node (node (lf 900803498022609030) (lf 117661166649416) (lf 900803498022609030) (lf 900803498022609030)) (lf 35737416605713) (lf 104576584825608357357961242) (lf 3522871)) (node (lf 84023517546408279781031942) (lf 12416622761) (lf 1892455) (lf 3539315)) (node (lf 1318945) (lf 140200551833775) (lf 8855513644349823500462) (lf 109961363914776)) (node (lf 88858040197222780681601030) (lf 7315496973) (lf 3293443) (lf 12080144436))) (node (node (node (lf 927837191354318982) (lf 15436734566) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691421747) (lf 68725718491165) (lf 3211591)) (node (lf 720660063086346376) (lf 104466155389082) (lf 16175145191) (lf 3408255)) (node (lf 123705863938201) (lf 7121298999747529801888) (lf 1908921) (lf 105563585773596)) (node (lf 10920688686960707141640) (lf 53331750395921) (lf 3260687) (lf 12214460470)))) (node (node (node (node (lf 1409359877) (lf 16107651130) (lf 1409359877) (lf 1409359877)) (lf 1417261) (lf 1761367) (lf 3178785)) (node (node (lf 1220629) (lf 125359358771296) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 8265145767599913156766) (lf 3211615)) (node (lf 86322065875085) (lf 9298023808193998979228) (lf 68726792478765) (lf 12886007872)) (node (lf 55528894275619) (lf 1035945575865442438) (lf 69826438225983) (lf 11274936360))) (node (node (node (lf 1122313) (lf 1695811) (lf 1122313) (lf 1122313)) (lf 7449468971) (lf 5839069209) (lf 3522861)) (node (lf 117110136348821) (lf 101717107974297) (lf 1892515) (lf 3539303)) (node (lf 6375596059) (lf 96114251522628260181950494) (lf 139104127590605) (lf 16912449543)) (node (lf 125905692598437) (lf 1925325) (lf 16980517089) (lf 13892943916))) (node (node (node (lf 9887797121271134789636) (lf 16107765832) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 106114751783085) (lf 122060556427418) (lf 3522875)) (node (lf 118209782210711) (lf 12953526425) (lf 13208400242012120989734) (lf 3449251)) (node (lf 35736342732825) (lf 1581121) (lf 974899) (lf 117657945423896)) (node (lf 127005875314855) (lf 13758931085) (lf 3449251) (lf 116560312827956))) (node (node (node (lf 3288604689) (lf 16913129596) (lf 3288604689) (lf 3288604689)) (lf 3959873587) (lf 121510733455517) (lf 3195211)) (node (lf 828750302635262088) (lf 103916399665325) (lf 16175145189) (lf 3539327)) (node (lf 8265006124671624773776) (lf 1613893) (lf 8389615707) (lf 13892812828)) (node (lf 10920940892388331913224) (lf 5839167571) (lf 3178773) (lf 123157516910646)))) (node (node (node (node (lf 2483134469) (lf 109964048269376) (lf 2483134469) (lf 2483134469)) (lf 11068532859376786243596) (lf 52232641372183) (lf 3309863)) (node (node (lf 15944596496389) (lf 139653010145376) (lf 15944596496389) (lf 15944596496389)) (lf 11437512780695877238806) (lf 53332690051153) (lf 3490145)) (node (lf 6936696433977169445004) (lf 35738356244511) (lf 13429720636300764741676) (lf 1695879)) (node (lf 55528894308389) (lf 128106595147973) (lf 14093884496544365527102) (lf 123156577386536))) (node (node (node (lf 40134926016521) (lf 15301640259) (lf 40134926016521) (lf 40134926016521)) (lf 11745452199) (lf 6510157849) (lf 3424565)) (node (lf 116560313417877) (lf 12953526455) (lf 1603340847951945796) (lf 3211631)) (node (lf 12819112095) (lf 140200686117051) (lf 8855504637150434525356) (lf 85772107743256)) (node (lf 1026919682362613922) (lf 128657491869900) (lf 1843393) (lf 125355869110316))) (node (node (node (lf 9961593105864873607174) (lf 14228774996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318390276241) (lf 68725718605853) (lf 3408193)) (node (lf 1253401) (lf 11585104751532957909018) (lf 16040911015) (lf 3391869)) (node (lf 53328528744465) (lf 175926223028256) (lf 1666398940255895602) (lf 16107372568)) (node (lf 6715398561535624495238) (lf 663631) (lf 3178761) (lf 126455917625396))) (node (node (node (lf 10805715081) (lf 123159530176596) (lf 10805715081) (lf 10805715081)) (lf 1482805) (lf 121510330736797) (lf 3342667)) (node (lf 10404368998033204142098) (lf 139100906021037) (lf 16175145129) (lf 10470088732)) (node (lf 2885984291) (lf 55531042086981) (lf 8523833403) (lf 125354795368476)) (node (lf 8560081976655523119240) (lf 5839151123) (lf 3408153) (lf 138550679928886)))) (node (node (node (node (lf 73735) (lf 117660629778496) (lf 73735) (lf 73735)) (lf 8707655931444491223180) (lf 14899929238) (lf 3457321)) (node (node (lf 46732801155093) (lf 139653278580836) (lf 46732801155093) (lf 46732801155093)) (lf 855785096552431766) (lf 12986944728738600452128) (lf 3391845)) (node (lf 8117414155484147122316) (lf 69823350956087) (lf 130307900350637) (lf 14362402902)) (node (lf 55528894275589) (lf 936859236700815496) (lf 2089213) (lf 138549740404776))) (node (node (node (lf 92919001391241) (lf 17046683715) (lf 92919001391241) (lf 92919001391241)) (lf 1450033) (lf 6241869907) (lf 3359031)) (node (lf 47832447000599) (lf 106115288703145) (lf 13134568226422339960868) (lf 3482023)) (node (lf 14966579355) (lf 105015911309471) (lf 69826438291503) (lf 100065759117336)) (node (lf 30239724216359) (lf 5436448781) (lf 3195139) (lf 139649520484396))) (node (node (node (lf 1695889) (lf 15034081376) (lf 1695889) (lf 1695889)) (lf 132503030833297) (lf 53332555702301) (lf 3522881)) (node (lf 10330320810210796666888) (lf 104466222637226) (lf 57731273498665) (lf 3506557)) (node (lf 106113677910173) (lf 12953575601) (lf 7986798679) (lf 94568469331996)) (node (lf 26940786663461) (lf 1712335) (lf 3326221) (lf 102266795671606))) (node (node (node (lf 14027202705) (lf 138552693194836) (lf 14027202705) (lf 14027202705)) (lf 1387137825643986964) (lf 69825498701915) (lf 3195219)) (node (lf 119857371906203) (lf 139101174472885) (lf 7449976939) (lf 11543830572)) (node (lf 1351843) (lf 125908377215173) (lf 208915598884956) (lf 139648446742556)) (node (lf 1400875) (lf 46734814781461) (lf 3195163) (lf 109963645616186))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123157785346106) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204227498147) (lf 14765695124) (lf 3440925)) (node (node (lf 5570224147) (lf 16107880534) (lf 5570224147) (lf 5570224147)) (lf 103366442524820) (lf 105784551419033653416149022) (lf 3211609)) (node (lf 10478164982626875817996) (lf 139100905971869) (lf 1925291) (lf 12482723847)) (node (lf 29139809902627) (lf 98530627489893313900199942) (lf 2089087) (lf 105564391079976))) (node (node (node (lf 1237127) (lf 138551351017536) (lf 1237127) (lf 1237127)) (lf 3288719399) (lf 5839167513) (lf 3326251)) (node (node (lf 99516339658901) (lf 17047617662) (lf 99516339658901) (lf 99516339658901)) (lf 104465886920854) (lf 1925349) (lf 3408231)) (node (lf 6375612447) (lf 69823216705591) (lf 139104396091597) (lf 15436144742)) (node (lf 125905692565667) (lf 12175328519692063703106) (lf 2072817) (lf 11543273516))) (node (node (node (lf 900812294115631238) (lf 123158724870216) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737416572945) (lf 14967087323) (lf 3359035)) (node (lf 100615985504407) (lf 12416622745) (lf 13208400242012188368966) (lf 3228023)) (node (lf 35736342749213) (lf 140200551833759) (lf 8892402629997261095088) (lf 10201194520)) (node (lf 88859811120685952352403462) (lf 15906513101) (lf 3326211) (lf 109963242962996))) (node (node (node (lf 1187857) (lf 1966159) (lf 1187857) (lf 1187857)) (lf 3959857203) (lf 105180088500219139439820828) (lf 3227975)) (node (lf 828750302635278484) (lf 106115557187765) (lf 132506789404841) (lf 3441023)) (node (lf 106113677893777) (lf 565315) (lf 1900728) (lf 10469531676)) (node (lf 10920940892388331929636) (lf 12396576851988690042896) (lf 3293455) (lf 13893025846)))) (node (node (node (node (lf 2483101701) (lf 138550948364346) (lf 2483101701) (lf 2483101701)) (lf 59926672416811) (lf 6376054807) (lf 3178789)) (node (node (lf 29138736029715) (lf 126458870415456) (lf 29138736029715) (lf 29138736029715)) (lf 11437260579116744491030) (lf 9371954918371161129118) (lf 3244383)) (node (lf 121506572230805) (lf 1564735) (lf 68726792429645) (lf 13422362631)) (node (lf 29140078370853) (lf 1646665) (lf 14093884496544902529118) (lf 13892911144))) (node (node (node (lf 22541666164741) (lf 14227767363) (lf 22541666164741) (lf 22541666164741)) (lf 7449468967) (lf 6510256201) (lf 3178801)) (node (lf 98966516727957) (lf 12416639157) (lf 1925283) (lf 3178861)) (node (lf 4228112407) (lf 106115691405495) (lf 130307497500845) (lf 16912539772)) (node (lf 125906229469349) (lf 1794255) (lf 16980517057) (lf 116559775957036))) (node (node (node (lf 95118293082253) (lf 138551887888456) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849709) (lf 1810525) (lf 3277119)) (node (lf 819742003801809030) (lf 12416524441) (lf 15638257831) (lf 3187075)) (node (lf 35736342732817) (lf 35738356162593) (lf 1007699) (lf 123155503644696)) (node (lf 100617059360931) (lf 15906611405) (lf 3482023) (lf 117659824472116))) (node (node (node (lf 82209907429036952849055752) (lf 17046683727) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3691405347) (lf 123709890928845) (lf 3244363)) (node (lf 32437539397651) (lf 103916399665309) (lf 15638241481) (lf 10200743943)) (node (lf 8265006124671624741008) (lf 55530505183301) (lf 8389615675) (lf 116558702215196)) (node (lf 92919941079177) (lf 6107603027) (lf 3211543) (lf 125356540198966)))) (node (node (node (node (lf 4630618117) (lf 12885549120) (lf 4630618117) (lf 4630618117)) (lf 97318390292621) (lf 103367511432038389123694614) (lf 3375401)) (node (node (lf 29139004497941) (lf 126459138850916) (lf 29139004497941) (lf 29139004497941)) (lf 11437512784544503480342) (lf 53332690051105) (lf 3514795)) (node (lf 8117288054694580748428) (lf 69823350956091) (lf 13429788191944845393964) (lf 14227767303)) (node (lf 55528088969221) (lf 110514274869385) (lf 14093884494345342271550) (lf 125355600674856))) (node (node (node (lf 40134926082057) (lf 15435874371) (lf 40134926082057) (lf 40134926082057)) (lf 16040452267) (lf 1549291054145634376) (lf 3473717)) (node (lf 1237015) (lf 101717107875993) (lf 1603340847951945764) (lf 3285391)) (node (lf 14966595743) (lf 106115691372719) (lf 9298226494919463764140) (lf 92369177608216)) (node (lf 1368103) (lf 1679437) (lf 1144052859925168320) (lf 126455380754476))) (node (node (node (lf 1187975) (lf 14362001487) (lf 1187975) (lf 1187975)) (lf 132503030833321) (lf 68725987057749) (lf 3440961)) (node (lf 1677910037) (lf 11585104749883086422042) (lf 1071984270166769830) (lf 3416479)) (node (lf 53330676293657) (lf 1441187619047604256) (lf 8523800679) (lf 138548666662936)) (node (lf 8486285992611741450374) (lf 647239) (lf 3227913) (lf 16107601972))) (node (node (node (lf 11879456905) (lf 125358553464916) (lf 11879456905) (lf 11879456905)) (lf 169328347856932) (lf 139103053717661) (lf 3211601)) (node (lf 10404369013426501148690) (lf 139100906021021) (lf 15638012073) (lf 11274616839)) (node (lf 2886000675) (lf 55531042021381) (lf 2072701) (lf 126454307012636)) (node (lf 8560118005452542083208) (lf 102157552558725185994768402) (lf 3424537) (lf 139650191573046)))) (node (node (node (node (lf 188423) (lf 123158187999296) (lf 188423) (lf 188423)) (lf 8707709976289488486540) (lf 14430027926) (lf 3522857)) (node (node (lf 29139004465157) (lf 16108011622) (lf 29139004465157) (lf 29139004465157)) (lf 104465954168998) (lf 15101321437) (lf 3424613)) (node (lf 8117414157133615890572) (lf 69823350956079) (lf 139104127639725) (lf 15033171975)) (node (lf 88255274378863047984037892) (lf 1044945627757707400) (lf 17114833137) (lf 139649252048936))) (node (node (node (lf 110511187435657) (lf 13422420040) (lf 110511187435657) (lf 110511187435657)) (lf 35737416622125) (lf 6241869851) (lf 3408183)) (node (lf 47832446984211) (lf 106115288703129) (lf 15638241477) (lf 3359091)) (node (lf 12819095703) (lf 140200551866551) (lf 13503516619794991923246) (lf 102264782405656)) (node (lf 56628003282983) (lf 7315497029) (lf 3227907) (lf 100067638165556))) (node (node (node (lf 1302663) (lf 15301640271) (lf 1302663) (lf 1302663)) (lf 106114751733905) (lf 68725987057693) (lf 3547567)) (node (lf 84122774184073) (lf 104466222637210) (lf 57731273269289) (lf 3539325)) (node (lf 106113677910169) (lf 12953575585) (lf 7986798647) (lf 98966515908636)) (node (lf 22542605918217) (lf 1695943) (lf 3162383) (lf 105565330604086))) (node (node (node (lf 7674638256168252833928) (lf 139652204838996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 169328347742228) (lf 69825498701911) (lf 3277139)) (node (lf 119859250970779) (lf 106115557073053) (lf 7315742763) (lf 12080021511)) (node (lf 11476983971) (lf 125908377247941) (lf 1711436586065690716) (lf 94569274638376)) (node (lf 10994736874783114616866) (lf 51132995510293) (lf 3244315) (lf 12482895930))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf440294a3984ca26ea4cfc99f12b928de22482de946b201c408847f100928ce2b48265142928c61798a2f84120b72516c02d01d1187613d861d03cd0ff61fe84b889af0f8c1ef84d694571c9c0054a0d8ad2283219cc44708310cde19c833700c928a60cd818f0f2d097e014802b09ad094612f8250944f255414f4347868a0d1c0324a25819603aa511c347143128862888898943f009c0054a1d8db215f250dc29f0396019450cc0c70541285e252888c942b283413c4a13816e1072508c4a5113d283e2528822941b18d44cf857c941702dc23d841c941306841028218940f099c13e49478ad2164a2dcc6cf0b72001a331c6c90cc5175e36485d685630ac44a34a059146157c3fb4a03911615843fb4a0189ea159a4ffc56f13fb117c2be46758cea0e9a479c27911e603724fdc9dd13f3235c1aa49f78ace27d627985b693e70abc15049cb89ba26d44e584b693e3099414a49ef913a129445149ed91aa22724a6c2a3054208e44a649eb8aa215fc4f4c5fb096d279e27b8041073d0d46188826d06a2235c4ee49e584ca09da4f1c0bb017223324f0c19512b125161b884b48c3b251430e49df89ea229a487c1c9121d277605e856105250b6e07c82da92b70e14265495184b2093403246a18af217ee4ad86a08bf325442fc45f78d9a17da2e9c5d30bf517862f0805493b702ac14349d9815a0a1a4ebc6570c8226ea4eac0510441173e2e7861c93a7073414f49d1919e07b230dc6cd0c350a2e0d8828a939f07b41ac88cf919e186a337c66f074d27360a6835493971a7430c49c98196107a4e3c1b703cd271606582a08d17072414f46718d16170e1d385c30ce1270e05b8964844701441114323837a0c8c14849c18382132a07fc13901fd26fe34b85f8937b032c15149bb8abe070414849b98ade0c442bd89b791b60d4a4dac4dd0382079a4d9c1c109be07a24d8c157121215ea327c09d04fd17b622480fc865b015419685e50d6e193a052c007014a16e436785ec8913122420c49af863a0d4a370c6e10dc618c24d6c63d0da526ae2a7827893531bd44d3c4ad0015149e29383b48cd70e2420c45bb8b7619ac1d349a585be112c2cd49a38ad215ea4d0c26704fa238c2bd499f8d9a1b622cbc13d0896123a2cac5970a9216524cec57505a5266e2a685510b2526662a8868389721a0646282768ba3236c1ab45cd8d9a1a022a7c6350c7217342e886d90d06153a4cbc55b064e0a4a4cac20505b9264e2a8857c9317262c032899181f20cf416f498b8406262a4c7c3890841263633683a693170cec16e46098ba218224c4c307050d0d061a0834300c9261e10282e2930b02a44ba433386620cca4c1c47f0b25092e12580649303181c13f46d5814e0a1a34fc5cd0d3e12e2303c8bb0c0d084628885808403084410a84ff0401172e2e586d5126215f2457c4f7115d25fe47f86d292fb07e40bc81fa92f70cbc1504979840a086a4bbc33f054125d623b840692e712bc1da497189721a842e7863704fd25be182896d834a0a2a494c1a51251181636b860492d724ac13f496984ae07ea4b1c2cf0acd18ce13f89630c65259e10282e492cb0e2420f49638b9624124b0c5690a2215ea4afc46312bb15bc2be454f8802153c2be462b842a18ac2bd495b8d7a1b6a4acc26504f5255e2d5884e92ab0724005495384f6231425c4333866601924a3c1cb128d254634b86dc929f08cc4a6c13500c9252e38688d4929307241514947866e0a724a2c5cf0c6d250e1ee83df0741182e2e9860a8c571b6c35e862a84a30944032469d8dae1a72380c70111a925060d18284927f0b0c49ec4f70acd24ee22f810892730b342b34937894a1d4a49ac5ef0bfb1b442fe46298dae18a2499c72b001524c6227840684c309841298257104909863d282610f7124be380800a925b13bc2b3492b916e195237ec6fd00151886368862092530c1414249278eaa169c3ab49258e1a002a491c6cd0d3d2486384800a8c47180435b8622923f21d42d1887e8c2f18f430b491d827a03f248dc3c907012466005817d0509245e1938592922b01541d385e112271b443364911876611e2487c29f054604fc068490d86da1022485c471080d242646d835a8d2b1a5c34a44c189821022483c2c70acd241632a835a920706c414248f591ea1b82354c6cd0d5119162e986449203160c14348d391a60a2247fc6e30dc123f60c1800a899f0c3c267829e91f704e406748f981f6113247bc6e70c831b3432048f58dc6194a31dc5d30c7523ce31986d70be91afe231857c8bab1afc2aa403b80aa00ec2ef86cf0ba923c6056828a91df0bbc145404f809e088a2f4c6690b9301542e485e891db063c13b48eb833609da474c26711cf065413b48e582ae0d52471c8bb0db12386133827891bf236c1aa48dd8afa236e32a88d98dae1b52352c6e30d49235e329863d8dc618f246ac4a90015234e0d4800a91a305f425848cf8d9a195a466c00700aa16f436885e091970424082804b01de176c2e0c0070b7f17042df48c984ee231e25b88c58c6e230e35e86a09183099c13b48bf84ca09e232ec5d30cb922f600383a70b7e1b2433748bb8b9a18d245cc56f0af5171e00385c90b8d22de36b8632916b015412485df0d9e18ba459c1a3001522c63cd87d7115f0b142b348ad83821322455c37d0805) (q (ReplayFast.packedGroup 6 0xb52599c22b0cd9071e0e381e8864709b4191432584da02ec1924b318de61d9c48a469189521a42597c243165b055c1ad4b2b965224540a4832106a92ca6120831f06a5248640484a912410dde1bb819709712c9e1238914964b061c2de427384e60b4a591c26d13751ace28a83a70d6519c6338888c9643252c4104b1f8e6220f448a4b1d8e5220e448a4b1b8e3e20cc48a4b19848e054c1ad4b178ef20c0c3dc4b158ee60c0c3d94b1389521ac2588c4a9126519c625486ca88cf19c4233412982520b52587c7ab0df61e9c48a4b0d82a61712585c02f032e07b242ac14906a90c96192829284e709cc2e0452d90da0ed2293c8550769148629085268a5314a42988b088a4314842968b0990d20ed2293c89910c2149a583c0b705412c16389866e9607062425b42a985520a12580c26904d6064c2e08ad095ff05e414f4afd82a20d5257dc27307e2179a007c1e7001e07aa57cc31714e92bde18283070eb92bd613985d495e7052418a835495e309041898352824b0494093859295df0f6c1ec858e95db0dac2ea4ae58aea1204572439f8f1e0ed21cdc39f073601e40214aeb833a12e2574c4f30acd2b9e1338a9895cb0cac2c9426380c201641314ae3925609da570c31713992b7e2d3887a95bb22dc13f4adb90320ed256bc8e1062e2b5a56cc433109928ee0c78a3a95af24ac1aa40cd819a107a56ac67d0c6d2b4e0c7863295a30c7c19085c4959f137425b4acd8aea0c5c4c14acb8f960ed2564c29f054604fc0684ac782ae05343b94ac58fce0ed2561c8cf03cd2b060bc81d6819b03342478418957f06a44924abd8d3a12e255dc23903ad2ae62ba8982956f0abc2b34ab5855e0a12559c4310fd92ac61cf836d09711ad60ac818703261ad2557c4a514952ab6211874c930715644c14aab89d2159a554c55f038213742654aa78e2a09ea16cc0550bca189430081ff01ea0b62552c47d09022452551c02f03d12a862d38890953f10c440d4a9d8b4e1ee254dca750caa22dc4764a99813a09e254bc5a70ef1188e07a862303fd2a465438a9110f92a5625686c8952706941424a9195162a3e4498a8d8b622292545c4310ead2a1e5438a7295131d4c25686c6925324a44994a878b4e16a4542c87b150710c44484a81884e0e1a53fc501000e18940ff4a7d810a24d607a8935018529ee3e684310fa129e6218889494ef0e2c256868894eb090c1a94a738b4e1d52538c431100d29be218884694db10d44214a6b94d6209c2da889294d716ac2d4881e94d3064425b4a6783820a52532c5a7109928662ad829093c7117c0a8810493431e343c488cc827304e4069404f85e6013a251c599094526360d081c905460a7c063833b00ca00f412a81f08e3b0cbc17482b306ca28644a8425384a60b241b2471984ca1b5c13c8715916e18fa389c26904d61702382c0f9067a0b8212cc33f05b90936174824d04b20b6a37ac47d08fe170c1fb85d485b70ccc16d80648de3112417146e38eb606543ba46d784ca0a4a368c2650521183e10286c2833f16e42e0860f0cde143c0cf46cf843e146c1da46cd8ade2682365c72100151b26397800a8d8f1bc400546c58e0a002a361c71900151b0638e800a8d7b1bd400546b18e66002a355c6f900151a5e38a83b48d231c4c00546898056002a1c6c3df07190e2e1ef838a8ca31c54005402387ae0da401146278ca2189a301c6510c05177632885dc874f1a441d340558d220152003c691000d158e36485628c271b2430945f18d9217c2333c6c90ccd178e36885e28d0b1b444c645bd8da216f232fc6d10d61176636885d88bbf1b3c2ef461f8cbe187a316c65f0c5917ae36685ea8bcf1b5c2f346498dae192233fc6970d0901be35e806e8cfb1af435544458dc611122b1c6c70ac519ce36585628aab1b142aa45eb8d8615522f3c6c10aa91116344844487ef19fc1fb45e38cfa0fda1d3c673074d01be2f5806e80ab179c02a45df8bbe01522e2c5e300a9001e2e28006932f007c4f1466d87b619b201dc01d007515061368996838f00840e341c5804207121fbc36b07ed14fe1ed854087cf0f541f3448787b614fa1c3c3d9090d0de61b383788073007401c402380460e1a062c01f0189030e00f80c294c70cfc2cd4047804a011a021c02500850116012804487d70f741f540d1804e0342069c02701a5033e01380ce83af00a40eb454587c615120eac02903a9076601481d8891f0f84247454387c6150a246c3e1091917b608785ec8b2f0f842cb48fb804e23ea2f2c5e500a928562318a1494c309ac13481930b81244e24383a712261a322dec5bd000d253e16a864d8cbe1932323c6e30c8d01ee03d894e94bf2354410424f84ba093c0324a5d91c2296e31885d58dc6175235ac093119914be0be800a8a3b14bc28e83b48b7f028c07a80070b7e17fa336c3a70a7e19b436886b494b311ec20c4a57819a0a8252ac2b305410f461e783d1043d294e471827e94370adc50d4a518196106a527c065149b009c014829c933f01040764635933e18d2525c737032a1d42524c1951131262e179898a948f14942614335866a0b72522c48509062452306c0550bbe1b3c30641ad8a4a06b42614a1581422852521c569089e15f2520c327114d1ade2b4857c8bcb1adc2f24a3f838228f6252880a947706543da4053822a) (ReplayFast.packedGroup 6 0x1e12383c7070fba156c4018807082e1e143848b99101e1fec3ff82cb058a1fe43e0831d04ca2dfc40287630e3209e405b8631083a23fc59a4b7f84ca156c2b480bd13ba1c6431f8641012e236437389a30afa251c2c8843b078613f423347fd96fe105c3c2893d0ffa10d43844bb3863a2ec64a38b8d91ea23925bfc709082e1e1416587f9058a1c1c3ee87c102ae2dfc32a8b8d06a92dfe38387dd04ca2e6440788b711b2202c2b48bb294e324f42b384eb07162e7a51ac45108b61a12405c279179215f220bc41710191bae23888aa882f105c2d987f8882f1c1c3ee8b8d0e12105c401880d0b6229c233fc4310e11105e5d98587082e19fc5e58a348cff1c1c3ee855b17c21c245f48b7f0ffa0e24405841d038202dc14b880d0c7a16c432988e5100d0e4e1c98546882f1c1c3ee855b1732203c2b48be907062dfc3fe87090b261bb437586450cfe105c40283891762202a20bc0bd13ba154c20b4be188f62fa45bf87fd1762202c1c48be110092ec65d987070fba07042af870917d22dfc3fe83831732203c2b485930dda1ba4322867d052e02ec40684cd0b6214f45d8880697d31c2406a870717c22e7c4024be197961c242158806970f111c2474b7f901a1c242d88b86921702b44854b5986360c64322861f03d207ac0cb8189048e265c2f08b5905292b762a8857a9013023406e47098e121ff45bf8add10112f7e51f86df0af92b765cc880f17c21fe456e88110e0e1f745ef87850e7e1fec3ff8be7120e1f025f3c1c1063a156c2b482650da228fc31f86df0dda22dc2bd857d0b22251c5c788ed078614ec21d86b290132f843fc87070fba2b74408831d1732203c2ad856917be1e1439f87fb1016241c3e08a3f0dbe1bb42bd857d0b22251c1e184fd087612944048b8f17cb19b445d8657165128fe132865d0c76191451f835297c702a42024be18e121ff45bf89390e7d2f7e38487fd0e7e2f7627b89628e131cfc3848785059e2f5c2b34bdb89e2159a5ecc4eb0acd2f5e27a880c97ab11445d2c56d0af928f62be857b0786114433747098e7e1c1c3ee8b99101e1c2416682c70ff21f041328a3d101a16c42d088071022156c18e849706aa194c32a863d116e28fe14881dd04ed125e2ad856904ca28fc14881dd04ee18c445d88ff0db2125a51fc5690c7e190446c86e7092f15f424b8946947b1c1c3ee8a3d171a0d4a51ec7070fba195445b8b8f101228fc5d2855f147928fe3838a3f0fb92e96329863d0e0e1f743688b8d863a2eca384c73f1796201c5d28805071e1c1c3ee8b99101e1c242b38b8d101a13942d085b310160e2c40887f90abe07042b4831d0afa1b4c20f863d016e0a5a5e9c35306b62dc418c8bd182b224525c6c457171a200a271c4e30acd2f3e123815906b52f362b484cb0d4e23642be4ba5974a2f2e2d8880c979302344984bc784fe09dc5e2c09b0e251d8e046809712161d8a5e1c5e10b8a16f4389808f04f12f06285866e977f1c4c2ea46db832a12f44cc86da977b0c7c190891488170db42054a6184fe298413c4b958c7609da5c6c44f08be2e32383c7090e0e20342d888071776159c27987fd071610a45ca8804977713942b34bb9815606c41444bb7883a16641504bb58756111c5af47078e0e2ece4088add8b422032490c08d080d1c1e15a87f905721e1415787c105761cfc383892081b71b4c36f88ff0cba18ec58c8b291766064c0c380db04f2153438985c515a204941aa40db811e036c2e08adc976709fc13b809b01b61c4c56ecad106a91c1e38387fb0ffe065456e86df0cba18ec13f82770136036c389835516322b4256ec1951732203c2b487070ff61ffc2bd857d0a16143c227880d0b62201c218845110062cac2038655011a2b725d8c7070ff61ffc37686e50cba236458c857b0afa17242278451078622ac33a850b10112ebe15d8566975b2d240c284b70bf616025d5c303050d2ea64d1831d11bd2e9e055828885530be41544ba58852201a5d1c4dd11592e465c888e497430e245cfc41f083205040674b9d8156101a5cdc5710ae624525ccc5a710192e5e2358406972b10d44e4873e959f06545674b9382a202841ad8b91925609e25c7c26511cd2e365b087629717025c13f4b8982ae0d625c3c435100d2e1604e871897070db42014b818a3e0ed24e3c5cf138d2dfe279880c96fb06a41424b7b91fe260a5bcc2af1201246e48d840696ef233c0f549d193a20d6a5bac65d11c92dce3ee856f0fe92dc618d8b6f82960d525b6c0eb01d2058405a4b6b91b615ea5b2cb450f4919961628b648a97152c1f683f1099616f4332802296d3067413d4b6784ca0c741494b6583560bb41424b63820a0424095804b0bb217822f4c0230cce19ba0dfc4c9098e06fc2f4802296c302a420346438cfa190a5afc38108052d762a8859096b70fcc1fa88bc96b309bc13885bc96af0df42044909921216025aac303156a06943614b5396a2144436dc8c30db615ea5a8c51114d12d3e0d286ca969b0b54042860385a60b5427f80f50c0619d25a5c4ef156d2d261578288968b0c0c5a24b47864e09b455c88f713b92d1655a81a512492d0e3e384e90fa92d0655a8b3f834a24ca59ec9090af92c6e42d8b1a9677211c1c488809673090c4d84b37894a12a45154b2b96322caa59ac47b128d048618a83550242))) (q (ReplayFast.packedGroup 6 0xc3c4ca4ca58c7a23fc56a8ca39416164a650c2bb1379185e4da86171471327e29886f4993b08145c082f3192d237605e838684ab229c2b488dd06a5092e0048a0904aa092a64dc79b14921f5a28ec7d71072227c1d1cbe70fe50e761d1839d09d20e320d3c1a70a3a088264cc5810dbe18ec13b826513d61fba367c20505e60b74171813b1702002407d824f0d9d325e0be8220992b10d43ac4c938ad2260a648c4351099323e0be8218970303ec64745318a622e02647c05112e51b3e10f852b0d9d2b760d28adc93ab1e2c2148792869703ec4ea8c8112e508ce119834a991b1e6c44c8c8b89ba227a1a5c24d0695043e201810f08112756254820505e6246c4ea8403021e0b8a4eac20505e60e041e5817d13a932261798994990f2264270884c990b09fc31988bb029605640ab86570db21d0c37787470eb21cdc3a88c8396523182640c37b08ea100a63fc097029a18ca63ec35312562e3a63dc89d0b42226263cc327143131de45b88d9132609e2488c3ad1221261e1ad835504fe09dc1238ad1013f027c38940fb85e603ec4c34ac586620b82105c20b158931d645d86d912c115fe22b857e98e70e2c20f4c718a2206443154c6f885e1f8a636c0550d7131ae21a87e284170b7410586c48aff14440cd857e98d311d42368ac48aff15bc50388e30afd319e07d82de98cb227418e87ee974b13745a948038ea2217c41a872311361e5c06d857c818b107c20c80270b2e23f41724001800200bc04d80c501b9183e307819502ae035441788530e2e15442b7856b0ada09dc40186391176182432b86d9165a2c6412082430f5e2e9448a8c638a1e116c2c04ba5861e04ac631845f174a0412307c195061e20bc429871718ba19545968b190482090c3d78c6511761b644b8857b0afa143c22f84510ede245418a860f100531960ca830f01aa09fc4608ba51006318e3b7860f85e6183c16e4c618ad225c44d1857d18bf143c228891498bb22dc46c827f04ee2f146144c5b855e316601489a68c1b029c60845238326061c2e045198a461464296415b8c1a056a62bc42d111131562ad81c109ba132c35686a90c8a1b9c629c99b13752d661578b9e83d707042af803716b207aa5b3c4351125265e26e899695ab156c5b349978abe07044f08ad5099507ae0e0855f006e191430f89bb052e26cc0f5826f032e091c12089968deb14ac28d852c8bd32bb437a454b86d6152a1b4c3690bd12636004898c8deb0f6437a4a71859629c2628c55f115929161ec8a44954b0f6455245e987b217a22dcc3670b712d6e1b58b5a963f21bc58f4b1d90ce2c72598c76b1661263615b898c85b70bac16d49a18dee26824a6c0291299313e15c8566921f002448742238a56088a5a0c3031681251626d89448533156c14c4c4d85722f620fdc2cf03f52fae5fd8bea8a53029c363451f8a3e14a2625c80107690e36015838c871700ac1c54c4982b21712623c17f03ad2a9e132809d154e0a52622c6450aa9310e05b814501cd30b60db8c2c988302344864c3f84120b8a006c00d01492c96188871893f309e413b809f16491b464fc86d0979715bc1888bca987b06943584c3b91c61602069c059007a034c0754aeb86e62baa61cc7c708521f3a61bc4db096d30d651784b08bd311fc23e85e8897f12fc2014c33804e00ac20f47278e4e243c5154c31865e0a7a0e5c1cb06760a7a617c419176a0332616c4db099501de014800a808b01dc0224c2b89b6256a614c9711479309e34586c683ef0c0c4ec4045808a07da09fc2a3027e0a7a612c5690b1d308e1778c149843066c13e4c1f88f610643a64c15982a15ea48dc91b081100a6013802905453076254882098370a7c4aac02912a930660bb81c4982f155c18f853d0b2130562b7841696ab2d543d74c1383461bf2608c2ef050d303e0d186b0981b1b6449184ba9817068c4994c099542224a603c1a30d953016452859d114d300e56f887c980330042d985ab1149300641285a7104d2ffe5f6882917fb16844124bfb8b6216d44124bf9904216cc44c4bf7913e16cc4114bf5903a16cc4434bf386ca08ec3174bf18a1e19d25f7c9250b6624ca4bec63b140d0ee61dc84ba83b325f40ec4bed8b4a16cc4534beb903e16cc4484be990362f862d9887a97af07243654aad86060a0a14cc26d064e0a62112c225069f0d3c43a842b10e50d3e2188427110108963a58aad0e9d07ee27b804103f505d60ac834f05a605d411288cc979709b44dd89ad935a15f25e4c04701d52f06219887480ef07cc03b81f6974b028404b874a973315a44fe476d8eda0ed2210c00b0d821a240138420966b1e8c0c787828d2f1a5c0054add860623c24bfc19504d6023c13d49718ad6142c2bd440b8972023420542a5818e0a92402c9e912c11ffe22a8ba48ffb09fc13b8091013e154413489930b8215ec22a846517811fee0cd851115ba09da2dcc5b90cc20de23c2c407080602341b6897089930c642e242278456089c2644763812209e233fc18d0b8118be0b3862e8447095c111462f82ba0192029c0530231177e4bf859084930c6418d85c90bbe18bc33f845108b619d412487098ad614342bd467f8bbe18bc2be85810ad615b448a85130491105e20b8bcb100d105e33f84168e0f17ec4d1441790061ff440385a310221c1c2b3841717ae) (q (ReplayFast.packedGroup 6 0x1a240624681912e220c4248389018901fe2a6827704f2065403f46518aee076c2a4854d0afa200c36f81951729036e21884350aae15242528863106e1c9443c884b01b618ae35b844f115501fe046840700fd17ae3fa87e908ee1d822ebc54d15c60d6a2b2c59705bd151e335884e8a8721f43bd847508da14b2290c4ad143e259228fc4f5113d139e18e83de898313ac4b143e3860e0f4a1f0c04112350f7e05e8b8487bb0ae45ed409f813e09fa1e9c0a70945098e2918713012609e2031c0ab058e241c2608288808714840218749059e0aec03188650fce0b1c3e5878f0a862064434882d07a6169c2d0886d17ce21c2021c3df07c2010c3c7851f04c5010e021886907ba0f8c29085650a8e08f42d088710b4e21b42a1881909ce218415c82570fce1eb418e81a68a3f010c43483dd07c614842b28547047a168443885a710da15a42d8885d0a8620642eb87cb055e1f9c18e851f1711175e2a1881910d216c442e815700860f741f185210aca151c11e85a110e2169c436856909ce2184416871107a6065462e89048a8716cc434406390d21394031452190d2148457488408a4321a42d8885d07be0f842904537889e1e12290c4190852216228fcb7b0ca51466276856689af0ab414444a3855a0a1a1e3c31115f90ec61788286807300e42eb85c4875f02b447743ad82b217221d4c1c1051d07561368c7883872bac052408791b215ea021c0870a1221a41d783b10086218429085250a321eb40e187e70b4221c40ea85b31031075612183ac8387129443287ad0e0a16cc40c82430b62168442e88710386075415783af07620ea44d189b10dbe1d2432e860d06b605443b641d5848620b438883d30f96063c4d1862b0da61b7c47f865d0c76305c1a9835b04ee09fc190815904d209ac00988cc838721c440c8801062e26dc4d1404390d20ec41d484b30086169c29b406380c6135c25681d48087021c43483af0a3e1bd40e186810a12010a02ec19503d1010e0ed84a30f960f1c42084f3120e01740218942878f0f1c2d9881909461f2c26284b307be0f8420c8859070a16c442e847f0a861f9c18e8c548a870ec44688ab4894703841e341c3875e1bd428481c3078f168443841c3838616c442e41c3905a1c441e983af07620ea44d186df0cba18ec2d9881903861f2c0ca88c1082e0bcc3b68151130d070e1d783b107520c0c17681c283430c5c1aa40878a1221a41d7878f0946149428f86f510c213d42d085b310e220640d089a30dbe19741e387cb010e268c369863d036e14c462787e6878f16cc40c85a110e216c442e83af07620ea43328303038720043b6831715f906860d087cb03560b1414241a18b6620642d0887113461b4c31e8087036e150a043c25709ea168443885b3103216c442e83c710ca068404387e683430edc0d08650810f15a44d186d311fe305c2ab86df0c76197431e86d9105a1c441e983ad04ca14c45d489e516e22b542f581c300da067404388cc8e0b0ebc1d883e107520f8c2b785691896298c438468190ca12b43284617848a24522a1c5310fce0724328453184ca0c7450c44a389460ec41d4853709cf12a432844bd8d0a08fc12285e08947169c4344351829a0d421e8c19b11910f1e27384d6876f0ae40f943ad935e236c4d1433585820a1216dc27101720a52131c41910b109660ca8acf118a230212ac1950d022b3a127c7b1049710a43d4423b84ca2e42119c4a9113904fe09f81cb00c9086622b8908834f0d4c46d8960822b0b144a040fb895a01ea03fc877013a1d4203dc2f3001208145c0897300f61c1407d8ca700fd03ee127852b043d01fe1798b81040a01ec382824b04b225cc1db83ad0a620d2c07d81a70a8601fc08a811f834a2ad208ac2f319360454284821f047a209443387291072226443d87d704aa142c229866f06a6195445b827704fe028c38941158f36226444f88a70fae03863838ace80ff0cbc070407b92e60eb41a582f3001203ec1028b81034e01ec12683351412087c10c83d10a1214ac1e38185034a150c070830f0666059c03f811f011a02cc01f87f30f36323444c87d713c218c431b863d118628e425e887906e2212a070c20505e62e04004824d043206940bc8973043e0f1c1e8834b17e608ec16d862f00fe047c07080b280f725cc1798009040a2e04644826300f604540d0824b044203e46544115801232241798b81040a25cc119826300f608f418787870f061e6c127852b01f2088408a81a5011a1e041a983ff925622fa131c205191d08ce179826304662652131c1db12e614c41a582f301f608145c081a7043e0864284852b030a0694646889907fe1f5a119c1db12e60bcc00480fb040a2e040d3823d00f608cc13182210a120f3c295811f1132227c3f980a71936272a131c23d061e0bcc07d82051702069c0c281a50d9e185a119c00900f608f4187897306960bcc07d82051702069c1198221030a06940598617022a03e4127423380f6076c1e7852b078e21ec1318755046610c42518890993f10b44264c998862207a4b9c0fb12e5185e44f87f31132185c3eb4297912e06543ea428f852e153414743ff99321b6c4638b8f04fe0ffc3f44c9d8dca164264bc5590f9d14c65c0820501f60bcc2988c9f192d30c615a8c308a6303ec64e8531114932a61e7811a994f) (ReplayFast.packedGroup 6 0x286e201837f86fe0ed24a8c34b00151bae1be86eb12a107460e88ac8943303ec03b4a17895a1aaa507c4ad141b30cc0054a0986961b224f6c02911a9272e1c58418936f214427b879e935f13a4272884c8e0f0d5462e865481b72f6c44640018002168c38380db0b4224f46488890923f247c451400180021c1c06d898d9402229a4a1c30f06a923464c589428e0f1c1c468898b8b42261e2d1889091a31c1c00088950b622342383c9870b421c1c64849878e0e000440c491f8aba222a383c0db00021c1c48f83f9128616842d18a84923f000448f8ae90ace1364277898711a2168c3ca86811119261e0008c048e0f036c4c3898b09b213bc27984910e0e2a124c5c0db0acd261e0008ae9180925ce31d88ec92af107c01388d492a713fc35946818a9215340ca86808e0f09d42a4854d1132326c340c2770d021c1a3b6c76d0f1525460578408929b227c2ae8886920b1fcc2af889e827f28a451d877e81b704fc2d185a11122036c15c813f0b421fcc2b088870abe227c06a843517422132477c0fb0d89036e09f85a30b42036c542484196ae10d440a40db827e168406d879a8ce7105c07d86aa8baf10d43c540db827e168c2d08891027e169406a827505a20a342d085d701b609d42a68c9b04ed036e09f859d0b422294000854911761b642be844f08b61144433883918f625c42e1842b0ce6137406d45d7827e1684000854d0bae09e40468b571921175e2a488bb0db230142be844f1156324209fc001108200044828001027e1ef43cf88ef031e20a412185d702ae250e4208894827f00044208001027e241644a82b90fee157c4518561111603545cf8389103104fe09f88ef80022fb2468c001114d23362a489fc903310d4428413f8002206445485490a9a04fc3be809704f2229c45d85b10db227f444a413f800220643cf8001108204fa42cc0fb0d6104fe00088a910521ccc44a885d082e21644f64043808604fa07dc04301f501ee021807a84a3010c12846cf80861b3a1a5c043069518be021862e918b010c4a8487180862632126c04304990ed602183b48e3b010c38e433780860cda1a3c043068d0d06021834090db010c50d48698086293a432c04312992186021898a8667010c19940658086019242ec04301f6002a42cc157000221bc41e87310a9215340ca88c118ba175c31888bb0caa090412386470db204842bd857d12e2317a420c5b1114d20b627988a690330004401c5a7114d200602180fb12491f9e02180fb0d911f2e45187ad895a1ac23c7c435109d1a5e51b86968a3f010c3be80fb0d610d8e0c6819e83f3143c233407980f201f40fc40018ab6155c00087f1019b12b436240018002155c06687990a3e313a066c5570002156c2ac80cd06c631343cd85b10edb10d43ca436386c61e644258679857224f21b1c363189e14843c5436389d613a43c540cd8f26221462687ea8003033433c800103b60d8c3c7855b07aa09d415a85670b662fe426c8c9b0ed91e3e2ac85571046207441081950a422054270876d8e0e113c3a4c54d0e23283413b47078a9a101c201808d06da254a382c43511190d8e0008a6b0ab6156400085570e0a10d41b147058e0e208a1b1c70509d2159c1b185ab056a1fd2382c95710290d8e382881c86bf0d8c1af82a0819b00042ab8a0f0cf215642ab85870e2216d415a84a5110a159c496838b0832033422384be8e23155c2ad855901aa1fc43f585b50fda2e7c1c48c6a8e0f16ac45047058a42205233cc0010cf21bd640d88250b62326233cc0010aae2fdc2ac85b3110e21ec21985211099162e2198a6e87ab16cc3f94297886a1fb2000c58b0ab2155c1ea838f0cf20004442838b083e009c46a855704ea153414b889704ee138445d87850db2290a000c0010b6212942a686f51176292413b46f587aa0e3c64386790b161b6435b844f01b62262000c67907aa162c00085490a9a1294446819509c209dc3c286819176113c50e467987aa00045e083d5086619de2d8887a8be316c444c43d58002155c1ea80c5111d0f562ac85f107aa00042f88a170a4219462d8884c8be3162c00085590ab6161c2a6819504ee22ec32b86d9134625c428785f111021c7c419885b0fda2cec5958439019917c62d885eb895a24ca2c5c001151e00041de43d5894a220a1dec5a9154109ee25686ca818b16c444f407f8b4e13a44264001886201fc601807f086210d424885590ab6155c2c380c5089e000413d83b308d6150a13dc5eb0d0211dc44488a10ca2213a000c1570a9a025c5c8858b000209e418f818f032618e445d89bf0c121a5432b8109093a0d6c58c83bd07aa078c5b1801f01b900062a680971722162c190843502ae15642ad827b0bae18e41218247137e182434a8109093a0ef41f386790cee17c42ec800100951a062f587770ee21da4328c389019903162ab8491086a01fc0ab80d5018a212c42785a7094a212464380db832a1e12062c5590aae161c4558403080e0db40468ad7082e036c06288890537169c44340c592ca0e245558b9f0536031206dc2750a9a0a5c450889704f618dc46184b90b4e322a03fc043086a055c24885590aae161c06a80db0ca2113c22d845108be01fc45d86570db206841ad8b191652239420b8243061e0c843408971161e2cc407d86f510621c6c42b8b2a8deb)))) (q (q (ReplayFast.packedGroup 6 0x93e15d82f7188e0c3c127808d197628643d884230f5d093e15d802905ee2644623833b00ca05842b384d9143228140768cc3049e00b432b8243031e186c0f6433d8576169c2b380cb067a01d44e48417011a0e2c1cc80eb028a2b5c3eb4cc3849e2be420b82f7188e0c3c53a4cc18c761024046827e997f0ab42684cbd973232be36f82018cba18ec3b14003831e090c62581590bc2188400186df0e1232ba001c0030c7618b4100827e9977063c4b58a748e4b22843928cba8f831f0456687ce82eb0c5c0ba4cb990fa32e465dc6df173132e631d865d10a61c5c41787628e4b18ec32e8725106e218c3b14bc197821f525d0c46516351d8e5ca809f813e09ac3b14b9596522e541aa8ba106b532de22f8c76996b2be43d84cb389ba2d425b6c0cb083e032c344818105452aee46f8b98867b032c20f802915760a8c150838b039e05e419e8065151e2db4178828480eb032c07480e700ea2192658c19504fd32be4b08bd08403004c1004bd196de2ca42b486b70af6116c2288bd10d6532b61df85b8803b23645cc400d8486063c47681ed04fe09a4135801d001932ae0ca8b209703091c2e2401582a20c3c19e833b06aa0194329865500ce23fc30288b7021209e413f80150aa2266c3898c1709021712595c56908ae15f436f865d031e312c0ac808282eb099c32e863b0c9a05d41aa449989320d5235acacd0dda197431d81a116522dbc35a88c08c23129c1da434989521a220adcb81034104d609a8b2b069101b61aa835300da08fc0ad41c58b7a18440e24ca980320292653c1a30d85038e01e816101c52a962c88c170a762a9264ec7710f6201ec3604c998a76179c64e4c978da61b7c323865d03ad323e52d88c095770a8c55d82a098f32b5c20b4c7385ea311a5bdc24316f5311e16e829f046b08d46234c6b86a60d54123815a97a32f446254c5f8aea099c2ea423384661ac20ebc57504ce0684578812102b60c5c036835282ff05fc0eb4a8f804a2a3a0bfc2a702fe0b720ebc2a705ba08d40eb4c4b84860d6a624c2ed06a60d5412181510eb901de156807697e716442ca856908fe22225e0c4ad125d2ede04080a49743091c5684b95828e053c2e2409f8a46027a5c4c7b301f61b2a5b7c32116dd027e04f8276901f2224566880e970b0d2c3584175918223841a9819302e91ad635a88e0957b2af43724b81925623025bdc3530ca6195447f88b7133623b25b1c18f04862ca41a9835b064205642e485c50d761c4c13b8631117623fc36c8c250e12121a5a6c31711eb2bf447a8acc967713845a94ad384862b4a598c2f3082d020e2b484570afa1b7c31d86d311fe09dc13f808304d2028c2de85c10bc22b44240894682eb024c0ba464b8aea099c18b82d50c96191c32488bb0ca61b9413b8b2906aa2b942918c48950b194c57e412982522d3252acab709ca16da514c87f0ab221ca50fc001192e1f6a50ecc3311a927a625583b48a9327a42bd435f8916166a0b7c16902be0192066c8a90ab61fd2000c0cd000216940b785490e92247c3f880cb083e00ac1c5803f94aa0d7c19b803f01d5261e45485571141152606680010b4a05bc2d9854917da1d542ad84d10fe525ee217884c8a9b032c4bd4549869a2fb42ac8bf482df0b3415a8a84819b05bc066854d0a92033427585a112c628a24a6c0e701da032401e8064926f0b3c5ed4905889e117c20380a90ec923362d0879a8d0302a448d4549819a05bc2a4854d8b4224122a4c0cd0b42287c4c384a50b42161c13a85490a9a301464d827711761b64466857d0ef2113c22b8b6110f5132629184c882df03340b7868115c6287a340cc4d129905be06685a3019a05bc4a6859d126e28743404b2b80b605b250ec0cb05762eda340c0010a92153439b874f0ea61d5c3a88a4b09ba09dc34088bb143a1d2a49bc94d143e0aec49b4a1f800216843aa494d8b42253250ec457143926be15d84d092cb25942b1c42f102905be0b7856309ca287c5144563851a03342c384c502de10342b184a50b3a2ebc00085490a9a1d1c3a1874f0eae1d44525827711c630a20b7c16f09ca221c27289af085222420b7c0cd0b4205ba421c843161f108c2178844908721cc2148842940b00fc5024175829605d2547c03f00c928160b080ec82df2ebc51440cd82de03343f8ca050aae156c3f847ad9052156c3ef40cd8f5a156c0664a039406156c2ac87ea950b1d642ad873c82df05bc5428a8f15c7032c20f8c4f155f13ac27b838a951f00046268748950b313448f4a6b91b21ada0b7c16f0b62229c0b785b10aae29ac44f4a6f87162722535c16f14d629bc2d8855909a2221a537c00114c529ae0b780010576298e2d88754947720a42ac881c82df00040b78a3b0b6e298c3a4891f0196107c574838a94c705bc51d8a4f977616da51dc5a71476227c2ab88a69477169c0b78a2909a2169c51d4a498ab2221a51dc8870ab2229a514c0010ea91346065856709a2107a50fc9c909a313446504937819624b4639491f923e155c2ac88848e931d642ab875282df000415d87590aae1d4c3a7816f0eae24dc3a58457155e1d2249bc00105761d642ac874d0aae1d4c39b85210e8a24dc3a884e10d0124de00082bb0aae24da4b9c9730dbd05be00082bb14e504760a48bc28233129c1bf407182320474099807102dd) (q (ReplayFast.packedGroup 6 0x17ca335c5470fce19ac1638a4f13ee10bc425466b88f61f54217866b0f8d1f9e23d87e708ae272c535ca6b0c7d272e18e8a1307511f9e26287d9058e188e4fb89ca8a8f11fc09888890262120423e847b0c46228421785468c470c741328a9b0f7628e432086e70fce105c2ba86230b2104c618e8130926b05d41b58935063a2a746378457128e29ac3724c6f8fb222845efc2c7149d2a7618e81c112d2194c4c48417182229d464e49898aea075447b8592926b192c18e826515361eec435872d10762f7c3f384168c970c7451f86ed128d0dae56f836b131232b21b5cc6f08fe120423e83d902ea0c7406a8265153a105c2ba8a3f0dda16443118ab90a8215541b583f1126a192a311c575063a099454d863f0c7a22dc324865311c2279416a82d31652024c0c385010c452a7618e826515362a72661cc730f7131be0ba831d18de105c2ba85930dda197457c8a3f1986314c6564cc589d2241a661c30706121e82647c0a7058e039a637c17518de323c656c5a70fad32763d08c9781f624ba647c0a707612a7654e80fb0b4e24ca637c5a718de31ce07d893298df0c745bd87b882eb00543f48761002a31640ba8b2b8f7e0b1c4fb8c6e82eb1fd422b85690fca1f84381857d0dbe19740ba8b291655098e2b484570afa1b7c32e8b290c76171413180829657105c59588ee98b3169c3f94c53814e30e616382869313029c16389889823029c1638c1097bf15d42c981750dd925e60d28978977f02841ffc3ff06a92db62ba8ca30a81263e47f863d0712263c05b8b6c96f3129c1cf49c38712270c5b6c29314b2266a362c7a3132a1b125a1c1c118552b0e46b81d486b3091c0a7835887630b1c1d843ad814222fa0a5c14b0759237e46f86b69573007c010828e954b0d2c3624a35860e2762515c243034d17ce43988890ad2115c14383030afa1ec429ec6df0cba29d2098c56908ae2f7a007c6a50c7a0c740e089bb12d20ea4628826f04e204c429e80c30bde17cc00785bc91df23bc3d14a0592de1b024eac1bd0cd925a631e88ff18a525260d48a2a91670c7418b87dc801f1794123800e908706a435547fb93ee246a268ca350bc1005600a88950576159c3fd84d109d212de25b888a8ff7005415d86b5002a2254428838b139210a444544b78852214200dc27f04ee12e425b826904d6006c65640a584d209ac05247758ade0962367c01510fe0aec44a842f10a21ad6416856689ff0adc074c0e9008202ac14481af123503a605580e90512009c459416d82da03aa00ac01509fe0adc2b384f51121186627a896889ff005415b8567127a2b8c27a89f5099f0adc2b384f5110d0f8e557856681c702a415b80e701c621920ddc9490d11005615d801507c606ec55b8a5513ee16dc423838b09da27244408425073221d20ddc3e30576293c1f182bb13ee06ea1f9c7730677118c10086df0d6d09661338c8e8377005444788470716272444080150f2a137c1f188930fa2207c2b4871f1066216c15d85670b6e13b4446819516a610943d982590ee6080435186ad0dbe30dc5758c2b0ffe1ff44b8850f037619bc3188b5b177d09663e881950ad21c8438f883310b60354080833b100e099c64b88c104b225744b886310a1e119c1f985d487c7005455040778aa2232200ac015156e01dc52a85b709da13cc1c589c90732210a12ac8890ad209521ccc0ab12350956444879311062d4c3d84077802a01dc09ac0ab16f2101a03bc0150b4e0f8c2bb807704aa04d46398886826b2adc15d80cb139227cc1cc813501d5095600a8255197e210a12ac38b1392210a03bc07705e205f455a40158576005412a85670b6e1394574838b102a2724214881c867b2d4c3d2433b8d9e002a12ac0150aee30020e1c4231039005615d80150ace0cec2db84e509da2ba41c589c913aa0e2c4e48c39071627240e184170aea0c5c133825515721bb4372865d0c76193446c82d311ce226c42f8723106a268c27f8bd084ab099c18b85751112221438d8831110609540ca850f1182056c318815911fe2a944a341c3867a070c35a8429109e1c3c41f882b1979092e44d885f0e4620d465e877483870aec014856709b20fe40808a0512a2065415d80d5099e0c3c14f81b70496090c0f38619116e1a7446c88ed04fe1fec134826b10761cb40e1884e899f11fc5bd824a867b0e2c4e4888910ae1c6c4188883108a15a465e8b3b19390cee2d3879b002a0cf415d85670676131426787cf08522d0a267c2bb002a159c19e833b09c6169c14d847f130a1de464d8151099e2642502c42910910cee2d387d70b4e0aec2b38b6d09de0cec20b8317110e2ae4376863b1936230219dc2bb0ace2db427785a709b20a6c19d82bb08fe326c3bc815113220c3c14f8c47036e0bd43dc82431586312a4c8c3550ca6195447f88b7133609da19dc02901520bdc4c88a05188e0cec0324b6d8b4e286614d89f58852213235ac4290ed10cf615d8b6c802b0aec19e8015149d0cf615d8567002a27d400a88430576159c4e489f50715005600a824f8b4e1e6a00ac0150576316200ac33d002a21e42118884802b0aec2d385770d6a093c50c8577002a31ce2118c02802b00a43b8887310ae1c6c418815101421164569801518e61ec235ac4171432300c44387291072219c35a424f849e28663e684230f9d) (ReplayFast.packedGroup 6 0x2ac1638c9301821bb420b86450a82310c1aa40c391121f643bd88f501560b1c0608416814b005403f831d014a194c2a38c6f03861d7c5ef8776814b029457e875f01560b1c2038a4f0182113c3bb8bcb082d03066248286814b1f6405582c700c61fea03fc7f50f7e1d8405582c702a2070c459828705da1e8c121835b0caa23644b087ef0a321fca023c003004200ac00a8047063a0294060807f0ca618f447f8c930f9e0b1c608841704da26ec527888480ff008400180150056011c18e80a5018215a40808a7500fe105c578835316de091c06180e5058e07da072c26d063a1f3c37f87c90f8211fc2f086ed131217f431086450c9a06e42a082d305aa02fc07240c3863a0dac3d08bdf0f6d01fe608807f0f41030644487d918de11fc60881c11312105a052c015005600840018047063a02a4203847508da003456587d9014a194c2a384ab0fa90296054840708da11d456584fb0f921bfc2278c33063a29d43d083551652052c35d8951082e15a418e8bcb0afa121c2ef40478f7e003616389f700c61a02001c021002a000c006831d002a0084001800d04ca00ac1fc80d5008e194c32a863d116e2ae456a8531171e06e451c824b037a0a6c2528724808f2bf4061877a801b1c0c3f087e50fea32f43b04003804200ac1fc801501aa04040548047014a0c7418b8321063e22cc3f087f50fd615a423f8aa50f46000c32986550cae23fc45b88d90c36309400687090afa258422d84510fde19b45ab84df0fc5000e3f287e10e061e8c0018c4b1176056436c8c610e122f42052c047005602a4080802107f2005406a80a504ca030432986550c7a22dc55c8ad50a6206e40de829b84ca09dc45f8193176d06f641d856915d90306132810114ea030c396886b1112030423f8417101e15d44c48af103420d4c5b786ed037207740ac863b0c8a193413f85e500aa2b5416982d50102180431280e581ea0e940ff40c386a6125c1aa40c194120302052c7f50fd615a464985cb0dc9011e01580a9020200841fc801501aa101c619844f008e0c7418b8321063e22cc3fa85690afa1b7c32e863b12a2000e3f287e10e061e8c59a88ed0006029413f4047805602a4203844f0812040401083f9002a011c06180e5082e15d424c86310da62e3c4ae8543094e226a072cc3312a1030e13280c10ca6195424c88b70ad223b43dd40c194ea0d4c1aa84970f75011e22787030fca1fd463485690d6e13ec36986df11fe19744a3859114ea2ca41a9835508f614e43f987a3029608f420c851b0d76121c262838b09e60e4a010c01500421e0c18e802b008e1e4c06087810186105c47a89850eb5030623f8783063a1bdc3c4878d130a1d6c0a88afd0da2194c32a865b0c7a23fc45b869515aa260c2ca80bf018215c42b9822f13ca22fc0b980190b822684337845d07ca1272023c9850ac61d6c0238780804303940158015004206f420b88b3130a0a6c1d888f50ebe02ac4b786bc87631f3c0558a0485370a6c56688f50dda1d7432e8af886d709b40e089bb131218f423f8653196906f665680c381560ec2010c0e50056179c4c28265063a035454b815115fa1b4451f86530caa00840de81c10d321bb431e88b715aa22fc5c78081011a101c227846b08e60dac240847f018620c44fc85ee86d7164c2ca849d0ae215cc1ed836b0182106c41b84a5106903f616e80fd05c5179e00a8c5881cb00ac072856381560b1c480840681cb00ac4c2801501ca1efc18e85630ca6151c5e0456395fa1d7a2a3c63d12d2282c1d44499863a329209bcb571131039600a802b18b2261424c8547008f0c740a883550ca6195431e88b715aa22fc05b808d083e10742038409088e123c02c813701ca0e5c0234547930a26a43bb4499863a28e431f863d116e194c2d387790e5220e443387628837121c33686bb07ca17221b5c9e911090d2e31e88ff0526282c4a341c382a22aea03fc34b125d00ae015881b00fe0dac01580150fbe099440d807f104e15a450a876503860c9c3fc878708ae200441387a512e615f2127c8010ec9070e015881b038600ac40d807f002a093c1b5c7c3058e27dc2b1424f904e115c2b487870fbe0994127847b06d612944108195083622dc34e89e10bce0ff420c84e10712205220dc63f14261b5a1b5c827104629ac51c424f928e1bb432286d7147202dc4b2882280ff15dc600802b802a00ac3c8807f0f3a115c2b48783063a05d62be813b8da61b7c47f865d0932251a098c65306a901fe127802b826205440ba831d005601fc55d887c80ff0c740a88459177e237c3ec82c702a20c7422c88df085e27dc427402b95be0dac18e8151177e169c03f847f08f60c740e087d7110e0b1c2a3841b005604ec20b8ac315f9151e05b83a90c7a2a121b5cadf06d6169c2a3807f8fae227c163842f00fe159a2a3c31d12d2194c3eb8a75058e24a43dc436b863a05441328b93132207743684175826200540ba87e882770bc448c40fd827603f20bac0150fca1f843818c590fea32f4595413182ea0dac3b78a970ef604c43af82c713ee10bc3b4436b82ea0c741b5854710fa17cc4a38c9308f621cc3f387cd058e293c31147e790fa0c7451f86df0cd7124c35b45f3863a1bb432e8a750f5e28fc3e680a7058e2eaa2a3c36b02ea0c7449a847f0a8e19ac3e780a7058e))) (q (ReplayFast.packedGroup 6 0x8ec2188083801a1d3c3ab8159061e0c74190831f0e7a020c15c8c268107115c35b86df0cba1bbc3a187470e6e2f3c0414263916e31dc13c84531609020e041819304c508ee2bb807d1805076618e823a839b2b54051c0d7117d01f6550843100f9027e27581cd076d01f60068a72802b15cc23e8592801b005403e889510521fdc1d888a9014607643cf80910fb60b1c483800d13ee293c26c888b00c62144451889d16861ab4353865d0d3a104c5a887bc8123005403e87f710520ec40ec879f112a21bc41e873104ca024436f865d0c7628fc5b884bd061e0c6418887bd1022027c3be81510749027e64486b081230ec403e80a3115200543fb8829112a125c048845f08d61df2048c8290fee125c3de886f107a1cc44ae857d0b0220442b5856d08e61e7c22e83bb078a2e143be81510902195432d8605116e31dc34a8107013e024424e812d0bfe03da240c15116e22bf41ad8319048e17942e28601013e18e43048109020e024407b445d90de20f4398866f0902194c32a863d116e31dc4f28b8f08ba27ba240cb7110de20f43988480892f0994437883d0e621c24255845b08a2125a25ec8eb11da227449b879e89571c24132886f107a1cc42be85810ada144c24bc4730f3e23b412188bb0cae2f4a235c07d0762028c054893111522574235881089030f8c5e94473859e2632235cb850f79117613285230102299a051c07d0762225443f80a30fb60b1c21789f710a1104e209877d15fa0c4440882ed083730f41424413987a0d8e0538aac814701f41d888a910fe225422b80150fee1ccc437883d0e6209942098655116e236463b89e50afa160405180930ad615b446a889d08222e3c1b1441380fa21fc44a842f10a200543fb8829076222a4437883d0e62104c36f863b13ca22fc049841b0f3e26dc4b14413912a1fdc4148b7108ae21bc41e87310afa16042b5856d0826143c5e983e317ba1e7a209c731107a21bc22b857d0ada104c3de856b12ba20442c082650d660efc42c877d014226aa1f1c24707c5106e5b88bcf099228fa209cb7108ae16043848513097a2f4a208c8eb0a2230ea1f2c8590f790f8e1208b1e876301f440143a58cba18ec1ad809f170107de2888ba880fb01f40fb41258ad20c7431e88ff02461b5c208894680db15a41328a15063a326409186310ca61b4c4f288bf00da268c35b80190126114c0cf81730aaa1914298412384ca1752036c31d06aa01b4091812511ee2b5203ec07d15410e4e08a86ca86d731d44754359859e280203ec00300fa076219ec56904ca0ce631886d310150a6e47a888681d30b0c074407d80fa000c00a82cf0982169c1f1829b14320b3c03cc04109ee279c1d0837b00f10a6e1f1893d0832107c5ed8141091e0eac2358b5e80fb01f40fbc00303b30b3c2b384f50b6d06f62888c0d12c1056622b813b0d6d02fe1328a1480fb02fc56f407987d6016c03e81d900f102fe05f8002829724f43b440bf885e0b3c2d3807f927a2132015c8c10dc22b32010c3db07b21652001c01500061fb43ca881f005601fc3e8802111260b1c0068881149e223c0ac87b3017e2ee40a5888c82b30704055831d048629d40d38657111a186c1448b57030a211c26f81e68297224c40f814b13ee211a0a5c31d070a2d0c62a86ad0d4e120c242865d11b22ca41ac86b712e22e8203fc02b07f2000c40f8795002a1fb418e871f1066216c01088930ad22f9c3258a3f0dbe1bb44d186b70b2213f41e1843b0cde119c5f2809e8057000c40f8795002a1fb443a802100561f44163807f149e223a03fc2c71126070403f820d017e118c5e5880705da2d3c14240bf8ee62c5436a407f91260c743d98a750ca6195431e88d903aa1adc403846318221dca015c875112615a440f87950fda0c74419885b147e2f9c13286df0dda2a6c4d186b70b2213f41e184530b761abc28a8b3318f900865508003802a00ac00187df0f0e01fc4138021149e0b1c3e182650296101c22784a5104206543884021800601fc413802b0f0e00543ef8823038202fc3e180ab058e101c20483c902b2208426e800d103a008464980c113ee2052010c8270ad20c3c19387f9182211e451b82ed0679003616380ab001a00820acc0ab058e2afc14440c18dd219f406040e5932626ea05fc0030f0e00543ef8823038201fc413802b04ca056440e80e5029610241b680bf0379052e41380a90296117c3b241bd9042209c2038409089e0df440a84df070a2f320acc827002a1f7c1328823120a052c204814506da20840ca84dd0d05052e0468a32828b101c204837d0716106420f8141170d039664988f71471030e274891a817f065426e84b90d3618f435280bf052a104c4e040c189be256a05fc4dd0d4a17542c488ac80ff000c03f40a58c7a23fc65186d680ff169c4124021880e102452789f707920e2c19c8478800700540018783063a00843ce807f03861d6a03fc01500061e0c18e80210f3a00ac1fc80d5020201fc3c98c930dda197431d8645014a304420b854106aa02dc0a28c8e814b1bdc3c4878104ca09dc56a8531117e05cc05f8ca880ff02a43ce8569002a1e0c203844f001a1e0424c80478da615f2001c02100560054001804700fe0c7405280c10ca623fc0618c9303861dc2061c88918de11fc4b440c1863a030c57e875f0ee2) (q (ReplayFast.packedGroup 6 0x197449182ed172a0ddc20b85c10a962bd206fc0df0eaa32840e740df80760e3c192879b0eaa22941c7838b014e124c3bc856900761afc36981f30ad200a4187831713e6105c11d80de89271de42b486bf084a1b7c32e8a75061e27cc240c0cb110d11ce03488b487d30c0c04f43bb92c2144436c892312890e7601e80ec864b159c2d884f88647031401d42d9956e16c462d84f8841f143c52241a9835224ca0f9c5b111fe251c23d8a51039f109444341af835e210a0acc4dd14d1037e06587b107da031c231857d0db2173404680df084a100437e87a906da073c1ce83e900c9026639f82ed0e710126024807d8356304a024c4730efd00ee0ac8c0902b200ec02487ec807705642c3834d07f201bc3e88323001a1d3c03e803b07760bbc40381010ad220cc42d826d0132194c32a863d0c8e23642a0832505aa15f42bd80b9087e1184301409982b2161c1a683f900de1f44191800d0e9e01f401d83bb05de201c13682d90f660d4c1aa80990c7e03642a040998ad2192446c899d041e15ea024c1590b0e0d341fc806f0fa200343a7832305b21ecc024865511b2258433840498b0e0d341fc806f02b21f44191800d0e9e01f43ca803b06a608f444884f5180e0b145eb81f280770b643d9879510b60c3c18b831d063e0c8440387ed05e20bbc15588930ee62b1c2b48463013215f436f865d0ba6182c1ad8109048a012415080b701ba10cc01d42d985da0b6418b88068647161c1a683f900de05643e8807d07261e5203ec159069a161c00683f900fa2a1c449407d8b0e0d341fc806f02b21f44006874f090201f416c84950f650b6618283030776224a03ec587069a0564240807d112612540ac83230d9506e636982d90c7a06e40ea432382b21ecc2c3834d07f201f44498493082e00343a78481077604042b4806f0fa220cc38f885b02e2069455a87ed04da0b6435b857b08c2114c19184978ca618f432381290a810c8e2848353047a086e0c1821a85b309b42b486d30dbe18f432388ff0cba15041918325133a0b544a3859116320214280844305b1124e1a6858702b2120403e88930926125612181a70ce1124e2c3834d02b200343a7848100fa224c5c483ba89030d342c3800d02b21d3c1fc806f0fa20c5c403848105e20bb417788930f661dcc5638569092512062c3834d07f201bc0ac87d1063a1fb418784808927090c2318b3c89030abc55a829f02f21b2a0acc587069a01f40ac800d15150f1601488d284770bb448141598b0e0d341fc806f047600340ac830f063a10c41e2873d058a309a239c1a50d5511ae42e84168827330c3bc43c580de01f411d800d0eae1cdc22b83c5061e0c7418b873d082e0abc14f86b70dbe1974209873502a20d6c121873904470bb4111441385de020c55a81790a510f1603e800d02b21d5a1d8c0fb0d8d08ee006823a86e30dc46068578847710c439d422b89e62242111c0b10105072e2978ab482ff31343ea40b388fe1d3204fc2c5050d020e157828680e310c43a0406f801a01bc40f8a9f0e8101be006823b01061d2c43a887d02ae027c187831d062e1fa420b887b00de06140388791057200a405987af0336235443b40b385720a8405b8619005a02cc3b78097173217e406e40b394620bcc1118c670a4d01c60c2831d0fd20c5c20b830f10fa076c65c860f031e1dbc43b87af05e61494252804f004e05fa037c74b10ea09d443e809f063a1fa418b8417063e0c841878853105e1c5c03787910572072c150822b1176195c36c8b2d17321adc3b7844f08b611441d880b300e10ec6384861680e3214c38b87af116a0bcc033807101f221a2115c31d0fd20c3c3a58853105e1c5c5e38ad100ce21a452b822480df21f42b48853105e1c5c65c860f009a18c445d88ff0cae1b644d186b717a213f4249858e809b15a40ab8bc704fe176c568809b1632091c01886530caa19644d888ff11b21adc51e845b0e1213f4026858f092a01ba06dc8bb0db2318204fc56910a620bc38b88e51762194c32a847d11fe22dc46c859113461adc27e83c30cea19bc5e3809f0316066406d85c6813f027c33786b3031a06740cf80db8e26023c5c8409f832a063c35940838476020c1d888931122027c187831d062e1fb420b822b030a0f143ca82b90826036c3d9441385720a8405b809d0c3200b42098773158e118c06e8c770be9104e1798a3104460fce63383b4878b0614390871f1066216c0ca818f111a1ecc292804f07e508ae18e87ed061e02743278639117626fc32b822b02a62c64319879500d60ae458380dc845722ec36c86b708c61dcc22989a307860c5c20b831f06422c6c3848b88813f15a444887210e3e20cc42d809d07760f143ca822b15ce193c45f8417030a1fb420987b304ae027c447845d06aa0d4c0a98149116a305c37288d913461424027445d8ad2194c32a88ff11b231dc2c889a308a6118429d86b3033a098a209c09d045622fc3f682b90c9e036e0cd80da845715a431888bb11fe195c36c859106aa0d4c4d186b70456054c0a483c309fa114c58d43c587761c8438f883310b6027465d83b70f662b9c32788bf082e06140ca87ed111a149402743bb8ee62b1c12ec46311bd013e430825d009d0ede2b48631117623fc32b86d90b220d545948b1913461adc0a485e1078613f422986848763) (ReplayFast.packedGroup 6 0x2d4c2be811f0da60c5c47f89471306307a08fc7390132047a24cc03b0ab6155c24c873b0fae1efc3ea82bb1775126601d855b09320b1c157873c893300ec2ad85590aae161c24c84c9099a139455b43c5878a1d42266c749123e2adc2798a6e89931d544438cbf113d12f613689d715f1049e13681c113760fc431e81268957143c25a44998fe22eec3f944958a0e060c25844938ab618f447f8b5d13b912062ad8ab287830f040844461932a30d222ec7bf0faa26bc50f417f82fe1e02024c0490505114e1d88738888b00045b141b18362246a213c0010ee90fc62ad83f0882b157c5d143df87be2dfa200c001093107ae27081ea8567156c4c741238002048a01fc2b3007d0a6e18b829a84b3000412c43fb80021b421f8c327131103062ae80c0824b156409240438052010a1f7c0010e310f7e2b083de879b000459243bb80022a9a1dbc55d18550d8e176897886770acc2a6426380021b5a12ec3cd070106ae1358278828f005c025407b829e0d6a036c2b7149a21b201dc03b0b6200ec2d4814700f601b427881ab013a097462788a50fe615a403f425d835609740a3807b109a221c33c84e70fe5097621981ab80f606ac1678754835701b45ed807a828f01ec03684f10ace0b1438040f383361ec2052cc4d109501b603685a9007501fe18e80a5117d01b6079807f114a1f5c036809d0ad2051c3f9831d07be22fc44384990c61051e03d867915b101b603d8755059e2f6444f806d028e1fca036c03b0ad220e4433872900f6076c248806d07da221c24c86310da622fc1fd86b6828f2b8c33c8887084a213203fc07b058a051c45288990356105c18b825d00fe2c5c08a89328357226403d82c50cca1ee403fc07f17b2227a03fc07b077601fa0a3c07b058a076c13184170aea0c5c452872910ce22643aa88af17b2213444f83bb0f7206ac1b1877912be118c36986df11be23fc32e814f028e305c45a835284c722bc33282c517b222944268899113e0eec3dc422f8b621e6a03dc03b0b5201ea0efca390e2a2e3a0dcc6d30dbe23fc32e894716322ca424285c4814b0294318408987b202220c9c569030f15f434f86d882a708bc336414989ba194c32a86a50d3a132c0ef84b8823b191405b83a880f701ec079c5b10075037e0a48b0c80f717ac03d40d9855e2aac56c40898c961f9203dc8a50f3601ec39488671072227c06c87d717ce1fcc15d8755013a02241db8cbb1532193c134819308ba0d545948b19023902262b4803b09220c7c19080df08c2114c044824715a22ef42e4853b0d26061c04e85690371022606f845306420c7c2b4808901e6054c56885c90d26098c0c3c193030e148c3898bc307e2296a131c09d0ad200ec24881b984fe18c447f8a810b1d03ce06f8453064202742b4803b09220d6c31986530caa064c47f88b70b1e2a6438984270d1e0e1a044c0df08c214ec2c6808881bf02742b4857d18ee1b7c32a863b16322a64580864e81130c8418f8317013a0cec2b480df02a62ef42f0845307de17f42be86d30dbe111431d80f301122a6206fc35b0c6619540c9826281b3227c41c88670e520b1c15787550fe6070418e85690076124406f8b2906aa2c640a485c90cd21a4c06c81b90da6268c2be8461122a13f42c886ed0dd2191433e83a918a2133405e84df004506e631e896911ba0ea206cc4530afa1b4c31e80d90751037e2b486530caa18f447f896911b20ea42c8857d017a02ec29d846108a6244a03dc8a50f36037c03d88670a3901ee4338839113e1fcc18e81c1080209743bc807b096607cc20b81d5179609b431f863d08c2114c32488d90ca629d42b482d312a6268a03dc31d113e100412e8779038220e443387290ad2075c3dc807b082e07545e5826d037218fc31e846108a6192457d86530ad2268c090860280f701ec499440183820c7443387290ad200ec24887550802105c4c481d5179618f423181278ca6049a200cc1106461de43dc853d0d7d049e5948355024e31aa191c2ed04472cfc14241cf863a194c32b863d0d4a25a430d83a91382105400740df8f36037c45281cf044624b456c42238fae02742b4883910ce1ca46468899193609fc45d88c7076e195c36c850b0a1e0c7c1908b190afa114c58e41cf8ad2073c20b831704ba1de45a0822284bb053412e41cf81aa0fe40e782238f72075c5a58ad883e70bbc5be893283af32345a98898839f2d0411140df8f36229444f832301be00ec3aa872910ce20e43eb833b0ace1de426c84ef02ca21340eb80e70196073a0ebc7291072219c19d877900761244046893308021ee40f980fb082e238418b863108ba191c0eb4401848632ec0c7830f04fe0a7c4e3863686471e6c4528569191a037c01d84910eaa1ca443388390fae226464d833b16a61de43dc816503e6039c24083ed0eea31cc20b41f38ef2219c394808d04fe24cc31888bb01f6191c32b81d7082d037e06f8b4903521e6c06f88a5191a2d242b4889916a605e659f87b881bf037c0bc8b4b109905e63cd8c8d01be02343aa80a702f2328414f830f114a0c8c2b488990ef2221c23186bf07da237c36986d90baa051c0a788ff0b9a266c60b85910802120c29d8375163905e6452889f036e07cc55a8179126507ce2b4872910ce20e444c877912661afc0b88b530da61b7c36c87b90d4a))))) (q (q (q (ReplayFast.packedGroup 6 0x29b400741178a22201206cc00f0b6203042ab855b10f61f5c44f80d90fe5030601d887a80ff09741c083cb043901ee123807a8087138418f83210402115423286df12e22c9c3ff8915006a053c4e840138aea0962007c013008624dc021800f002601fc1a681350002161c04885b1142101fe0078013026a00042c3834d012216a40078013026a00042c3834d012201fc546408988d211bc253852c80ff003c00980c1008604d404481170f0600ac03f8792822f00042c3834d01220aec2b384bf08d211bc5bc4089801e004c0608043026a045c0008587069a02442d88001011220e41d14117826a00042c3834d01220aec2d88567097e03fe394883910ce15a409d40e392562792021c043001e004c09a80010b0e0d3427380908087003c00981350002161c1a680910b6222640078013018204d40008587069a02440ba85b10982227c0008587069a02442d8856900861fcc132802b024a221a021c0010b0e0d3404885b103b61ca441c8867059e15a424883f9051a19e45718c4f109a221c26c81b10086105c0e289a30d6e25c4287844f039e1de423381650152038c21c840501fe097408b41cf8ad2071435b844f1346143c4b8896104ce00043ff866f0c26073c34d8aeb03ca06340cf8b5b01de253c2aa41e58d3618c42058a06839f191c35288ff05a60edc60b8c18838b099c00086d30db2191c35288ff0baa248c16983b7182e0fd457581770389010e00081b1008625843dc88711265010e1c285690da61b6435288ff12460edc2638c17128e06dc29d84850906010c0338b1d06de12aa0d8c30f0d1624ca0bac00f002604d40008587069a02442f8800f002604d40008587069a02440ba85b10bd6227a0bac00f0026030409a80010b0e0d3404885b102e90496092833882eb131409a85690002161c1a68091191a219c41c87290f36326c3c2813b889e11c42be8caf0ef104d61a68587026a030c00641358b0e155c2ad845c818716c43eb40c18026030c060411f8002040e01d86768187000401d8587069a19dc04840c1801e12643e64013801e004c49340b3955e2e7a03fc125067900ae2b4807f0802113c02340138e76004c000803b0e9600ac059873d04ca15a4060874d08020ce2060c73d063a1cec00081250276194c35b849b06a901fe2b48001080e023403f40b394c61d3a015c737023e313a009c9270e76298c05980c10e8a14843a684a50e9e11fc26286ef0e861d1c65e873503b61d44525802b0e7e114c2b481db0b0e090c4b08c71190a1b7c009865d0889030625286ef0e861d1c531874f197a1cd40ed800100761d2c3a88a4b09c2030423a846d13d103063c2875081671bbc3a1874714c61d3c65e8735000200ec3a580b301821d14455847508da1842060c00100761d2c53180b30e9e0e3c1c5842912ae1d32059c7530dde1d0c3a3874f197a1cd42b481db00021d4452584dd174a1ce40598785089e05d2059c31707621cfa007c2750932003c0604099988a26ea007c2c70e960b1c49382af058e1cf4162873701861d3c0818751026a12943a785870ea607040078739051602641f881450165003e18e87470e861bbc53a86530cae23fc30d84091926003c1be84df0e8904d615782c70e7a0c7405681c30e69040e3a7873d063a28ac0e1873902061cd2093c6ed0dca197446c8bcf16e2320a081cadd0d8d030e1638a62818303040618587069a04d40818127036200342ad87f109821e0a0d8c0ab0b521e745ed840707c206c2093c587069a15dc0e781270019073e2d880e90f3506c625080ec8207030409a80c30b0e0d340ed810309ce000c2b180cc8207076c06080c30b0e0d342bb81030006049e52787f08207030409a80ab018612442d88103024e138c4a48288824f16c405584c9113e22645558a2b0f7206c41444103818204d405580c30992040c3f9812717721ee2093c1c104860d4c32986570c7a186c14483a9030a02dc51681e48207155c262856903b6030c646886710721ca40eb87f30646073c0e0841706aa07545e5826d024e18fc081864905a9132618e87f2826b09d424c80c101861fa42c3834d0ab613aa060c0c301821cdc50087548183249c2c3834d0aee298c0608a4f0ea50306531874f0e7a0c743aa873d03821314574874507162e7c3a680c11925030e26480c304ea12641a684cd09f613fc09a879c89f7161c3c8887d189a16a443c85570d9d133613a84990992030c1a6857709f613fc266879a89f7161c1a68791189a21e42ab84eb8cee0032264c0c30e6e2adc08fc4f50ea9030e264811f03b609d424c8587069a13ac06185a9000604d443c8cbf1451030e13a8499023e1324275887d114202ac4838063018513ae2c3834d0aae0034273c5b10b522292264c927023f076c1a685770992047c266c5870b62000c52a84cc823f132408f82750932139c271806310f1139e264811f04ea126427380ab113e2aac48d44e798b621e2264c11f15110f161e18602823f161c1a68557023e00342d883c4830f13740c343c5823e09d424c8029078a234c13a8499023e0f1426487b9167e2d22191c3230f711326262856903b6075a1e2c0ab10f5047e2b4827509321d2c08f8735015a276418187390eaa2ba43a284df16a60f1208fc4c50eaa2ba43a2838b09be16c43a7845f0aae15a436384a90ea2) (q (ReplayFast.packedGroup 6 0x5340984037800e16c43eb800f0b620abc55b823b09b21e6c0f981b705460a7c05b830f109a036c3dc8037029a29d412189cf0cae06142fb8809169107ce00781f3006e21320f9c2af0476036c3dc814d04862ddc1ad41b5800201ba0cfc65d0c762c645688193978e148c0478a6081c721ec01d855b0fe5036e3eb8779055e07ca062c7cd143e00ea052cb67109d01fe18e80e311c9010e0a6809707fd001e003884f001e2a345b34007801e001c42487050be2001e0528c33001e03540038a77173d00ce190831f1785001e08180a500fe003c2c38007006630bc1c58c4d0ed900ce081807f014a001c01980430ca100ce081807f014a00cc2b48001018a164c23d8419141e0e2a062c19b0ad2003c37686e50cba18ec46c8355101605341338357082d00ce003800f0b0e0c3c18b8417006630bc1c584c5189a175c1b9404f92c2091436f85c50c762f1a019c651061e15a4000832500660f5c577878d0dd20ae4626867d053e30b443140338086066c1ab80c5012e0534021819b063e0c84262838b052e107c05b804f0caa17d41ad80dd006622d2027c18d033a066c0cf4043818a136c3c2844f03261adc00fc36d19821b7a003c569001e0654003801f008620fc415870f0702211a021c587000e007c617838b001e10d413d401f8ca2003c0ca82590ad20004270801f15de1dac55e84711705007e007819509c20d9c09d849104b20fe41d1814f0369001e0ca8c330ad2003c0008587062e0c8418f8417003e30bc1c584c5000e20fc415870f108e317465e8655009a2c6406d4007800e10d442d4007832a13841b38037061e00ac02784350e3e010c003404f886a013a00fc317082e003c32881950ad2000459d84e106ce007c57787ab0dda217431d8b8b0ed50d9e1b385370325007e2708037027606541d1814d012e09fc31c88c7137e142c06e801f04e10e8e2b48b3b06ad0e4e18e83de870b15a438d88810703317432a88e486e71e54447836f8572274a1abc5b108250d4e0c6819d0336053404b83550caa067e45b88d904f2268c4b887ff04d6067a192c5b110710c8e3cd8c4d113d0b6618f83210ad200045688055178e1ae431888bb11fe1b644d189710a1e121c522858e852f16c43944291800206c20dac013082d013e2b48b3b03b609d439087b30ee6224451882f301f6319c1da81b5009d0a2e18f8321032a000442b88310e36036c026427198fe080412386df0ffe2ef212ec0ff0f0909660a6809712d60d5203fc00f01aa040c12c807f0fb209745cf8a95071509be47f863d16d909762c3834d151a087212cc07f109e315c00741c58486274203fc07f1092003c2f8870482cb2ed4247415381f6283203fc5690206003c06a8587069a059403f80a5173e0e2c26281c5149e096416287c50f7e1f4418e855b02ae2ec44728ba908f611f4329850f0a16107431e88ff016e16440a9828e84b31e043ca8783063a070c138875a838b03545cf85b10f362abc45841758b0e280c3ca87930f0611fc5d940a5801e02940e28175001d08f63e781eb88561f420e8c2c5047a161c50181d1036207aa11ec31d11661d8417789d883d71fb40fb8b15072507463f5877103ee02b41f487b0839f1fac440817f863a070a052c2590ca101fe0b28103001e01fc0e8878b0f8e0294422800f01aa13140f581ce80ff161c1a6807f018a08740bf40c5818a313450b407f8b0e13142ab838b185e030c03f85b1029a083a03fc38b083211ec2c38c2f055e16c4192849f1816100c499868b061e251c37686e50cba23641ab8961047a1ee40c1807e83a30594007825d01aa09bc6268781055e0744355426f81aa1e6415c872684bb003c06a84c502ea030c0f5c2af064a16c4487893282cb040c0b287c703d61f8c18e884d0b62211c0e182710ed107ae0818587069a07ac328821c83d7003c4228651039f10ac423416582ca003c0ed810301aa161c1a684e103d6073c5cf838b04de293c168825d086a1dcc138c0ad123509762708569029a0a5c18e855b1752070c1aa850f0a161c7c419885b04b909be2d8826f041f083c3eb426f8ad205343f9883910ce1ca418e855b17520d54287850b04bb194c32a865711fe0d2c46c861b0b2209bc13887ff166619d458585c684b316c412ac42d110d07ae007810303d6161c12a87d70b6210d43e84255869a08740ed82d8843b30bc52a838a809f14ac027420f92161de20f5c00f039f10b444385b102e905960078569020603542628557071605945cf81cf10561c3c3f18845063a02f41d4863f0c7a190446c86530dce15ec4b881e596322ca41078946839f003c26e81db03ca07ac0e7842d0f9e09543b88add0d8107ae216883083cb10b442b41cf885a073c0c48197029a155c3f5871b063a07ac0e08ba906aa1b7c287850b0ca61ffc31e866f052209c42e041cf829a00dc0e7842d0fd5073e18e89b3119e0d520b2c00f020613141c5858702ca30bc0e3c175038b211c2158844836311fc5d84175886a10b44404165898a076c19282af018504962b481870d6e0db436f84090ba62022081c1250002161c1a6810300dd001e27081950e22064c35b826904d60dcc36f80070cba187c30a8b29038d053e2a988c90e22142c21e8466827713841b7850f0db5049606c813b024a21d209dc58b001d04d62888b38824b) (ReplayFast.packedGroup 6 0x1a449d40b9801e055c2b4800107ce1c8c41a885f0496225c20580b911c9102e42f88350e46003c18b819f082e1b7c17986b70f6a113c4908ad287cf003c0ab8569000204d40ca815b082e09ac21b840b07cd10de3d582f30ed5102e18f83210ad204d40ca826b0816109c17986fb18ba067c32a86df16323182213c1950eee1bcc26e819f07eb1e1436f8a4284d72e6404b8a5283af15a400787951066216c446888f03ae065407084dd174a096428787b30ee6053c1798427082d0136007826b009a04fe2158792809b003c135815700020fd4391883510be220c1258cbd06e60a4420b82f3027e1ed4026840f9256312a1fac00f02ae15a409a819502b6105c21583f488171d9c17987a6880319545e743f590ae20c438d87b1197a0bcc3b8426b8ad2003c3ca88810e3e20cc42d888d032a075c13582590f661dcc179841704ce23a412a87110c6222ec58c8b2915e6191c36c82d5134625c421f850f1635075e0ca885b10661c7c007831701be067c20b87b30dbe0bcc4d1897103ae1dca1f0c42b11110ee61f087ce876f161c0078007012a0d342db84f3076e1f64449879d156e03343fa831d11ca194c31e88ff085622242a389c311410ede1db87d30f0202543e8800f07c21f3c37f87c9000e14843ea855707720f9e4728bb10caa236433543b989ba155c0078569026a0f840ab8007071e0c5c190831f082e0e8c5cc845f0da61b7c36c86dd0d4a19744918695165a2c645ca81bf0b92199c2c6867b0046127426583e703ba143c1dc43e18856003a1dbc0070b0e02541a685b709e609c41fc8ab7076e280c1f043b78b0e003c003809504e203541a689f7173e0a041c48407089e011c0ab83f50f2e1e0c18e81f703860eda1fac58707ea319444b87ef11ca0ffe2a3865287eb15a41fa857d11662dd436f40478ad21e543f6888f063a151c02343e1801e05d41f0815703620fd420b88b306e62ec40e1885710621fac23e81a687eb0bbc17683f08363161c63281b111050fc62b481350f4605fc3ae43e1801e2204419885b111a1fb405e831d14561ecc17683df882e09b40fc854084e302542c3834d036a003c04a8a7b000e161c1a685b709e62adc138887d019a00ea138c56901fe21dc43a87910fd204d418e87af03860c0c3b740ff890200ea04ac5a90129010e3f980430ef10256546800704e203fc33c80950796003c24885b110721fcc1c9802b110d0f2e2d88866878b1d8417987a281ff09c404a80070b620f14452879b01fe22aa0dcc19303710f1600785b1012a09d445288390e52219c3cd8899193615a41d88417062e099c12a88e90e222c645948af30c6222ec2e486470db20b544d18971087e2fc21d8c8390e52219c1d88259009e104a1d8c8390e52219c0cf80df0dbe104c4d1897103ad09c608f809483af143c13840958b5203640618007012a2d5c140892c812b003c00385b107f212440eb84170aea0ec4452883910ce2c5c44c8ae10caa23644b8857b0d6e1ffc287844f0d0a19d42dd866f0d0e189c33083c5115e02521e2caab04e70a0420340958f36003c57086570bee195434e865311fe191c0a688990e5220e42ba8317000e0e3c44f8c8d0aae305c2c98189005e025406e840f086d06261bc84b9031207fc13943b78eb60c0c3bf43b183ae0d34106890b0615075e2d882ef0ef20bb400785b1029a1ee400385b1114a22642b481f70fe60abc33c8aab03ae1e6a1d1c3a30ebe0bcc3d043a385de0bb43ae4373862e0dca1c3c7cf00861dc21c0c38100750d9e3e6800106cd0e060008cac86a322043b987b30fda090c1a84353910e22445a68b470ef20d4c3f94373971a2b321b3c58700de1f321abc7d71122326c0ab815a86a70abc51a43258f261d6c3c18ae1017a194c31e8540818329240604007801e0c94003433d812e2b4a192ca650b5215dc21a8c0884d729d454d8b7b19761954134826b0906026c46c85c713460a5e289850d0ce908fe2ad831d02ae15a4132835517522ec45c886530a1e142c04785e883f30c5c2b4863f0c7a190432488d90ca61b9c16a897113461adc5708947088607e20d3c26d062e15a45d483550a1e125a027c9610336069c36f823f009e197442a427b86a6096208bc19b022d037e18f832112c2066c36f804f0cba18ec1ad8bc701bd07160c881c482072ca40814007801e001c05280071519048e3f6802b0fa100de0ab8587140615a414888e50fd620c438d86530caa099403f8ba907f623fc46c8b91003205cc2c8808f0b8213f451e4007806e001c091800e84ab0a5c13380010ad2194c576827a824728740e341038326037a05cc6530caa23fc45b88d90b22064c29d8a3c806f001c0818255006e003c000849107f215a4192835704ca0cf431e88ff04c627744a380bb0172048c22083870bc61a321abc4f1189e0a8a192c4f1189e0c74151c5b10fe50a5e0a6809715ad09ee1338317000215a432986550c8e23fc45b88d905aa251c47089a312ba04b4221808f0789095601b8103000e12942d8800f07161e6c42680ff04aa12242538a1a806f001c01b80c3058a2f6a01bc007001e00dc20b827b045e12942d8889f07161fcc42681c1085a0fc452c888684f716c43eb800704770abc4f640378206001c00780370b6212943cd884d113e1fcc18e842d110e083c0f9c54701b7))) (q (ReplayFast.packedGroup 6 0x52e148885710620e1206dc19501b6003a093c00f018a10ac0ca80db911e067c26e85370d6d03160ca856910ae20c438d8881197a3174200828a812b08f40074055801e013400380d5069a02542d8805505a22aac062405580aa2a32066c4ef06fa07141cd4055819a129406684c50b62161c0268a1f01860c8c2b4800f0e52219c44c8c9b0762105c18b825511d22c645948af30c6222ec02a88ff0db21ae42c88971090d033604a8007001e03541c680cd012a16c402680c1818632343cd889919360972026c0070b0e0d34060804d01a2068427484a5001e06fc00781750ad213142c38a03001e052c18e80db085606c409a885710621c6c3d8812703862fcc3b8853915ba097c00540db863a003c4408833111a036c51587730f662b7436541a1869a161c00380c1009a034400780d5071a033400781a1037f0f8444941a18b0e280c0078175034206c444641a18b0e280c007814b063a068405e842b0e3e20cc44783a90c7e18f432088d90ca61b9c4b881e51345068618e8007071e003c42b88310e362204442812702ae2ec44728bf31752194c29d850f0d4a0da4554414b801e05260df87ec81a30abc4fb404d81a21294068800f01aa001c016804d018208bc2d888a5098a003c2d88275110e20e43f98899041e036e18e80bd029a0d545d486530caa143c285863d0926236414787ff13a9034600780d5000e00b402685b1018203161fc838d018a0336277837d07350316452879b0b0e280c248800f018a105c45988871072219c3f9889904da07e44ee40c58ad2221c44f87f311322e940e0831d017a1ee41478c730c7a036c3bc404d956a0abc5558ac9009a2b02060c00f01aa089404ac5b1018101361578ac900c208e406889f2805b001c00780d5069a0254016804d115e0e042d3858306ce101c0468aa102ae1f5c63c82f7015d0136003802d012a0d34026838106ce0524016804d012a169c066800f018a03ce1ab8416818b003c0ab87d7039a1e6a026c007009a00b400780d50b0e0bc420b83170aea031407988e50ca618f447f8b9f07121fc42c9847b083a02dc2a08c5881e7031401682f1082e15d418b800f01aa001c0268577156e13cc27485831522100c1ca841908f62394329889f11fe155c2c940c5812a003c06a802d000e15dc11585670b060a042038a90809b00b404a8007001e0314026806f047a05240a5842b11061fac18e838700fe0c24079414b91021fb4446831d017a052c38a82628297279445f819b012e1ecc1848772809b001c026802d071e0bc418382c5082e06840a585a7053506860078095005a0bc420b8587018a280c01d88750b4e0d4a062c0070cf201360168007009a03140a4c583115503160168095001e03140e7823d019a04fc00781570292105c0d083730caa220c45b88e8839f001c026802d012a003c1788305060e105c45981cf06e60c943d887eb097a221427485670b0609ca0e7c3510f29031601680cd018a169c0e7414982ae0bd417b842b0291073e3cd800f02ae073420b8373110d073617a82f70f720cf43bc41498f620cf43b840c5818a0ee4066411388561f3a066c02d0aee025460440c5800e01340168095001e0bc455b841709e60d4a037c587069a287c0378587018900b604a8007001e00b427b80cd1126313c3fa831d11ca194c32a863d116e22bc0e687d8819b001c01684f7012a003c06a8587069a03346278149173e22bc2db8389039e0df44558145022606b418641cf801e025400384f7189e0354457812302ae161c5cf83890fe2076c0e7802b0fde1f940e8841704aa06820e8c7e10e061f940e8827b009e0f120e8c7e10e061f940ab8321063e037c3d182f307ce1d820e7c00f02ae1efc3e987c90f8a0c740fb8bb1038611f41d181a7082d0526003802d09ee0334627800f012a0524457823d0c5606e436f81570cba0d5418e81bf88561faa0a4c007005a13dc0668c4f0b0e280c1fc800f012a052411e81b9036210ac11f87ea83732204419885b07261fb20a4c007005a13dc0668c4f0b0e280c1fc800f012a05240ab81b103a210ac0e741498b0e280c0078095110220cc42d888d0fda02f41ef866505de1ecc56381f6819b001c007802d09ee02541a688af02920d9a016c007001e035401681bf037202540078587069a21f401d8001130e033452a8a7a837f001c016800f01aa06fc0dcc37d125a22ac2048281022602ba0cfc0010ad21b4c47f8aef0dbe18ec3ca88810e3e20cc0cf81b8838b12941c641bf800e00b42778095001e0d340a4879106ce025443a8007009a24b400782af02b71fa418e855b11ca2ec4329847b0566151c43c4149807603fc0008ab714f5013604a834f001d00b604a8007071e003c13883b700020134435883b0e5a224c44d879d114a055c0ca84f302b6105c05c840d0a42228426e802d0f760bcc3bd8259040231fc190831f0d461ab412385e1159e12e40df865f077e14ec28b402d89ba00045698c4b005a0714046838308120db40a440b987c2003a016c1951896071432a802d0d3a2ac2026c3b7000e02540268521012a003c13883b707f2075c05c878d0dee1e243cb840b11ca09ec02782550eb62cc43bf440b8f121bdc3c6800f02ae0c5c190831f01be105c3bf82f30eb60f9e5cc809704d61b7c0ce818d0cba18ec3058bc3165a) (q (ReplayFast.packedGroup 6 0xb40ec808d012e25d43bc402d877a0082015c007002619e462c8021800e0084019800f006e0df44558409011a00b401d802b01120764449403b805a161c0038013004200cc33c800f01aa00dc5cf83890fe222ac22788af0fb200ec091831d1762239423d86530caa107431e88d9016e264c149403b8026001c45780c2805b00cc003803706fa102404688ab089e004c27b8679115e003c01687f50f7e18ac63b86df0caa18ec470827f082e061425384c318d212a41e787610d2e05344a14037809a008401d8007001e035400980330056226c01b889302ae099418e8587069a13dc2db8679173e01fc5c883fb030a066c04681b70f76102412b839703e9013601d831d0b0e001c00980210cf2003c06a8037173e0e243f888af0fb21f243e287d10fa6070c0ab875f03ee1e840078157063a070c0108c33176211f40d3846a8077001c0098679001e00dc45781db0fea1efc3f287030fc21fbc3f6803b009e09ec472876104aa23bc20b403b800e004c33c87e10e061f9445787bf001e00b418788b301be1b1201bc007002600840198679115e16c43f980c300562292019c013000e22bc04a8013000e22bc06040218042169c0198047001d00ce1de80218042003c01d8033009a052418e83e10b0e280c089803707b22ec2026c89303721f4201dc0210066124400782a30b62229444387d71072219c1c94033800e22bc0094021800e19e4009c0130b4e1e6c0268c3311aa003c0098007009a169c01080d5173e0e241c1803b11321fcc05c889e804301340038521009a28740078021000e004c02685a7006600b406a805501e630cc062847719021614005850301f614d2062c0c50962060c0578b9701f903161d9850701f90156016804d1866072a026c0130b4e003c0108891008f10ac443403b805a0c3c459849505b900ce0108013069a00ec019838106cd00ee00985a701c500ce00380130aee0abc2d38aab180600ec2ab889e804316a4009c013000e013401987d9000200ec43e852111421e7439780210202287444d84dd032a1e1406285428043004c2c38007009a008401987d9000200ec43e800f0a42228444981570f3a1cb441d886b0ef6011c44d80d90289011e04b8ad309ba065465882010f0a31fc12c86390d46113c12082470642182456784b90bc204241df85d9028d00ce00780130f3a001c02680d50b0e0d34010889301a21fd418e88e50ca62e7c2a38389114100865468013800e0134290800f008e001c0268055018200b40198c81143a004c3c686f70f121e543c087970042239402782550ce61dfa010c7890dee1e34007830f062e037c20b877f145e319c1cf4013800e320461983f90ad200b400780db0026239432986550c8e23fc45b869d11b2008435b844f080e100c005808d06da038439188350fa6225c0c98001147a14ec2c840e18d6e114422d80210ad2001c1c7800f026a25c465886ff0f8a1f543d0866f074e137460b80fb0cc6189425c8417032e0622009c10107f215a4419885b0fa2223c446819501c22e9426e850f0f661e140a7844f08da004c0c383b5082e0db4104810f05c5036e0038c81186600b41878317082e319c1da80c5895e002a019c00f008e015456380db018a1e3437b87890f2a1e043cb875b04f62e6422f809704d631dc36f818d033a195431d860b00662cb407fc0690211036e007805501aa011c0268587018202bc0a240d9801e035405740c5801e0154563834d01aa011c003804d0b0e03044fb82d10ad203fc062875f0ee61d9c3b586f30dc6109c38340c5818200b4007858701b2070c1878317082e03141c180da81ff223412587d281b703645cc845f0da61b7c352865d165a036c39287d481b7155c26e84cb036e07740f082a7016e049206cc71f1066216c3e8888f0402065426e83f4818b159420c40c1801e0d341b3803b000229ea023c055000e013400780d50b0e0d340688b9f0692011a05ccc55155211ec356811d0839011e003804d001e03541a6858700aa03445cf8389005a011c05c87950f0605fc3ad40478b0e0d34003804d00aa034400780d501822e7c1c4802d015a3204203844f08da011c0ab88df061e0c7410588b28173003c56380c50ec21ddc18e80b8818b161c062888d18ca225c3f783ff15f903160078ac7018a0d540e186530fda151c44740c5801e0c3c18e88b30fda11841f840c18b0e003c003804d00aa0d3406880ff0f22056c43a4055800e013400780d500aa03143758521018a16c402a80c0818b015404ac11f01850156003804d001e035402a84e907122adc5cf4055801e16c4026805504ea02543cd889f0fe6083c18e81f28173151c0984095800e16c40168ab5169602543cd8899145605e204ac2af005a0c3c18b829f082e01be11a82dc80ab09d406c404d80aa013405c8892809b003c06a8007009a015403780cd000e013402a8587001e03541a6809505a227da04ac055001e04fc2c38055009a036c2628a1f0076003c04a8127001e0654062814b032a096438f883310b6067c4d189710d6e143c233843b128e2644376865d0c76040a062c00f062e031420b842b018a065438f883310b61c8416c80df00ce091c3d98c7f10c21dca06dc055001e036c09fc13f0f29036e026805500de003c04a80db024f2234215888281b7003c0ca812701b6) (ReplayFast.packedGroup 6 0x7c0428b450f8616840da88010ff203cc06d87c30f0e32ac38680cd001600ac60e40cd84ce24c43884085803e2d143e1882517f616845ff81b5100203cc5f58c010e822d143e187f904ce0404106870b102e204c066808d014609e4492845b0c6222ec0b8864711fe1b64254882112e2021406d8786819b2d143e180cd00a224942578adb08da101a066c7f904ce2494203844f08da11d43888adb030a081c28d8220803f007c06687de803f007c08ecbfb104a16845f585a7055e0474574894b01e61d04215821d103904765fd88250b4203cc37a8740819b007c5fd88250b421e945ff8c0117d6252c41089610db2248c36986a5051a03cc3a0842b103a2e7c05983830f0e2aa44118389019e205200fc7a517fe300438687c3003e1f7c132836b14bd015e47188ea803f1f0c5fd88250b422ffc0da80f30f4a300402b86790f0e007c40e85211046287441089610bf632ca00fc6790f0e063c20680cd1042258400f81bc819b19e4066405797f620942d08bff17d61e94600881500ae2074590851112c2066c36986d911fe248c6498c37061e208c067836f0f0d015e40a81b5143a2084617896107161b64626892300ad03ce00180f281b70ae4500405f968e1f7a02bc0cf0f0d009e2118bea801b015c40f800310821d02001c0570006206c055800d0b0e2ffa001c027127e3314411805717fa20a42ab800280af16c4412402797f6009c40a400d858e003451d80750f59009e217881e804b036c1a682c70b46314c142811d02f6002c013802500ae017c0b6411d858e0a1462985a305c600b40be842108461b2a08cc32b05aa04b42c941138a220dc207ac2f30c5e080c56240af800e21fc02a875880571f0c0578309104e05c41068787011a1c2c40b8813020202a407d87410ff2281c31888bb0c8e23fc36c802b0d6e25c436683c3010900ae0808a0711761b6400083f9102e204c35b89710d9a0f0c233843d00550216000856904ce042457284510b860e9c33a86010c4a07fc2e482d70062055407a808511e5042619482d3045a1642079c00d00021f0a067c4e116a10316000882909ea2fac5fd8b99001a1b7c3a0863b012e22fc62787de81870c4459140c18322144459786550d3a12ea05cc2430f3502960b5816f001901fe0ca81ec809f0f6c636853e808f0c6c42a4013802606645e340438b3a00ce46680298052030c062802980521684023898a805300a407985a10b4600cc20b804f1122055c03f808d080e113c02187f50622035c05c404392ba1b7c32e804280ff055c13c88bb0cae010e1aa83110fe500ce06a80f30b4616840148033041a054c563889100fe010c452407f880e102448883c900fe11e2021c08d0fe61de43948867008622fc22f8319063618e445d86090cae0424239835a80ff2e7c03f8449014a0d0c06740a582320d7a014c0d5014a0ae4062890f005224ba052c0f30066029408980c100660354332811d06861664067841c814b1f6416285a3127a0292089c0f30066044c060c417023e168c09182c50181048e3df87d10f9e0c44136815713f5047e06a85a10b46047c09180b3858a02cc2b341238f7e1f44068875e823f047c1f487d6823f02b43eb411381e600cc3328113023b1f3c2d181ea822719942d085a30226101c20483c9192e244423c848b06be112420c811985ca134c10185448227199406a8c97015d043e18880b88207122c22688fb00fd037e17688fd05c5036604b88be81a30c444ff88db15f900ce2d0879b0b4600cc15c893d038e031662682b9127a0e2c20c8c330b32289a061c2b90b46030649e81c6805300a400540a392ba238c4704033919a167406f80d9131600cc06080c30b421ca441c8867014622c2060c4f509ee3242019c0330b421de2051c097117e22ec32b80d1018a2bf2019c59d0066028c3bf82b90b461ecc49e84350f5100ce46680330182168451088a4818312a42d089328067028c07983dd0b4200cc3eb82b9114a22640cd856709b2030429b89ea8067028c15c80f30b42262c0ab89d900660c3c1aa865511b2308c45240f380aa036a071c66f0ada28f2009c7130025028e2ce80a281c3066c4f240a38146030a009c279011e004a061c5a10fe5028e06c898b0186028c06fc5a11149028e0ab80df06aa1954329863d116e0384051826281c316843eb40df8b421f5c41c88670e52031406840c3818603662d087b88187030c3ce82c5127a1e3a061c05501b2055c1aa865511b2036c06184170ade037c2bd85a11441037e0568407081211b408c40c3815a030c06f87970a2224c42c040df835e0eba06dc5a110f503661878311082e030c177879105ba23c40bd81af036503460ab8b2d0caa22dc46c89e5117e1c240c58199011e17042e38a3d0ada0a5c45e845b1211031618d8319048a092447189e5031627940cc8bc281870bbc162828513b2329a060c4d909ea13c4452889914420f4205cc35511ae098a04ac19d0cfd01fe245841c80ab0154003807f114d0226557841e80ff001c02a85b114f101562d085a31505013e13282670fb901364dd8643155100ee4a08932805300a415586f8806f141411b8544805715bc0154033855e306a016c44b123900ae1338a5c804312bc1da40138b821c4c0c58276801f0ab44e24007800e003c00980330042169c45787d70056)))) (q (q (ReplayFast.packedGroup 6 0x1b6425c8bcf165a239407180f50482198c1968379025e026c01780dc808f142c28785110016001c453805d000202443ac81570e6209d4437828d04ca0b440ed80950caa2cb4472804704520c4445a841700d202ec3be80971276181c45f40958002024400580070eb222dc46c809481af002c00380bd10a2000404888a70b4e22a402e875902ae03e43cf86790fee099406b8b2d121226c432a845b0ad622dc46c80e1012b046c04a40d78016001c00080910f3e19e43fb883d0e621d64437805d01ae22ec32b86d911ca09242c088b9048a117c20b810f8a3e1ef206bc00b000e038406b87bc81f3065426e802a81af002c0008091000e1d6445f80970efa035c00580070002024402e875902ae043c42c8416817b017400580010122001c64a40958002024400580070eb201343de80af107a1cc4437805d01c62f1c0c9871300ee1e7c13c889d09ea06b404b84a706fe1df421c818d012a305205dc51107c9025604a86b28033099c2b7800112ba028c38886d30c7a191c47f8018813b05a41ce400982f605f410b80f9001102260638bc880d70b1c4ed405d97d6262c003889480a7076c021404f83020a7a01cc2c906ba0a940c4402d8272014a014c84d0062159c5ed8aaf005200e44128007114e262c21a83990ea900a60188567155e076c01689c90eaa013c2c3859d00522ffa027c0310ace2abc5ed88a7185e001c5fd403183b60b2c16788250eaa001c02188a6805b159c0188bdb155e2e7c20c80c9005a229c0038bfb02c900b62b38aaf17b62e7c01880c911321f5c20c80b709b21fcc2c3859917fe301402e84070f0a0234054893303360f34016804f0f71017644c87f304ca113c20887b9123602342f683cd1266013e4b3880c80730af420c85b5006216940a08c2f091e05fc2238b9c806302242b3402380aa10c45f5400d84ea12cc64d879b10ce1ca40a3800d0866008a006c79b028e09d42598c9b10ce1ca40188959001a18c431b863d0b9e230c1bb803880631e6c5c78631006218da01cc1c104ca000414a8a39025e26d402e822900d600e2018c79b0c7a28e43528415046207041328001052a04bc0a382750966326c43387291072173c46189b500ba2b3c25c83fd00d613f41df85d51736013a011c1c104ca000404e83bb12b2265c30e80bd017618c431b80230d4a173c334822700ba00c42e44199840a03ec07e418f96222262042c01d0ea900260048084814b0024052418d801221720a6c009029905be004816e831700244a64189801209420bfc00914e105f600488c482f70024126417980121c720bac009066d05ce004834682db00241a0416b80120cca0adc00911a90196004806482ab0f543ef40098012054e4998bef0b42001c358406f898a01ba01bc4c5006d031666280c4829f1314623414d934e03120a5c9af0189052626080c4828f131464541459556031209fc1d3018904de1c480c4826312b4062412d898a13e2093c4e90189049626a80c4824713141c6411f898a0e2a08ec4e50189046e04d8b6880df30c419782e900dd041e22b895c81eb0c5418984d112b9025604a866e81e72f1413f40df84ce0b5a06dc8b503261712066c575122d03165fb80071146168444f408585e603d408d40798256041a03bc095178d017e23a837b17c5013604781aa807f000462f401d809a16cc166887b00be2aac02f85a5114e1e6c39582cd069a227c00e892d180222642b4803f0fe601e4055840700ee113c040ccb30a221a8203cc8990f36077c3eb403f819600fa00ec0710b4a229c1a6888700f202a43bc8c0119260074372407980f21f5c44385a5114e1e6c02f807108fe227c2ab872b059a0d340408a390fe6159c60084d909de251c44c8c9b0dca1a7446c8b5109721ee41b68405089e2574406871d065e0d846234081910e01c42d288a7069a19043738c93180101e6443805f0f3601e416680ab00ee01c444f85a5114e0bf44528c930dca1a74659813680f302ac166828680ef1ee417c8179050501c61a68bea80bf16ac45285a5114e0b341a68beb00be138c03889af0fe61a043bc845f123602ac3eb8c9b04ca1c42038c8a5069a2fac2d288a717ea324c37288d900e21a043bc4071914a2e64453405f869a2fac5fd884d0b4a0b3402f842917e9017e1c58567083e272427c814500c602dc3f9808d07de1f5a026c2cd069a2f842d285b317f62fac0268bf5126e159c49e8aaf083e10640648164809b0b34260840d071a27d4260867900f100660848019064e15040ea899d0b2202040b98a7e8043100c1bd8020805701dc2a4401f8576032c4bb400d93c218dc46185cf09c206544cb89b3072212e2005cbeb17f620942d0800b103603cc038400b97f620942d080f30e82002c3d687df003e2ffc5f58c0100561f0c04287f900be09b4193881d173e02cc3c3800d015a1d944ff826f0da500361c1800d123620841c4804d104502162d080f30e821c3406f859711f61074215881c805720946008bfb17d62ffc00f800b129620842d080f30e821eb401587f9010a1e1c0ca826b049d021600f88250b423004062824e80571f7c132856900be0c9c40e834b0671002e00f8bfb104a1684079874117fe2fac600800b0eca10c440d811d0f8603141358787030a0654410843509da291c1be8814801720946008bfb17fe) (q (ReplayFast.packedGroup 6 0xa640bb8093015209f42178261030a07ec4264093812616fa054c57f126e2262016c755003a058c0188be1010a02a44cf830f013a039c0148253005900ee01882fb0075028602a8825086201c2006c825001a1fcc6008bed0ad202fa006c0a1001a2262050c825003a1e6c03880a1032a30045f68b9908461b7c443863b067602d201cc423110d003607f834d000e015408a8755180a262c01c800d12f503fe07f80230ea903fe41282cd01fe24b442640ff885e01c2006c79b01420d340038115001a24b415d898b180a1fcc05f845902a2099445f856b0ada2efc5c986390a9e0c6418d82470c120f0458e400d829a028413a8c9b04fe22ec36c8899069a045400687f30b3a229407f8887003e257c20b40ff8846262a01cc1db00aa1d5423180a110721ca44c5842302a200e43f98265075a2efc31c88bb1726182436c80ff0251057e00687f280c30b24030815f0315035e10180c6806f0b7c16e8037134a035c2cd4197860a031a072c45f01c906361328c0117fe2fe441c836b003303e400c4169831a031a08ac8a7020b001c00540ef913a001c41040199182006422880ee81f309940d040ef91761b6431886470c7a09942b4832712ba22e42a0845b0229034e31a88c0806700cc0634095800215bc57680f4808313dc4f3804106f60e8407c816901a5014e00380d10fee0abc5748818806706e400381bb089e16840cc8417006606bc0298157180a1ca441c87790ade2c4463d857d01a21b7c3f9865d0c16187c1578b49179e2bcc4728af1011a24cc1878095020a2adc0b8829f01de13640db81970b79014e0d781bb0372066420b85a1000e1d54602877901562d2406887f2806706ec0dc805300661cdc1638ba680a706ec0dc85a100a61d541628ba683330bb40a982050de206620dcc1b9001506ee0d281528007000c3a041ad82ae06b43b880d1111106e617c82c11526054a0dac26d064e267201ec03d0fad06c64b881108347096c063414185d2031a070c141176a03820a0c05902be05045e4403d8b66168401e87c281cb2bf432986550c7a2364072419f88be0544484416f856a159a089c56908ae0644089413d8896035e09e80d6828704f40cf41338ad615b404840eb951e2892071c13300c901f603e82888167070405940c7818e1ee2052c0cb1392047c20e89c5137a029411c8143151d031e2d085b30f7a001c3d240b5940e105a044caf70ef501b6044887f00da038c4284089855a2c4c35a839880ff0ab4511800700b2031c432808900db20b4483403d800e1f6a01cc4cf1392133c15b80cb0375007600e80390b66213201cc2b71279007615b801d019600f200ec1a3003a05a4036401d8b660adc076801d015203aa00ec03900fe0adc05a83f902a61a2c187801c81d7221c212887a807b0ac40b780eb00720adc0f7803d02ea0a7201cc955056e00e40f881a3807a01b60ba806c80131de43dc8009101901fe0d18152806b00d4123807e833714440cd4197832e2a8a0d7cadd02a5066e0cd802a833b106c3de40b3800227c2022cc0f016606740a981c9055624f44ef8044816706743ac82c5127a02cc428842d111506b6188826d13f506ae22c8580814b289406580a510c90676161898c81e303bc078819c834f0eac1d985328343117c388408980b202220cfc44b01c103a6428889d114e01742d3819f115220442888c110efa038c22f887f0b02241c07486d9023a1e7c4918cb2833f169c45485110ade15ec36c8923120e13d408e8cb30f3d038e453842f00b9011e02380e281b7011c06d40f5808e03d20cec0471179064e02388b482ff011c1d24165808e30a20a3c0470ff904de0238bd28253011c1244115808e04a2088c0471229043602383a6817b011c2e140bb808e19d204cc0470bc9025602385e08123011c3374087808e1712031c0470659014600580a700c601540038759012a014405380550d8e03ec39f81a50606045455a87370ade142404880870c7d024639e826d062226ec0984051814e0154048805104ae1d52028c0a700aa1b1c0d280070eb20c0c55a8051012b16743ab405180aa03ec39f873d0622001c3ac81830442044407d873f0ade1cf41368737021a014409884af01320ed41f6844d09161d32048c0a700aa1b1c0d283030435018e39c80550f49011e04a8091107e011c2178852808f024441f80470f92025421a87470156018c48d4091808e1f240488747058e051a048c095017a024406a80470f9222bc3c681370d22217c05d82af028f2ba443340bb8fca051c43583d907b60f5c55486a910ce1b9c2d080ba826f011c3e48145026e2d62048c165102e001c048886e82cb011c3e485a5058221bc2ab8144828f169c43340998abe0262084c575021104662ba8118813b0b2404e40cd8ab6033209cc46d11f1029602d80a4805f16bc017411b892216da07cc49107d50386248848e81af1244246405d8b620172017c59f0b5a00ba05ec42b10ad02ee612886e812b0f2c02e40478796011c01780918b42219a023c5b310cd00be005802f000e1f2a017c00b000e08cc0058007017a21440008091015e229c2d388a915d20fe441e87310eb221bc02e80d70a1e142c02387f705721e7c0ca84dd005e013413b819319621544134866f013616e42288186805f06540ab86390c6e22ec4df88c30cae) (ReplayFast.packedGroup 6 0x1b644b880f4809f22dc4bf803a80930c6c18c82650326015c094403b916e236403b803a808b0d3413281548083011401a85a1000e1d645748851086a017201dc16518c604ca01ac15b06b201042d080350b6613cc00580ef000e1e7c483803d005e22a45c788bb0cae1b642d08007107a1cc402e897116e2318c5ea83e3026d00d602085a100ba16cc2d3800b01de001c428879f115200ec20b8035007a03a40014035915213845c781950276066c31b88bb0056173c32b86d90a1600d45b8804906322f5458f4049971e22ec32b8afd021d00ee27085a1000e09b42b78049023a241c01e8195007501262b7831103be2e94023c0030079010602e85a1008204742d9800b000e2ebc3fb40418082001c022c5b3001501062d08041008a00f2020c5a10fee000415d85a115d2029425b403b84ee22ec36c857d089e115c3c2887e806f10bc42440338b82011a011c097196d008600a879a80070084024802100060b1c160803300a20522001c033004200dc0018053015e008c02780408047008401d80c70d86008c001802100e9014e0018037006600842d2804100a601b4028874a80db00cc010805516aa02c2029c0330042013e5b280b080831f7c3f480550e79000e06a8037008216ac2ce804f0005010601b80d5004201040018053009f001c022c06d0fed01060108072806f00dc20b8093009d00de01b8041000601142ce807c808300dc0198021008200ec2d285ab018e14a436186b10d921a2435e895f08461b4c36088ff14b2033203aca730eaa01d42d080ae80eb002c039c5b3004900de06a8033004202c4030804e806700cc1608172806700dc0198007004221fc024c5a10b3a0092019c0370066012403a857700e6001c3fb807d8042014a03ac04900e61fd40cb8c3880e700840418197000e014c036404980aa00840578a7300a500ce01b8055006601240cb80730eae1e74163807c80e700dc02280210aee014e2d080248093027c39b82c7009100ce014828d0082024c0cb8061082e014c044807300660f1a039c0550eae0314217884e80a7024c20b8045008203442d08b16808b001c0108041015e0b1c0ce8093032e018420b88a901a21df201bc02100822a7c001402182e20084005803b066900860208007004200dc45480450126018420b877d00e61fdc0368759069a014c08a407381a20102022c021000e01cc3fb80450f3e010401b88a902a6044c3be807501a2105a03ac131020e0c3c0724073855e013e0638152806f00841a685a7022900ce32986550c7a236406187f516e627f2014c12302a500860a680410b3a00cc20380ab02a600a42018021055e013c55b859908320e5408f4021973e047c081802080530534020859d0066101c0a98181030612a403a80ab015a16840bc82af050205dc01b80fd02da069c0148073014d05e602080c71592024c0bbc4170eaa06b43f94041931601020b9c03b050d010602e804080a30144058417180ea054a0a4c0af1035031e54980c680df01bc063412392da031a08ccc3f018d03ee07d80c682272b740634107932a031a07fc17d018d03c60bd80c6817f05e406340b99462031a05ac209018d02a610681b2814f088406340a1843e031a04ec20d0615024e17680c680eb0694063407185fe031a033c2f3018d018618180c680770be4063402590f622940308025114e0454160809311320b042b48457002a1e6c21887550076031c018c113109a02040a240258b4a2294030887b002a1e6c41280550eaa0b1c012803100ce0404053860d162e135c20b856f035222642178ba5018a2132033c87b114a01844128025047620943bc8151114a00c402a8755058e00543cd88390e52226403880c705da105c4ff842f0dbe1b64426860b1246031426e837700ce142c287803900ea02344f1893302e203c2033c45713fe1b6449180150f3620e4394842f109a031426e83770dbe182c5d68b03096a02341ba84231196221c0338173001d01c641280550eaa0834185801f007100c602a8755058e005455a83d3044606a43bc80c7126628840a880b915fe06ac18785d0804b21ec02a875500c21fcc01880710ef203440128416806300543f9887b00aa1d54163806100621de40a880d1082e0bb406380b904322884049c92d12f500c600a879b0fe621ec02a8755058e018422b81010c1a2c5c20b80b9179600c44dc4071802a0b1c11180c70172029c3068283082e06a451089b880c3262c020c071022900ee17c82bf044500c659b8a20805b0aa4063402986c6031a00ecc671611005600a8115006224f4426801d10f600a444384291315007600a8115131600c449e897a802b01c400e802d0eaa0d3400a8779001a1f5c49f897b003900b6050801d97c200a4443807108562f84014888700e200c400e87550292048c02089f4803b2f8400e87550052221c018893d193d00a6018893d005100563aa801d0fe600b41758417002a02142d28a40802b00b41758417060222943aa801d0fe600ec3eb8101069a2fb400a8070805b0d340388c010b4a229c2b4803b0fae00b43aa801d0fe609940b18101069a00c422b8015082e330c211857d110e1b7c49b863b113230840468061013a06240b58364802b15a41328755000220e43948327020e108c36986df0c7a191c47f863b05aa06d408c801514fa))) (q (ReplayFast.packedGroup 6 0x460cd88a48003014c000400f886a0222000c07b0092019c00788d1010e002c0088001048614440cf40018002011a008c00f001623440ab8055010e004409a82430322144459780c1121201dc32a845b0c521a740998215019e198c00b8378802301540398001007a007401a8028801f012403380370022005401c80ab09ae0614156800b094601fc46880870006003c20b80610ade2e94011806900be2d4a007c51104860ab400f8075053e117c10886df0db218b4491821302b207f4092800e802b00dc008800b0072234404380030486144400a84171372016a00ac2430a22067c03a806a8023002c01c88d1010e009c02c88d1010e00f40ca8077010a004420b82670ade23a406986311176116c22886470cae1b640908bcf15e206c2008c087010a01dc468801f032a0fe401782bb002a159c14f888709b206dc0cd841300221b7c36c863b124610a400d401182a2117c0ca802b0a1e142c0cd8bd5028e15f405d86390c6e22ec4cc85dd0c12173c32b81e703d22f3c57e82410022012c03c8b1c804f00f403b808500de016a007c01f004e0b94007813c8073012401c8083007900e603e800b00e623440438067032a115c0698417008600bc00a803880fb01f4041c02f004901f60178021005e2344005803d010e22943f988390e5201be5c788bb0cae1b645e7806e801b003401b4071803a00a202cc03d0087000401b402380860194011805880d303b40548a8f00462bfa031c01d050d009e00f802680c3040404e403580c200d202bc15d006901360b380348087058401a404182c600d2019c2fb006900c60858034804f166c0204023868a010200fc33f008100260d18008802b007c00a40138b4a0052000c07d000e010402180670106009c02b8035012e008c22f804d0caa028c5968b19082e01dc04282410026000403140278106055c03380070082010c1218b2f15a6009c01886550136023c13485130a1a236403b80850065015e034807100ad0226017884c80e3020c0ab8067000e01040388042810f00bc44c407180e20216017872880df25c45b8806e80c7001c020815700862b4c01788bb0cae1b645968b1917aa090459b889912e2318c0b48b1d009a00d2000c15700ee001c02080430002008c32a863f165a239458c8241009a05fc009806301321b7c31c81c10c022f5430482db01ee278a026c0230caa239459685f502ae001c020804d0085020e00388d080fb001c03dc59d008101be6318bd500dd01de017883880eb0bbc01a4073805e21ea009c01301b501c647488bb0db2195c318826712e22f3c04a835480df04dc120811080db00d4034c169082d017e0178c8680b700bc3f94059853e0a8409f80e2806f00bc3aa4031804e0d6c2a88b6a804f103c476401d815a00d200ac041005e001c00e80370966008400a8825059a017c01e8c9b0b5622942b48beb08ae009c018800717d600bc412800d006a058c1668729096601c402c806501fe0d941988175082e06343f94059805e001c412800d006a16ac4528beb08ae0164064803880b3001c017882502c60b34073808d17de1adc07d86df12fa105a013c041003a00dc02f803d00b2016c0038beb005e2094006803502c60b3400a8069004e10bc5fa884d024e03ac0af40698082001c01789391049017e0208007005e209400e83f90b56009201bc037020a010201bc037059a00bc4968898806f01040038beb003a017c59b803680bf047c020801d00be2c3c22b802f0ad215dc1fc8021004a107c01e80b701961fcc4d680b280cf00bc452401d803a017e020805d800e300200ec041003a01460038bea803b01040038be90aee00bc08d82cd008215a406a805300a2015c2598021010a0c3c02e8145003a105c04086b700061b7c01e8c9b0c76281c6208186803b0b340a2802f00421374029804100d200f408b801d00de1fca00ec02f00820084166814509ba01a401e81170282014c2598c9b00ce050c07c8119006a017c00e405d861e12cc2bb802f0236014c166804101c201743f98327082e019e033803d00d30b9c0354067805e008402882cd032a099420880f9028200d40b18b61027211d41b28b09016a03c202ec02f096621342bb811b00a60b342b3812d029610a44434057805e063a029c02f00290146227845f16c200d2027c071006901260178020808300bc453403b83fe037a009c013010d00d63bc802f8b4200d4020805d0b66002c0038731107a1d640ab803b0efa01243cf82c5057200f43fb809701b218e445d86090cae1b6401788a906b60d5449d80690251012601a85b303b6010402482d1051a1684005800700761df43ac803d012e01740ab87310b4e22a4011845f0caa17d4051807b139a0d6c1148063009b04bc09580dd13c6078c4c040498b4216cc005800700761df402e80350eb201242d388a88093000c22f8b2f0caa23642c08511009100ee2d985a1007601260ad80ee807701742d9800b0b42001c2d388a9006a1d640ab883d0e620104027879f058a0ae401e87f700761954472835b0622012420b824502d100ee45b804d0075013e057800711521d64028804f007a000c056890d0181013e454883d0e62013a028c0af000e22a43ac883d0e6219545978003007a239458c830f086a21446408053082e23a445d805080a702e403383f280a3) (q (ReplayFast.packedGroup 4 0xe02d8003007a000408280490b5600140008011010e065407c8066800f00042d581048007003c00140058002041403b85ab00ce002c00780870092006c00b8005007a0654069841703b6003c197804f056a053a002c0870092003c0058017007a065400d84dd00560214007800b002e00f4008845b08a2113c0438049003600042ab85690032013c284850b000a105c004832f002a0ad41b24005810e0244006863111fe191c0868625017a001c008800f0002099c084803f000a10ac1fb401b8016004400c843501120ad40a2400d832a03cc473400b8092019c006800f009e002c01e800f00e1002e0088001001e0d34043819502aa02140054015809e015c02680ff02d6019406b801501410016002808b007500660098036801b001c039400b8032003c036400780360044218800f000600f40178001000e003401b8001000e002c02080870092003c001803d032a004422b80d3082e02fc0228710801f003c008c0510001003e0088001010e001c005801d006e00bc01082c1003e006c2b4845f01020514007401f802200bc000800700160b040198c010aee018c012401d8002001c009800a802300f400080070016006c0438577000200441b584d902de011200dc05d0001005e0b8802c802b00c41704011805e0042000cbed0001) (ReplayFast.packedGroup 1 0x56c0038001020a004c01b800300020414024800f002e00f40338087032a0014008826b0001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  intro h28 h30 h44 h56 h58 h60 h64 h66 h73 h113 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4055,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1049 u5 5),(R Z2142 u58 58),Z3446⟩,⟨⟨(R u1 Z389 1),Z4140,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1326,Z2392,Z3710⟩,⟨Z652,Z1542,(R u37 Z2716 37),Z3904⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z1761 u66 66) u97 97),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3981⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4073,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1127,(R (R Z2222 u105 105) u123 123),Z3519⟩,⟨⟨Z459,Z4160,Z459,Z459⟩,(R (R Z1390 u89 89) u123 123),(R u128 Z2477 128),Z3780⟩,⟨(R u7 Z707 7),Z1563,Z2790,Z3926⟩,⟨Z891,(R Z1869 u108 108),(R u128 (R u124 Z3295 124) 128),Z3999⟩⟩,⟨⟨⟨Z187,Z4104,Z187,Z187⟩,Z1187,(R u37 Z2287 37),Z3575⟩,⟨Z512,(R u124 Z1433 124),Z2583,Z3835⟩,⟨(R u71 Z749 71),Z1594,(R Z2830 u56 56),Z3945⟩,⟨Z926,(R u37 Z1912 37),Z3322,Z4018⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4121,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1226,Z2346,Z3632⟩,⟨Z586,(R Z1497 u125 125),Z2663,Z3880⟩,⟨Z795,(R u128 Z1648 128),(R u57 Z3015 57),Z3963⟩,⟨Z976,(R u101 (R u71 Z1999 71) 101),Z3384,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4059,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1058,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3456⟩,⟨⟨(R u1 Z404 1),Z4145,(R u1 Z404 1),(R u1 Z404 1)⟩,(R (R Z1338 u89 89) u122 122),Z2409,Z3733⟩,⟨(R Z678 u30 30),Z1546,Z2753,Z3908⟩,⟨Z868,Z1799,Z3226,Z3985⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4078,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1137 7),(R u44 Z2228 44),Z3528⟩,⟨⟨Z479,Z4167,Z479,Z479⟩,Z1421,(R u121 (R u113 Z2523 113) 121),Z3787⟩,⟨(R u7 Z716 7),Z1568,Z2794,(R Z3931 u56 56)⟩,⟨Z899,(R u101 Z1889 101),(R u128 (R u124 Z3302 124) 128),Z4005⟩⟩,⟨⟨⟨Z264,Z4108,Z264,Z264⟩,(R Z1205 u56 56),(R u101 Z2311 101),Z3591⟩,⟨Z526,Z1437,(R Z2616 u49 49),Z3854⟩,⟨Z764,Z1603,(R u57 Z2919 57),Z3950⟩,⟨Z945,(R u101 Z1936 101),Z3328,Z4023⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z4125 u56 56),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u57 Z1244 57),Z2356,Z3651⟩,⟨(R Z596 u108 108),Z1528,(R u124 Z2681 124),Z3884⟩,⟨Z801,(R u37 (R u1 Z1672 1) 37),(R u57 Z3106 57),Z3968⟩,⟨(R Z994 u28 28),Z2055,Z3390,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4064,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1097 u30 30),Z2183,Z3500⟩,⟨⟨Z446,(R Z4149 u56 56),Z446,Z446⟩,(R Z1363 u28 28),Z2435,Z3756⟩,⟨Z696,Z1554,Z2771,Z3918⟩,⟨Z877,Z1822,(R Z3233 u64 64),Z3990⟩⟩,⟨⟨⟨Z158,Z4087,Z158,Z158⟩,(R u7 Z1149 7),(R u44 Z2236 44),Z3563⟩,⟨(R (R Z488 u66 66) u73 73),Z1425,(R u113 (R Z2537 u97 97) 113),Z3811⟩,⟨(R u7 Z723 7),Z1581,Z2799,Z3937⟩,⟨Z908,(R u101 Z1896 101),(R u128 (R u124 Z3307 124) 128),Z4009⟩⟩,⟨⟨⟨Z293,Z4113,Z293,Z293⟩,Z1213,Z2332,Z3613⟩,⟨(R Z541 u73 73),Z1441,Z2630,Z3868⟩,⟨Z774,(R (R Z1627 u28 28) u30 30),(R u57 Z2925 57),Z3954⟩,⟨Z958,(R u101 Z1940 101),Z3337,Z4027⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4131,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1251 57),Z2368,Z3666⟩,⟨Z609,Z1533,(R u124 Z2688 124),Z3896⟩,⟨Z811,Z1726,(R u57 Z3116 57),Z3972⟩,⟨Z1017,(R u57 Z2074 57),Z3425,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4069,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1123,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3509⟩,⟨⟨Z453,(R Z4154 u56 56),Z453,Z453⟩,Z1367,(R u44 Z2442 44),Z3764⟩,⟨Z701,Z1558,Z2780,Z3922⟩,⟨Z881,Z1854,(R u128 Z3247 128),Z3994⟩⟩,⟨⟨⟨Z163,(R Z4095 u56 56),Z163,Z163⟩,(R u71 Z1172 71),Z2276,Z3569⟩,⟨Z496,(R u124 Z1429 124),(R (R Z2565 u49 49) u58 58),Z3824⟩,⟨(R u71 Z742 71),Z1585,Z2806,Z3941⟩,⟨Z919,(R u37 Z1906 37),Z3317,(R Z4013 u56 56)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4117,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1222,Z2342,Z3617⟩,⟨(R u44 Z553 44),Z1473,Z2647,Z3876⟩,⟨Z778,(R (R Z1631 u28 28) u64 64),(R u57 Z3011 57),Z3959⟩,⟨Z969,(R u37 (R u7 Z1973 7) 37),Z3373,Z4032⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4135,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2379,Z3691⟩,⟨Z628,Z1537,Z2696,Z3900⟩,⟨(R u65 Z840 65),Z1734,(R (R Z3179 u58 58) u64 64),(R Z3976 u56 56)⟩,⟨Z1021,Z2117,Z3437,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4056,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1051,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3449⟩,⟨⟨(R u1 Z395 1),Z4141,(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1335 u89 89),Z2394,Z3713⟩,⟨Z656,Z1543,(R u113 (R u101 Z2732 101) 113),Z3905⟩,⟨(R u113 (R u65 Z856 65) 113),Z1765,(R u128 Z3200 128),Z3982⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4074,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1128,(R u44 Z2224 44),Z3522⟩,⟨⟨Z460,Z4161,Z460,Z460⟩,(R (R Z1391 u89 89) u123 123),(R Z2483 u108 108),Z3783⟩,⟨(R u7 Z710 7),Z1564,Z2791,Z3927⟩,⟨Z892,(R Z1870 u108 108),(R u128 (R u124 Z3296 124) 128),Z4000⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4105,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1193,(R u37 Z2291 37),Z3577⟩,⟨Z515,Z1434,(R Z2593 u122 122),Z3837⟩,⟨(R u71 Z751 71),Z1595,Z2853,Z3946⟩,⟨Z932,(R u37 Z1913 37),Z3324,Z4019⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4122,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1233,Z2348,Z3635⟩,⟨Z593,(R (R Z1498 u89 89) u125 125),(R u124 Z2675 124),Z3881⟩,⟨Z796,(R u128 Z1651 128),(R Z3024 u60 60),Z3964⟩,⟨Z982,(R u101 (R u71 Z2000 71) 101),Z3385,Z4038⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4060,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1067,(R (R Z2168 u105 105) u122 122),Z3458⟩,⟨⟨(R u1 Z405 1),Z4146,(R u1 Z405 1),(R u1 Z405 1)⟩,(R (R Z1339 u89 89) u122 122),Z2420,Z3746⟩,⟨Z680,Z1550,Z2758,Z3909⟩,⟨Z869,(R Z1814 u97 97),Z3230,Z3987⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4079,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1139 7),(R u44 Z2230 44),Z3531⟩,⟨Z482,Z1422,(R u121 (R u113 Z2525 113) 121),Z3789⟩,⟨(R u7 Z719 7),Z1569,Z2795,(R Z3932 u56 56)⟩,⟨Z901,(R u101 Z1891 101),(R u128 (R u124 Z3303 124) 128),Z4006⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4109,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1209,(R u101 Z2317 101),Z3593⟩,⟨Z529,(R u124 Z1438 124),(R Z2618 u49 49),Z3855⟩,⟨Z768,Z1604,(R u57 Z2921 57),Z3951⟩,⟨Z948,(R u101 Z1937 101),Z3331,Z4024⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4128,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1245 57),Z2361,Z3661⟩,⟨(R Z597 u108 108),Z1529,(R u124 Z2682 124),Z3885⟩,⟨Z802,(R u37 (R u1 Z1677 1) 37),(R u57 Z3110 57),Z3969⟩,⟨(R Z995 u28 28),Z2061,Z3395,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4065,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1098 u30 30),Z2185,Z3501⟩,⟨⟨Z450,Z4151,Z450,Z450⟩,(R Z1364 u28 28),(R u44 Z2436 44),Z3757⟩,⟨Z697,Z1555,Z2773,Z3919⟩,⟨Z878,Z1845,(R Z3234 u64 64),Z3991⟩⟩,⟨⟨⟨Z159,Z4089,Z159,Z159⟩,(R u71 Z1163 71),(R u44 Z2238 44),Z3564⟩,⟨(R (R Z490 u66 66) u73 73),Z1426,Z2541,Z3816⟩,⟨(R u71 Z736 71),Z1582,Z2800,Z3938⟩,⟨(R Z913 u66 66),(R u101 Z1901 101),(R u128 (R u124 Z3308 124) 128),Z4010⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4114,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1219,Z2335,Z3614⟩,⟨(R Z545 u73 73),(R Z1469 u30 30),(R u113 Z2632 113),Z3873⟩,⟨Z775,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z2928 57),Z3955⟩,⟨Z961,Z1958,Z3339,Z4028⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4132,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u57 Z1254 57),Z2372,Z3668⟩,⟨(R Z620 u5 5),Z1534,(R u124 Z2690 124),Z3897⟩,⟨(R u1 Z814 1),Z1728,(R u57 Z3117 57),Z3973⟩,⟨Z1018,(R u57 Z2076 57),Z3427,(R Z4046 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4070,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1124,(R (R Z2218 u105 105) u108 108),Z3510⟩,⟨⟨Z454,Z4156,Z454,Z454⟩,Z1373,(R u44 Z2448 44),Z3775⟩,⟨Z702,Z1559,Z2783,Z3923⟩,⟨Z882,(R Z1865 u108 108),(R (R Z3263 u123 123) u125 125),(R Z3995 u56 56)⟩⟩,⟨⟨⟨Z164,Z4099,Z164,Z164⟩,Z1177,(R u37 Z2278 37),Z3570⟩,⟨Z499,(R u124 Z1430 124),(R (R Z2566 u49 49) u58 58),Z3825⟩,⟨(R u71 Z745 71),Z1590,Z2817,Z3942⟩,⟨Z921,(R u37 Z1908 37),Z3318,Z4015⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4118,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1223,Z2343,Z3618⟩,⟨(R u44 Z559 44),(R Z1494 u89 89),Z2650,Z3877⟩,⟨Z780,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z3012 57),Z3960⟩,⟨Z970,(R u37 (R u7 Z1974 7) 37),Z3375,Z4033⟩⟩,⟨⟨⟨(R u71 Z368 71),(R Z4136 u56 56),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1312 u28 28) u58 58),Z2382,Z3696⟩,⟨Z635,Z1538,Z2700,Z3901⟩,⟨(R u65 Z843 65),Z1749,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3978⟩,⟨Z1022,Z2124,Z3439,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4057,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1054,(R (R Z2165 u105 105) u108 108),Z3452⟩,⟨⟨(R u1 Z398 1),Z4142,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1336 u89 89) u122 122),Z2401,Z3722⟩,⟨(R Z675 u30 30),Z1544,(R u101 Z2742 101),Z3906⟩,⟨Z864,Z1773,(R (R Z3209 u122 122) u125 125),Z3983⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4075 u56 56),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1132 7),(R u44 Z2225 44),Z3524⟩,⟨⟨Z462,(R Z4163 u56 56),Z462,Z462⟩,(R Z1392 u123 123),(R u121 (R u113 Z2516 113) 121),Z3784⟩,⟨(R u7 Z713 7),Z1565,Z2792,Z3929⟩,⟨Z895,(R u37 Z1885 37),(R u128 (R u124 Z3297 124) 128),Z4002⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4106,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1196,Z2299,Z3579⟩,⟨Z519,(R u124 Z1435 124),Z2594,Z3841⟩,⟨Z758,Z1597,Z2855,Z3948⟩,⟨Z938,(R u37 Z1915 37),Z3325,Z4020⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4123,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1239 57),Z2349,Z3644⟩,⟨(R Z594 u108 108),(R (R Z1499 u89 89) u125 125),(R u124 Z2678 124),Z3882⟩,⟨Z797,Z1653,(R u128 (R u124 Z3096 124) 128),Z3965⟩,⟨(R Z991 u28 28),Z2026,Z3386,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4061 u56 56),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1076,Z2170,Z3469⟩,⟨⟨Z440,Z4147,Z440,Z440⟩,Z1341,Z2430,Z3752⟩,⟨Z683,Z1552,Z2762,Z3910⟩,⟨Z873,(R Z1817 u97 97),Z3231,Z3988⟩⟩,⟨⟨⟨Z141,Z4082,Z141,Z141⟩,(R u7 Z1145 7),(R u44 Z2232 44),Z3534⟩,⟨Z485,Z1423,(R u121 (R u113 Z2529 113) 121),Z3792⟩,⟨(R u7 Z720 7),Z1579,Z2796,Z3935⟩,⟨Z903,(R u101 Z1892 101),(R u128 Z3304 128),Z4007⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z4110 u56 56),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1210,(R (R Z2325 u105 105) u125 125),Z3596⟩,⟨Z538,(R u124 Z1439 124),(R Z2620 u49 49),Z3861⟩,⟨Z770,Z1606,(R u57 Z2922 57),Z3952⟩,⟨Z952,(R u101 Z1938 101),Z3333,Z4025⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4129,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1248 57),Z2362,Z3663⟩,⟨(R Z598 u108 108),Z1531,(R u124 Z2684 124),Z3886⟩,⟨Z808,Z1712,(R u57 Z3111 57),Z3970⟩,⟨(R Z996 u28 28),(R u57 Z2067 57),Z3412,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4067,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1102 u30 30),Z2188,Z3505⟩,⟨⟨Z451,Z4152,Z451,Z451⟩,(R Z1365 u28 28),Z2437,Z3762⟩,⟨Z699,Z1556,(R Z2776 u56 56),Z3920⟩,⟨Z879,Z1847,(R Z3235 u64 64),Z3992⟩⟩,⟨⟨⟨Z160,Z4091,Z160,Z160⟩,(R u71 Z1167 71),(R u44 Z2241 44),Z3566⟩,⟨(R (R Z491 u66 66) u73 73),(R u124 Z1427 124),(R (R Z2562 u49 49) u58 58),Z3820⟩,⟨(R u71 Z739 71),Z1583,Z2802,Z3939⟩,⟨(R Z914 u66 66),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u128 (R u124 Z3309 124) 128),Z4011⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4115,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1220,Z2339,Z3615⟩,⟨Z546,(R Z1470 u30 30),(R u113 Z2633 113),Z3874⟩,⟨Z776,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R u57 (R Z2929 u49 49) 57) u58 58),(R Z3956 u56 56)⟩,⟨Z964,(R u37 (R u7 Z1962 7) 37),Z3351,Z4029⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4133,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1288,Z2373,Z3670⟩,⟨(R Z621 u5 5),Z1535,(R u124 Z2691 124),Z3898⟩,⟨(R u1 Z817 1),Z1729,(R u57 Z3118 57),Z3974⟩,⟨Z1019,(R u57 Z2080 57),Z3433,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4071,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1125,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3512⟩,⟨⟨Z456,Z4157,Z456,Z456⟩,(R Z1388 u89 89),(R Z2459 u64 64),Z3776⟩,⟨Z703,Z1560,Z2786,Z3924⟩,⟨Z884,(R Z1866 u108 108),(R u128 (R u124 Z3291 124) 128),Z3997⟩⟩,⟨⟨⟨Z184,Z4101,Z184,Z184⟩,Z1182,(R u37 Z2281 37),Z3572⟩,⟨Z503,Z1431,(R Z2567 u58 58),Z3830⟩,⟨(R u71 Z746 71),Z1591,Z2824,Z3943⟩,⟨Z922,(R u37 Z1909 37),Z3319,Z4016⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4119,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1224,Z2344,Z3619⟩,⟨(R Z567 u28 28),(R (R Z1495 u89 89) u125 125),Z2651,Z3878⟩,⟨Z787,(R u128 Z1641 128),(R u57 Z3013 57),Z3961⟩,⟨Z971,(R u101 (R u71 Z1988 71) 101),Z3380,Z4034⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4138,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1313 u30 30) u58 58),Z2385,Z3699⟩,⟨(R (R Z647 u69 69) u73 73),Z1539,(R u37 Z2703 37),Z3902⟩,⟨(R u113 (R u65 Z847 65) 113),Z1752,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3979⟩,⟨Z1023,Z2126,Z3443,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4058,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1056,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3454⟩,⟨⟨(R u1 Z402 1),(R Z4143 u56 56),(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1337 u89 89) u122 122),Z2404,Z3726⟩,⟨(R Z676 u30 30),Z1545,(R u113 (R u101 Z2745 101) 113),Z3907⟩,⟨Z866,Z1787,Z3211,Z3984⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4077,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1135 7),(R u44 Z2227 44),Z3525⟩,⟨⟨Z478,(R Z4164 u56 56),Z478,Z478⟩,(R (R Z1393 u89 89) u123 123),(R u121 (R u113 Z2519 113) 121),Z3786⟩,⟨(R u7 Z714 7),Z1566,Z2793,Z3930⟩,⟨Z897,(R u37 (R Z1888 u5 5) 37),(R u128 (R u124 Z3301 124) 128),Z4003⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4107,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1199,(R u101 Z2304 101),Z3589⟩,⟨Z525,(R u124 Z1436 124),(R Z2615 u49 49),Z3853⟩,⟨Z761,Z1598,Z2908,Z3949⟩,⟨Z943,(R u101 Z1934 101),Z3327,Z4022⟩⟩,⟨⟨⟨Z334,(R Z4124 u56 56),Z334,Z334⟩,(R u57 Z1242 57),Z2351,Z3645⟩,⟨(R Z595 u108 108),Z1527,Z2680,Z3883⟩,⟨Z798,(R u37 (R u1 Z1666 1) 37),(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124),Z3966⟩,⟨(R Z992 u28 28),(R Z2034 u56 56),Z3388,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4063,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1080,(R u44 Z2177 44),Z3488⟩,⟨⟨Z443,Z4148,Z443,Z443⟩,(R Z1362 u28 28),Z2432,Z3753⟩,⟨Z685,Z1553,Z2770,Z3915⟩,⟨Z875,Z1818,(R Z3232 u64 64),Z3989⟩⟩,⟨⟨⟨Z155,Z4085,Z155,Z155⟩,(R u7 Z1148 7),(R u44 Z2234 44),Z3545⟩,⟨(R (R Z487 u66 66) u73 73),(R u124 Z1424 124),(R u121 (R u113 Z2532 113) 121),Z3810⟩,⟨(R u7 Z722 7),Z1580,Z2798,Z3936⟩,⟨Z905,(R u101 Z1895 101),(R u128 Z3305 128),Z4008⟩⟩,⟨⟨⟨Z287,Z4112,Z287,Z287⟩,Z1212,Z2329,Z3610⟩,⟨(R Z540 u73 73),(R u124 Z1440 124),(R u113 Z2624 113),Z3866⟩,⟨Z772,Z1614,(R u57 Z2924 57),Z3953⟩,⟨Z954,(R u101 Z1939 101),Z3335,Z4026⟩⟩,⟨⟨⟨Z360,Z4130,Z360,Z360⟩,(R u57 Z1250 57),Z2366,Z3665⟩,⟨Z605,Z1532,(R u124 Z2687 124),Z3895⟩,⟨Z809,Z1724,(R u57 Z3112 57),Z3971⟩,⟨Z999,(R u57 Z2070 57),Z3424,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4068,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1105,Z2196,Z3508⟩,⟨⟨Z452,Z4153,Z452,Z452⟩,(R Z1366 u28 28),Z2439,Z3763⟩,⟨Z700,Z1557,(R Z2777 u56 56),Z3921⟩,⟨Z880,Z1848,(R Z3236 u64 64),Z3993⟩⟩,⟨⟨⟨Z161,Z4093,Z161,Z161⟩,(R u71 Z1171 71),(R (R u44 Z2244 44) u60 60),Z3568⟩,⟨Z493,Z1428,(R (R Z2563 u49 49) u58 58),Z3823⟩,⟨(R u71 Z740 71),Z1584,Z2804,Z3940⟩,⟨Z917,Z1905,(R u128 Z3314 128),Z4012⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4116,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1221,Z2341,Z3616⟩,⟨(R u44 Z550 44),(R Z1472 u30 30),(R Z2645 u123 123),Z3875⟩,⟨Z777,(R (R Z1630 u30 30) u64 64),(R u57 Z3010 57),Z3958⟩,⟨Z966,(R u37 (R u7 Z1971 7) 37),Z3353,(R Z4030 u56 56)⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4134,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2374,Z3690⟩,⟨(R Z625 u5 5),Z1536,(R u124 Z2693 124),Z3899⟩,⟨(R u1 Z823 1),Z1732,Z3158,Z3975⟩,⟨Z1020,Z2086,Z3434,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4072,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1126,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3515⟩,⟨⟨Z457,(R Z4158 u56 56),Z457,Z457⟩,(R (R Z1389 u89 89) u123 123),(R u128 Z2464 128),Z3778⟩,⟨Z704,Z1562,Z2788,Z3925⟩,⟨Z887,(R Z1868 u108 108),(R u128 Z3292 128),Z3998⟩⟩,⟨⟨⟨Z185,Z4103,Z185,Z185⟩,Z1184,(R u37 Z2285 37),Z3574⟩,⟨Z509,Z1432,(R u113 Z2570 113),Z3833⟩,⟨(R u71 Z748 71),Z1592,(R Z2829 u56 56),Z3944⟩,⟨Z924,(R u37 Z1911 37),Z3321,Z4017⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4120,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1225,Z2345,Z3620⟩,⟨Z574,(R (R Z1496 u89 89) u125 125),Z2657,Z3879⟩,⟨Z790,(R u128 Z1642 128),(R u57 Z3014 57),Z3962⟩,⟨Z973,(R u101 (R u71 Z1997 71) 101),Z3382,Z4035⟩⟩,⟨⟨⟨Z386,Z4139,Z386,Z386⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2388,Z3703⟩,⟨(R (R Z651 u69 69) u73 73),Z1540,(R u37 Z2710 37),Z3903⟩,⟨(R u65 Z849 65),Z1755,(R (R Z3183 u30 30) u58 58),Z3980⟩,⟨(R Z1046 u5 5),Z2135,Z3445,Z4054⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
