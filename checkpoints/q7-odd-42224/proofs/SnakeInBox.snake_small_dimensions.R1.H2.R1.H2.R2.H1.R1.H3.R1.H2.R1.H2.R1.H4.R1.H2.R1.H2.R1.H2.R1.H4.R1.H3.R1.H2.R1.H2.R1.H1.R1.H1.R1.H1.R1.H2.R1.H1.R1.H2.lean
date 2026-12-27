import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s830397 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 11543371820) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863938193) (lf 125908377182341) (lf 7449960491)) (node (node (lf 24740957888517) (lf 125357748158536) (lf 24740957888517) (lf 24740957888517)) (lf 127005875298467) (lf 1695943) (lf 16712130791)) (node (lf 46732801187861) (lf 11745452199) (lf 6376104027) (lf 3326221)) (node (lf 1269787) (lf 7010591510958326464662) (lf 141302345474209) (lf 15033171975))) (node (node (node (lf 2483200005) (lf 123157382692916) (lf 2483200005) (lf 2483200005)) (lf 15235080355) (lf 468418346611146760) (lf 7315497005)) (node (node (lf 1433735) (lf 123159530176596) (lf 1433735) (lf 1433735)) (lf 128105521160357) (lf 941365585509941392) (lf 2056315)) (node (lf 99516339626117) (lf 97318390276241) (lf 53332555702301) (lf 3326247)) (node (lf 51129237020685) (lf 833265998702641304) (lf 15772475619) (lf 10201096216))) (node (node (node (lf 581639) (lf 138550679928886) (lf 581639) (lf 581639)) (lf 55528894341157) (lf 1794253) (lf 7449960495)) (node (lf 11879456905) (lf 102815948431523) (lf 46734747664404) (lf 8389607516)) (node (lf 3691241495) (lf 12550840499) (lf 139103322218709) (lf 3178833)) (node (lf 990879889489035404) (lf 9224227823600260169882) (lf 1062977070778040484) (lf 10469531676))) (node (node (node (lf 84122371432581) (lf 14227767363) (lf 84122371432581) (lf 84122371432581)) (lf 125906229502117) (lf 14027432133) (lf 1007667)) (node (lf 7748434236364146507923) (lf 130303739125901) (lf 6308904982) (lf 17249042680)) (node (lf 101715631349911) (lf 101167217918116) (lf 6510338079) (lf 11275395112)) (node (lf 2214846489) (lf 55530505183301) (lf 136904835916005) (lf 13087604776)))) (node (node (node (node (lf 1597573) (lf 125355869110316) (lf 1597573) (lf 1597573)) (lf 1008894837821472912) (lf 8412670170696942895236) (lf 16846282987)) (node (node (lf 95118293082253) (lf 14227767375) (lf 95118293082253) (lf 95118293082253)) (lf 8486322024707362447494) (lf 5436448841) (lf 141303956299993)) (node (lf 86321931657363) (lf 16040452263) (lf 14967070931) (lf 3260687)) (node (lf 102815008792731) (lf 9076653869361651826838) (lf 8302034753247350751392) (lf 1884167))) (node (node (node (lf 11074084997) (lf 138550545711156) (lf 11074084997) (lf 11074084997)) (lf 24741763391523) (lf 128107668906183) (lf 139104127639781)) (node (node (lf 927837191354318982) (lf 138552693194836) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560081976655523119240) (lf 6107603027) (lf 8389615675)) (node (lf 6641530511650192507012) (lf 97318323159184) (lf 68725718556701) (lf 3326251)) (node (lf 414348759850450956) (lf 1531963) (lf 57731139018789) (lf 13892780056))) (node (node (node (lf 1630343) (lf 12482895930) (lf 1630343) (lf 1630343)) (lf 99517145063587) (lf 1794243) (lf 131407076245678)) (node (lf 14027202705) (lf 129205167022243) (lf 119311307530437) (lf 141304224768221)) (node (lf 819742003734659206) (lf 12282388643) (lf 139103322218653) (lf 3277149)) (node (lf 423355959239458838) (lf 105015844192414) (lf 128108608643239) (lf 13892812828))) (node (node (node (lf 110512261111941) (lf 15301640259) (lf 110512261111941) (lf 110512261111941)) (lf 8412490009117514285188) (lf 15906480325) (lf 67076786634802)) (node (lf 46730922074131) (lf 1062946280693907620) (lf 123709622493337) (lf 3187075)) (node (lf 101715631349909) (lf 101167217803412) (lf 123710025195679) (lf 12080701492)) (node (lf 2214830097) (lf 55531042086981) (lf 136904835915945) (lf 116559507521576)))) (node (node (node (node (lf 1597587) (lf 100067638165556) (lf 1597587) (lf 1597587)) (lf 2885984291) (lf 927851487757353094) (lf 7315742821)) (node (node (lf 112711552966797) (lf 15301640271) (lf 112711552966797) (lf 112711552966797)) (lf 57727112241189) (lf 6510223433) (lf 141303956185273)) (node (lf 117108525670547) (lf 401455) (lf 53332555817045) (lf 3277077)) (node (lf 120409073901723) (lf 136901614297269) (lf 9445746396616225063072) (lf 16912449543))) (node (node (node (lf 13221601413) (lf 109963377180726) (lf 13221601413) (lf 13221601413)) (lf 55528894275619) (lf 8560226109437932765320) (lf 139104127590573)) (node (node (lf 2214731785) (lf 138553498501216) (lf 2214731785) (lf 2214731785)) (lf 1400875) (lf 14698569875) (lf 16980599019)) (node (lf 17044108140563) (lf 3557187619) (lf 105181121517887267174711324) (lf 3227975)) (node (lf 86322065875085) (lf 549471593488007194) (lf 486444291670442020) (lf 15436283928))) (node (node (node (lf 40133852209157) (lf 125356808634426) (lf 40133852209157) (lf 40133852209157)) (lf 125906229436579) (lf 1679437) (lf 7449747505)) (node (lf 1812127763) (lf 216197523944275980) (lf 119311307415701) (lf 140754468946140)) (node (lf 17593863946260) (lf 1482805) (lf 139103053652125) (lf 3252619)) (node (lf 10671579287) (lf 581699) (lf 9076843046387410583718) (lf 15436316700))) (node (node (node (lf 110512261243017) (lf 2031683) (lf 110512261243017) (lf 110512261243017)) (lf 30239724216359) (lf 15906480269) (lf 2023603)) (node (lf 15944596496389) (lf 1433647) (lf 136904298930377) (lf 3260675)) (node (lf 119307817394313) (lf 3691397142) (lf 53332622934096) (lf 12483354682)) (node (lf 53328528744465) (lf 117111747322053) (lf 128108474212521) (lf 16644374568)))) (node (node (node (node (lf 1409359877) (lf 109963242962996) (lf 1409359877) (lf 1409359877)) (lf 11208532131) (lf 44535120453701) (lf 7315693645)) (node (node (lf 1302673) (lf 2031695) (lf 1302673) (lf 1302673)) (lf 468400752277356552) (lf 101553310987325458780586000) (lf 1153058410315186360)) (node (lf 117108525703317) (lf 401453) (lf 68725718605853) (lf 3309861)) (node (lf 1286173) (lf 101716973658265) (lf 13060772240729089523746) (lf 94568200896536))) (node (node (node (lf 7231862348606289805445) (lf 123157516910646) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 29139809902597) (lf 876621) (lf 1957999)) (node (node (lf 10805715085) (lf 2031846) (lf 10805715085) (lf 10805715085)) (lf 58827831877675) (lf 46734814781461) (lf 16846119099)) (node (lf 2080579607) (lf 3691405331) (lf 139103053766869) (lf 3244363)) (node (lf 720662262378037388) (lf 1126004372998078634) (lf 130307766132933) (lf 94568469331996))) (node (node (node (lf 40134926016521) (lf 13422362691) (lf 40134926016521) (lf 40134926016521)) (lf 99517145063557) (lf 6241755205) (lf 60480119504944)) (node (lf 14161191059) (lf 486415151055273996) (lf 972894631594852500) (lf 999534)) (node (lf 88520954929301) (lf 3557064724) (lf 6510338139) (lf 10201653272)) (node (lf 14966841503) (lf 1630403) (lf 7047258185) (lf 98967321215016))) (node (node (node (lf 1155085) (lf 13422420040) (lf 1155085) (lf 1155085)) (lf 100616656707747) (lf 647239) (lf 1859795)) (node (lf 46730922074117) (lf 11879702699) (lf 1117015867454554312) (lf 3350935)) (node (lf 7969822190145161576596) (lf 101717107957927) (lf 53332488618016) (lf 1695751)) (node (lf 123705863954589) (lf 117111478853765) (lf 1925227) (lf 102266124582956))))) (node (node (node (node (node (lf 1106053) (lf 13892943916) (lf 1106053) (lf 1106053)) (lf 123705863905425) (lf 8412670172896167502018) (lf 16040960235)) (node (node (lf 42334217805837) (lf 15436677192) (lf 42334217805837) (lf 42334217805837)) (lf 127005875364007) (lf 1827023) (lf 16712130743)) (node (lf 46732801122309) (lf 12819226795) (lf 6376087579) (lf 3162383)) (node (lf 32437539397651) (lf 9076653869361651925158) (lf 141302345441489) (lf 15033491552))) (node (node (node (lf 2508919334607006007301) (lf 125356405981236) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 15235113123) (lf 119310502125765) (lf 68726792429613)) (node (node (lf 1433759) (lf 125358553464916) (lf 1433759) (lf 1433759)) (lf 128104447385737) (lf 1008921229322190992) (lf 1024123)) (node (lf 117108525670533) (lf 97318457409704) (lf 68725987057693) (lf 3195179)) (node (lf 144131132739452940) (lf 1116994424628740264) (lf 15504007331) (lf 13087473688))) (node (node (node (lf 1122439) (lf 12482797626) (lf 1122439) (lf 1122439)) (lf 55528894275589) (lf 1925325) (lf 131407411994799)) (node (lf 14026940553) (lf 129205167038635) (lf 414377900465750036) (lf 68727664902236)) (node (lf 100615582834835) (lf 12148170915) (lf 123709890928797) (lf 3211601)) (node (lf 2080595991) (lf 105015911309487) (lf 1044961022799544484) (lf 13087506460))) (node (node (node (lf 92918464454789) (lf 14228676692) (lf 92918464454789) (lf 92918464454789)) (lf 125905692565637) (lf 14832771277) (lf 811091)) (node (lf 1220629) (lf 130304007577765) (lf 5503500310) (lf 17249042656)) (node (lf 119307817394327) (lf 101167217918100) (lf 778331) (lf 11543085063)) (node (lf 6509830175) (lf 55531042054213) (lf 128108608659657) (lf 109962437656616)))) (node (node (node (node (lf 1204359) (lf 15436447788) (lf 1204359) (lf 1204359)) (lf 1008894837687255184) (lf 8412670172895966150788) (lf 16040943787)) (node (node (lf 112710479126669) (lf 14228774996) (lf 112710479126669) (lf 112710479126669)) (lf 8486322024707295297670) (lf 6510223437) (lf 141303956299961)) (node (lf 99516071190675) (lf 16040583343) (lf 14698569883) (lf 3293455)) (node (lf 102814874558611) (lf 9076653868811560468630) (lf 9445746397716005191840) (lf 1884295))) (node (node (node (lf 13221568645) (lf 102266795671606) (lf 13221568645) (lf 13221568645)) (lf 29139809902627) (lf 119310502125705) (lf 130307900350637)) (node (node (lf 1187857) (lf 125359358771296) (lf 1187857) (lf 1187857)) (lf 8560118005452542083208) (lf 5704933395) (lf 1007723)) (node (lf 7822122132367603810436) (lf 1466419) (lf 68725718491165) (lf 3350935)) (node (lf 88521223397525) (lf 67074169126954) (lf 486445941139456068) (lf 116558433779736))) (node (node (node (lf 1122313) (lf 13893058618) (lf 1122313) (lf 1122313)) (lf 125905424130211) (lf 1925315) (lf 7449976937)) (node (lf 7674638256168252833928) (lf 1053937981860438178) (lf 121510330785989) (lf 141304224653533)) (node (lf 1253401) (lf 12282388627) (lf 139103053717709) (lf 3318163)) (node (lf 10805829787) (lf 105015844126878) (lf 9076870068535266394310) (lf 116558702215196))) (node (node (node (lf 92919001391241) (lf 15302418532) (lf 92919001391241) (lf 92919001391241)) (lf 8412526040113556504708) (lf 13758931085) (lf 2056439)) (node (lf 29139004465171) (lf 1062946280693907596) (lf 136903762026697) (lf 3195139)) (node (lf 119307817394325) (lf 1499191) (lf 122610177917086) (lf 12214255623)) (node (lf 53328528777233) (lf 46734412128261) (lf 128108608430249) (lf 123156577386536)))) (node (node (node (node (lf 1597603) (lf 102266661453876) (lf 1597603) (lf 1597603)) (lf 2886000675) (lf 8486430125394151096454) (lf 8389501035)) (node (node (lf 918820095555379332) (lf 15302516836) (lf 918820095555379332) (lf 918820095555379332)) (lf 216195324652584968) (lf 53331750363153) (lf 141303956054201)) (node (lf 117110136283283) (lf 3288703017) (lf 53332555816989) (lf 3244315)) (node (lf 120409073868947) (lf 101717107875993) (lf 1859683) (lf 16912539772))) (node (node (node (lf 11074183301) (lf 12214460470) (lf 11074183301) (lf 11074183301)) (lf 29140078370853) (lf 8560262138234951729288) (lf 130307497500845)) (node (node (lf 5435957257) (lf 15436906596) (lf 5435957257) (lf 5435957257)) (lf 25841543503907) (lf 981901281160872082) (lf 16980599003)) (node (lf 30238247673875) (lf 3557187603) (lf 123709890978005) (lf 3342663)) (node (lf 121506572230805) (lf 105015911211163) (lf 486445941139210276) (lf 16644243480))) (node (node (node (lf 40134925950981) (lf 15436562490) (lf 40134925950981) (lf 40134925950981)) (lf 99517413531813) (lf 5436448837) (lf 60480388137040)) (node (lf 3025491222364862709779) (lf 486415151055323172) (lf 121510330671253) (lf 139105000063196)) (node (lf 13745371906056) (lf 3557179428) (lf 9298167940976811344076) (lf 3187075)) (node (lf 12819095707) (lf 680003) (lf 9076870068535266164902) (lf 16644276252))) (node (node (node (lf 6198790635083801870468) (lf 2031811) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10846892702916925472774) (lf 8707854109071898083468) (lf 2056419)) (node (lf 29139004497941) (lf 7449468971) (lf 123709622395033) (lf 3285391)) (node (lf 119309428072601) (lf 30239925518358) (lf 53332622934048) (lf 1597575)) (node (lf 6509830169) (lf 125907840344261) (lf 136904835670185) (lf 138549740404776)))) (node (node (node (node (lf 2483101701) (lf 12080242740) (lf 2483101701) (lf 2483101701)) (lf 11476967587) (lf 44535120437257) (lf 7315693613)) (node (node (lf 1433745) (lf 2031823) (lf 1433745) (lf 1433745)) (lf 101716168335525) (lf 123709085556937) (lf 1153058410315055288)) (node (lf 99516071190661) (lf 401449) (lf 53332555767885) (lf 3211559)) (node (lf 18143888236565) (lf 136901614280873) (lf 15504023779) (lf 98966247473176))) (node (node (node (lf 73735) (lf 125356540198966) (lf 73735) (lf 73735)) (lf 55528894308389) (lf 12175328519692063703106) (lf 909419)) (node (node (lf 11879456909) (lf 16913318012) (lf 11879456909) (lf 11879456909)) (lf 10994736874783114616866) (lf 51132995510293) (lf 2072701)) (node (lf 3691192343) (lf 3959840803) (lf 121510733455517) (lf 3260747)) (node (lf 990879889489084564) (lf 1126004372998078618) (lf 130307766132901) (lf 98966515908636))) (node (node (node (lf 40134926082057) (lf 13423370312) (lf 40134926082057) (lf 40134926082057)) (lf 125906229469349) (lf 7315497029) (lf 59380607877168)) (node (lf 10403111059) (lf 130304007577771) (lf 990909030104334484) (lf 999518)) (node (lf 84122774184073) (lf 101716973740197) (lf 6510338139) (lf 10469212167)) (node (lf 8191210140627843104918) (lf 1728707) (lf 7047258153) (lf 100066832859176))) (node (node (node (lf 15944059559941) (lf 13893173320) (lf 15944059559941) (lf 15944059559941)) (lf 127004935774371) (lf 778319) (lf 1859763)) (node (lf 46732801155093) (lf 11879702695) (lf 1008925627771322520) (lf 3178761)) (node (lf 7969822186296669536392) (lf 105015777091751) (lf 141302345490649) (lf 1695879)) (node (lf 123705863954585) (lf 125907571875973) (lf 7449976939) (lf 11543273516))))) (node (node (node (node (node (lf 1204357) (lf 116559775957036) (lf 1204357) (lf 1204357)) (lf 725166411895472272) (lf 7822338331541218279556) (lf 15906726115)) (node (node (lf 9887797112474236461060) (lf 16644636744) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 6715398561535624495238) (lf 1958095) (lf 16577781943)) (node (lf 83417800140907063963435012) (lf 16040452267) (lf 14832853203) (lf 3211535)) (node (lf 50031738724379) (lf 9076653869361651925142) (lf 141302345441441) (lf 15301640199))) (node (node (node (lf 9463472261) (lf 15436513332) (lf 9463472261) (lf 9463472261)) (lf 8338730055520019054755) (lf 128106595147973) (lf 59930162339885)) (node (node (lf 1695903) (lf 15436775508) (lf 1695903) (lf 1695903)) (lf 6789194545579406164104) (lf 1728595) (lf 8389615723)) (node (lf 117110136348821) (lf 97318457409680) (lf 68725718556749) (lf 3244331)) (node (lf 414348759850500116) (lf 1116994424628641944) (lf 15772442787) (lf 109961363914776))) (node (node (node (lf 1237127) (lf 13087752250) (lf 1237127) (lf 1237127)) (lf 88253503491431971867082756) (lf 1794255) (lf 131407344877774)) (node (lf 11879587985) (lf 102816082649251) (lf 50583239688212) (lf 8389492828)) (node (lf 100615985504407) (lf 12148170899) (lf 139103322218701) (lf 3342673)) (node (lf 6375596059) (lf 105015911309471) (lf 1062975421309026468) (lf 109961632350236))) (node (node (node (lf 92919001325701) (lf 15033172035) (lf 92919001325701) (lf 92919001325701)) (lf 125906229436549) (lf 15906513101) (lf 811059)) (node (lf 15944596496403) (lf 130303739076749) (lf 123709622493385) (lf 17249009888)) (node (lf 119307280507017) (lf 828761849185206420) (lf 6376087583) (lf 11543830572)) (node (lf 18143888220177) (lf 46734143692805) (lf 128108608659625) (lf 11274936360)))) (node (node (node (node (lf 1335431) (lf 16644407340) (lf 1335431) (lf 1335431)) (lf 1335331) (lf 1630279) (lf 9224444023324234498218)) (node (node (lf 95118293049477) (lf 15033172047) (lf 95118293049477) (lf 95118293049477)) (lf 1384489) (lf 53331750395921) (lf 136905775325369)) (node (lf 117108257235091) (lf 8781505959783715651750) (lf 9224371956933029675162) (lf 3326223)) (node (lf 120407060603027) (lf 101717107974313) (lf 9445746397716005126304) (lf 2031623))) (node (node (node (lf 10000375941) (lf 12214362166) (lf 10000375941) (lf 10000375941)) (lf 55528088969251) (lf 8560262142083443769540) (lf 139104127639725)) (node (node (lf 1140957193) (lf 15436873824) (lf 1140957193) (lf 1140957193)) (lf 8560118009301034123400) (lf 14698586323) (lf 1007707)) (node (lf 7822230218758660702340) (lf 3691421747) (lf 105180088500219139439820828) (lf 3178821)) (node (lf 88521223397517) (lf 67074169126938) (lf 486445941139456036) (lf 123155503644696))) (node (node (node (lf 22541129293829) (lf 116560715481146) (lf 22541129293829) (lf 22541129293829)) (lf 99517413499043) (lf 1925339) (lf 7449976913)) (node (lf 1204243) (lf 1053944579064422562) (lf 121510330785941) (lf 1153060609606910172)) (node (lf 18143619768341) (lf 12550824099) (lf 121510330736797) (lf 3228003)) (node (lf 10805829783) (lf 105015575691422) (lf 9076870068535266394278) (lf 123155772080156))) (node (node (node (lf 110511187435657) (lf 1884227) (lf 110511187435657) (lf 110511187435657)) (lf 1368103) (lf 15906611405) (lf 2023651)) (node (lf 46731190509587) (lf 1062944631225090188) (lf 119311307448473) (lf 3227907)) (node (lf 101715094446217) (lf 30239992635415) (lf 1843297) (lf 12214919222)) (node (lf 6509830173) (lf 55531042021381) (lf 136904835899593) (lf 125355600674856)))) (node (node (node (node (lf 873787397950718084) (lf 12080144436) (lf 873787397950718084) (lf 873787397950718084)) (lf 3422904355) (lf 1035941177349128326) (lf 68726792478765)) (node (node (lf 918828891648401540) (lf 1884239) (lf 918828891648401540) (lf 918828891648401540)) (lf 468400752277372964) (lf 5436416017) (lf 136904835801273)) (node (lf 86321931657349) (lf 26941055115281) (lf 68725718605909) (lf 3277083)) (node (lf 981871590655615122) (lf 136901614297257) (lf 7181475939) (lf 85772107743256))) (node (node (node (lf 13221666949) (lf 13893025846) (lf 13221666949) (lf 13221666949)) (lf 24741763391493) (lf 8560262142083443769480) (lf 139104127393965)) (node (node (lf 2951695242168969035784) (lf 16644866148) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 32438747504683) (lf 1744981) (lf 16980598971)) (node (lf 1677910035) (lf 3959873587) (lf 139103322218715) (lf 3162443)) (node (lf 121506572230797) (lf 138001528610971) (lf 130307766132963) (lf 138548666662936))) (node (node (node (lf 22541666230281) (lf 16644522042) (lf 22541666230281) (lf 22541666230281)) (lf 95119098552453) (lf 6241787981) (lf 60480388137008)) (node (lf 10134659219) (lf 3984712917445207425036) (lf 990910679573217476) (lf 140754468831452)) (node (lf 17593863946248) (lf 3557179412) (lf 8265136760400524181660) (lf 3219847)) (node (lf 14966579355) (lf 811075) (lf 9076870067985174806694) (lf 138548935098396))) (node (node (node (lf 7379382255801213173892) (lf 16912449603) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10846928735012479320070) (lf 1695823) (lf 2056403)) (node (lf 46731190542357) (lf 7449468967) (lf 136904298930329) (lf 3293443)) (node (lf 6789122479188201341064) (lf 3691298838) (lf 436900847076114464) (lf 13422362631)) (node (lf 6509830161) (lf 112713432342661) (lf 1049465172316979368) (lf 98967589650476)))) (node (node (node (node (lf 2483134469) (lf 13893009460) (lf 2483134469) (lf 2483134469)) (lf 15235063971) (lf 468418346611163204) (lf 8389501005)) (node (node (lf 1695889) (lf 16912449615) (lf 1695889) (lf 1695889)) (lf 101716705222823) (lf 123709085524113) (lf 1121531562716496056)) (node (lf 117108257235077) (lf 401425) (lf 68725987057749) (lf 3227943)) (node (lf 15944730714125) (lf 136901614280857) (lf 15772459235) (lf 100065759117336))) (node (node (node (lf 188423) (lf 15436529718) (lf 188423) (lf 188423)) (lf 55528088969221) (lf 1695949) (lf 7449960495)) (node (node (lf 14026940557) (lf 16913465468) (lf 14026940557) (lf 14026940557)) (lf 10994736881380318601250) (lf 50583239802948) (lf 68727664902236)) (node (lf 2080563219) (lf 3959840787) (lf 139103053766813) (lf 3293515)) (node (lf 990879889489084556) (lf 1126004372998013082) (lf 128108474179749) (lf 100066027552796))) (node (node (node (lf 79791760533807327459983364) (lf 1695811) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 125905424130181) (lf 5167947789) (lf 1007715)) (node (lf 14161207443) (lf 95119232770189) (lf 990910679573102740) (lf 901214)) (node (lf 101715094462613) (lf 101716973740181) (lf 794719) (lf 10470088732)) (node (lf 1318945) (lf 1859779) (lf 57731139051561) (lf 102265856147496))) (node (node (node (lf 24740152582149) (lf 116561655005256) (lf 24740152582149) (lf 24740152582149)) (lf 100617059377319) (lf 909391) (lf 1728691)) (node (lf 29139004465157) (lf 12819243183) (lf 1117012018828214424) (lf 3326217)) (node (lf 7969822190145161576584) (lf 105015777091735) (lf 141302345490593) (lf 14227767303)) (node (lf 88521223381137) (lf 125908377247941) (lf 7315742763) (lf 13087637548))))) (node (node (node (node (node (lf 1335429) (lf 123156845821996) (lf 1335429) (lf 1335429)) (lf 1008894837821505688) (lf 8412634141899923931268) (lf 15906726059)) (node (node (lf 86321394720901) (lf 138551887888456) (lf 86321394720901) (lf 86321394720901)) (lf 8486285992611741450374) (lf 1712209) (lf 141303956300009)) (node (lf 83418980732527781374738436) (lf 12819226791) (lf 14832853147) (lf 3244303)) (node (lf 10404368998033204142098) (lf 9076626847213796245654) (lf 9445746397716005191888) (lf 15301927012))) (node (node (node (lf 10000343173) (lf 16644472884) (lf 10000343173) (lf 10000343173)) (lf 1351717) (lf 128107132035271) (lf 68726792233005)) (node (node (lf 1695919) (lf 16644735060) (lf 1695919) (lf 1695919)) (lf 8560118009301034123428) (lf 696403) (lf 8389615707)) (node (lf 117110136283269) (lf 97318457376912) (lf 51132995575837) (lf 3309867)) (node (lf 414348759850500108) (lf 1116994424494424216) (lf 1876069) (lf 10201194520))) (node (node (node (lf 1368199) (lf 109963645616186) (lf 1368199) (lf 1368199)) (lf 95119098552483) (lf 1925327) (lf 131407344681134)) (node (lf 14027071633) (lf 129205167055019) (lf 121510599237843) (lf 141304224768237)) (node (lf 711652314142883974) (lf 12550856883) (lf 123709890863261) (lf 3195229)) (node (lf 6375596055) (lf 105015844192430) (lf 1062977070777794724) (lf 10469629980))) (node (node (node (lf 110511187370117) (lf 15033983072) (lf 110511187370117) (lf 110511187370117)) (lf 6641602578041397330052) (lf 14832738501) (lf 679987)) (node (lf 29138736029715) (lf 792728653582860428) (lf 136904298930389) (lf 3162371)) (node (lf 119309428007063) (lf 99517749035156) (lf 778271) (lf 12080021511)) (node (lf 2214830105) (lf 55530236715013) (lf 136904835915977) (lf 13892911144)))) (node (node (node (node (lf 1335443) (lf 138550008840236) (lf 1335443) (lf 1335443)) (lf 2617548835) (lf 12027628456416746422278) (lf 1941613)) (node (node (lf 112710479093893) (lf 15034081376) (lf 112710479093893) (lf 112710479093893)) (lf 22542605918217) (lf 5436448785) (lf 141303956185305)) (node (lf 99516339626131) (lf 1450033) (lf 1810525) (lf 3178773)) (node (lf 120409073885339) (lf 101717107974297) (lf 9445746397715736690848) (lf 2031751))) (node (node (node (lf 11074117765) (lf 13087719478) (lf 11074117765) (lf 11074117765)) (lf 55528357404707) (lf 7969930299079227113608) (lf 139104127590605)) (node (node (lf 5435957261) (lf 16644833376) (lf 5435957261) (lf 5435957261)) (lf 8560118009301034107016) (lf 14295916691) (lf 1007675)) (node (lf 1237015) (lf 3959857203) (lf 105181121531399715726917660) (lf 3211591)) (node (lf 121506840682651) (lf 67074169061402) (lf 468429893160960036) (lf 125354526933016))) (node (node (node (lf 22541666164741) (lf 123157785346106) (lf 22541666164741) (lf 22541666164741)) (lf 125905692565667) (lf 1053962173398220994) (lf 7449944145)) (node (lf 1543675923) (lf 1417261) (lf 117112149942421) (lf 140754468946156)) (node (lf 13745439023113) (lf 12550824083) (lf 139103053717661) (lf 3285391)) (node (lf 12819112095) (lf 565315) (lf 8781695141208057757862) (lf 125354795368476))) (node (node (node (lf 110512261177481) (lf 1884355) (lf 110512261177481) (lf 110512261177481)) (lf 30239321546787) (lf 14832738445) (lf 2023635)) (node (lf 46732801122323) (lf 1062946280693858444) (lf 136903762026649) (lf 3252619)) (node (lf 119309428007061) (lf 3691397158) (lf 53332690051153) (lf 12482723847)) (node (lf 2214797329) (lf 97926090784102505085681668) (lf 136904835899561) (lf 15436415016)))) (node (node (node (node (lf 1089541) (lf 13087703092) (lf 1089541) (lf 1089541)) (lf 6644129827) (lf 1646665) (lf 8389501029)) (node (node (lf 9961593105864873607174) (lf 1884367) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 468400752277372936) (lf 6510223377) (lf 1153058410315186392)) (node (lf 99516339658901) (lf 3288703017) (lf 51133398294557) (lf 3326235)) (node (lf 981886983952621714) (lf 136901614297241) (lf 6778806307) (lf 92369177608216))) (node (node (node (lf 13221798021) (lf 116560447045686) (lf 13221798021) (lf 13221798021)) (lf 55528357437477) (lf 8560262142083443753096) (lf 1067481769849749676)) (node (node (lf 9731940489) (lf 138553766936676) (lf 9731940489) (lf 9731940489)) (lf 32438613270563) (lf 51132995624981) (lf 16846250171)) (node (lf 30238650343447) (lf 3691405347) (lf 123709890977949) (lf 3195211)) (node (lf 121506840682645) (lf 855786745484361882) (lf 128108474425541) (lf 92369446043676))) (node (node (node (lf 40133852274697) (lf 138550948364346) (lf 40133852274697) (lf 40133852274697)) (lf 125905692598437) (lf 5436448781) (lf 60480387940400)) (node (lf 10403094675) (lf 486415151055323148) (lf 990910679573217428) (lf 8188182622)) (node (lf 17593863929864) (lf 29140413874196) (lf 1826911) (lf 10200743943)) (node (lf 12819095703) (lf 1614019) (lf 1908841) (lf 94569274638376))) (node (node (node (lf 7379454313395251101828) (lf 16913031292) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 96218610196643) (lf 663631) (lf 2056371)) (node (lf 29138736029701) (lf 495422350444281894) (lf 136903761928345) (lf 3326211)) (node (lf 7969714099905612644488) (lf 30239925518358) (lf 53332622835744) (lf 13422878792)) (node (lf 88521357631641) (lf 125908377215173) (lf 1117020815994978472) (lf 100067101294636)))) (node (node (node (node (lf 4630618117) (lf 116560312827956) (lf 4630618117) (lf 4630618117)) (lf 11476983971) (lf 468414498119122952) (lf 8389500973)) (node (node (lf 1302663) (lf 16913129596) (lf 1302663) (lf 1302663)) (lf 101716168319113) (lf 1008921229322191048) (lf 1153058409375531192)) (node (lf 117110136316053) (lf 97318524526761) (lf 53332555767837) (lf 3309863)) (node (lf 51129237069845) (lf 136901614182553) (lf 15369789603) (lf 102264782405656))) (node (node (node (lf 319495) (lf 16644489270) (lf 319495) (lf 319495)) (lf 29140078338053) (lf 1679555) (lf 909359)) (node (lf 10805715081) (lf 102816082665643) (lf 50583239802900) (lf 8389607532)) (node (lf 3691175955) (lf 12282405043) (lf 123709890928845) (lf 3342667)) (node (lf 990878240020267148) (lf 1126002723126591642) (lf 1062977070778040516) (lf 102265050841116))) (node (node (node (lf 79791760605864921497911300) (lf 1695939) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 99517413499013) (lf 7315628109) (lf 1007699)) (node (lf 14161240211) (lf 130303739125925) (lf 6308905030) (lf 141304224751841)) (node (lf 119307280507029) (lf 101716973625493) (lf 6510338079) (lf 11274616839)) (node (lf 2214846493) (lf 1613893) (lf 7047028777) (lf 11274838056))) (node (node (node (lf 24740957921293) (lf 123158724870216) (lf 24740957921293) (lf 24740957921293)) (lf 127005875314855) (lf 1712335) (lf 1126035161941164210)) (node (lf 46731190509573) (lf 16040468655) (lf 1794139) (lf 3195149)) (node (lf 7969822190145161560200) (lf 105015642742935) (lf 141302345474257) (lf 14228185172)) (node (lf 123705863938201) (lf 117111747289221) (lf 7449960547) (lf 109962706092076))))))
set_option maxRecDepth 524288 in
private def p830397 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x61c00086ed0e250f1e1e480a3078d1be615d843b0df21ca250eca1d06a911be236846f05d529ee1a38a798d6e0b0c1dc4a778f2e08ec3d74a758ace158c48644b9897212f2539c0e302ed29c631c85d494df095c2e34a6d82020d52535c48308fe163a534c6a30d811c26374872c877b1d3c38443b7877a19dc1db4a6784762022532c55d109d102e1eb840a94c7023412a82ec8973198c25c85ae94c3129c25f4a5f890a12042e9496f870a0e0c0a2896e94bb050c0ba4a5b8c721b62231c46708c610b252cc24104661fb252bc0470092174a52ac0e306a9138e25384e2936b166c2e5406980d226d2529c24705820b9a528c2c10449293e0c581ba949b1a8c36d4753811207f40e046e78ea61b9c0004a4b825e292620684e2948f13dc2f98071086d29162d1867e937319d41ed86d10d9e14144dc4553837606e4282846f0aa5290e1cd83688e7f1cfc21d4a4187361a7251fc34106cd28f6371869a947708ec2ed829891e70e444794a398a9e135a51bc5390a1928d62a184e509b924ce1c38385060e24ca519c4d90cfa0d9a518c3650cfa1362361c6610d8528be1f184c0945b13dc2f98071086528ae28e84be94530cd450b4a2789e21a7a512c04b1435288e32f84be94430cb41a94a1f826e04cc468493b847624ea50ec667097d286e1368296943309e44854a1782760dc250ac6170d7d1c16382809694270e7c46a4a11824a0d8a507c6750b22118426a4a0d8bce1a5a505c09105d91c0e04b87410ea61c0a4ebc63513ad274e13f89d2941309fc1c14a078432242a502c46508c61b52501c26106cd2806248857893ff1ce421d49fd8636016c14c49af8d6219cc33589ae93f713dc34e49f987c617642d949f78bb6012c14c49f583e60542466c0db119927ce2d78663098127c61f1892893df0f8c26249ed84ae17024f5c66b13d313c44f3c5ed0d2d279602d815693c70e5c4f0c4f50d35277e2ab858c93bb09e41c149db87fa17124ecc23505311cee3a486f388761bcc39d49d781220bba4eac27106dd23360e881968d9b19cc2ce88cd0d99274e1c3812f02a1274632c841d139f18e420685d4939b0b0c17649cb9362097415585c10b8611a4015840491c707ec47146a98c3e1aa24e4c5d70b66090411d880b0bd21f5a354c6a90d7d0dce01e803f06e5271e2678404938b16b432e86be9387198436c49c1865a0dba4dfc67f078212b40e88194937b150427384dc937703ec1ac49b988da181c22749b781ae141c0ca49b584ba0aaa387c0c50151041e00081070dce1d4c38749b38b360fdc2f185c29363097420085c2935f172c2e883090c8d26b625684d48c13182433f473587e21352374c6e90e6a10ea4d5c55d0db926a61978352934f0c7424b865a860b10542f584108417180c323830b060a0ee2103c2070132082a4d2c4a709c1268e07d83550cce13024d0c6af0755267e33086da933b19742d7499b904e08ec45a499986120bfc15649978cc21b024cac9850152264e0c483c50775261615f898493230fdc2df498f8ce61b4a4c6c18b1231262e2cf85c08e6f1cdc21d49898c1e261e35186be930b0f0c1dc498384da08924c0c6e50da125fe16083be928f0d1c0c483c5128d1be637c873e92fb157436d496787760efc0e7896692f70c7c054497984fa0f0c1c04969873e17cc4b4497789da04640bb49758cf2135a4b9c10f06c525c61568219055d25be13e80a892db13bc08c817a92d71a0c34e496989ee1a7a4b3c3030151252e024894a92cb166c2df4963849a0d9a4b0c26112bf18c42e0495d849a0d824adc46908ce1b324acc27f0555255e129836092ab18c43cc495389ea24824a8c931086610d41f984a2929f1a8c31186be929b1aa4360494b8d3a25263408414927b24f44954947870a251633583ba92870fdc2e14941848e0c7c13b82a8927f09e41a48386927b10d421983f1094524ee19683569273005449bc3d707b210ca1c4c671071124d617e8933839e02a2498c47f090210d2497c24906c124b61a18360925710d421984610815246e33c859f12361362494c4a70981249e1a2810b06c5249631886ce8e471d5439145698ad21432491c6770da5218e431801492431b7c34f491f89ee13b4453491d87ee16fc33c84d49237043400a4919895e0382422c8450ee2005248bc39d07321fc248ac39112271a0c34d49118d02178434b490f873617bc34f490d812e10ec38287550e6d242e1c1838703ae051a484c54309ad24162738904920f153c36849058a82135a481c6810bc21a62480c68f0b7a136247fc39d11fb13bc34e48fb868a044c1b148f98bde170247bc51f03da15ca47ac181075923ce19f838491e31ad433f48ef8b3617942e648ed8aba15ca475c33f04fe0e0c2e885d30b420c2c32348e9895a19fa473c10d095e135a472c5290d81238e10180a891c304941b3470d812e1be438648df811202a246ec23306a5236e11d835291b30cbc1aa48d7872e2356277869a91a70e4434c48d18002025c37587550e091bbe00086ed8dde1bb2467c32d06a9233629a8545089d232e000843b0dda1d4439c48c98a821b32463c18f077d23161d982ea83f308040fc80a89187211c428884d07c612f2225c21b0596112c00a455f8282157c460c4e10cce0dc22acc48b0a4215e2289c5130ab215ca45fc3f709a9) (q (ReplayFast.packedGroup 6 0x2b1e11a8ac6958328a43d48ad1046a2b2a55cc01512e70d144b94a9f891624322c8c0010e4e0aea11ac6d10daa1ac43598635001107560ea8a9f046a1e7c4098121038200bc1b3867715ae1b4211aca290f321e6c3d087570b22048411a81c10d2600bc1b44a9f953e1efc4268aa90f3d2a7e0ea8017066a2a7c36f8a290f321e843ab87a70f2a1eb40f686af075a060c0c2836f1342156413782b911952a7e0ea800314521eac3ca8ac1153e1ec43acc681141907563ac81d5087a02740528445103a02540e081bd021e065a0eacab90f3e204c0ea8ad78dbe2b5a0eac6d10daa1a8435886b3108a119423881c1037a043c0cb81d50b1a299436d4ab994521e643d0875715a208d619a81990da21b54350860f075a2a1c54e80d1038608d455c4aab83e62aaa567c01100261cf22c8c7990f3e0c4c3d88591159d2b5e50b8a65133d2aae02d85df0922279421084bb0af12a7618983ad030206f447ac07905b11d7647a81ba8eb30dac54e8aab0eba2aa43ac4ad58da21b5435886b30c6a2ad2569c26f030a1be2568c6df159f1eb4566c6af12f92b2e36886d50d621acc31a8ac9802600443d14ac78da21b5435886b30c6a2116009801110892b1600980110e9d2aee36886d50d621acc31a88678026219a555caab0fba2ab655687da956704ec4fa4aab95562a7455d883f0f3a1ef407a81e702ae016c41884f115652aee5558a9d15761e7c3ca87b315832b0427887ad1587147c0f688ec95830cd43d886810822129c1b7826d1581008e07f808107ca014c11a802295831abc36c86390baa2afe2c9866895772aec54e4aaf84e22aba55dcaa915752af60f38aa6957728a43df4ab9866a1abc4d083ad0db60adc55bc50307912ad600980110f852abe1378a1e95572a74555883f10821e7441587bd03ce2abc36f8ab390722ac628f88ec955f1abc36d85570aba162c41c4aab95561efc514879495572aac3ee8aad94521e5a555caa90f321ed43cf87a10eae1e9c3d98313066a2a6c3d885910f5a147c0f685590af215cc35789a10ac2156c36c84970c022432554c1e701ea2a9e09d8150954b17842cd8aa38b861704550c46908092a7e3cc87a506261ec42c887ad1403147c0f68a008b231a0436f85910d2e244424385d70f5e186c32d4a9d909a20dc51487aa95370cd44ea4a998fca1f7c4684a9783a2036c0a44a9581120b9a549c67509ad29ce0978a7295230d1c160824704f208943368387070605141e180a900d60c841524a8f868e0e041c2866b0d0a0ee41608286951b0b04376801294f30d3c53c801095171ae42864a898b3a19fa51bc34f069a11224e3c2e105be00e24a5c33106661bba4a4c46d08d2136a435c6b910d60eea2b4c189078a0eda031c0630195064625686b9032214cc2b449458ce2251248cc34f123121ce30b87ec8a0f141c35c8873127b0d341df49378cea1362475c7b704761f3a43bc32d06e121ce35c844910d621be1a783be8b9f173c33685d290d7064c224486780221d92431c3d709b5024e018809290bf254449b485b8d0a23aa3fec481129500563c180148fc31e4c3fe47a38eb21e8a3e1c78f0fc11dfe3b687c28eab1da43aa47658efe218a3a8c78b0ea11d3e3ae874e8e971e1c3a547478ec21d1a39ec7650e791cde3bb8736905f1acc51b477b806a271a182c4810609113e3bd844e87b301241ec4817861624f23b9c4811291105624084148823120420844138902104a395c77b0e55103e23c83d1081d113e3b9844e8027004c22740098012113a008c011089d005643380148ffb21dc00a47a38f4600523f0c87300291f0e41780148eab205c00a475190de00523a7c7c300291d2e43580148e8f1f8400a473d8ffa005239bc85b00291cae42f80148893112400a43d987b200521edc3db002910fe21f801487af0f5c00a43dd87ba005237bc72b0ded1ca639587288e431cac39047178e561c5a380c72b0e011bf639586fc88771d2c21d40978e96025a000c74b00011bc63a786f08e3b1d4438e47318ea21cc2385c7550e6d1bae3aa86ea8e0f1d543a346ff8eaa1bfa21dc73d0875025e38580968deb1c1c04b40018dea0002378c6f100011bde37b8000927b180c3234937926e24f2475c38d11d525be1c9896e943f00f450f49fd8bbe27f24e5c009139526561a3899484171214105491b87ba246a495c9371255283e29f8a0e8d9b0f74366494b87b2252a51bc4ad146d271e1eb89c6939b18b44e6430587b20c124c2c347130925e61a3897892c70d0c4b14a87866a0dc213ac03f04e909ce01f827287df0f3c1f7405f8076017a02ec03b00b9103e020840e893311dc24c48f38d0623ca4aec34312b925261ec8948880b0f5c2024077808601da039c04300e501d60218074894311fc25044a388fe128a24fc47f093d051e0228146829301140a44289808e0a22143c047050d0a1602382848517011c14544b387b612ca201c3d70805101e1eb840688130f5c2044645890a1912323c4850c8d192624286488ad7120c2b5441587b21052208c3d90821104e1ec8412936f06cc4db4a85894e04ec27043bd877a025a541c333066208e437746eb8dd600023a6c06305491ce607181ba8b3310ec2cc87390ea21d3249ac0c512692a06332835694ff0c840544a7d81de2342389c2c107711bb635b83b88793) (ReplayFast.packedGroup 6 0x10a42c488cd8aae1b6a166c26d05060a0414a82cd044e0ba417680bb064d1ca652d85cc867b0c6c0f380f5059e176c44d88990f1a21c4369860f0c5a18d432a8ab509fe1abc31d863f119a19fc2c985ad0b5608b411e83e90e7e1ca437b82bb067a0eaa466c4ff11321e3443884a502ae0544260805502720fa448645b58b5a0a542c9826d0b9906365a1818d1171065e0518099064d063619f889b031a1ac43598ab5012207040de8739021e23340cb828103a60e2a0c6cadd067e226c369862d0c6a063455a835f0e72168c14082250cfe0b8428581bc8b1b1ecc19f8855114e163440689df044e2d242eb87b306362d0c19f889b06ce038c5a585b50da619cc35985c5156a0f7c1f988b9110a016c20f829702a61034136812f0716175418586468b6b175c18d889b0c1e1b1c31785b50cb619fc55a84870a122d143d988a7110a13f45558589115d2d2e35886290da52d2645387b313be089c18d8b4311720cfc1b3878f1136166c2e185c108d200d430786c70c5219fc55a80d90a160f5c09581bd050201e41128b4785620b5a4efc31b16862b8c44289df168b178c45c4b438d0a22e24efc33f06362b8c442889b13be1b4c33986b10d6616fc1f98ab493bf0c6c44d860f0d8e18bc31482d905a62ad415a82b913be19fc2cd88b893bf13fc03c88990f1a21c428581bd0fa6079c07a83150106054439f81390e19163644d82610c620d9c36986730d621acc2e28ab5006a11ac17682ef05f20b34193800f0132065c0de812a88470754211884d106e16344ef881e90cf00244334abb892e15da4efc8a51352089c119823b100a255657c88a28b1b21342c6895513bd1c2638483ee92ab222c55d458d8dbe2b34450442383aa25542c684229683060c3754b3f8bce214a069c1830262034a59bc5d5112d2b160048ac494cf08cc533458d8b1a2cda59ec03d0076054a59dc23b13752ce611d8358966f2b6456387f9046626ea599c1350ddd2cbe288890c93eb103431c85ca8b1b1b7c07d88d90ede210c424884f165e29944fa813916662144598858c96670c6c11d8a3b009e015459986f5166b18fc36e4b3392960d5a598c5e110a52cbe3fc8a0784660d622c6c84b0c621b4c33986b10d6616fc2e08845044e0fcc4fe88468847108c0ea858c93bf1a0c1c88699067e1b543688b1706c61ac435985bb006618dc1348471001e08640958387119a06f22c6c58d1056204c34183910d320cfc3b88ac70daa2c5c50383628b1b16344ef4b2d8c5e18a4570c81d15c12cae11b85ac964f0cfc14c8297044e09b41b2838701c604bc0a9458d86361b54368860f0d422c9c4be86db1042155c2c5858d09e2121c40c8b298bbe196a593c6d10cee1a0c18d8391162e1a641b182270bae0a541368b2587060e1c0eb8b2381aa051a56fc1f303ce1f32502c81d0da21acc35886d5046a18d456f49df8da21a8435886b3087e281456686db13be20e221fc83500260024008877e88471b7c0ea8955087e20ac409884f16462144211885296470c6c2ed833f07221a0c58b8363044e038c4fa812f070e2c86136829488471b7c1c886830bc21a7427d868308452c7610c8286887f075421f4b1181ea147c25f443f887e1a04341883c887f2554588843f16392c7e1838286963b1b7c56688ac887f2c7421f8227162d292e2cd85e10b8110fe4fe843f06362c741c886df13fa2c7c2f3833f094e1abc4be86d9115618e42ed829504da0e1c52585ce963f1b7c58dcacd10fd10fe36f85e116362c74211c3910dbe178434e859b067e2c5c1b1843f04a209944478423002910fe1c885e10d3a166c19f8b1706c60944130826501c627d40978385070e0c1c02383cb014a02640e9843f0256108e06c867f0d8e26bc21185be887f043c0de843f01292c7636f8acd10412c6e27d881916330e4434e4b1787222c5619f8360962709841b04b118dbe2c3e5668838961b19cc3588b0b8b961744184864695a30a5414c826d00961744219859307be16ba4aac79f15a2255453b89a8961303bc08188ca92ab1ec42cd85e11352089c11989550b812c1e18b861b160b124432d4b038a22146c39f4aff8c1e2bee31c865495f3166c2f0895e95a31e743cd8ad115f1281e01985bb04d2003c5034af98d060e4434d833f15fe1eb427887a515f21ebc48187b095f32be457d89f89603038c1b14aff8d321a6c2b684fb15fb179c3d84afb844e0d8257cc60f0da92b46568879e95ef18fc37a4af58b36196c32c860f0c7216fc2e583df15e7103420e4af18bce1a72577c6f50e62103a576c5dd07c627ca575c02f03812116004884495d3179c2e64ab580122ad256ac89b046a2b52573c18707612b962ad8561121907c602a81f102ad2b8e02d85df0531063631a862d1136258c0e081bb011a2ad40c687c2943f055c0a88055143d0c5618a807f05b12aee11a8aba959f002456744ab895612fa570c013002200243aa4adf802600443aa41d583aa215419a8a170f652b764ae873906c60da40e0867705ca1b4a39cc121021e1f0a0eac73903a92b6e42b8ad981f6236239cc32d0e722134565879e958f212c563473994521ce2565c0fb06a91ce619687ab0e7229b43ca4739865a1abc1d6835503021ce20eac1d51596215a56bc61b13f12b2e51487b4958315b437141d583aa2b04425879f15ae))) (q (ReplayFast.packedGroup 6 0x301629e884493931b7c4e48c05109a139c60e4c0593921b7c42986810d2e1a6427a84f10f3e211c602882b072a234c3ee8813182a214460bc5dd15030f8c5404c0593921b7c42986810d2e13c442384f50f3e0dac09d8c1510a20f8c60288771025301636f87710d021a5c278841109ea1e7c34c84a70736130407180f50f7e152436886730cee17445df821906cd2ea62cd8b0a9393272460b884d10a61b7c6028851094e175c34085e70bd21a6c42387dd09ea0f8c3cf8c1915021b44409867717520d8a60bc9c90dbe139c5fb869a93932cc46118c1f109a214460b860f0dbe2b1c4e483e3179527263fc85d71391308e60f884d10a2175c60b860f1096151429a88450c5a1fe459f884707c627262d989c9046e204c1cd87dc984317a44294c1f8dbe150460b86950da2212c33a86b30d6213542348844982f1b7c60b4a8181f62a0260cc50f183130765fb8696983704041ac4c19894e12d44614c1790961b3c36a86b30d6215144224c158dbe3012609c91110a52fd636786d50d622fd2608c1f313c9303e1a1838d1431303633682210d3a0a9c15584eb018201d25fac84b0a722fd2605c25b148530264818852980f0e6c12d85ef06ca19c434c49e1873a2782602c84b180a1acc3588bff108a151436a4c058da21b3c29a8bfe9807150436f86d098030cfc1c8836297ff212c314862f10892fce371891094630d94518834506862fca5fec59b0ba12fee2cd8bbe97f31a745fbc68110a52fd62a5884497e710041eb4a418be629025f8c39b17d12fae1808bea97df006c1ab4713869a1c4a5f6c34f03160eea5f5c21f05952fa61298be786820d82540c23b15022f9a398c73113fd2f9e11d85ae97cb135426b8be3806a101a49bc93708ce2a4a078c04f01e2055a5f0c33f071e0e1a5efc2c904492f7609c813511a12f6e19b83390dd52f661fb85c317af19e426c4bd58d7a1a94353873e97a72cec5e74bd1979a2f3e5988850979b1a8c50a4bcb967e211a5e4c55d0dad2f1e26f89f50dad2f1619f839102aa055c09780e3070e2ebc136822705252f0e1308b169783188c5954bbf8d0217442e5830986120a12469c68311a52ef61d680d10bfb0eac1d685fd030e1c5c39f4bbb81ea079c4f24a278bda289a5dcc5ed09e22c625dbc26104ca09445dac7b912e61cf25d2c7d102422e925d9c7bd02421dfa58cc68316312ec60878366975f0e4419f8364975b0d141a187c28bff17fc3344bab9032179c41246638b6616ac113866306d22ea607184c0974f11ac0e04ba58fa2043c3a84ba3811207025d0c55714992e7e090810f0ec92e7619d85970cd12b9e3008ae697370cd409b8370973327fc2cb86ee972f185c4284b958d0a168c14085cc93e70fb411e89f297270d143d1473b8c761b62296c73b0a592e460e183ac87631f3408781210029085e334821707612e3e292861d0d790f4e1e983cf09792e36195833506ce09843fb47418e8212625b6c59716d92e2e2cd85e30b812cf659e8b4d12192e2635981d493b3013c4ec4b87845209bc14a4b8586de2abc1b84b838b3e17125c0c04f047a0a625bfc4590e7d2df614c820f052d2da65b485cc96f701545bcc275052d2dde07488ca8e071c0c24c4b75913e004c00480110fc1219e445886695931acc35887a900122b225b9c3df0b89079602a81e502ad2dc6097838496df252c4ff4b6d845a16b25b5c6ad0db52b263d486b10d662b225b4c26d044e0a525a8c4a9097e11645a84b67821e04843d14b658dd61bbc382863d8c7a27fa5b1c80704c222aa5b0caad066a20b25afc5110ae52d7601e803b02a92d6e1b38369067e0e925acc47708fa19625abc45508a613125aac3db07ba19fa5a9c48b0a3615c222cc4bf08b213025a8c6f30e9214ba5a7c6eb0e352d361e983cf09812d2631886d2968301540f78156960307840e38150895312a428084be95bb1abc0e386da95b711f423d86d6955b0f4c1ea8668953b1abc517c5610db5277e357898f8c7e1b623a3c3ed0dd50fce4c785c4803f007c3ee87f30fe20fcc55641d58fce0752394c13b10ed1bfe31c85cc8b1b19a41b786d90b2609b453843f38fba1bfc1f987d90d060e4434c87e9067e2c0439487e3094e163451787ec8e531a0c1c8869b09e2194237fc7dd0dbe194656687ea8b1b17843f743f38fd22b643cb41d58012004c0088746803f075400f88bd10821a0c3da83f30722163434c831b0bae0e4434188bb0bce221c308c05b164d163618d83910d061ed437188bb0936221c02d85df164d126e2788af088470d8c10c8033021e1f821f9c7b511522b6c414401f83aa108c42a801f104e1ecc56c88a6867b15dc32886dc862f18442ca85ac859b12a428884be81a718ec3088654803f215406986d10d62226c3598ab50d421b5456a860f0c5e203445a82370bb60c5c3c6887105b20b4c2d985ad052a0adc15a801f0cca09d454e83ad0e362d043e9418d87e6178c2df40e58b2616b2069c7b3107e215444c878d114e21c418d858d116a176c0c6880d0c3608dc16c82d30b5a16cc14a865b08ae02bc15b82b50cca198c1f682750e361c7c37f86eb012e021407280d2831b163445a85db06361ecc19f88551136229c0c687d303ce03d45a189e5110a0cf433986a10d621acc36386e5156a126c45c82cd0e52277c52d85d493bf) (q (ReplayFast.packedGroup 6 0x2b0457a4b318bde1a72560c6051582215a57acc2117f11a9e35386c095471a8c52686d9130e1b0428085fb08be1cfa3b8c79f0ee20e744098aa30d161a4418d851d10560cb446d835310a22bd4113826d0522214c2cd8aff94962bfc2e64af58a3a27044154aa38ee21e7c1ce881315462144429860510ae2444560c4f509de30f44264aa38a3a236c41547718ee21e7a540c6170b651dc614684170a3a1dc42088853150221443028bcd10ad2a0634085e10b36244c2e88bbf09de001c10c8aa292271a042f0869c8a3b2b04489881311a62f2c54087dd0a3a1e7c61f8913162e204a28ec6831226204c56083910d36181442b88d509ee13d44268847109e129c28e8c0910a12a06489881307222b045fa491392261f741ca8b3092272b04489884d11ae1e7c5408af50636213c42384e700b628ec6098850986b03cc1ac48d78d06235a599c35906a603dc4a54af5922621345608af495032cc41ca87dd072e1e7c489884d15821a0c540884715eb21144294a818636016c2488a3b15022bd44284b319226213456086830d361a6427584e7108e213c2488a8106362fd43ee4a818bae181442b8b3110a2185c32d4913922630e427a879f15822a044288c550fba30d4423860510ae1dbc421884917a614542928b330c2627fa62ac683072a31062f78698966703ec02d89fd02a608ac11c8b329873181461e8856986b244c3028c3510ad2a06489860510ae2a044238c3589ee13c43cf8a2b109d2a062ec860510ae244c56084a70a3a213c27a879f15021f7442988c3872a2f1a28ec4170b4e12d428e88c297a7265c565491395821a0c34b8913072e1e7c1ca8bd30fb9244e5608912986708ec2d94bff8bb630e2560cac1109e2ffc4238c330d2230d2619cac1109e2ffc42384f118aa2134302885718661e7c341869d16320e5440987dd167603ec428885313122e2c113835897ff181442b8c410fba261c30288570c1e187c30b87f910a2095c5ff4c5598aa211c62c839518ad316662a88471582213c27386830d3a308462bcc410fb93156560884f186a2b0442784e70c0a215c348891c98a7089c628c0e306b1247635186c1130e143c3078617123a2142627c5f31899184e30986a50d7d3136275869c989718fc31d890c9457129c07d8a2a989316843234c47804e00cc1554c458bd2174a621c30b07952a0e1aa8a8306b12bd62ef8af4988330cc3cf8b29965230fe11389fc9867214c61983970d0613d434e860510ae17845e68850987b213c61dc51d14d130e611d8294986f047c1308a30986b1a0c24d8852958318145604c338c0a1b8a4fdc39d13f52ca63028b2910ad2ffe52588529653261c429860f0c2e292c42845238a4629a2532c3490d0a0a041c54405880a18bc23389c98da619cc2e0464f892215da302c9c90c0a2ca4348864f109e12445328c3317fe20aa619ca65082e1dc42088853183a1e7c1ce88131853270413685cf17ef18e436e464f9652193c61a4ad184da2702327c64f139230a2327c60515a2214c2ed88510b36211c594868b0d22272442786390c9e172c2068a65186618c42df83f717ed30d63ee839f07360e5461b879e95a3211c4e48a6515a2103426f865f0db52b4630289c914ca2ca434586930d221aec61a839f073a0e5c3ee881310560c6c4e0826d10a617442cd885104762b4261ac79f186a0c6c3ee839b072a30de4098729105530d6427879f03e61e7c2bb8573090e143c21a842d009600ac0aa81570276038c415839507221f740398813053202fc51d8227003e2f644284c338ff22ffc4158bc90f3e0e7c1ce87dd102630c619688dc97ff0e5c3cf8bc983e615da5b5ca4b17fe16fa594cb6b1392213c3b7884310922ca461881e303e607d43cf84f709de211c426849116a62cd43828bc90e1614442b84bc98d5618ec5e44c318aee124442384eb109a13dc3cf84970ede212461889a5027230cc2074c2d8d5630b2619c733166a1c32618c4eb17ef21345e7c4a709bd2dae5fb869d16d630843ee4b6b97ee1a745e789c917ee1a7442788530bce211c2488b6b185f15742bb4b6b9392213c5fb869d1852214c2f38847092218ec31f831b0bae1dbc421884903c607d432d861916d530b6356890c96d72b945b5890c9857045c1b14c2994ca1b72613c5a10cfd309608e84d9005605ea60fc53909ad2a7e24b8a9e983b04ec50b866709c1305609d8c0589c2197c4be4b098a22146c5844bff806e1012594c9c914c9181630287dd1652204c1cd8bf4965318143ee8b290f3e0e7c5fac853178f1a042f48698965318143ee8bf70e5220ac1ca8c210d312c8607d8ab2962309041ac4ac78922177c32c4a0d8c36195246dc32d11b518164e4884f0c0a21345fa860f141a21445ff86b30a721b42506c31b0bb6214c60a88458d0213ac50646059392213c59488470c0a1efc59f84a7108a2c443cf484589ee3072302cb29108e307c42288510c0a2c844258ac70c6a3012590cc1f1652211c42886051392213c31b846d10a61b4434085e70ce61a842ae84a7178d18162ed831b0c0618b430287f9046e214c34085e716421732594cc1f0c1e0c6c4e4884f09222ca2611cac70ff1307e4e4884f0d9e3066350897c95eb124457a8852982b2c144234845908a1b4436a86b317fd2116425853d0aa22ffc42286b10d9d) (ReplayFast.packedGroup 6 0x12d444e88751082325c0f081ef19260a5c0a988871176326c5714153955e054a64dc227002e08f455288b6993318ec5a84c9381d203e46494c9780b62f5a64ac973125e30f43f04c93908e0a5a528c34d0b46091c52842a9817e0aa237fc26d0dfd2a2e0c78a8a8b7f19e42df4b51969a2d425b5c68116d530360038c0c981f00346074a91801a2a42145c39b051521ae005886a84d71a141354bdf8b4a2f7a194c481090a173a191c32301360ca25e2c68317892d4623d8b5096cb11f45b24c058aba3012606c21d18192c1e2ef8b0690a700ec42943e1879e0f8206ec68501b910162028408989711f46254a9f88ee2a7a423c03f108d2f7601e8bdc97df040c5f74a7588f629d2572c47b15c92a8633c8aa087df0f3c1f74c0f801e303a54cc28d003d2a461c98a90951b1d7c54c49cb869a2a32499c325126501a603489ca90a317944284a19801a2862145cc55051521ae35c886a8e9b0c843a64c91872a0e22135c39504d531163408c4497bf0d345ef4bb1868a2ec20c6c59b0319126e340849a973f04945cf4b67822e2d9a567c803159d2ad644d8ab490571adc415409388d6024a182c04906091dce0248772882b012420a44138092104a42ac51d10a9323e10f828690a701544294c8d82a62d04429c04f10a5322e08d825906c9322633685ed1285321e16183be990b19c41cd836490bf0e7c2f9807102fe217c0638434990718b43674c8184d20d9a63fc09900d605240be4c7d8c2e30ca52fc62d0da921ae0c9834f001e0014226886b14be0efa63dc66d0b8131e61a587c298ef22e463ac27f0d0a2ff2639c1230f851d3612a874c80d317c40344c718be216fa5fec5e517f9242e192890a96d7166c2e58b0b0886180c5b5441180921042637c42b00ea0aaa603c34704fa0f0c1c14aa189aa135c01a80d507b9243e2ae864e855f185c41d860f0c3e292c12b87f6851717bc4878c4104b6301c336828b0b8617042688aa08517001c0138c47006a0abc2e182fb0b360a2a636c5a304f6173250cc00f143131ae5d788e51749124e249857687cf062c0df43e187c20f9c4654c698aba25f432f84de83af0e1c0eb838298cf1f3c0908c2098cb12cc33f4c63895e318433e836498c3092412c83da9233062c48c4c5f8a1e1b1262ec4d909ae119c2034325808a011c1c342a7854e10ac1924c5b854e00a41564a19869228624eec34913b9316625780d509b5074630f898681b7036c0e84c5788ca128a490c4f112412e4e5218363049209645c9492f868624ba61ec12117e930e61ef892898431d2c08787ce97f31ad41a083ba97eb09645214b998a1e1b4259fc6af0db52ca6234840a958b18e42e74aa38632202a53fc4d709aa044c1eb4a5f86060b2a52bc607059528be517870492e325c41454377866a0dda0e8c1d1028d10a62e684290ba9014607b805102ad2666140838692b305e4013817c925b0d241ec48498ad61622215c2a701820aaa135c27f0bd21a74135884912b20e0c1c0867b069201142e883d9082210ac27b82ab055a2664496814693f7040407987aa92b317a434e884904fe0c2c62485d10092104421584f705560ab44ac890a909309fc2f48c450b9a295c208867b09ee242a135c8490bd21a7413f8a5f000a002c007834b070e0e0c0eb89fb188a1734215859b05560ab413582fd14fd27ee13f80dd86960e0c185838701ba3124304c6090c8d25661a4834707b2310c496c25501320c92428c59b04ba092c1ec85d0909b176432c4849909209fc19f8387008a17a434e890b13f6059420887710ba20964124867316a910ae215841090930cfc13f838701aa0d8a361c6c306a5210e3e48ac48e1f1b54369868f135d0f061a386810b3617842e88b0b0b960a0435b86030c1619fc52585bf0782037c01b83da87131a042f4869c87030e241c0450d913618a43178ab48397072c38744a5894a197c466850c90571ad435c8b748fbb0c0c18382248f7f0944496472d8962035c28646e7892215c2353c5951731146628c86a687df1b9c39683ee8ee30e4c4ac476f872605140be462382fe07340bd46058462090c4a586eb01d703ac1aa45d3816602c42bb451d8ba61f743b8851d10561dbc302839b10260cb443b814f06a918162e987dd1842147441587bf0ede012c2e987dd108609b415582270c0a288440946058ba61f74302862310ad210e28e882b0ee21fe609d83748c47096c12986228f7f18144c388568d4b1a9430a86be8edf1fe428e882b0ee204ec0aa81530ede213427380e303ce1efc484866f16522cfc5fc476f8a3a20ac30288570ee21dbc421884901d203e455186f7066e285a3fcc7710a3a2fd441546238ff2188c4284c1383ce0552594c51d1056174c3ee877107361ca4409484784e209bc46845d3908e21342e9840d0ee21474415891d8276138a423cb29108e13ac59f8605123a215a429cbdb0e09174e28e882b0ee204ec59f860510ae1a8c429868106ea09b452d85d2981304944844b2996521dc25fcc7710a3a20ac34e84e717eb213c0f98bd7827605525e8c3df17ad2e5e07480f90dd52cfe3028bd110ad1dc63b88847167e181442b86a310a61afc5fa859b172d2fd628e882b0c0a215c351879f0ee2211c34089fb10261b6431c8bcb95a2173257acad10ba12b0608c84dc8ee31e7c3b887dd073e)))) (q (q (ReplayFast.packedGroup 6 0x1adc2a388b1092233ac57985d499d70bfc32346099996333416082ed001a001c4bf807505d622f410e8219069a003c17e86810966104430485d499971ad466586d299cb10942ea4ccb8582003466682eb0d6a0bb41a683b905fa0efc0e9821d00ea001c4bf800f0a921b3c1e686e50d06319265dc74309311d062ae88b0836b1ba43a04075869a0b040da85a3197608941138a51199a33946658075001a001c4bf88df19d622d414e89c58bb62712675cccb00ea22f265dc1b514a233346728075069a32ec006800712fe0b0446f8281104e22d446d883e999b0034003897f012233344e54a5184f62942672c0750fe1338e3f7897b801a294c190897a88cf209411d88b2853b22d430b88bc836b01d445c41b38d6a241a03ac34d19760b04006800712fe06d403a84eb036619e433a83b9077e33340e988df053a119c10c8ce305d6183c6748cbd19ca06bc0d584dd07be1fbc4598c33104933a62f388170b9933961a6807509d606cc33a82c1077233340da8679053a1fbc03a84eb001a001c4bf834d036619d416083b9199a237c0da8679053a119c1138ce5009632f4673c31b0531339603a84eb03660d341608675077233344bb800d077e074c67182eb0c1e119c10c81b50cf20a74003897f085e121c23280130c06339421985d50bae1fbc18d865a99cb109c2e6841499c713ac49a82fd015203040648977085f10dc21785e70829119e0da807509d606cc33c834d058219d41dc8ccd053a0efc0e98cbb001a0b9c3ee8225126a02a406080c908ce31342f38415085e25de26784cb0381119e1bd8a9712ee0e8214ec2c1069a313c1238a53053a089203ac00d000e25fc160834d00ea139c23386750772333446f86790a86332c0da8ce319b5237e12788df05d9338e1a682c107720efc0e9800d0ad6338c49a82fd0b1203240544ce385820d3417582e70432334a66dc8bb198f2f344594075999606d41a682c1001a001c4bf8075023213bc23386790cea0ee41df8ccd03a6331c66a82eb05ce237c10c8cda99c30c6c3ec4cdb89de334c2fa86e30d2d33560e9893505fa02a4060817702fe0df454b4cc7999a294c5488cc080eb0034003897f00ea272c389867313b61a846658cc693b7093c31989da998f25f466d4cbf86361faa03acccd0582331c176821d049e089c03a800d126a33540e982fd01520c841da830f199606d41a68cbb000e25fc65f4cdf8f36206457187d8997f19fc3718cdb197e038c0e0854d098e004c34b860d0bae18e432c849119ba221a663c075001a333449a8cd503a60bf40548321076a0b0466581b5069a001c4bf860f05c6237c66386e319c217d434c837b19be08945ef80e30cf225240094ce1869a168c1408cd299bf336c4c387f3110e30443da4cdd8d4625f266dc8b1179a22aa663c00d000e25fc46f860f00ea333449a8cd503a60bf40548321061e0d3465d8cd1198e124432d8cd7998617643f64cd585820034003897f037a24f42a6801291bf18ac46f4cd191561fac41088db1071331e66d87e280eb33340da834d05820034003897f00ea331c17582e70b76086410e85f519a2004c2a6846919aa026c04c8cd719a5336e40c8cd99102236c4184cd7836a0d3433a81b309b60f3434a8b23070d335666983b5037a073c1044cd38416333a668c603199f10442ea4ccd85820034003897f069a024404480130b4a24f435b81d3132a0f343ee830b05ca1832663c2c1001a001c4bf834d048e294c54a80910026169449e87dd199901d6160800d000e25fc663824714a62a5404880750026250449e8ccd83a602a2663c1b5069a32ec160800d198e15a41e180a9152a0864127821d082217443f78883104a22cc3d8831b00b628ea663cccb069a32ec1d08cc699970034003897f0d6a153c3698cc98c6a18b40094cc7836a1b8c34c41b58cde19ac0d984e70d12241c0da4cbb849a238246fc633002506d634088ad0d02157452688ba83670b04006800712fe0d342338cbb0026272c2d2893d0d6e074c33f868311be33040da8937044e294c0da82eb0c1e06cc1ef8681197a16cc4594cc592fa20e20dac1b50362135a660c2fd079932f63f785db116524de1a687dd079906ce26a81b309b1237e1fb8cbc88cf0b04006800712fe0d3449b8467049e167c3ee8cbd07fa004c315893d05da074c46f4cbd8b3e093c26a85c50a9a18ac0094467926e0b04006800712fe317423384d50a9a06cc505c93d0025119e160834d001a001c203846908ce11ac50582eb043a24d417e81bd076a074c33f8683079924de160800d000e25fc38989cb0d6a24dc2a680e30232049426a83df08d20ff45058227048e32f466087e30fda17645404cc19982330e2ed85df110133065408359104532fe1ac879b103230443ec4cbd8fe61ed44fe888699770fc42a684d4997313dc2084cb787362f1a65ac6cf08da1b42491c92306cd32ce0dd81bf01720252658c99706a932be1a08362995b03f44a54cab80ee05da654c6310d661b4a4bfc18f0d7228dc4bf4ca789d622fa652c0f913e512ae07484aa99471ad45a586d30c5e10fa650c71b04e92ece1b4836106862eca64fc26111c132760c781bc927b1adc49e4c9b8d72063c1dd46ed8c0e1bb2527c10b03fe293a649c1d70706089418183ca955f08e411586ee82a7221c2ef831b00b6) (q (ReplayFast.packedGroup 6 0xd34007830f05c61ad43fe867f1972242c144c20b05110c3e626841085c709ec34085a30bd2174445482e305d61a7217dc1d7180e02a2175c4f108210b8e528880f0d02168c13d85e90ba20e2465c87b50dc632dc6208829116e03ec58842898b460d3433a86d30a0a154400982c9127a183432183b903120f320e3c39b125d03061a682c1032e168c528814702ba03043ed87d9049a08941b0826d122e1fe43cb40c1832e071c060846e838f109c0cbcccd0582065c2b4897b02a60034003897f11be071c1268b171171071e0e382e30fdd071e23387ee832f071c00682c1199a065c14482eb126a0bec123897b05da062418742fb832e1fba175ca530fdd0a260cb82c1199a0edc0c48ce2832f0a341608ccd069a0bac12682e7032e0a2411286730d310a2617d828885d70034003897f0582333446f846702a60034666800712fe0b0446f82e385c6185c45941c7801a001c4bf82c1199a004c4e585a50d6e071c175860d05fa19240e382c1001a001c4bf8013127a06240a386d6838f0034003897f00263334160893d031225ec4e585a5038e1fbc0a3815d0fb2093449b4409822e0da20e3c153001a001c4bf80130c1e3334160893d031225ec4e585a511be0d3406081c7081208943ee8289162e119c1714409999a0b04006800712fe237c06081530c1e089c171c9c51165071e06088b8818b176c11e83ed1501030652885a3199a0b041a680c1018a102421340c585ce089417d83268183001c006897f0582333446f80751652054c213815d028e29441a6809b01320f3438989cb0d42114423684650182102417340c181560c6c2ed85a3001e066417180c5018208940e0826d038e20445d981170f3a0e9425d883100b60a5a25dc4431989071e0e3881f022e0dd409d87aa838f185c1ba81c7102a045c09d87a0838f00f436c847d0c7e071c625870d0a2a2f520e3c1c71499109e0ae81470b460034003897f0582333446f834d104620ec126822504da28fc08b837502761eba0aec1470b460034003897f0582333446f834d084e12ec113823b10760cb40ae44bb828e0034003897f0582333446f84bb0d87288441d44bb80ea054c0a3842708de183c2ed86c51866236c1ac84bb106d11be66682c108120bb2221c4f10bce10da213c00d000e25fc1608ccd11be054c528816190e6261a0aec22504da0dba0a3ca510b4601d4006800712fe0d3400782810d0a051c0ae81610e821fc20b0c15d058200340a38075000e25fc66688df0b460a04528815302c2228c45a8ae918760bfc67588ab064e110c27880c10192102c217416185820d342d18281081208920aec5a305021a140a984110baa18e40adc6a30db1051e0ad815d069a0b042d18281044a0934342856900ea3334006800712fe003c259867f028e0f0c1da80a9037e07f409641478d0a0a040078a65070605840a3416d8d6e31920aec2c1001a001c4bf846f035e282a0adc15b199a0034003897f0582237c0a9816d05d6143c307815c82db0b04175834d0b460a04112824d044e29444118af30fb105761a682c10b460a0411282270d86054a0adc00d000e25fc160834d0b460a04112824d14a2333417586850ad201d446f800f037a0704096815d07860ed4054820b172a17540b6838702b6109c208416d872e05b42fb8427884e032a0aec685050229940ae838295d31a045744af38c1e2712204c153044e102236bc2c1199a0bac006800712fe33044e5469999820ee2204c617138905ae1f18c7c82a70034003897f0812332445d834d058205ac006800712fe10246648ccd02a60b9c10e8219044e237c03a88bd1152183c1058681116e1734304c5e713f2221a218c5cd0baa179c208416b801a001c4bf840919920b04666815305ce093446f8a53043a086411388bd00ea22a4307800f0cd61a84415846f08ca05ac0c48431038204b42b5860911621b8c579816f09ee32e434c85f50baa157431c86d695e71fcc45b85db0d2e22ec2f385b307c6221a304c4f50b1110c66668075001a001c4bf8409199222f4160815305ce0934335882b08de05ac1da818908ca294c3f98829043a086446f8b29116e22a430781ab08621ed460b88870c1208042788073085d18263f98829116e1ed460b88870cd6082404d860915d222ea218c31b0bb600343a980a915f60c320b5c007001e06f40df812d03fe05ac0b48a3c82a7001c006897f0582333446f807508122ca466488bd069a0b8c0a987f312f606241db83bf126a20ac187c46d0379054e18788b711520b045798829147e045c3da8829162e054c1a68841051a22ec2d1822505f60c9c06085a30bce089417d8327019210c448ec40d12392bce2ed82c1069a08ec14a826d044a168c45d4409999622ec66682c105da332c45e800d000e25fc03a82eb043a08641a6800f0d0210243a0c5e70b9a0bfc259867f0c131adc3234409999622f43408ccd05820bb412382eb043a086420480c9064e0bfc66744099996333416082ed048e1fcc1268829001a001c4bf88df116e01d44548887182e1ed420488bd0d020bac10e8219069a18242398013139620ac49e860d126a074c31c8cc103820e5c1c3856b02be16243a086dc8c13332c66682c105da091c3f9800d000e25fc46f88b700ea22a444383e3117a1a042ed82eb043a086430487131396) (ReplayFast.packedGroup 6 0x10f656a85450a6a2ad41bbc6b119050ca62f08b6a8553229c3e9854f11790a9e2b984550aed029e2a785390a96210a052c347070d027644d8689113e029444786df013a029c052888f054e1ea404e8395073620d4394881c854f1a2444f86df013a0e7c053cbc7112d0296344889f013a120405380a5088e10f4242855d112e0a9c1948c450d0217a42e583cd04f619cc33d83770f520aa424f887b0806222c2488571159a143c28f884b0f922fb436983b90e5618dc0328115138d0dde44b8329106a04ec1bb449f8bd21a041cf88fc86ef225c1948835013a12042428c4504da127c1bb884a8ef30e544b542a9813a17cc27b82a8893f20d4344843d1056227c04e80a7014a0f344e0881d07362fc43bc849f0da51f9e27a87dd8dbe1a6a3bcc341013a111c21e8be906c2096c31b47418dca1b3a399c10111b11c6637b87328d131a8c3448a1511250916000871904891a26344889a813b02743f3471384da0c3a194c09d0fce09fc2f483288e1b048436bc08d037d1b0e247865a813b027444d46998c3e1afa2b4ccad06b1027604e85691039163e35a86d288ff07cc3274445955e27fa171c11f073a13bc47f8a3112020b261288265050b12bc1ed409d813a11fc44f409d8d12027436f888f050a200c18d858f051a224c2ed861b05c6225c16485e7160a21ea171c447087a18dc05380a507220cfc58b8363006609a410d821907060f2c35a83bf136e1b4a142c09d088a111c21e847f113e1b7c447828507220cfc58b836305c6044c087888b1586210a142c897013a11fc44f86df111e163c1468481014e121416486910bce257443d82850baa19ec1b0836305c6038c0858c110f5111fe23f8689854e225a23fcbcd112511d61a08a10840b046c1b4409d8b1e02720dbc2df06cd027623f88350ad2207404e888f0aba30743d4839d08ea1a6a04ec47f106a10f42228447036e210c2b4881d014a02744f087a9040a079c53584f1192e21ea23fc1b70ad2207423f87a90d060e4419f88d3051a029c0528b1706c61a64591887b070e1a1e2f38b1c88ff1a0c1c8869b087a1114223884313c2235c27b888f1116280443d41b78ad2207423f891508fe06dc4478569103a20d42ae8c1d0f520e7434d858f8d02225a23fc1b7111e11fc41a855d08ea30743d444758aba21743bc847509ee13bc43d888b0bbe124436e8b35112e18ec153855f11260f8c210857116a60164597447f8ad2207423f8483822e12ea23fc569103a234c34381b70f5215a440e88d30bae0c6c43d84fb00b604945d78227053106de2b4881d036e0e743d48391106a0a3423f86950592225a23fc13b10ba11d423f84830b1e161c0ee854311160dd450b8a8502aa09c42b38852836f15a440e847f09061b0c0ff87a90d1221ec278869b0b0e19c40db83628d8715a440e8a6b09e213d443d87a90d131a6433886888d3330fc1b04689851a120405384850cf60cfc1a18285166d1a1e2f388968c93087c142464393862372111c621044515a644b82a7112615a411d831b10ba1de41a9835914762ffc19880198666270c00c85a58dd618fc65042a78bc20a9a2b4c28d06d6225c16485e111b6224a264c143070d12ee19f838f06c5127e1a080a7014a111c1dc83bb059626dc10d836688df098451f446d83162fb41be80e088cb07d438642dd85ba0efa016c255005a0bba187c33506dd0b8e126825f0e550b2624080a7090a1a042e583290b460a12154c07112610a9e24084850d0226d2111c31304660b4a0d8c5510a7a004a006c46f05c6225c00686830cde19b41a682a70362092c11187dd0c5e18a41e6801303b214f454542a781821ad41a689450772063c10d821f05920b140098cb50d161a1c15341b1818200343b986830cde1ad411081c7000e06c436986d10d0e1a24154856909ad0aa630782a9165210b449580c318ad06c60d680c1001a1a0c33686b50442071c1a680070a9e154429e840b00260b2449e860d0312183c1e6809b0fba315c11381b10d32291c41288a5115a1ec4590883c801b1ad41a6800d0da6154444b846d0b4a0b2430681ad0771088e2cf830e801b1ad411088970019088636f85490da106b61858648801b0d3435a800d08da169433f844d001e06b425941b18d86208a0d6c00d08da18a4164893d03120d3435a83b90b4a19fc22680c1000e003c2a789070442025405b81ad0362026c1e6839504f2242c277817e84431054307822118ae127c03780c70be613ac4bb84328443105406080070976101c2678977099217cc21a885f00de0822006c0c10d6a071c1a68441196a154436f86d30c1e18bc238846908ca12ec33f8221043a088c1dc83bf0312003426a86930d1e13bc606400d801a0aa634c88b2801b0034003800f0be6291c09681c1041224d415444bb801e12ec3218c4f09651a664058825114a220c12089f88c8722cc55188ad1106176458244bb838e0e5434984bb09ba15a60718825119e20f225dc00f096511b606086b5038e0d34003800f0026063c29e83bf0da632cc10f82c5044618dc23688e9073e04b2237c2e3117511b612585ef054d0c3e12588f885c7168c340827b0bd20ca42e682e307360e54144882910820d345108227044a2f7c162864685131a042d1834d0d6a19fc35a834d05110b8e34085a304f617a42e885cd0652))) (q (q (ReplayFast.packedGroup 6 0xc94085811b02be2f841408c1916a901b6342806d04fe05ac4578a9109da1044442855d17fa252466487d292930464483c8b50dca2f3445e8199096a0aa44838ad50daa19d435889490c6d33363e981658aba0592548c16b114e22bc1c9827f09f201c42f582ad094e157413f8685133a103426f499d8ba2173c2d08cea82d70e4c13f8685197217a4548406d80da13bc0b5899d1042207c56187ba933b05ac2778cb909ee26743f588a10f9a040459c8329115526762778cb909ee0ca44ce887d0f96332e2ae8cc983da193a4cec4f7133a2b0c3e2499d89ee13bc2a98cc919860f8c11d899d12f9332656187ce8aa71fa456187b682d713bc65c84f70aa620843f58cc91162228443f83291156330c0b54cc990fe0e5c19488ab047626a428e823b11421a141a3832515e62b5c403455389de32e427b8553103e157461d8cc190321f644148ce10922177c2b8850f0e1e183c32d455389de13dc2a987e9184e30ec3f94c278fc60e5c656855d0fd22d4c3af87df0fca1a141a386b5064a264c57988f5078602a40558c26996718ec5814b6b8bae2dac66b4c278aba309a2a9c553195b2b3428e43b583121a141a3832510be02a41da82830705154e1cb8685068e0c9427784f719ba157465085530d6a264c57987ff100a1fec3b1880111ea0f0c05480ab16a6309e36e8b350c7625f432786ad03c62432579c6b5068e1a14060885f184e04245794c27811207f406086b50ea606e429e8551031612cc5aa8be90011154e2ae8685068e0c94454880f018232b42a987e1134a04bc6248c2702ea251c03080a8995b042408a87e0994315744cc48f58d6a0d1c3428bed07760e0c1dc818f11ea2faa2a9c3470286062c0708c270aa501b6457855d00da1f4c0f6816509da193c4424999933e23720b2c8f7114d01b6036816f02be2662036c8270fe222bc0b288bd00da325e2638ba78dca06ca036c827115e131c27c88af0fe215744538165117a1ad45d3806c97832fdc3064ba7914e15740ae800502ca22f435a83470f1e1a146138c73010e0704505853d11eb12cc5f4453b8f1e030442f87c303fa0224236c18b037101b6036815d825e2692036c347094e1e3c3428c2718e601b40ba84df081a05743e18bed08da1b741bd867914e1059661d891f114e22142088165098f2b3442a4165931a05743e183470d0a325c0b18165174e131c406808d0a75131e1898233178222d42cd88f50cfe00bc26381c0978308cc2ee8bc091eb166c20085c50072183c47a4c97868e1e3c3428c27174e31cc043853b8382131c2a6853b0cfe168455a415d8d0a168c140815d0baa203431c8642931b0d1c0a1898c97832f043328352974f19d435b86b9156a15345d384da93331a14084811512ee26643e14c79940e2032639cc49132602a2632c1c1007215442014c498d0a0a0c1e1838a98831b944924c2782e607f444947418c5a1d025dec24904b21f0a5c8cb911779305e1b2825918b930361c6827f067e168c1248c92966f24bc1b18b3706c12fa63588c2692ff003c4bf4be38226049c5aa4b298012004c5944bd58b4617520bbc11500c207f40bb485d889e217259bc0330f852cbe4bb87c305020e0a1fac3f51569257e12b895e8c6718cc3158ab4965300443d14b2180120044009874a936f0c6c2ef82950dfe2562213c7cf101214f4213862d136d2c4608a81090f85227e1c9878f070e0e0444f89769583153c5604afb8a7e2ad24d6c5c50c6618ac55a853313592bce08a8b54954701b45514ac580da02a2551c1fd02fd256618d8ac6913f01944ac817b113e00cc15244138bd217cc2094a918ba2173c33d83830616312253cc6b10d6626d2535c26d081a2b12533c0ef155d0c162ea83050b99294e0888c72948f14f42a8843e941714f42a88ab4940318d455a49cb8c521712496c67b04fe174462d892c938f183c30f85c104ae203213ec54b1389073613e80a8817306ec0df81cd01720822496c34b125927160088009002600524dcc63511fe26de00880090e9526d620083fd135f113c008801307ad2656008801300121d421ffc54d07fd260e3688cb50a722ad213ac71f04e925fe140890a92f70fe426e4977869231e24b7c045008e0e024b5c90106a5259e368862d0a7a219a4a2c62d03a924f6307850f0e1d16fe2cd85e1044e16fa49bc23313f924d61bd85d09267143c26e493193060a5a48ac7ef0bba220a480ca5914ce1f5a265c679099617122dfc60f0b8106c61fb85bf194d027604e81b08513027414442fb813a0bea060c09d0181065e04e8196884f0274213415d813a05720a3c09d028d23fe04e8cc891c7027466a4153813a054a03ac09d00e9072e04e81ca8e1f02743874009813a0022008c09d002108d604e823491bf02745484013813a004a44fc09d1269226e04e896e912f02744d74893813a24ca447c09d13711b3604e86cc91170274471487b813a259a42fc09d1329216e04e885a8153027405441f9813a07e21ffc12307fe137242ec09d14f629e40048b549097153c05382c30f7120d63a687c29057009c26e481d8dca2e6201ac4d5006a135a401c5390a962ad23fcc4d509ae256c5f147c98b362d2c58547a981860324156472b8fde220c1ca8c4e8d1317a42f387e2890b1ac43598ab48903011c2e844558466202a223c5db0b59) (ReplayFast.packedGroup 6 0x1cae132877e8b73317401b84d886970cfc1c98285016e051a142c07100ca010c08f83650492096c1428c5c828f047c0bd8365191601141248c6107ae136205bc10b028605ea036c06d016e214464888ad028e02dc4288683051a0d2c2ae85b90e550d2e4bc8147816e051c032806b00da02dc1c988510d06027c1a5814513250d2e3418393127e32840bc889306961d420a3c06d016e0e4c4288683013e051c08c862302fe07f44c9ca390151051e03680b710a20e4c341809f132605140a38af3015207f40bf81150ea222944ee8c3b001a0f2a579c6831473301c65649938726051c341817b127e2c22428c851115d260e31c830490a301b405b88b90d0a09fc44f812f18091dc613f86850bca21443b843e1823228e2050c80d1a1e18b44c1409f808a011c04f80a112de02941e54147828604240bd40b7816e1fac0a38683072e01b434e83e1067e264c45088ad1226179c455887f144a201c4ae8361097600cc0858014944b08dc56b43e1816e051c341839700da1a741f085e711590f8605b87eb1042051c341806d072e1a742eb8781111a21fc4568913115608ec1a983170cca0cc4199899f0b5e158c1f040b7828e1a0c1cb806d0d3602dc371437f825e309462e40b7828e02dc1bf8993872e0cfc676437f828e02dc1bf8cac8d1315dc248887c86ff0cfc3418cfb0d6a003c58b821d174d02fe2568be4816f051c05b88d7017e1b8a1abc8b70a461f3a030c34710be01845aa40bf828e02dc1ab837f195a01b40a3855d0d060e5c47e8689017e33243db437f8fde0d5e0368147016e0d5c1bf855d19ea1a0c1cb88fd175602fc66487ba86ff051c6568147016e01b41ab806d028e02fc1cb89130d0623f42f3855d06fe08ec47a437f910233243e740bf8d060e5c1a383250d6a23f42f389130232153c560899309ae25d42c780bf095a11a4669840706fe1bb40044357904a1a0c1cb88fd06ae17b42ae846711eb267c1a943578d060e5c47e85f506ae32b2431c11910c50d5e1ab88830aba16e666487d086af1ad42a78ac10b721b4a0becc3b116d02de0368147016e0e5c3418a3c816f051c341839700da1a7405b87ef0bce309c2a940b780da051c0be8cad0d060e5c34e8913068e0c9405b881f1756208c58384910aba15c43fa851f15e61eea05bc683072e1a742f389130bae02dc2ae830110fa33243e543018aba23dc68040b78d060e5c1a3832512262bcc48088f50d060e5c34e85e70822157436e899f0c7202dc0718356816f1a0c1cb8347064a1ad44c983c3015207f40bc817f06fe2f5405b417d8d060e5c34e85d7114a2b3418d855d0a3a23dc1a386b50fa20c944c98301078602a40fe89a5025e0294512817c991f0d1c35a80c1064a2d520a3c147115d31ce08c854f152626020a3c147067e0e3c676855d114e120c47b87d2974f086c33f83bf0a77142c25941478fe2051c29d87d3104e07b43c6887101d61574438889912fa1aac35682a713fd14ee2638ba702ef337445e4147914e33543f88827117205943e9817701c6045408487c3140e20340a388d910a905de26387f1104e22e403686b50aba05dc29d8c8e82ef229c2ae86b5068e1e3c4d2812f02ee31ca684c523117533d6566881281d733d419980ea9a070a9c289890c817f0d1c0bd81791a0602fc0544b5f82f202fc44948638a9e073654986d282bf08ec4d4415d8ab62d7a036c06d115a218c341815d072601b40e6815f127e13bc452855d11ee34243e84ca182121d420e6c1cd025e218c277806d114a129c2ae84e0839b218c277806d039a25e665088a4839b05744318683195a0e4c0ba834712f207341e283250151344e12482590029251e0ba89469a23092412c8764928f07dc054486380da22e20e6c39302ea251c0e6438187b6218a0bac06b03fa05d20e6c96f039a0e02684c109161304543a8415d82ba01b4456415d82ba01b458484bb023e2292584c15d00da15742418b0882bb01b4456806d104a01b40ae8d08963f0d1c0528b1f070934266868d091171343661d88ba82bb01b43f7806d02ba32846858d091a19343e35a86ce9a1b07b448f890f1109342e3e984ef0f9532862ae8b0991ee1f420aec06d02ba131c48f8d0916110576036815d00da13dc45c4c8f933220320aec4b509f232b4650815c86030d1c1dc83830602323a684c4ef114905761a386b51172202c1cb8683032e26142ae828702ba0e1a683c2c30c19341635a89809a070f0c1c0830107712b160218ac4970718c45c14d018f761f043ad87c70f961f142ca87ce99ff14f40dd4cfd84be005267dc38f067e0c9435a84bb19f3042c08d8b5498570cfc61540cf819e041a249c66112f907ae0f5849299ef077c0f486f499eb2abc2b44cf39352299c46c4bcf8aba2f3a577c47915dd33c631a858e99df0f4463445698ad20d4a42bcacd10ad2c265d384f88b2b0f8c11d859493df1a141a380a50d6a0c941408b548b2f1b9436a408f811e07022cac5af09722bb42ca8597161112e61f184b913dd11b60f18572816f0f1435a80a900c202dc2368b549293338c1b1406d929201b2676c11f06c533ae04c81cf02ea00a403b4ce38216046c3e14cd5987622f2667ccdd115125261c7833f12920d8c342810b0236057c00a828117c125261c7833f12920d8a548cb3f0a3925261c78685067e)) (q (ReplayFast.packedGroup 6 0x105c208832916112e9e4cc880b124b1a042cd8924918f0d34144867f15d212cc10f88c68c1b1ad4306850f0da61b5c31a862d031e0022306c067011a04542b9857103ba121c0e0817f0aa214f43068008961b1ad45a4853d0aa2023413189cd0011059604a806d0f7a15740b24223940e237432181030662252c31f863b0e4a27fc15e82228e830e7451e416582ce01b40b28741102228de08b839d06c60d0454847418eda266459f87f70a3a030435a87410a1e1b4c31a862d087e063c36b877f146e04245f683bf03760c0c34647418d6a03042b9874103ba1dfc084834f03160efc0dd82c3148d1d0604681150ae615c437381dd090e20c40e08067148e05fc306c62d139a343c01b8691086d06be08b841882cb2934420410593860dba04ac1650129013602680b48133229c4ee8826812b1f4c3f8809519aa229a04ac8a7161a2b3442a897d0d420d0404c806d022e02540a58741020902663c781fd035e21ea04ac55d159a25f436e88550d4218e41a0846f13020d9c2a88a0b04a209942ce86290c1a1f0c163818b17da0f343468099012a06e25b5c25104ca1f0a59cc25f0ea12c363f884f9114e273c5668c3b10aa1d0445e49258aba27045e789250db9273e4138c3110191b5e08a86d6924b09b44e74301816615e20d7c1af1301059e18084ef02ce22ba13ec53904f9224e2ae81eb118225f44cf86dd0dce05041b782f50a4230b20b3c30109de13b40b384b51a16332c442430182ce01b418087cd1126228449288b10a5314a45344925907213dc65c88a1094e2494410839d10fe1fac3c188ad0d020e8c45583e3144a201c4ae8961109e0cd435783ad0982067c25e496186821ad467c8362927b1a041b183690cf619dc184868f0da124963f588a102022ce44924893860222ba2a9c5e30b36258220cc39d195d0c060b3855302ce01b44498301127a1062558ccdd108124f65618cce883333743ea4301997213dc180893d03da2b0c430888910fa157445283a3114617742af897d18d2267c0f585771472197420c823d0b5d277608088ce927b07b45588836860332e427b8d0b0f8a15743e883a30f9e17741f18301073a12442b8893d0cc511960f1846486031f143e785dd0601224e0b38ccc8e5703fc0768847112500f601e803f06e913e6036883e82cf059c27788af02ce13e427781768e33094439544f982ce13bc64b44db98322602213c981169619d435989b509b5101e018840682cf01b40b384270e3213e2492c8ab074622b238cc4f710fe32e445087191042045c1b4836312e6089c1a1801504be09944038ad711551c6641c87eb115a0e8c2c9c8db115513e64578427924a32e427b84270fde1f8c3f48cdd0fe60ca43f683e30d022dac248855d0ae2143c387860f0dba18e4238868f18321b42238c5cb0b2616aa213c92502ce01b465c84f709f2109c238811719ba0d8c1a0885688e3333c2388cdd105111c61968c3b06e621d444e888711760e8c238817c87471a042f083a2884f13e465c84f713ba109c40f8861111221f419688a50652330c451831b04760a642af805900a628e2213c6bb0332157438c8c19084d1c666608824884f0cb45868373084e2164440831b14762ffc49d8bcf17de09bc0778718884f0cb41b9855d1986165420e84268b2b11f436e441d87a20f3c248841c884f11c42ae8595084e1a3c61445958b2a22ca586c32911062c2619688dd0aba202c5a4850f0dcd2bce61d8840957f0ca441e44f9997213dc27c89dd822e0d8c1a08cac89f320dc41e832909f1249649287f092cf045c657492582ce249408b836d86da0d8a492c8a7104e157461d8acd133222f442a874110191c6638c840e8e831ad44c0874114151a360e783cc82cf01b40b3892509ee32e41ce868d0d261a5441088a1094e21fc41c87eb115a0e8c48f88ab0bba0f8c4ee89671161277619686a3134b2afc57a49678d9e183c619492582ce22ba48ac18f19fd0c262e885cb04320c222ddc5bb0d9d05be1a088f082cf01b40b384f719720e7434686930d2a05bc3f48c3b0fe61fbc1d187ed122a1f8a48fc67315e905be0b7881f0aba26644028cad199e343c35a863512cd05be0b783a30aba247c40c8c3b159a221c28e86b50da232d4367853d13321ffc060862d0022002439b491f99ba247c43a891510d1247e66e8199084e24544148791113a11c248acb0d07c6129c36887118a1e12f2213c55d104605f4566851d0d6a1b4465a86cf1332109a27cc8110ed620b44198831107611c62ee85948747166c5df85d1000e0864552416f82de220c3c4886d112a209445989150b290b763188d0e82df15744128d0d159a147435a89251332202a0b3c7f109f222e403683a302ce05cc0b7891f05ba0db61a084c685bb01b40a589dd020a0db426380c10f860d9c0c580e1037219d416e436d84be0d9a082c8b5107e1e34438835106ce1c44134821b098e2034189894f117a08dc41f878d10e215740cc86b5077e0ee40c483cd01360fb428785db052a04141b689a487db0704369847101290416253810507da12f2388c55d0332005c01781c10a1e267c082c36f06e209bc09f86f10e2204145304a3986de0dc409f884693bb20fc2ae85e3179e267c36e840d06de264e31c897984da173a49fc08d18c9224e5ed836e90a3062c5f6867501c1) (ReplayFast.packedGroup 6 0x3ac296444f86ae0634010806d115a20e43f58c31100e164c31885e10b3616544c88410831b0084036816706ae06342278821073a01d603a88ac889f0d4445686e3122233420c6c0211142129c1ab87eb00da20e43c18167031a20841ce84311156113c403895d115a1a0434e89610bce213c20886af066a1632227c39d115a1a0434e85e7089d063601087eb00da20e42c980210fd601b441c832d11ba201c1ab8631115a1a042cd83a314960634113824f04c626a400a884f03720d3c35a858f0cfe14142aa448d8f9a0ec44b98cfd06d1113e512887e8863244c4564357804222ba166c34f0cfd033e337867913ce0fdc2f689910d96137203dc66f0cf2270436e826d0c7210c201ec4110b9d008601e802119ba1fca01ec03d0042231c0b38cdd059901d63408a3c80cf01d408c867d0cea12b4257810d07b60ffc046800905860efc47188c505ce183c01b89330d790136187851c807b01b401080cf089e0cb44638067096a059c0a5803d10ee270446d826f06ae013403d8bf31a11113e42085230f79043603a867d0cea12b425783db07720ffc1618008819f019c0cc8021096a01b40a58ab1065a00f443b89c104de013403dc32d06a6233c11c80ce809b21d43518aac804301b40268067118e059c01087d9083232b2010c55d0fb61d7c3ef87e500f61edc0f689c110ee25f436e813f02821aac35682f51442233c10780210dde2a344ff8521091a15d203dccad07c212b433a854f15821f6c196844f0da611a40ea8b4b12d50136463806702ce01b40868cad083220443b388151036157442187bb03da267c4be86dd06de0dc435586ad0c7e0c6c137813f02822a7c2ba8521189627fc377807b0099210e20c86b507c22b042a7844f0cf219f433784ad0da62cb410584690c6e20943768607077e074c1e6830715d2334a20cc11f08310436463806702ce01b451b874714d60cb446e8a7d021a07b4467835311b6038c113884309ae212e28788ec90871ad433e84ad095e05f4161888f10861b4c5a489b8908712b42a586cb09962c82086c55d0fa21a04421893b1096135c01a810d0e9d212e35a80a7109616843168bc090871ad433e84ad095e05f442582c30da618d4421417d877205f41df4a7d865a23742ae88f51016089c48089b308221652535c6b5065a0f84560854f095a0f7c369860f08d2113c5354a6d959e2d2c4044a6b91ba29b2227cac10d6a153c369846907c212b4535862d089d29b65678b4b120220242ed85b2946f231c036883d0aba28da535c3e110c601d40dc84ad07b618d431680089277168c49d4a398bda264251bc99911ea1fdc113823b15f220ea49dc34d11e1231e0bb88c70fe1249617a8a9e918f13e40338167159a215463987d303da15743c688710d6a2604287880312fa267c2ba85f90d5a0dc41b7814104e22a7a3e3c09b07991b9e63987d28b2b17842cd868106122c2c3148a4a812b2fdc574406780ce02542ae88f70fd102562ae809482cb312c61686d8812b025403387b702ca28dc3ec416580ce1fa40b281e303ea1652344c6dd0db61ab462545958ebe1f7c3f2855f8dba1b6c31f8b531859059603387e900da1f6c2b9851b0a221d7c3ef887702821b742bb84971895019e04a816700ce05942af85950a4622a22cac51f13ba29a4166455f8aba07b4561899f114a1a042af881f073a1a742f386888abf237446d88f5100a228c1138af882cb019c04a806d106e15740b2417d83a606520b2c06d02ce0594408839d0a3e20f4340869d0bce1b9c4184165933e29b2033c55d00ce1f2c0b2809502ce05f43dd839d0f821d6c3e886810d3a179c3e2855f0b2905f63e587c10f8e1d6c3e8892514fa1f3a033c067199e15740be4741873a1a6a0bec06702ca05f404a42cd91761a043a0882882fb059c59f86e30a3a05f40d78a4d10510a2648887630d3505f6686891111b605f2033c095195a05941668095035e207c19688610efa059c03688a500ce228c46e8805018206e43b28017029621dc4e0813f04de041c49d40678d0206bc40f83a30b3617840338bcb035e207c31c82890c861d940dc88049003045c1ce83628ec70e7441242cd8aba0b323a3c51d0d5e1b64346c6af065a23744d489d50c7608ac11c8aad007a2a1c1d683ab0c1b03442c8442f901603045868750859b02545488165012a059c03682cd035e1d9c40a8ce1104a10bc411855f11822f3c09f85951032103c397868d0fea03040dc860d0ea91a362ed82370c362e1c3a385b28b2b193c24886dd16a607d42b88511189510be0d7859b0746019c21781b9001e21ac1338b2d149510be34086b5118e1d52033c5e10b36244408a83fb00ce259421785c30d96315c0638aea874710441d142cd812a059c0368b09065a1d8c1b9841d03720b3223cc9c1179e29ac36e41b98d6a04241a7818b17da0efc16182bf0d1a06e40dd80910a7a004220ec479179d0b36166841d0b2a33bc53e4595818218343a5441d910221e43ba885914f90b3619685950bbe193c36e8373083a078c0fa8b350c762d4c51c890d02060b323b1c9990ff61d8c400880914fb0cb418d8bff147624ec2af827104de2fbc2e98a7c961301b404a86b5174e03045a48b0d0aa214f45848bfb0e6e17b45f24bfb869e062c643801097cb0f645fd875097ab104419488829613))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4c31a862d165208260c78915037e02241708209039e0eda102c8a7040a00e445787b3145622f2123c68504fe23ba102c0390f66229c56c88550d6a207401c87b3114e03ec50e41f78cbe1aac5a8417782ee14c43a486f30d561b6c36c85610c820ef20f5c50f1a0905ee35d81530d6a154429e8bfb16521e8c31682c314c505de356855b0db505c61fb8171136505d61fb8a3302e30b2426c4163823a246a07ec5e90b46155203ac059108d00e607e8039004222bc03a8170829319ec1b24075804200e40368839029222bc1cf88b11142058c03a417393821b64136898282c70cb435181628293052407ec039004203f424f88ac829300e4010814901fa0e7c1c488ac829300e401080fd029205c6410839f038e0fd44938014829301b401c8839065a03f40108171109e29540a441718d5e20e419688a102c7129c65c88ad0bd21a044d2414980da00e441c88a1029227743e6414980da008401c80fd09ee1ad44508839029206e4060840502c600520a4c4a7073e201c0a486d10d1e27041368877144204bc1138175055605c403283ec8293143c29e8551138a288425e822704820f7c455859d139503f601c88ae813712b460f403f8bca22e201cc0390136008401f8cdd093e22ea04dc177007f00e4010806d007e03f4277839f093e07ac04d8825023e051c338867d166216e41b44147823e0a140a384af029103f607e8039023e00841cc836c82930d9412d8c1681fb209c01fc039004201b40b9849f107a0cb40a4817b03da270401f88770aba25f409f86ab0d5a23d4467820f01fa10c467782a7119505ee24f87d0829313bc08c83e10a9e05ec2578a97029207dc0dd417b873e13bc08c83e10a9e25b40bc86790cfa19bc257804300ca251c47e838104ee0a8c11282b1058a268428e409b873e13bc03885f3145a10d41f8809a82e705cc27c832d00720dcc438855d10ee050437381ed138225f436e85130aee1aac4924173807213e41968373113221c4276888502f621dc0a0855d02e505ee01c84b50d76342c1548119084e241a064c7050dea18142b44039819200e466740c9804200e4064817b00720324010820513822f3c4d5826d081a18e46228d0c840b01b4579417b98760e7c41481c707ea249c3f040c999aa00e6123817b007200841cf806d019207f61c488a483d7104c3fe40c9840a207c44488610efa13dc43e855d10ee04bc0a080c90f9605ce0f689c112fa1b740f586ab05ea340a064c4f71972081440f88a50652228c0b98cad09ee1aec00680c882e720141208a20819306e40b987648137128c04d80c912e21ea20b1c1150c46058c0b9417b807200841cf817b038e249c1fa81fd15861d3a0fec39f124e071c1fa83d9022e07f452184f700e217cc12d892a87eb046c5fa41fd873e249c0e38117187a290c39b822704a6096c39e8ad70e9505ee5618247004200e41cf806d08060e24412802100720e7c1c487d1195a008401c839f07121054123806d02f601c42f98a2d086a11840fe84a282f705ec208841c82f7104435d89c104da0fd40a981b90aba1b7431c8c4502f61d42201c4f71972100c21788250bd2225a217c55d1032209424885e90d020ca441183e30bb215c428786d30c1e1b7431c8470880732b465c84f70aba107420187d10bd211e220ec41d0aba270436e826d0c723114441844f1165107643b81410aba1074196837319de2f542af81f50c9d100e65c83f50372100a202c5ef0c62095c58684050b8d100e35d815310ee04bc2ae8cb909ee270436e826d0c723114217875102e704540b943f595a2157436e8639188a202a01cc039114d0d5e2ce86290b8100e601c802101330e642c94039904e091c01080990fa621dc0a08357101a00842ae878d10e2091c03689c10db61b7456686ab0d5a0bd442a8a9f0072143c2b8435786ae22e42f285eb116a113c44240398aea1aec1fa815303721f0c0328255022a023401c8cf1080511b62b0846c8c47019412a893e8b2f089c5104205873224bc49387651a2208122c9c92f19c60da41b183451779163608b8973177a0da20b9c25500ca023401c800302e624fa1fac0710d76054c0dc87c304aa02344e68a0b0dae063c08a83f5007115d6318859714161ac4620417382e6251c201831f13ad10c623e847b0db90d5e2ae84791171091e010806d09f2091c40883570861091e27c8021073e01b441b82470fee15d456187bd0b1a20ec1208ad7106217cc34e8681107916361cf8b310bde1dcc55f807112a207f60fe8aa3021231fa2bac83709ee32e44188abf1076113e1208ad6848f01b441b824715861ef2123c06d004213e412386bb089e05ec3bf800d0861155613d85d082f70e7c03281150c4605240bd444f80da06e4218cb0f0a39106612b8c7a848f20dc2ae88f70f7a091c65684f719722afc35d815303721dfc0328115011a273401c883d148e100c31a870e848f157447b87bd04aa091c3bf81b919590d5e1cc8341125e0d8c645810b0efd059e3de816712e6063612482590efd059e3de8973176500860c68021089e208408f87eb00da20e40b38357073a10644278555100e0c4c1ce8431115608dc543812f13ee05ea2aac96306d223ec67e444f831a12d401087eb0f022194446844f1162148e3518521949a261c282ca690db217ec22f850113fe) (q (ReplayFast.packedGroup 6 0x544288851b156610c4231c82d0272021a21ac3410d060e446008b17086a00cc5db846306360544097838704da086414a85db1841118e3db87d7021e323a217c095084e021413b85110a3607cc0718c0116ba10bc3578b61003910be2188c010a22146c28f850f0a3a1ad41a086d306ce183c231846506e204dc04383d5085d11963308665003a10be3fd846f085d118e3fb87bd12c60b9412f83e70efd0c061808156889f125c2bc443587a60e6c0e38b17056600cc5da43d3838e0e6c521836304b2094c1a2873c86ef1abc36d855b02f60f4c00e42d58af2057416a41658862059216acb5d098a288c5ab83cf00390ae65ed8b84856f1b4435a8c2285670cfc1c68956810b02143e9851f012a03d43c6887103e6288c0ab815d08da15e40bd86d90166312a042c0950dca2264438878d056e203403ec319033207cc0ae817b010a143c36881bf0daa1a8442a860f00fa0072042c1f302f6057418c846d0af2125c0b2801d0d42197c35584ab0d9e12fc39f860f01f21c0437b808505660b5215bcad506ee282a03ec2d905a601f405682b9056e2ddc0ab442f879e16c443444278006208404a82770a2220840f988150ece157425384e112fa15dc36e81390d5618fc54f441d8fb217cc41088250d0210343e4440b8aba20821f0c25707c10fee001827710410b2e1a384b301b62fa45328c49059509de0f988ec843f092412c87a2812b00e43d680030f361014205851f0f2a087c04a8796843f10bc21340958072000c3cd87ad080a102c28f87950a1e1d5c3d087a704ee2d9c090804d0f5e02543d287b10d02168c2f3840d1616172c35886030da5025618d8491109a18fc31d8b0308ca243a026c34316961efc128859f07221e743d8868114962a943178ac9165219fc2ae80950a1609b410f83bf009909de146803900061e6c3d684050816147c3ca85110a36143c60083fb0f5e1ec413b87a50bce103421a87af0bb630043d8840d0bce1a0414683090ce619ec36886d306c6183c20e42778bb60c6c14687ad0eae1e8435d8491160e1e6413b801f03ba193c32c85611896016414c443586ce19ec1a18bbe885f071c5b3440b8816104e0718a608817000c20280390f5a1e6c209840b0f2e109e1cd8b9288171ebc3d8840b06ce19ec1a0851d0d5e1a042ed84b90db21e9431c85e7081a172a205cc010f621a043d7828d084e183c30d879912c6097c3d1834506c610bc3d2840d0bce0c2433986cf0da61a4c231892b081601cc061842c885f176c25c442798021ec43d785db084e258c12f87a3068a0d8c206841d001632b220ec681051a1a4420e400b8d6a002c36786d1196a0b7c31685070021109e3d7879915ae1e942ed828d0f621a042f3840d083b039418444138006101401c879b0826302c3cb44138006101401c87ad0f360fee20983670cf619c41a283430f461ec42f085c307f626dc3d24413851a099412887a3068a0d8c1c887b10b2a10362068bce880b00e43d944038c5e1b4a1fac6fd0e890f862f7863113910d5e00e805f0d561ba437d42058bde0d5a0dfc6b50da1007636c801d0db5000e0df8205000600e43d588a111521a8c44488610efa29342ad86d9130e29a42fd845f13fe2ccc113860f0c2e229452588a2877b14a43e643b7809e055a1b6ccb106aa14545b741bf8006081401c836d037e00e41b680fb0dc622c41db87eb077a233c41c43bd918622b21dbcb3b115622b44dd83738b7e261a1b6c7ad067b30ec3da4003800600e4102833d0f561f2c0798359076e0dcc1b688a4876f1f2c0798805140e0dce3f48373119e20da1b9c26b11490db6113823b12a90cf60cc8003114200e43d581f3111221843be86bb0aba2aec0bbc2a702ee15ca188c65d0d5a16bc2d686190e11000e01c80030f5a081418887cd13ba20e44dd8227115a09ac3f582330476201c57c88aa8623066435d80fb1596199c4cf8c9913850bde31682c305d10a162f9877883eb14f464e41e38d6a0b240608683068e29ec1dd818f10b9000e00181bf81f6124c1aa41ab8c7e0bda0bdc51b091615e2043cc4b02ca1a24188856f0cad00762b08c4a800700e400680390eae1e843d380030f2a27ec0f6851f03520d641aa801d0cc2199c1988333133e1b6426186f70ab618ec22e873e800700e400186b5050a0b243d7808702f6163c13b82a30c5a038c0d58b29067a0d62043c7af0eae1e843cb8a770636236c1ac835317fe040c07783310b4a270a001c03900060036566879e800700e4102800315861e52001c7990eae1e843d38003143a0d541ac83310666270c11f86f71965000e3cc86bb01c6078c113823304821e5c3d785ef001a000c2a8853d06ae2ca2001c6b50da62d2c3178b29031e21ac48a81bf0f4600c404380030b8619ec43d41e382061d5c3d087a706da078c0fa835312962bdc4e1436d8d6a0ea43ab87a111ea156c1a986610cce0cc44a586d90e4a0db4369860f063218ec31f82bd05a50db63d087a70a1e154429e8579097a2ca422985f913fd0cf627f836d0a360dcc188831d03ba1d5c3d087a702ca158419e437389fe1e843d384a509820f8c2d480d30e161cbc2078bce86db129425f42c98aa218d436942a38d6a1aec0a986d30c6a18b4594818f037a0234170886f0f450a1635a86bb02a62d2458685510a7a2fec3d142778d6a) (ReplayFast.packedGroup 6 0x5ec476850f01f203a40ab801b08c6007404386ab0ac21ba432786fb00bd03e6307861b0da6208c33988f881d300e425a8003002e1e6c0f980e9092e102c2bb40e9807212d400180170f3603e407481f318760534414809d010a23b4287817b02ba206c40a8767003a021c35585611606193c37b8819045e10744114085802e12d40018cf50242005c25a80030fea053401c879b187620a404e87d915861eec0f9881b102a1d9c35a82c9010a143c288851b0b1e0f84307862d10462b840c784a502ae130400d83e30b52269c1ab4121802e12d400187f5029a00e43cd8c3b105202743ec88150ece038c07480f90242147435781310a1e12dc1f08823173a0912098c1f3089e0dda090c017096a000c01c8c3b10522b0c3dd86b505920484287858f0c5a08245704121896a000c00b803904ee1e6a04ec017096a000c61d882900721e6c0a6828d03e6206c40a876719c22aac4128bab07f61a0428785110a36103467a833b0b1e1f243078823045a176c06989a71606021c37b804d81d204c40a84017829a089c090804d013a00e41b3834106562d6c1b4838d03e61e344388bad107e215400b86af042e2e6c1b8836f075a057410781330791048609b80e3029a013404e812103e61e3443888990fe21f4c39c820d125e0e3441f80850a22146c0a881570266006c37789ff0d561cea09bc217013904860a6804d013a00e43c6828d044e2d6c07181f1084e144428d812110e22154357801c82430534026809d0072089c61d88bd051a2d6c07181eb084d0276202804d850e01341c8839b013a0cf43ed409d809a07cc1438391029a089c04e851d0d5e085c0908367065633145ae8b9b150e2a6c1878adb0db20cec0ae813304de0a3c0ab8b61026e15e425b85ff030d04de3788a9f0e2a2b9a090c04d050e027428e86af03e60e440a680e302420c3c1478156824307c43b5882d05aa144428d801c813b0274026814d044e0d041b380e303e204dc0268287029a089c1a0836701c607c404e86b503e60e443b682d50a3e2e644f281570f7a059c34986911062012c0878121018224e204ec04d050e0e4461d83b6809b32b401c828707361e5c61d87b515861e543d8814d044e12d41a0836716ce04840a98799046e1ebc5258629013a013204ac0950fa90a1e656814d044e2f9a103c80d040e1f4a0a6c4b518760aac25a807d18760c5c3f98039029a000c14387b5192a085c3ea4317896a01f461d831710ad108e12687e0862f12d403e814d00060a1c61d80390f6a07cc44e88750f220d0421a851f0a22146c3ea842306c6038c0f88151062e04bc4208683014910d625a807d187600e413b87b488470d042118360884f07c416a42ab829a000c03e828707220aac1dbc841067b15745424317862e0cee07c83b6862f2e1421a866106720cdc36c86ef0c790aae03e803906790a1e61d8828840f030439c414d80fa335204ac1210fc101f601c8095084e01f4232814d0332081c14382ab06320c5c41c839b067628a4427433b8d6a0d0465783611a26096c06b88ab077e186c15882d285570c5c41c839b0332201c4ab825307a60cac1a2812b004e0dbc13688ad0bd20aaa18bc26b11590c0619f86b517f20cec1dc4287850e2aa441c42878fd603d40f381990602279443f8199059e0e4419f86830d76300458b80330256003c06a80d904d223cc1c385ed060e0a1c469859b02de19fc364801e86030e4419f86830fd60d846008b63006604ac06a838704da32fc2ed8294829b119403e84270f9a05340fbc1c7073630f455c414d80fa109c232809500720c0418b888d10ca1fac1898839088e07bc0f0814d0d7622b422d863f0db207dc36e445b90721fac3c08865111a1c1422d88ab0bb611b65c082b888b720e448e859488071544201444790ca22345eb8055009e2e142238661131d111e3c08865111a2e1415c899f0ace1c1218bc7cd0d060cfc1c88c01162e25cc1d8821912150c063f5880706020e4441c88ad197e2194446831703de0784571887f0aa622ac2ed8ca5052a0a645c2827110a5053607c80e9029a211c1ba4317915a1e04432888d15c621fc2a988ab0bb6329414a8299062e09c41378055143e2e5c5c280e90e0a19944cf86ef0aca111c2d7845b13fd119603e88ae8603257424642178a3e03d4042c1f3060101f60428095084e01f410b433b9802035c19d407d83e601f407a851f06030c0416a407d995a01f40718ab300fa038c16781f302ae059c231c55d0ba5059e0f980e302a204bc0bd815d16ba0d0416a8463038e0e6c0b38683070e09fc5d244638d6a143c369860f025e10c423183410d6a1a0c1c88b17070e027c019821904d22d54314862f10d6004216ac1f305a904de0f98151026e05ec0ae843116ba1ad416a850f0da6183c5a68086886b10c45c282b90cc228ba03ec07d085f124c50b407d83e60c645ae8431195e0e6c1a0836718021ad4167882d0f7a1f6c03e883d0d161a4442586d30c1e082c217883b0bb616d2217c71910d6328a19dc68307222c5c04f803304362d5210bc095086a10ba0c3c5110a36147c07180f901d212dc6008b61160627fc37787170676061c10b443583e6125c617442f812a109c04282770a22146c21784350d5e10c454e86d913be18ec59e44358a1e147435a86d30c1e147c0f9843516ba))) (q (q (ReplayFast.packedGroup 6 0x27fc0d78cf30a3a0d5c41d88cf14ce28821abc681072e027c00a81ff06ae02ac42f83b50d721adc0de809116410d5e434878514e906be1ab81ae86771a0419d41af907606bc434808686af0e5c0e7882309061f3a19ec31b0d461a0436c89870c72183c30b864b0f5e0cee2f0859b16d2292a0d7c823035e1f3a18bc3530c262dba17ec3df09850be61e788690bb631f2012c02511750ab62978a60804b00943f7419786b208e41b640258d4600940cb82ad072e1e2444a886d104a1ec407d815b137618ec11c8b8f06d90b5602a805b0e05065e3518391107a23940cb42ab8a6e151c5fd86b70021065e43688950d462f344c388b30c3a187c40586c10a2a065c043c0870a39065e3e88197174a11ba012c8bb0fde009415582ad8d4620f43c4889510da2094196815b130e18ec30e86c10a2a28841aa8a6713fd0aae35188e5179a22cc13b828783a2202a13bc26106d21efc5d241cb86822c4a012c0250fdd05e65e9852501f6268c1f28178821307bc02b8154804b009434180150f12225443688bb0d462394084882501f62cec4598061110627f45e982390a4a05e6309836c82132c5c6008ba504a20934459894f1015018627885ed0d3900963f788bb19b6169c0e58683013e005435187b1112a21b441284f50a521f440ff810902f205fc0a184a703a2202c012851d065e26a43608b8f0c2608ac33485150b3100960ff80c100c21d4435c86b7004a002408ac54703810426071811502121d44503880b0182236428e41cb802a09dc0e58cda84ef01dc3d84245988e31ba117c2830502222c134802902fd085e35786d9075a1b6c32d8185038a12542448c4a841f01ac0bf4209863228320fbc07104fe17ac1568685060a2e5433d83dd0706311c17e813682630cfc0fb868504fe027c1c1838703ae050c0988305061602a406a8885177a17ac21541f79172220c27a828483d7072c342809f039e22140f581cf0d0a0cfc09b8365050613245b541eb839e042c5b58b14839f13d448941cb91722ee444141878d6a05bc0be850b077d059e27a849b0fba221a0aec25f049a1f0a09bc4f3111605e40bf8145158904c633985a319162d5203bc417002a01dc208813118ee1a0c27a8b3082630cfc09888b90d0a09fc1c38143177a12ec5f38c0d19c504c634184f50ef232443ee85d7116622ec35181370262089c5d74077882e0cfc00a807702ce05ec45c8685030e32bc1b28b6b02862f840ae8384830f166c342833f0216338c5b5828117ce324a0bdc68309ea1f7448988ba82cf01dc00a814d0fe222d419f8121101a08dc24187d30bba0f8c44c878d10e2129c2d986250bba0f8c2d78aed097a03fc07685170d4d053634184f50fba22dc0a68c0082bb33ac14183ca829b038c4f8407780ee057445c86850d46105c19f814d06ca2dac0a18be1070a33ac14183cb12ce14a43e9415d802a13d448986a3026e2ebc12882650a521d443e8814303fe05e209bc11711ca1f4203bc6a3002a04dc45a894f082e239403b850f0d81053608b88e50fa504de00a84f516322c5c11385d7185604c429487ce82630f8c540412192ba252203bc7d3101a07fc08b840904be09343a987c300ee297207cc4830fa5036613f85e90d0632441758c45133a0374496890a81ab17a464882eb10b5007e3da86830fba13c43d286df094e240c3d78b1507c60cfc4bf88d3013e12d414185c90172035447983cb039e1c4400f40d5896a30045b3803301aa04aa05cc16f17ce32bc06c803307b502164b7889b00d6080c0bf407d8d0a282200ac017002a1fac25a8003104200e404288b100fa089c457839b03ee2c5c5218be706c220e428e8345025622b42f48713188d021600b80150fd612d40018821077a07dc457401b83de1c1200ac017115e005c00d8015046e22ac25a80031042089c58b8839051a021445888ad0d02292c2f0859b0c5218bc4e280b90a3a1abc074c30f0dfe1b6205cc6b3068205bc105850b0b9a2fe41df83070c91021600b89870c1e292c4564015802e12d400188210036089c58b883900721eb400a8a3f0139005600b80151162201c25a80031042006c1138b17107200e43d6828d10ca223407180b90d6a02142098adf197e143c2c78b490c1e22ac11e822d0bb6038632a863f143d02e600b84b50006208400d8227162e20e401c87ad013b28a428e40858332054c1d84015802e201c25a80031042006c11387830d460ef40cc8bb1010a0ec400a808d14d21afc287860f0e1a070417682ef05f2072a042c017077a06643518807096a000c410801b044e2c5c41c8865111a0304042851c803712d400b807d11621a8c34c801a810f0cd402f401b802e12d403e88b1003614741de81990d46000c4108865111a02741d88c01010d027600b8807096a01f4458801b0a3a0ef40cc86a300062084432888d049a2c5c043c839010b0cd453486bf0a4a145402fcb91150d006e00b84b500fa22c4351869900350076128898a803712d4001801710420d0401c807d11620ef40cc880701820ec41b3825f002a0074287801a803b062c05c83e701c2024433a84b117f5006e00b8807002e12d403e88b1077a0304001882103320ec423788ab0d46185c35e4017896a000c00b8827007212d400180170f3607cc40d88150ece30ec414814d044e02743ec808502ba) (ReplayFast.packedGroup 6 0x1ec43a0839d0ce20d844ae892716710a4627886df044219dc335880115fa1a5a144c56d00bb08dc18985db0c360c5416c82990cb6020422b805d07ea126211ec6df0d6a0ddc36886cf196a14d4007836d0682085c3168b2900220e740be82df17cd085e31b86070009003e16786370c0e013c002c341077e05f4002800f01ae3202027cbab104a1a0434b401f802a009436f84b5042e007c0a68882803f085c027801f1676220210bc015004a013c00f86df042e08f456c851c847b0ddc16e8bbb126e1ee210bc9fd177608cc475854915b20ada027c01f002a0094027809d8dbe12d40a68883096a1b7c0a68bbb0fa215241108b4b0daa1acc3178994809f085c40c831b1102330c00f8015004a1b7c02788311702027418d877510b221e42b686b506ee1b4436787c50a1e183c0f380f50cb606a40578457057232ea027c8810eee1dd442c88791986007c0a58015004a1b7c34188d3072217d42538023009e015405c851d0d5e277c5ce86db17ba159c57784e281730cfc4bf8caf0172172459242179986007c0128015042e009411e80150dbe2eec3e78549037e0272126c5450c6a1b5211ec3e300b60c6c5ac8ca50842107c1e882910479085e02d8cc3042e208c41d8683046b0e440114217998608d410b831b00b61b7c5dd87bd0a92088436a86b10d6610fc14c8635046e1fda11ac6df19c2016c5dd87bb0a920a6411b8a050fe9085e66181af87221a0c02d802386362c9a00fc015004a1b7c25a801f004605340d78087002a1b7c41e832d11ba202c16e8746835f12d400a86df0f6205361ab891080471b7c0a6808719b2053466186df010e13d4011832d11b6237440488771442233c09780e3020223ac2a481ff0ea608d46554023907608ec011414d99861b7c3d287af14ee008e4d4851d07c60934619401f804a12d400f814d07461ec4441883d002a13d436f831b0f122254436882505120e74338866b0d3e20043e881af0a3a1abc19a830f150e0eb436d826f027e140c0118b131015008e35786d90c76177c10b80230c42232a0d7c5bb17cd053600f8015004a1b7c661814d035e1a044f0881110460ab440c436d8fea0ea41b643778a9206fa156c81b0ece205400a86df045a147415682370fea0db668786350c5a0adc29a8ae0855b27e4126c60f1a1d06be2fa876312a5053666180150eae1e843d387a50f3a1ebc0a6822d0f3d053636f86b50d9e1b4465a8535165228943168798803f005401286df0d761a0c043879b07220cfc3d8801f164a300204ac47b1499021e34189e2809704ec02d8313130e0a5c08486270c2a09c453a88c0804b009404387f3009602540a685e10b3603ec4dd82270499053659d88b682672df45bc40e1894e137c22c8563055902560438015004a1fcc0258829029a21043408095116e17842cd80cd8276285c27189f51385025618d88750f22176c5c080e1012a1474357833517360c3c54383ad0db609bc0998ab6812b03843ea831b0bb6034c5c0889d10ea1e441a081af0c32186c4078153012a0d9c113825f052a0a643f0826f00aa03345c288470dde267c2b289fe812b1f54087809485230c6c2ed8b8100b60f8c210864d092a270c5c241af8faa0c6c2ed8b81113a21d434086550cb618e40d7880f02a608f444385e70b6a089c51f8bb1012908f62ed83e3092a16ac3328b84835f1a0411b860902cd038618d85db01a62e0444e88750f22079c07a80e10c3206bc33086ad06e20dbc4ff813304de1bba0d7c89d10ea1e4436c86db0c7e04ec50b8567191903862ed8b81113a21d45b680e082cf176c18d82370412186c31c85b4829b0c6c34084b50722018424d888719861842025c0870fe600943da814d002a0c6c340804b116e073c2f0859b072e210451089c1044e09b41488afe809713d418d823b11b628ec1ac88410096038c080839702fe07fc3ea414d802a021c44e88750f221fcc012868110520e740e7849b02ce22dc661814d108206bc28e822d866a1abc18d80d3061e2a6c54383ab075a1b6436d826f15ba140c068822d0c32186c37c422d93f2196c11e849509122d920d7c39d06822894407892706c60d8408d8422810f1a8c01281af010e1d7c3ef87e5045a1f640b086c10a4a1454309898713fe183c52582271665093661c85c2845b05844c3860f0c3e292c13087d6818b0eac1098272810f1a8c56d81af0d46009404380fb02b618ec6588acb13762e3c4c385150666089c11d860f14960be43c28444810f06bc0438024809b0c6c2ed865b16da031435186d90c7e1af428a8b8f0c7600542b6804d0e7e1c2c4ff87210e8608b45bd8498845b176c0628b6d0dde04cc19c8370809b1a8c18d85db0db218fc31d89f90cb608b424484950d7a14544ff890d0dde078402640878d46239418d86d903a22e3c30989870d8218e4325860f0c2e145419d8869104620244ff824d1076021c3e788690f0a03046338a3f044e097c14a82990e9609bc02780cd0ddd093658b8c0104be093461040618d02244c030835785d60ca20d7c6a315b6009400a81af0f2e0d5c4c3860f10e6292c0e78227072e28843ed4357802a1f641ce81cf02c106be01281af06790aae0c582ab037506be18d86a3002a1b6452681d111ca2e3c4c386c10c2618e431f860f0c2e192c287851506761e143e788691012)) (q (ReplayFast.packedGroup 6 0x338c225821d1686061a14ec0090fe20adc413428b80121eca142cb2d0da503be077833306a906561a386b517f20e3c25d83b9124e25bc5f3811b043611240ca80a3028a2a3c225424d8a1a1b4a047c2c5058e2c443e1808f1569017e004805f11790916467883e80bf002402f8987053a091445c4247916a22e431c8246848b17942cd89c6832f2c042548b3c822b03043c78c9b07722fb415f82c30f8607e455a808d022904c60e8880c81f30e6400a80770261017e02f80091179017e02680090fe200240ad847d10e21e34351861314d22e3c0cb8515020603bc4ff8aaf062d013600488bd00121fc402f804d0d46239418d814b0012209c45c87d30b361b640e8880d04c22d6c4c387390c1e193432587bf171617141d2888507be1a1414089d0809b0024438878d113222d414e804c80bf091400487b30012209c44c88710d4623940e88b8f130e29a43e9802501f2145408b8b8d00be20fa122c00902f30a744c3414d8382033604687c2804b209c4068855040e11ba004c009004a17bc00a84b5019a1b7c1228c55049a05e41568417029a0ed20bcc1490dbe0b7c0bc8824849b1b7c1c187b102f3105c0a640cd82f20054004824d029622ec06c88410e5203320bcc24d019a03ec0048179119e20f413bc2af130d05e6066824d0296002400a828501b2220c44a878910da05e2066c009002a00941268277073620942cd8681096a0a2c1d185ef019909de25a806111762094294827710160ec630f812a874720f4408839b00c10a2e0a58683072a036445d882514321a8c12d8c6a849b00940048015096a0a2c3da824d11750a2e25a8015001200942f7828b00c2166c1cf81d1130e1e6430789ec851717bc3d884f5073e07444c38b311016183c20c424d873e0182122c39f12a5052636f839b063a0a2a034c5ef0736096c6378245029201a2012c24d1166093400a80250dbe002465b8bc710460e7c1ca87af070f1ca441d424d849a00940048015070e0e8c156c01500120ec41c186df055a13c43ac83b58e5220f21d8c6df09ea0e7c4b4838911050e0e36f87b107061e921d1c6df050a021c06c8882870f0e1c00a800907460ec420b80150dbe002420883b5076e13d41cf869b0cd608821dbc7b10d0217a448f8220876b0ed427a839f07121f4408089f0876b12d43ca89fb13e10ec63ce883d073e17a44a943a38dbe021c06c87b1070f03ec4f8424d802a0094004824d05bf1b7c16f8819104a0e0e278875885bf1b7c1cd8cb7063a220a126c015001209340a586df05be209406c881102760e0c1bb87bb06af079c07a815085bf0f8c00a86df001232dc2ec82df107a04ec1ab8383950e14721abc6df073632dc5f88be710160bae1138ad685bf32dc1cd82b31016186c331424d8dbe093417582df196e1ec444189e10ce2255c0ea8ad7044e27c40718c84863b17cc49042df873e0b7a175c6df0be625a449082df87361e6a15cc7a513c22062156c729106109363cd882509ea0e7c1c44025804a002400a824d10460ab40a580fb11660364467883a855b002400a87af09ea0e7c148c389116509360048015049a052c5e6882911760364144c729108103661ca80d8836b16ac32a865307d20c740da428589e20a1200dc1e100350936004824d073e2f343da424d801200545e687b509ea08f61c488ba83ab202c0ea8798804b0094004839b002a08f428e824d116e14a4459868107120bac35480fd18ce0f4a126c51d0012005412688bb01aa28a4420424d8a3a1abc50a423d97e208f445b81d1101108f61cd8bcd192a22ec3ea80d503ce03d45538840804b0024012801483ab13d41c44025873600941c48cda8257261c45d402589ea1ed4007cbcd0f5d002600484b5002a009400786df025613c43ac87ee82571b7c0a687ee809f18a40ea401f92221fba007c009002a009400f804f0fb21b7c56c89bb0a3a003c480404f802a009436f8009009e147400f812b002206de51487da82571b7c3f684f105d61f8c1f18cd70fde1a0409587b70a92088436a86730d62183c58586950cc504ae07a8928809f1ad41bb800f0d9e1b4465a8535042d007e0048015004a1b7c3cb80870fb613d43f6801f0fb21fbc3ac87e3009e1f5c4ee87b70a92297c368824d1711013e52c8ad6803f002400a80250dbe13d43a086810fdd003e35a8d0f049a18b4368853503a9002600a80250dbe007c2788759001227ac36f86d10d9e32d429a86291329002600a801f004a1b7c27887590012003c148851c801f00540128009047a1b7c00f84f10eb2005436f837706a2119c61a87d08013009400a86df003e13c43ac823d029632f420b84b50012147400a86df09e21d6420b804f1166003c00886af06361e24436883d066a27544d083ad061e2a1c5c080d304261832008c68307221f72007c0150ada08dc18986af0c362b6c3c486d90c7e1b6c16c8b2b0532196c22b866505aa07141d640098dbe1ad41bb86d10d9e32d429a800f06da0d0410b862d002200240be812b036d08f601280150dbe007c2788759047a27a42f68a270d061ec41ce8825107a0cb446e880b0c62165c63d423d804a005436f801f09e21d6420b823d0a3a0a24148c15f11650a2636f84f10eb2105c02788b305220ab414487d0847b1b7c1bb823d11661f4411d8c1a856f08cc60d42ad9016) (ReplayFast.packedGroup 6 0x1ce408785a302da05bc31b84410965022e0e081bb0116025c5f48636812700bc02f86b501ea2eec44280930aa6178c61c8164812700bc0f3831b01e22eec07a8151027204d4253889910e21e3400a856d00be22d453084590bb6034c28781530a2e1b4c31f83bb0c1e06d2047c02f0012017c35a80ad0d0a226400a833f0636052c25a8bf90772024c06d809705621f4c1c5867f03ce03d4136859b02a222d409c8bbb0356023a056c009117102663e9880d040e2e8a04bc0df0a75024e5fc80db14ca0cfc35a83b90d0a2fb464d8739022a0b2a047c02f01ea176c18d80d3094e2d0422c81970082137a03fc16b192101de48181cf0dc501ae06a86e3196d00be03f802f00d600243d987d30fe20e0c07c882680d700bc03f806b00be002400a883f0f661f4c0ff854900ee023c406832d0d6a28841aa824101c622d448a824c805f024c017807f00be002400a88550f661f4c19a86af03fe152436c8099022e1d72017c07f00d6005402f800901261ecc3e981ff0a9200bc4e7808f83720304588814c805f15240ff86b50682293c08b802f07721b4c48a8367022a023c10d8a56812701ac004883e805f1ad41a081170da607041b381bb005e0b940c487c707d9020619a86af018a0c3a03fc07f00d6002441f88550f1a21c444c83350d5e024c1878a8707560eb44ef86d904260344300818504e61c6c38e87230dd61c2c67b82bb0102149c07f81a8812701fc42a86af001201ac41f8335113221c43c6831b13aa0c3c54383ab075a1b641378add01a218040c2809301fe06740cd88470dee000439f8727091e0aec05a8621051e0c52049c00900d620fc03f88550d5e1b6404c8335075a06041d5860105622a1c068830f13aa1ecc1e3805f002a025c049409980121a3441340978bb6025a049c8b9033222d42cd8099101a098431885c505da0ba405d809281331abc36c86390db6155c56e812f04da0a3444c88710f1e1e341678323061a222c0ed80a90156211c53a815307d6131204bc07f10aa1abc36c800900d620fc19a83ab0c020eb454380d1061e09bc4ea889910e21e3400a856d045a017415d872513e61bba03fc06b001220fc4ee800900d620fc41380770f6601fc40681870012005402f8199021622d42ed831b01a60d04438878d08621ad404b80e301da03fc1b38227052a0a641378847016202cc05686ef0cb6183c30c86d313fe143c35681a70a061b6a04bc009002a017c0cc810b116a176c082831b01320d0435a809703d2040428786d30c1e196c05980af0532068c1138181147e040c1df4101815606940d4818100f202bc05683bf0cb60a6415f860f044e0c9c17740978bb621c43c68153020101fe004806b107e017c4138077020a0c6c03f8097030f077c0c38567028207220c3c1c50386230203fc3410d6a07a403f818701c60d9c113831505a2183c15886d3077e143c0c081a6830f1ad40d481a30a1e060436983bf0c1e2d1a04bc8710f1a20fc21887050e561e344388153059e22e441f80970bae176c45a84a705fa05962cd89650b8614344358b6a812f2e1c04b41058c7e09c4082409790e21e3421883a9012e1c9c0be81650d1105f621c862101060af416b41658ac605920a9c5170a4e0592085c3410d6a280c5a4810b19c614d4160817c820321c43c681010db61a2432e83e90c3216aa080c8710f1a158c08041038582338a080c16507d2129c26140778fe21ecc04c882680d70a2c03b806b020203e6077800910aa1e3443886af065e23644d486db07560eb4081821101f1040600487d30906209a052c5e5020101ae14580a500ee017c004806b002904de10780a88237038c48a406b8d6a1aec3e9848303fe15244138153101a065407181c10376062c45c878f07261a1413f8c0705f604dc03580bb110a1dc415282eb1169029605280770516002442a87f10f1a21c43e986af0906209c4d4832f045608e41d686db01de03e60e28ab6814b01dc145805f0012005408d86b507521aec3f8878d10e222643e985db0906152445a88271696054c201880d156a13fc111407785160024052807710aa03e4399882680ef029400488550fe21ccc14580150ada0024413838f067e01dc0c381eb00ba22d20b6c5a102d900ee23b803a85f70d1c17d42df8d0a0b7a1a4c24f170505b6226816c81731a1405c41f7872607da16ac349192500ee01d82d4810b0e4c04241478732051a1ddc3d50d4d0ede3428b2e85f70c9417d43a38d0233a2067c4eb019d0e0e1cc858c862f0d3c42842df869225fa020c04115dd0b1e088898c816f0e3c05b42b78d6a0eea0d8c5ed03610abe29e8ca8855b167c4ed4045808a2a8207ec68101f909f62a0827c853b105c66b424788d6101a08dc0a50236017a10ec5e30821046e00a800905161ad41b586bb10e21e343f887d30a92120c4138153023620320a9c78f02a6217c588875282370c6c0778233140e2374321829502060cc42d241018b36257a052c28b023600241c98593104e04040ca880d1172237c3c78393068e09fc34280a505f6050c41a419586b20d5412082471385061e4068187104d046e02f800902360d1c35a87f1101a061c413810106b20d54113899b0cce2d2431888b90a1e166c5b984c2830f0e3c090411b8332002414e84bb023606541e1838f124e2f9c16783470f1e)))) (q (q (ReplayFast.packedGroup 6 0xc601c811f179a22f42a088e709ae137433e83df00560074406402b82ba0d9a00ec5db046e186c2d9400d873a1eac006839d00ee1eb402e87b507360e4405787b10d0217842ca859b1222012400e817108210076043835f06ba00744a185c30c5e1b1c3bd867e801b0e743d7839d00ba1ed400680770f5a02bc04d839b0f2e1ec434080ab0f32258c01584d709b2152c5948be90c5a0cac1a2834106b61e8c3cf80310d5e0eac15882ec805719f4257802b06cd02ae2ed82370c3602ac5e885b2815f0e743d886810d261a5427587a50822157432786dd03da18e43ca85cb0a9e19cc368400d873a01dc3d6805d0f6a0e6c3cb808706ba1ec434085a301561e640068675095a133447f86d2801b23c400640ab8bb60c6c11b80ad04120a543d280978c7201fe1368ae880ef0e7402e87b509ce01b636f85410da21b5433a8ac908d2135202ec39d073600843cb402b84be1e8a010c33d0f61003e00a800f0042229c3c7811f007215b4274802b117a01fc2a087d311ce135c33e8c6306ca04843f88b6b101a22d418985db015a0172016c50f14d100ae00780150042229c08f86a3005a20fc01c84e90f1e2f3445a8a3116d612bc47384d90a1e0fdc2de86d9132e18e41b788b904da00f2010c00f00da0084015803909de047c05587930fe6318c0578096805700e408f86bb09de00ac03b87ef015f2cc412d8c84805700ac277811f093e1e2c631809789ae025c0bf858113c225a43388146812f01c40328c5c8057047c27787ef0d0200aa010c00f00da0a3404b802109de047c05588bb0d02073c015c49b11aa00ac1b140ad8c3608dc2d982990836196a055c7e70cde241204bc28d001e0084007806d023e1aec277802d012e01dc3c58a31186e0994128880b0ea2187c62f88e6805719f426b84d918ba16040154097823e13bc0478bcd1166126c1b1832b0cfa0dfc1b8408f979a20ea015c02b02fd01b600a800f007201b445487e70d022292036c039114a073c046400f805a00543d587b3001e1e5c03683890f6101b6007879709ce1eb40068be7195e044c10f400f8f3a1e9c3d08757001e1ed43d8868100da1a743ee85e70f5a1e9403f88930f2901fe092854f09ae19f41b1406d801e1ed43d8828d09ce13ac3d684110f4a157432781ed0f2a04942a7893c805b0054016808f00fe229c3f8834b09d201b203fc33f002a023c0168ced0fd201fc452403799221ec2016c33f002a0a34016808f012e229c3c788bd023e04841b28caf00be22e404c80390a82239c26e897516d600dc11783b703ae0f2c18585d50b9a1094208409989d2008204bc08f051a1a0c04b87e70041025e00a802d011e0cfc67688a8811f00543d587b1067e0b7c1b18087824e044c3d1401189ce0042016c02d00bf1a0c5a1402d80be0a34010805f0d760cfc00a808f010e229c08f84e9005a0d92043c33f064a021c03b82e31149023e02f8015067e33b4046cbcd1145017e00a87ab0f66003e00787b0805f117c2fe400f8d461aec00786e3120628543d7400f89ce244c007402d96d6050c5af80b6802b00b400a802f15b22152016c041012d0056047804100be00bc0a584b5002a002441387d301f60264016880d032a0912016c5490f1e1ad4060802d015a1f0c04680ab06420c7c05481f9031206f2056c78f069e062c5f683bf06060b0c0fc83cd037a0aac0ec80910e5a2ad2055c78f04aa023417b82e705de0afc31a81f903ea2ad2016c5490f1e1ad442f802d0402022419081bd0382062c1d9812d00662a5204cc00900be005404787d30a921ad40178041104e03ec3f88a07101a2d244cd89ba805b0d1c64d86b517da1e3c42f80c1022a29ec19087c3140200b2047c08f005e03d4020805f012e00243c68871113226ec1aa80ef119e19843338331107e06544cf86d9101a22e431d80a5116a090c37b856316fd025e0048826811f0024017804101ea017c41387f1011626ec5dd8227133622143188b8b1171022e4138c790fe101060458009107e005401780410fe2017c09d80ad012e1f4c2a4808f0fa60d0435a86d3041602641b38253177a09240c58bed077e0c0c52b40998fa604ec25380e30e7209ec04c85eb1492173a04cc8850822173c2f289f11169025e554802e8127270c50b408b80120cfc02087f1071a024c04587d2812725cc59b408b805e002402087f1071a0cfc0f380f511721a144e94041802a022c004883f0ada00bc02f813b06ae1f4c2a48041011f2a1c42a404180be0024017808b107e04ec1ab87d302960a341d2897311321e3435d83410d6a2f9c65786d316d6038c10387390c1e22d40a8821b011e07840f783b9077e074c1e682f10036010438380e081170024056808b10aa1abc34288710f1e1e3400a856d06d600bc18d805f0d76052c25a84a701261f4c2a48a9903ba07e417882830db61b642b386390c76025c04c859b0baa08742e6409990e21e3445a8b510bb62e740a78b970e3604ca04bc4e302aa016c02a8040812700bc35781e701ea054409c89df0db61b640f2856302a6312c262845d0351023e11b89f88117017c35a80ad0d0a00243c78015067e00bc0a584b5011e0f141e180a90156024c3e9854903f21b4c04c820b0116166c286816f122a07d42848739017a1624140842909f9022e16786b50da61a1419f84b50116) (q (ReplayFast.packedGroup 6 0x281a00cc05306d6003c3f888b50bb60c6c00688270f66017401c80130a8213a447380590f8608343c6887106b20d4c5ff80190531016608e897a80a7003c3d9805d001a209c01c80130a8213a44738067010a1f0c10688850fe222643c688710636177c1a9829505320ccc4cf89c305ea014c02c856711a10216200808480cf003c45a8885001e1fc42ee800d104e017425a88990f1a21c405a4013801a003c41380b300ce003c45e805d002602bc1fb85f103a2261c406860f14dd004e033800d001e209c45e805d0f6600e406e87d31352046442a8a35058e0fdc1fc88b50f86253c00940dd801a003c3f888bd104e22643c6887100e9019e007800d104e02cc0578067001e03462088c768167288441f40af801e025e0bc88bc810b047426e406d89d2021433784d680cf003c45e86a3001a209c3d9803900ba13a425a856d0f1e22643c688710fe201b445a80750fa626a408c854310aa261c36084dd1212117c1fe84ad156a019c2fc880d0a5a158c4cc40758d46261c36085190db2117c2fd80eb13fd01b60078bcd117901760078021802a229a009c0c11019003e007802100ba01b4009839f093e17bc598866d0072254c45d81d103aa095c4c485c0802701b402e800d001e00840598039002601d43ed87ef0d0224442f0859b0dbe1fcc3518af50822270404b86d880eb02cc01c802101a21b7c0578911112a21b441e88830636177c4e08877027e050403a8299044e08cc405863111921b3453c85c481a302cc01c802101a217b41fb80dd11761a04488859b1366259411380df0a6614fc2bf8b75086e18ac301802904ce08642e640df98a2137206ec02d131206c2068c0dd11761a042f0859b0822034206ec0390ada12d420880c501ab1a042f0859b01a32c2c2e58309019f180c52540c5812a1a8c3c4886d025614145264013816600e40108683072e23f40bd81cf005a21b444a86a3013e00e42b684b502b6074431d880b002629344c386c110aa158c30e832f11b20eb40cf852c815f150436f89e90cde329a009c8e7068e02f400980c50c8a06b430580af0709004e4738347017a031433c80130c56341a009c4ad136a137408e83db055a004a062c4d50b6e19fa05ec6750d6e1ae405bc9b509a902ce01087d90072209448886df19c220a404cc6a30db218e44c3860f0c960cea036c05d001e008401c80b300da22dc04c87ed073e02b204cc06d001a003c02e8099007202cc45b86df11ae20ec2a0802111661a0442287e719860c6c4e0826d016e1ac43598a93164205a450740b78a8223243fc860f0cf219542088a7080db02cc007805d00720084036839f093e22ec056c6df0a820c7405687dc80db0034007805d013202cc01c8021016e02f43f987db018a01b4064c5410dbe026c4de8a9312b6251446440c59202288203ac05300e902f611d80391352215446d884101771b7c2a081be816f00e425a868311ae0e5c47e86df0bae227443a87910fe622ec24d8887016b0c6c11d835306b228ec14a83310666267c4e1805300b20bd40838567019102ce007805d0166127c66340b3801a003c02e8099179a1fb444888690f0a00e4058c56d096a148a057c6790cea04344df40998042208c01c8bcd10521b7c2a08099073e0c7450980ad8cde19ac3fc409980722f3441486df0a82235c40880210fb2209434088450572176c18d803910362054056810506da034c40983350d5e0c3c1d683ab0db609bc2ab85030576162c2c38727040610ec22884a080bb003c010805d0072002404c80af11521b7c48888a4815f002401c80af0d46002443088890efa15b429040998012008404c88371146236c057c7e9073e07f204cc00900720e5c04c88a3039e229204cc009072e1a0c01c87e7179a22a203dc009114901760068037802a207a010c4f50071003e006879b001e1e5c010805d0f6a1ec42f480090f561a0434b86df0f5a157401b879d00da026c04c807b09ad02662a58b290b42270413689830db901b607188ce80bb008400787970f361a8c5e687af0bde1de43ce89c10db21ec413686390d0223ba010c00f0f2e1e6c00487ab09ce1eb427580210f3a10443d8855d0dba18e44e0826d1889008627584110d060e5450c87b10bd209fc622899d01ba316c3d1400f8f360a3400780210f6a01741d080af12261ec202ec0090f5601b43d680af063601742a58539165218a42ce8a390f4a25642ef863906761ec202ec0af00121eac18d806d0f5a1ec4489891100ba177c3d289b3194e314c067405d8b361784341805d0c720cec2e686c70c5e18a41bc809880bb2b1c02e8654815f01b43d6828d14ee02ae2ae88f4813323a4594406d801201b43d540878dc6279a02ec7a50c1e06c2018c4810781003e3cd80090f560174018800e80bb1a043d8403189ce1eb42ae84eb08221b743d886390b3617842e5400f851a29dc00487ab09ce1eb43d789a90f3e157427587a5179a1ed4327899903ba07b43cc87950a9e0a8a006c015001e003445387b3071e0e6448b8099107e00e408f8031116a017445e809b0a8214340e6405d91721e3c08f8171110a177c01c86bb0dc201743e981ff0a8601de5d0858a80bb1aec37086a3063622644388105149a1b642ab863b00ba187430f880d08de215419a830f07562b4c1d6405d8d8a196c28784870b0d) (ReplayFast.packedGroup 6 0x1fba018c4e70d0602242f0859b122610442e8837b0b36178434180308113139c0e880af0a8602f43c5880b0182217c02e8089040212bc0e0812307b502be3f7889510da1e2403a87d0811b011427386a3001e001c04685ef0ef202bc42a80b31022209434080dc8167139c12d839b166219c41b040af815e139c2f780b30d462094340859b13621b6431c8c6d0eaa02fe25782cc815f139c2f7877904b60e6c1a083651226038c092883d157a1f42046c00f000e023442a80af0d4602fc3ed87ef0d02178406ec59b01d102fe05f80b481630c6c2cd85e10d02016c2ef80b113f902d6514883c815f0114273800f000e052c34180af10321f64670805b0bbe20942f0859b19be02c614b822704da2bfa057c00f0722244c0578bc3101502be1678286811b01140078007011a139c0a580b1074202ba058c4e701621a042f0859b016a02fc0e887d6817f0c6c04c40b58682098423785c3099e134c05e867e81631fbc1a0831b0762220c405805b0bbe0984237812702261d44160859f12610236022800f0d0602343b480b1104a17842cd8411126a0f02059c6b70d7202f429f8ae08163139c057c9131049023627383911226072c14340618dc63152022c045002a33744504045801e001c0a58061001202bc0468044815f00243f4800910fa002418d815b0bbe18e445289870c1e0cea036cb33155e039c541406180da005440f839b00c1023606c807a80db01ac00a831b01322292030c061114901ae00a87e88047002440f400f800e008c035806d0fe6003c14480858dc6230c45d400f80d6008c007806d0fe6001c14484e7192222ea036c02300d6221c003805b00d9016602c84d680db22dc44385dd0476339a033c5430f26019c06083c5078601740fc80a9095e02243f08123038101ae011800700d62f341c387ed00da001c0a580d911650206394883880d7008c003800f179a220403588ab00e3157423f406b912221a43c280b080cf04340334023804620a4007800700e21fcc1cd806b108204ec0408c0511610206273823c80d7008c41480710fe601ac45d40718046001c0388841110e04ec3c88875113a22dc18d801a80ef091c26e401b80b6177414b827102aa0424236801a80e3008c4438007116e17740d7882880472f34411800f00461fb4036839b09ce0a42011c02300db337445540239102001c02d84e700da1f3c092854309ba091c011883b027605540ee81c08047139c604866f0046001a036c1e700da2f5c41d406d89ce1a0c011c3911632175c011406781820172032c03514fd01762a1890900b3135401a811107ad014e66e88ac808b1ca441b403d8012023201cc36906c20d0c5cf402d8276024c4c983748027038c0ab400f802a0234454400d8a662bea003c013044e003c3d9800d104e00e402e84e90f1e001c016854111ce01643e180450fe201c401e88b5048201b4406883f00a6215445c85eb1282222c5438a73119d014e01c84e90a820164473807d0f850116413899b04660fdc1a4880c805b001c0098227001e1ecc01c805d09d21e3c45e802d0fe205e401ec3f70be2250c0b18bd8805b001c0098227001e1ecc006882700720174274878f133608cc01683f7101a021448d89ac800f003c003806500ee1fc4029800f001a0174413800700ca01dc3f887b3007213a42a080670b3e00f4040883f10aa0834009878d10e2203411f8044807b003c03b87f1000e1ecc02e800d104e00e427480650a82019c2cf8013044e0d34068883f138209b45ef8225058a191c45c85e5007901de00787b300ba0034413803909d2001c032854100ce0834009878d10e208cc40686310032218c42a87d30d5e0cbc4d083ad13be1b6430082bb03062abc392406580ba001c0098227001e1ecc01c88bd00ca01dc032800f117a017400387b3007213a4033859f117217944e389868103003c00982270f660e4c13c805f05a901de299853f156a167445c85e50b8218cc0984067810a239c3e14065801e1b840068827117a1ecc01c805d09d222643c688710fe200b403a87d303fe01da016c00f005a22f2003c013044e003c3d9800d104e00e402e84e90f1a21c445a899b0482090c11887f1101a02bc2a088e7014a163c42a8007107e01164ef8a87010204fc5a740078f1e0e4c20888b900be09fc44f814500ce001c032874d008a0a9405482ff0609029631a862d017e2ad203eca511171014e05288b880331ad45a44013801a003c41380b300260064029806d801e1ecc038805d0072150427488e700b20e4c03e878f00da22e40fb8c43076d01f60fd876e80db003c3d9805d0072150427488e700b21f0c13c897707261e3c45c805f1276301c0eb82fb095a222c24e884880a70064007841118ee004c00c800f0f66017401c84e908220e4c2a088e70f1e014c45c805f04fe227c0a28067000e019408e8035008a05fc33e85d511160c2c03e40678f860edc2d183cb06161752029c00f0f6600641c9805d0072004c2a084e90f1e0d1c029806d078a0f0c445813680a70d1c0078885116a176400980190f66017401c84e908220e4c2a088e7023a1f0c13c88df101a186c45c805f0b4624ec4f785d503ae12b40ac86390ad6162424386528033003c3d9805d001a209c01c80130a8213a447387f100a601643e1801907ee0d2426e880d01c6))) (q (q (ReplayFast.packedGroup 6 0x19d435886b3016d00e6004809e8023004403b8039002201dc20880df024a300402a4077819e01da008c09d0822027c00880dd0b2a220c357805b0fa2079c063409f88220ca4452401b8036007e00f87eb03e61fac2ae864f0fc5007e00487e90dbe139c00f401b8822006c06680b3013e206443f87290aba20c434188830bc2166c5fb85ca813f02cc35a809f014e07740f98adf0a9e100c00c8b4b100e271408d8a06814f0c6c2ef805b0d6a0a640aa8227046604ec0ab80b101e620f43418347101618c400c84cb1512029a059c6df06ee139c16e8911005e20643e280b30ffd00be4fe84551049006e35a814b0682006c068807710fe15740178c1d1061034600d84110296033c01780558b2a02e200dc6df180602743688cb50d9e14d431488668017003c003800b10aa006c02a87e31032057c44040c98006207a02ac01b00aa034402d809f06362b3406a40558036002402a87d90fd2139c46c89a901c6032448040558036016c02a854109ce1b7c35780c703ba23342c540558012207c0af88a28037015400d80399636004451488308037006c328801b00aa016c66180df0072089c6734039824a153c25a803906ce19dc33e86d10d26135a06fc05b0d5e2b7c18d8155178a04ec662401b80aa0374008801b036d037627382210cea302200dc0110d5e330c02d831b16b2031c0f387cf0eb61f043de813b0035031e2a084e70dbe1b6c0ab855701c6162c2c389bd08c2031c250405580aa01da06dc0091141033e00480ce80ef002443e405580121fa4661805b114a1a045148235106d00c6079899f06a9002e0058077017612d435d80310fc6206443c88590eea220443f8cc3063608ec2ae81f3186a0a6402a817680631ad401880d180e21faa018c29d0062153c369860f01a2027a06aca3b1155034602d831b053208ec58288aa813f01c4410403195be00c4487882080ef1ad40058c0302960d04017809f00ee10bc43f40778d6a002c601814b068200bc04f8077036632d436786d10a72085c316842f04f901de35a800b1806052c1a0802f013e10bc3f5805b027605540ee8adf0a9e049450881c10d2601da05cc0711159027e4188071107100be3418391162e300404f8b2504322f8a005c00b00121fa440f80030dbe00ba005c14b001600243f4883710fa04ec02d80b9019f01c445040b98d6a088460987ca80170d0435a868306020e4458b8c01078a027c5928033164608645aa8b1f04d202e40058b190dbe13ea066c0090fd2207c00186df06ee0b743e58805016703cc5034075848230d2018c29d0636016c14c823b11d622ac0798c10805f228c11d800306ee30d43e540138d06078c1a386b50a9e0adc36983b901b61bb45f5838a801f003c009883f000e00c44428411005e00fe01f804a809b0d04470404b805a22e2017c007117a21c441f813b0e52209c3c6814b0fe20e9402d81551172079c3e9802f101a09840268038805f00b42eb804a8027003c01880d1002500960e888bc802702cc25a800f117a004c42a8885000e1fc402d803111321e344388411004a203403a87d3019a00bc41340cd867e327a03ac00700b61a8c44c878d10e2079c0aa8135149a1b6407881570ac61a8c4c38a6908be17ec0cf873f075e0eb410a86f6804b1a8c1898acd149a1b642b18639018a03544c38a690d4a117c2964013800e003c3f888bd110a22643c68871029602cc00983a7104e01d43e98347000e016c3c788990f1a21c466e88af0a86009440680c114a602fc0ee81f902aa0f0c02f8b70817f03040e082ab0199009646e8999140e0cc4199856301ee1bdc06789868027003c442800706a20ea402d8031017e2034012846f03ce004a05fc00f110a001c208834700b600c445e86a311321e34438831319ba293436c88af0ac618e406280d50fa6049405f847511c20df448c8b6a81ab0c4c0f380f102aa055c09a86f7019e1b1429581a10e7e180416b40cf8c4e185439f40c584522df414985d712f222e205fc543024a238464d8b6b062e31645f686b7136902ce0078020810b33744574045810a03042a6809107fe0112057ca29107d023647d8b3681131ca44134085868e29ec64d8ab4808b1f0c08883e68063025c007c007001e00c40448045029602144208729027620a4034826d06e90226018800f008a00544548411117601862f784e70d02166c1c48bfd1616172c14d80ce808b00c43f98031110e003c00380b1117500c6007800700620114044885500c2337451488388113018466e88390e52208412d839b17cd014e2f7877904b62ebc268812702260f742e1402f81660cbc3518aad005d0116018800f0822011406a8052808b1044351868300a617842cd8a5b0b9500c6022800f000e02340188089017e215405985ef0b3626c434084e70ef2104405780fd17fa2bd42a1877f008e12bc02c40bf8bde166c4d884e70d021de4351841102e602f634080fd16161dfc35b80be8113003c02284e7006217bc3bc8089011902be39487bc81130ed40034031811a003c003803110aa02bc04440b381e62362057c373135100be19786a3075a293446c8987129a071428180e7005d022619786a3015e06643f7886d0f1226a41158239075a293446c81c50a06039c1e44031808a139c0078007029602341a880310742244c2b684b5018a) (ReplayFast.packedGroup 6 0x8c4148007029600040018029116e1fcc11d80aa8033001c0a58001004600540018019005313ac2f680270ee6021a013c3f7086610b406180730052009c5ec4019804600540018001007a331a00ac007004600040a58019002a0e8424d84151176331c27885ed07ee00b45134015802a1fcc00080070296006401188290d0613c401788b70bda0fdc4f4802d082a26cc1138c350faa314451a402f8d0600042788007047626a461a88550faa019c40788bb0bce059a00ac68300020064278802f002a179c1fb89650c1e166c4d986a30d061b6436286390a1e2e542e58ca709ba12bc01983d8802b008c004801102c215b400382f9179a02543c28014805f006400084f1000e052c20a8cc70bda0fdc4f4802d886610b406180730afe20aa00cc023006e00640048007111221842b6877d0fd200564c3861314d2187400a852d0a022932011c001004600b4017803d8dc62112016c001004613ac003814b005a00bc34085e7093600f44d9859b06be0c240248170808319e42d18064807b00bc003814b000200b4011803d02c21fca01ec007007a227443a8791116e210418d803f8bb6024c0828a170c762e0419b899f06721bbc2b185670dea27fc30c86c2807b001c01e8855179a28a441d403d80021a0400384eb0682023c5e687870276024c50b83750c72265c136850f15d219cc2d18be312e900be003814b0002008c275841519b617b41fb8433085a010c0618175024e01ca016c683162e0e4419f8c0109362c9400f8b1c8047006400487e90636229404c803c803f0e44341833f164a028c1838b2311e5006e21787da8007000c0114019801222a200ac6130a3201b44ff401190522f34411400f9482096c644400b8dbe00543ac88a48003002c442889910e2003c00380110032215400d8827159a22bc00a8001114e007c40685410fa618c421e82af16962d2455a89b500aa02442c18472803f03cc0f3832f0d5e30d41d586d900a2055c0a882f30422015c5ee40018002002c0088411003e001a000c01910aa002c00d8827065e1abc20888850f1a21c400387f100b60c4c1198a070c86039c07b8639018a285c1d5829300020ad413a401b80322154005801b159a22ba00dc00f0022002c02088a70a82006c406863104c22d2449183f309a2015200dc00b002201044538411110a001c00d87d3024a00bc01f802c805f052c3f88c3f16b5006e005801910aa01044538007003628a43f8802d808e20fa00fc03f18ee20fa00dc01910aa1abc005800703ce1b6431c888508221e34438805b062603c40628155145204d4000871f13be177c09940198016001c00786b5003222bc0f9855d1302143c2b940198016003c35a80110036209c00a88a70a82006436886d30a1a12b400f87d31516155c2bd899f14aa026a00fc00b104e001c079880d00221044045803f032a20fa00dc00b001e1ad40088885000e0d0402088a70a820064369850d10d62dac5f3804d06ce1f4c07181e7005a27943f840118016004400f4017848223d2008c00b116a004441380070f1a21c400b88550d5e0cbc00d83ab13be1b6446c89a90c76039c07b82310b21006e12089a8802f002c0088827000e005c394883e802f002c44288b5001e006c0088827002a229c2ec86b50a821b4c30786d1000e10443c783470416005c40680a50c5a18d44c285850b0615ec55a882f0322064c0c0818f01521f4c19081e701e622e402f81a314a22d5403c8062802f090445c805f04fe03942ea40118036002c00888af002e229c2ae8007008e305441f4011802200bc42a801b0016001c0578047867e0e34046402f801e006c0058007068201044538541011a00b40ee81e70fa6049402681bb03162ef2016c00b000e0e3441f813b08220544071804b05420d9a00dc00b0036007e457855d000e002c23f88848037006c42a86af001622d444287f10bba001c02d84110bee0c6c45c86d913260a5a00dc00b110a1fc4003801b133627f200dc00f0d6a002c0088541116a22143f885dd000e016c20883410da6082c2fb831b1172286c2e740118042002e00d80110016003c003801f00a600b442a802d00d200bc0238071065e285c41c402d805e17bc01685ef08220ed4340859b13622c2c05e8597040900b62088811005a2092017c41118ea00ba029c01f0022003c273854100aa300a00fc01b0016001c00f805280d333d44104053882200bc1358053008f011c418405384d617a40388076808f1ca440c40398e522092017c0b91105007e008800b001e001c36f84e7015a0e5400f80bb016a215200fc6810bd21a5a00dc00f001600441cd80070296104400d85ef00d2096c1368047040a2f9c42a801f005e1a045d4402f861e20f200fc683181e014a00dc00f0016004400d8007003e215458d801b08220e6c01c802f159a17a403bc02d107100be017825312ba23ec1b481270ea100e620882b3005e17a442d402f9166202c2ec861b06322c14456401f80360e6c0e38be711f6096468980710e6d006e1cd814909ce02b2008c0110016104400480c9000e052c45280d90bd200b441b40118022002c1cd8007029613ec1c4804111490046005800f0dbe32dc03d400b801e001c005801b10aa007c0088b1b0d5e25f405888ac8023004436f803909ce15044888055119218c4017888280ab)) (q (ReplayFast.packedGroup 6 0x3e2728013117e1b4c256850c801b00240018007000a20fc005800f0006001c002883f001a000c002883f000e022400580090002000c00986d309ca001441f80070f1e052c008880d0c5a18d455a84ad00ca25741d2813b150e01f442a40118012000400184e5000a20fc003878f11321e3443883191172010409d8093007e00441ba86390fe21f4c13683050cde3022008c0070006001441f831911321e34438813b1452024c50b803f06ea18ec31f8337133e09cc2b1871b0e4605f4385400f8a82003621788ae800b000c003814b0002002c0048005001a22bc0f9884b0006001c0a5800100160024002800d09b622ba006c3f70a82139400688bf09ba19f433784af095a14342e28c7116d600cc1d387c304322c92002c003000a1f4c00788af0016325c004400f80161aec00484b50006001415487d300021394009800f104e1b4c00a880d00220b243168855156a026c07188d8802b002c00080030012004c35d84b5000a0aa445a87d3001e209c369860f04820d640718a3506a60f7c33285b0801f0004001800b0012004c27286bb096a001415487d3067e049460488e10da628d44ba866f095e0fc41fc802b0f8618dc10c8603117233945ca4005800622d40038005001e209c07988d910aa002c35a80090006001c37280750141003e005800900061b94007880d15aa152c40184851905003e00188af001e002425a878d10e2000420b80070c36011c3f882370bb60c5416982d90b660a544ec80d30caa0bcc109808315ca1a241f7813d1809001600080030016002400984e50a82001c0cc88b50f1e052c002882701e601d446c880d10aa0d1c2c78985087a18b431a8ab5095a026c0c88035025202a439680d7093a15f41df82e105b630d4065899b00de1fc2002c003000a003e18d83190fe20acc406400580060cfc000800b0012004c27285410f1e001440686d30c5a18d455a84ad00ca22e402f8a44800b000c45a80010016002400984e50a8200140078854800b22d430d82cf0332011c3f88237003a0b4c1ef82b109aa12b4002400f800e0cfc00080030016002400984e50a8215b43c786af13be1b6436d88b900be18e4020867f095e159c0078b9517c625ec1c0401389ca150433a87350909003e30d85d70bd6196c3f88237003a0a64229803a8017000c45e80850012000c00084e5001e0fdc006800b104e004c40682611359004e001800b104e0004004800f117a1394009400b8002000c004800f001a0fdc272878f000e002c40689ad04c6093c11387c3186a12bc02e87d2801b139433c859d001a22fa009c61f0d8a143c45f84af16d626cc45c40118a861e3c02280c10786294c0fc80be801f000c04b400b80060092004c0210007000400786810026004400c800309d629040038009085e1ca441040098002003c34080130022006435d800309d629040058009000e2044419876b105a20e42ae803103e62f2424b81768023000c00786810002004c2758a41189e21140058007002a006c00b801107ee01844d9825d04960a7c1ec8443095e15fc6534011800e00543948003001e1a04000801309d62904008401580162104001800f001609da009c0130016002441b80070e5200da009c00b001220dc0078001000e000c1cd849b0025003e00a800f0072001a00ac00b1079003e000807b001e006400a401b99ba1ca441440178102208200ac4eb0016001c001839b11f6290433883611a2610bc0c6400f800e002c03d800f007220f2007c00109d6000c1cd81c711f6003c520867106c209643a58bcd0fc1004e21780da8017000c135800100061a0c1ca8c4f00f5000e000800309d6001c0a5801b00160e8400f868115e1002e001800b002a0004341801f0bce008c3f584c70d6a0d1c00987ed07ee166c4b288e90c5e013a009c01b0046002c3f584c70aba001c00a80010006007c3ec87610296005c01887d70f6e153c34185e7189a13ac00980c10b1e0dec01680588047000c000801f108a179c00a801b09d6008c2d383f712ca1b2c363862f0c62329c26e84ad01c60a145038a6c8047001c01381f30002105c218802310d200a2011c001004e001c18d843103e6105c2ed80d30aba31a44be8cef054e008c207402d8cf20e8a013c0030d06000400f85e7189a002c00a801b09d6001c0a587831042009c455823b0a9e26a442a80130b1e205c1bd8b9515d219e402c402790421f3461a8227047626cc455401f8016000400180070036052c20a80270fde32f425a88ad0002105c003831b086225f4677846711661aac5c083108037000400184eb000e052c00f801b085e001c0f98001082e20cc41680298aba31a436e897d054e103c31d80238d5a1cc200dc0070296000400184eb003e002c00d8023197e20e409d888d10ca1e0401f809311560dd431c859b00fd006e00d87ea8047001c0a580010006105401384eb003e002c011402789d617b401340238862008c3c08865197e22ac01f8838804710bc41e401f8d060e4458b833f18022c64592801f0d0d000e003800b01b6000c0118009085e20da011c1f300d6052c3418391162e0cfc60080e3164a07c410c80090efa21845cf81510aba1f2c09c85590d11002e00a8001001600662788541180619d435886b3006a13541f889ae8017005400084f10015005600a80191162) (ReplayFast.packedGroup 1 0x120004001800d116a002c0028539100614342ce8b451321001600480010006003445a800b000a003c45740058006001441f842f000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok830397 : (runProg 6 (evenMask 217) (s830397,get4 s830397 0) p830397).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h31 h32 h43 h44 h51 h56 h58 h63 h94 h122 h160
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u160 := posOk (f:=f) (i:=160) ((endpointIff z 31 (by decide)).mpr h160)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3864 u216 216)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u5 := Z3893
  have u69 := Z3894
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u130 := (R Z3330 u207 207)
  have u136 := (R Z3395 u211 211)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s830397 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4006,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z799,Z1758,(R u37 Z2716 37)⟩,⟨⟨Z264,Z4108,Z264,Z264⟩,Z958,(R u101 (R u71 Z1997 71) 101),(R u121 Z3027 121)⟩,⟨Z459,(R u71 Z1167 71),(R u37 Z2278 37),Z3380⟩,⟨Z599,Z1388,Z2477,Z3925⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4027,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z853 65),(R (R Z1844 u44 44) u164 164),(R u56 Z2769 56)⟩,⟨⟨(R u71 Z328 71),Z4133,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1011,(R Z2060 u120 120),Z3105⟩,⟨Z483,Z1220,Z2344,Z3506⟩,⟨Z670,(R Z1441 u96 96),(R u121 Z2525 121),Z3946⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4048,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z882,(R u101 Z1891 101),(R u63 Z2821 63)⟩,⟨(R u71 Z366 71),Z1054,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u43 Z512 43),(R u121 Z1268 121),Z2367,Z3689⟩,⟨(R Z704 u94 94),Z1499,(R Z2589 u122 122),Z3966⟩⟩,⟨⟨⟨Z178,Z4085,Z178,Z178⟩,Z908,(R u101 Z1932 101),(R u57 Z2925 57)⟩,⟨Z436,Z1112,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨Z578,(R (R Z1336 u94 94) u122 122),(R u63 Z2392 63),Z3900⟩,⟨(R u32 Z764 32),Z1724,Z2675,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4011,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z809 u96 96),Z1762,(R u101 Z2740 101)⟩,⟨⟨Z287,Z4114,Z287,Z287⟩,Z968,(R u56 Z2023 56),Z3084⟩,⟨Z467,(R u71 Z1174 71),(R u101 Z2313 101),Z3386⟩,⟨Z628,Z1392,Z2483,(R Z3929 u51 51)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4032,(R u65 Z64 65),(R u65 Z64 65)⟩,Z865,Z1852,Z2784⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4138,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1019,(R u57 Z2070 57),(R u57 Z3112 57)⟩,⟨Z487,(R (R Z1234 u96 96) u120 120),Z2348,Z3525⟩,⟨(R (R Z678 u30 30) u142 142),Z1447,Z2557,Z3950⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4054,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z892,(R u101 Z1898 101),(R (R Z2857 u120 120) u127 127)⟩,⟨(R u71 Z370 71),Z1067,Z2145,Z3187⟩,⟨(R Z545 u107 107),(R u121 Z1276 121),Z2371,Z3746⟩,⟨(R (R Z728 u31 31) u143 143),(R (R Z1602 u96 96) u127 127),Z2624,Z3970⟩⟩,⟨⟨⟨Z183,Z4091,Z183,Z183⟩,Z913,(R u101 Z1937 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z444,(R Z1124 u94 94),Z2262,Z3318⟩,⟨Z584,(R (R Z1340 u94 94) u122 122),Z2412,Z3904⟩,⟨(R u32 Z772 32),Z1729,Z2682,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4017,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z817 1),(R Z1813 u107 107),(R u56 Z2754 56)⟩,⟨⟨Z293,Z4120,Z293,Z293⟩,Z974,(R u56 Z2028 56),Z3096⟩,⟨Z473,(R u56 (R u32 Z1191 32) 56),Z2330,Z3417⟩,⟨Z641,Z1424,Z2487,Z3935⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4038,(R u65 Z68 65),(R u65 Z68 65)⟩,Z873,Z1867,Z2797⟩,⟨⟨(R u7 Z339 7),Z4151,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1023,(R u121 Z2109 121),(R u121 Z3136 121)⟩,⟨Z494,(R u57 Z1244 57),Z2354,Z3645⟩,⟨Z683,(R (R Z1473 u31 31) u157 157),(R (R Z2566 u58 58) u178 178),(R Z3955 u51 51)⟩⟩,⟨⟨⟨Z156,Z4059,Z156,Z156⟩,Z899,Z1905,(R u56 Z2869 56)⟩,⟨(R u1 Z398 1),(R (R Z1097 u30 30) u150 150),Z2158,(R (R Z3207 u94 94) u122 122)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1288,Z2375,Z3854⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1672 1) 37),Z2644,(R Z3975 u51 51)⟩⟩,⟨⟨⟨Z187,(R Z4097 u60 60),Z187,Z187⟩,Z922,(R u101 Z1941 101),(R u121 Z2938 121)⟩,⟨Z451,Z1129,Z2266,Z3323⟩,⟨Z590,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3908⟩,⟨Z776,Z1749,Z2689,(R Z3996 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4022,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z840 65),Z1819,(R u56 Z2765 56)⟩,⟨⟨(R u71 Z320 71),(R Z4126 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z996 u28 28) u148 148),Z2033,(R Z3100 u122 122)⟩,⟨Z479,(R u56 (R u32 Z1197 32) 56),Z2339,Z3495⟩,⟨Z652,Z1434,(R Z2511 u51 51),Z3941⟩⟩,⟨⟨⟨Z87,Z4043,Z87,Z87⟩,Z878,(R u37 Z1876 37),Z2806⟩,⟨⟨(R u71 Z362 71),(R (R Z4159 u51 51) u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1032,Z2126,(R u121 Z3150 121)⟩,⟨(R u43 Z500 43),(R u57 Z1251 57),Z2361,Z3665⟩,⟨(R Z699 u94 94),(R Z1495 u94 94),Z2579,Z3961⟩⟩,⟨⟨⟨Z160,Z4079,Z160,Z160⟩,Z904,(R u37 Z1910 37),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R u65 Z422 65),(R (R Z1102 u30 30) u150 150),(R Z2167 u122 122),(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z573,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u43 Z2383 43),Z3896⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1698 65) 101),(R u56 Z2659 56),Z3981⟩⟩,⟨⟨⟨Z247,Z4103,Z247,Z247⟩,Z945,(R u37 (R u7 Z1971 7) 37),(R u121 Z2942 121)⟩,⟨Z455,(R u71 Z1158 71),(R Z2270 u107 107),Z3328⟩,⟨Z595,Z1369,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3918⟩,⟨Z788,Z1753,Z2700,Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4007,(R u65 Z19 65),(R u65 Z19 65)⟩,Z802,Z1759,(R u101 Z2729 101)⟩,⟨⟨Z267,(R Z4109 u51 51),Z267,Z267⟩,Z961,(R u101 (R u71 Z1999 71) 101),(R u121 Z3029 121)⟩,⟨Z460,(R u71 Z1169 71),(R u37 Z2291 37),Z3382⟩,⟨Z605,Z1389,Z2478,Z3926⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4028,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u65 Z856 65),Z1846,Z2771⟩,⟨⟨(R u71 Z330 71),Z4134,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1012,(R Z2061 u120 120),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z484,(R (R Z1230 u96 96) u120 120),Z2345,Z3519⟩,⟨(R (R Z673 u30 30) u142 142),(R Z1442 u96 96),(R u121 Z2529 121),Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4051,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z884,(R u101 Z1892 101),Z2845⟩,⟨(R u71 Z367 71),Z1058,(R (R Z2142 u58 58) u170 170),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z522,(R u121 Z1270 121),Z2368,Z3690⟩,⟨(R u7 Z716 7),Z1590,(R Z2591 u122 122),Z3967⟩⟩,⟨⟨⟨Z179,Z4086,Z179,Z179⟩,Z909,(R u101 Z1933 101),(R u57 Z2926 57)⟩,⟨Z440,Z1115,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨Z579,(R (R Z1337 u94 94) u122 122),(R u63 (R u43 Z2394 43) 63),Z3901⟩,⟨(R u32 Z768 32),Z1726,Z2676,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4012 u51 51),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z810 u96 96),Z1763,(R u101 Z2742 101)⟩,⟨⟨Z288,Z4115,Z288,Z288⟩,Z969,(R u56 Z2025 56),Z3085⟩,⟨Z469,(R u71 Z1175 71),(R u101 Z2320 101),Z3388⟩,⟨Z631,Z1393,Z2484,(R Z3930 u51 51)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4034,(R u65 Z65 65),(R u65 Z65 65)⟩,Z866,Z1853,Z2786⟩,⟨⟨Z334,Z4147,Z334,Z334⟩,Z1020,(R u57 Z2074 57),(R u63 (R u57 Z3116 57) 63)⟩,⟨Z488,Z1235,Z2349,Z3613⟩,⟨Z679,(R (R (R Z1469 u30 30) u31 31) u157 157),(R (R Z2562 u58 58) u178 178),Z3951⟩⟩,⟨⟨⟨Z141,Z4055,Z141,Z141⟩,Z894,(R u101 Z1899 101),(R u56 Z2860 56)⟩,⟨Z386,(R Z1072 u69 69),Z2148,Z3198⟩,⟨Z546,(R u121 Z1277 121),Z2372,Z3756⟩,⟨(R u71 Z733 71),(R (R Z1603 u96 96) u127 127),Z2641,Z3971⟩⟩,⟨⟨⟨Z184,Z4092,Z184,Z184⟩,Z915,(R u101 Z1938 101),(R u121 Z2935 121)⟩,⟨Z446,(R Z1126 u94 94),Z2263,Z3319⟩,⟨Z585,Z1341,(R (R Z2434 u107 107) u127 127),Z3905⟩,⟨Z773,Z1730,Z2683,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4018,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z823 1),Z1814,(R u56 Z2755 56)⟩,⟨⟨(R Z295 u69 69),Z4121,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z991 u28 28) u148 148),Z2029,Z3097⟩,⟨Z476,(R u32 Z1193 32),Z2333,Z3445⟩,⟨Z644,Z1428,Z2488,Z3936⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4039,(R u65 Z69 65),(R u65 Z69 65)⟩,Z875,Z1868,Z2798⟩,⟨⟨(R u7 Z341 7),(R Z4153 u51 51),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1024,(R Z2112 u107 107),(R u121 Z3137 121)⟩,⟨Z496,(R u57 Z1245 57),Z2356,Z3651⟩,⟨Z685,Z1487,(R (R Z2567 u58 58) u178 178),(R Z3957 u60 60)⟩⟩,⟨⟨⟨Z157,(R Z4060 u51 51),Z157,Z157⟩,Z901,(R u37 Z1906 37),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R Z410 u137 137),(R (R Z1098 u30 30) u150 150),Z2161,(R (R Z3209 u94 94) u122 122)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2376,Z3866⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1677 1) 37),Z2645,(R Z3977 u60 60)⟩⟩,⟨⟨⟨Z188,(R Z4098 u60 60),Z188,Z188⟩,(R Z940 u51 51),Z1957,(R u121 Z2939 121)⟩,⟨Z452,(R u7 Z1145 7),Z2267,Z3324⟩,⟨Z591,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3914⟩,⟨(R u32 Z777 32),Z1750,Z2693,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4023,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z843 65),Z1831,(R u56 Z2766 56)⟩,⟨⟨(R u71 Z321 71),(R Z4127 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,Z998,Z2048,(R Z3101 u122 122)⟩,⟨Z480,(R u56 (R u32 Z1200 32) 56),Z2340,Z3500⟩,⟨Z653,Z1435,(R u121 Z2516 121),Z3942⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4044,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z879,(R u37 (R Z1888 u5 5) 37),(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨(R u71 Z363 71),(R Z4160 u51 51),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1046 u5 5),Z2135,Z3158⟩,⟨(R u43 Z503 43),(R u57 Z1253 57),Z2362,Z3666⟩,⟨(R Z701 u94 94),(R Z1496 u94 94),Z2580,Z3962⟩⟩,⟨⟨⟨Z161,Z4080,Z161,Z161⟩,Z905,(R u37 Z1911 37),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨(R u65 Z424 65),Z1106,(R Z2168 u122 122),(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z574,Z1316,(R u63 Z2385 63),Z3897⟩,⟨Z754,(R u101 (R u65 Z1703 65) 101),(R u56 Z2660 56),Z3982⟩⟩,⟨⟨⟨Z258,Z4104,Z258,Z258⟩,Z947,(R u37 (R u7 Z1973 7) 37),(R u121 Z2943 121)⟩,⟨Z456,(R u71 Z1161 71),(R Z2271 u107 107),Z3351⟩,⟨Z596,Z1372,Z2467,Z3920⟩,⟨Z791,Z1754,(R u37 Z2703 37),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4008,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z805 u96 96),Z1760,(R u101 Z2732 101)⟩,⟨⟨(R Z269 u5 5),(R Z4111 u60 60),(R Z269 u5 5),(R Z269 u5 5)⟩,Z964,(R u101 (R u71 Z2000 71) 101),(R u121 Z3040 121)⟩,⟨Z461,(R u71 Z1171 71),(R u101 Z2307 101),Z3384⟩,⟨Z609,Z1390,Z2480,Z3927⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4029 u51 51),(R u65 Z62 65),(R u65 Z62 65)⟩,Z859,Z1847,Z2772⟩,⟨⟨(R u71 Z331 71),(R Z4135 u51 51),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1017,Z2064,(R u57 Z3110 57)⟩,⟨Z485,(R (R Z1232 u96 96) u120 120),Z2346,Z3521⟩,⟨(R (R Z675 u30 30) u142 142),(R Z1445 u96 96),(R u121 Z2532 121),Z3948⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4052,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z885,(R u101 Z1895 101),(R (R Z2853 u120 120) u127 127)⟩,⟨(R u71 Z368 71),Z1060,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z525,(R u121 Z1271 121),Z2369,Z3696⟩,⟨(R u7 Z720 7),Z1591,(R Z2592 u122 122),Z3968⟩⟩,⟨⟨⟨Z181,Z4089,Z181,Z181⟩,Z910,(R u101 Z1934 101),(R u57 Z2927 57)⟩,⟨Z441,Z1121,Z2260,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨Z581,(R Z1338 u122 122),(R u63 Z2398 63),Z3902⟩,⟨Z769,Z1727,Z2677,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4014 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z811,Z1765,Z2748⟩,⟨⟨Z290,Z4118,Z290,Z290⟩,Z970,Z2026,Z3088⟩,⟨Z470,Z1177,Z2325,Z3390⟩,⟨Z632,Z1422,Z2485,(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4036,(R u65 Z66 65),(R u65 Z66 65)⟩,Z868,Z1865,Z2788⟩,⟨⟨(R u7 Z335 7),(R Z4148 u51 51),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1021,(R u121 Z2096 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z490,(R u57 Z1239 57),Z2351,Z3632⟩,⟨Z680,(R (R (R Z1470 u30 30) u31 31) u157 157),(R (R Z2563 u58 58) u178 178),Z3953⟩⟩,⟨⟨⟨Z153,Z4056,Z153,Z153⟩,Z895,(R u101 Z1901 101),(R u56 Z2862 56)⟩,⟨Z387,(R Z1075 u69 69),Z2150,(R Z3205 u122 122)⟩,⟨Z547,(R u121 Z1279 121),Z2373,Z3769⟩,⟨(R u71 Z736 71),(R (R Z1604 u96 96) u127 127),Z2642,Z3973⟩⟩,⟨⟨⟨Z185,(R Z4093 u51 51),Z185,Z185⟩,Z917,(R u101 Z1939 101),(R u121 Z2936 121)⟩,⟨Z447,(R Z1127 u94 94),Z2264,Z3321⟩,⟨Z586,Z1355,Z2435,Z3906⟩,⟨(R u32 Z774 32),Z1732,Z2687,Z3993⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4020,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u1 Z828 1),(R Z1817 u107 107),Z2762⟩,⟨⟨(R Z296 u69 69),(R Z4122 u51 51),(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z992 u28 28) u148 148),(R u56 Z2030 56),Z3098⟩,⟨Z477,Z1194,Z2335,Z3446⟩,⟨(R Z647 u69 69),Z1429,(R u57 Z2493 57),Z3939⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4040,(R u65 Z70 65),(R u65 Z70 65)⟩,Z876,Z1869,Z2799⟩,⟨⟨(R Z360 u136 136),(R Z4155 u60 60),(R Z360 u136 136),(R Z360 u136 136)⟩,Z1025,Z2117,(R u121 Z3138 121)⟩,⟨(R u43 Z497 43),(R u57 Z1248 57),Z2358,Z3661⟩,⟨Z687,Z1489,Z2568,Z3958⟩⟩,⟨⟨⟨Z158,(R Z4062 u60 60),Z158,Z158⟩,Z902,(R u37 Z1907 37),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R u65 Z415 65),(R Z1099 u150 150),(R Z2164 u122 122),(R (R Z3210 u94 94) u122 122)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2377,Z3868⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1678 1) 37),Z2646,Z3978⟩⟩,⟨⟨⟨Z189,Z4099,Z189,Z189⟩,(R Z943 u51 51),Z1958,(R u121 Z2940 121)⟩,⟨Z453,(R u7 Z1148 7),Z2268,Z3325⟩,⟨Z593,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R (R Z2459 u64 64) u176 176),Z3915⟩,⟨(R u32 Z778 32),Z1751,(R Z2696 u120 120),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4024,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u65 Z847 65),(R (R Z1839 u44 44) u164 164),(R u56 Z2767 56)⟩,⟨⟨(R u71 Z322 71),Z4128,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1001,Z2055,(R Z3102 u122 122)⟩,⟨Z481,(R u56 (R u32 Z1202 32) 56),Z2341,Z3501⟩,⟨Z657,Z1436,(R u121 Z2519 121),Z3943⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4045 u51 51),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z880,(R u101 Z1889 101),(R u56 Z2810 56)⟩,⟨⟨(R u71 Z364 71),(R Z4165 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1049 u5 5),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u43 Z506 43),(R u57 Z1254 57),Z2365,Z3668⟩,⟨(R Z702 u94 94),(R Z1497 u94 94),Z2583,Z3963⟩⟩,⟨⟨⟨Z163,Z4082,Z163,Z163⟩,Z906,(R u37 Z1912 37),(R u57 Z2923 57)⟩,⟨(R u65 Z428 65),Z1108,(R Z2169 u122 122),(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z575,Z1317,(R u63 (R u43 Z2388 43) 63),Z3898⟩,⟨Z758,(R u101 (R u65 Z1704 65) 101),Z2663,Z3983⟩⟩,⟨⟨⟨Z259,Z4105,Z259,Z259⟩,Z948,(R u37 (R u7 Z1974 7) 37),(R u121 Z2944 121)⟩,⟨Z457,(R u71 Z1163 71),(R Z2273 u107 107),Z3359⟩,⟨Z597,Z1373,Z2471,Z3921⟩,⟨Z795,Z1755,(R u37 Z2710 37),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4010,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z807 u96 96),Z1761,(R u101 Z2736 101)⟩,⟨⟨Z284,Z4112,Z284,Z284⟩,Z966,Z2011,Z3083⟩,⟨Z462,(R u71 Z1172 71),(R u101 Z2311 101),Z3385⟩,⟨(R Z621 u5 5),Z1391,Z2482,Z3928⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4031 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,Z864,Z1850,Z2773⟩,⟨⟨(R u71 Z332 71),(R Z4137 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1018,(R u57 (R u43 Z2067 43) 57),(R u57 Z3111 57)⟩,⟨Z486,(R (R Z1233 u96 96) u120 120),Z2347,Z3524⟩,⟨(R (R Z676 u30 30) u142 142),(R Z1446 u96 96),Z2541,Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4053,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z891,(R u101 Z1896 101),(R (R Z2856 u120 120) u127 127)⟩,⟨(R u71 Z369 71),Z1064,Z2144,Z3186⟩,⟨(R Z541 u107 107),(R u121 Z1274 121),Z2370,Z3743⟩,⟨(R u7 Z723 7),(R (R Z1601 u96 96) u127 127),(R Z2593 u122 122),Z3969⟩⟩,⟨⟨⟨Z182,Z4090,Z182,Z182⟩,Z911,(R u101 Z1936 101),(R u57 Z2928 57)⟩,⟨Z443,(R Z1123 u94 94),Z2261,Z3317⟩,⟨Z582,(R (R Z1339 u94 94) u122 122),(R u63 (R u43 Z2401 43) 63),Z3903⟩,⟨(R u32 Z770 32),Z1728,Z2681,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4015,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z814 1),(R Z1788 u51 51),Z2753⟩,⟨⟨Z291,Z4119,Z291,Z291⟩,Z973,(R u56 Z2027 56),Z3095⟩,⟨Z472,Z1182,Z2329,Z3412⟩,⟨Z635,Z1423,Z2486,(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4037,(R u65 Z67 65),(R u65 Z67 65)⟩,Z871,Z1866,Z2796⟩,⟨⟨(R u7 Z338 7),(R Z4150 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1022,(R u121 Z2100 121),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z493,(R u57 Z1242 57),Z2353,Z3644⟩,⟨Z682,(R (R (R Z1471 u30 30) u31 31) u157 157),(R (R Z2565 u58 58) u178 178),Z3954⟩⟩,⟨⟨⟨Z155,Z4058,Z155,Z155⟩,Z897,(R u101 (R Z1904 u69 69) 101),(R u56 Z2865 56)⟩,⟨(R u1 Z389 1),Z1076,Z2152,(R (R Z3206 u94 94) u122 122)⟩,⟨Z548,(R u121 Z1280 121),Z2374,Z3823⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1666 1) 37),Z2643,Z3974⟩⟩,⟨⟨⟨Z186,(R Z4094 u51 51),Z186,Z186⟩,Z919,(R u101 Z1940 101),(R u121 Z2937 121)⟩,⟨Z450,(R Z1128 u94 94),Z2265,Z3322⟩,⟨Z588,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),Z2437,Z3907⟩,⟨(R u32 Z775 32),Z1734,Z2688,(R Z3994 u51 51)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4021,Z35,Z35⟩,(R u1 Z830 1),Z1818,(R u56 Z2764 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4123 u51 51),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z995 u28 28) u148 148),(R u56 Z2031 56),(R Z3099 u122 122)⟩,⟨Z478,(R u56 Z1195 56),Z2336,Z3449⟩,⟨(R Z651 u69 69),Z1430,(R u57 Z2497 57),Z3940⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4041,(R u65 Z71 65),(R u65 Z71 65)⟩,Z877,Z1870,(R Z2802 u120 120)⟩,⟨⟨(R u71 Z361 71),Z4156,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1028,Z2124,(R u121 Z3149 121)⟩,⟨Z499,(R u57 Z1250 57),Z2359,Z3663⟩,⟨Z691,(R Z1494 u94 94),Z2570,Z3960⟩⟩,⟨⟨⟨Z159,Z4063,Z159,Z159⟩,Z903,(R u37 Z1909 37),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨(R u65 Z418 65),(R (R Z1100 u30 30) u150 150),(R Z2166 u122 122),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2382,Z3895⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1692 65) 101),Z2647,Z3980⟩⟩,⟨⟨⟨Z190,Z4100,Z190,Z190⟩,Z944,(R u37 (R u7 Z1962 7) 37),(R u121 Z2941 121)⟩,⟨Z454,(R (R Z1151 u31 31) u151 151),Z2269,Z3327⟩,⟨Z594,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3916⟩,⟨Z785,Z1752,(R Z2699 u120 120),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4025,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u65 Z849 65),(R (R Z1842 u44 44) u164 164),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z327 71),Z4129,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1010,(R Z2058 u120 120),(R Z3104 u122 122)⟩,⟨Z482,Z1209,Z2342,Z3505⟩,⟨Z659,Z1440,(R u121 Z2523 121),Z3944⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4047 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z881,(R u101 Z1890 101),(R u63 (R u56 Z2815 56) 63)⟩,⟨(R u71 Z365 71),Z1051,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u43 Z509 43),(R u121 Z1265 121),Z2366,Z3670⟩,⟨(R Z703 u94 94),(R Z1498 u94 94),(R Z2588 u122 122),Z3964⟩⟩,⟨⟨⟨Z164,Z4084,Z164,Z164⟩,Z907,(R u37 Z1913 37),(R u57 Z2924 57)⟩,⟨(R u65 Z431 65),Z1109,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3302⟩,⟨Z576,Z1328,(R u43 Z2389 43),Z3899⟩,⟨(R u32 Z761 32),Z1712,(R u56 Z2666 56),Z3985⟩⟩,⟨⟨⟨Z261,Z4107,Z261,Z261⟩,Z952,(R u101 (R u71 Z1988 71) 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z458,(R u71 Z1165 71),Z2276,Z3373⟩,⟨Z598,Z1384,Z2475,Z3922⟩,⟨Z797,Z1756,(R u37 Z2712 37),Z4005⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p830397 ok830397)
