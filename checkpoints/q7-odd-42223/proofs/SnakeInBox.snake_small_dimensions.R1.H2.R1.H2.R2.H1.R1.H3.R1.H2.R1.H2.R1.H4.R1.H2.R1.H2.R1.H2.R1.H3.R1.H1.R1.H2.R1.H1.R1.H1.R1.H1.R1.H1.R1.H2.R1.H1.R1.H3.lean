import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2292840 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14362001475) (lf 155653) (lf 155653)) (lf 26941055131685) (lf 101553901350691461298454544) (lf 7986798679)) (node (lf 1140957193) (lf 3959840787) (lf 8255168603) (lf 3293443)) (node (lf 119307817394325) (lf 11732417495893935505438) (lf 140202833862871) (lf 3211601)) (node (lf 35736342749213) (lf 43985364631620) (lf 8389500973) (lf 10469531676))) (node (node (node (lf 188423) (lf 14228774996) (lf 188423) (lf 188423)) (lf 3288719399) (lf 102157552558725185994768402) (lf 8389492828)) (node (lf 14027202705) (lf 1515689) (lf 68725987057749) (lf 3227925)) (node (lf 102815008792731) (lf 17114325167) (lf 123710025212121) (lf 3318163)) (node (lf 106113677910173) (lf 745551) (lf 62129856897071) (lf 11274936360))) (node (node (node (lf 110512261243017) (lf 131955623329876) (lf 110512261243017) (lf 110512261243017)) (lf 35737416622121) (lf 120960574849172) (lf 572024230268092478)) (node (lf 46731190542357) (lf 12752224443) (lf 139103053766869) (lf 3227943)) (node (lf 88521223397525) (lf 141300197728433) (lf 7248314404) (lf 12482723847)) (node (lf 8265006124671624773784) (lf 7315628109) (lf 62129789829168) (lf 117659287601196))) (node (node (node (lf 385041) (lf 139654083887216) (lf 385041) (lf 385041)) (lf 97318524526761) (lf 123709622509721) (lf 141304224686305)) (node (lf 14429708439) (lf 106115557073053) (lf 1826911) (lf 3350935)) (node (lf 4228112411) (lf 46734412128261) (lf 7449960491) (lf 105563317338136)) (node (lf 26940786647049) (lf 778319) (lf 8892402629997261095088) (lf 138550948364346)))) (node (node (node (node (lf 872488965) (lf 16912449603) (lf 872488965) (lf 872488965)) (lf 59926403915789) (lf 132506252353737) (lf 8389615675)) (node (lf 3288473609) (lf 1540280) (lf 14967087323) (lf 3211529)) (node (lf 7969822190145161576596) (lf 106115691405487) (lf 122610245099679) (lf 3342673)) (node (lf 18143888220177) (lf 114912455614661) (lf 139104396091597) (lf 116558702215196))) (node (node (node (lf 22541666164741) (lf 15034081376) (lf 22541666164741) (lf 22541666164741)) (lf 4228243499) (lf 46734814781461) (lf 139104127525053)) (node (lf 3422724115) (lf 12416524441) (lf 68725987057693) (lf 3277079)) (node (lf 119857371906203) (lf 35738356162593) (lf 123710025113761) (lf 3211631)) (node (lf 123708011454623) (lf 12175328519692063703106) (lf 69826438291503) (lf 123156577386536))) (node (node (node (lf 24740957921293) (lf 14362132566) (lf 24740957921293) (lf 24740957921293)) (lf 26941055115281) (lf 531472590289027094) (lf 140203773386943)) (node (lf 10537345173) (lf 12752216218) (lf 139103322218709) (lf 3244331)) (node (lf 121506840682645) (lf 9445602264933595545760) (lf 61029808136231) (lf 1695751)) (node (lf 24741763391493) (lf 14832771277) (lf 132507192107241) (lf 138550008840236))) (node (node (lf 385055) (lf 132503030849705) (lf 119311307448473) (lf 1157564759124345056)) (node (lf 18143619768329) (lf 16980091053) (lf 69825498701911) (lf 3342661)) (node (lf 6375858207) (lf 13691846853) (lf 68727060930667) (lf 13892780056)) (node (lf 26391030824968) (lf 1827023) (lf 1007735) (lf 12885549120)))) (node (node (node (node (lf 1409392645) (lf 116561655005256) (lf 1409392645) (lf 1409392645)) (lf 486415151055273996) (lf 8855378520966094717072) (lf 8255266875)) (node (lf 5436219409) (lf 12819308695) (lf 1810525) (lf 3195149)) (node (lf 1269787) (lf 17114341567) (lf 1843297) (lf 3178845)) (node (lf 53328528777233) (lf 7969930299079227113608) (lf 138554573168844) (lf 131951865233436))) (node (node (node (lf 40134926016521) (lf 16107823216) (lf 40134926016521) (lf 40134926016521)) (lf 7449600047) (lf 46734747664404) (lf 1153060608667254972)) (node (lf 5570224147) (lf 106115288604825) (lf 68725718491165) (lf 3326235)) (node (lf 18143888187405) (lf 35738289045536) (lf 8302034753247350751392) (lf 3342703)) (node (lf 123705863938193) (lf 14631420108) (lf 140203907735727) (lf 139649252048936))) (node (node (node (lf 9887797121270329483268) (lf 15033221216) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62125695672337) (lf 999917878962077846) (lf 1153061708313116862)) (node (lf 1237015) (lf 12685107357) (lf 139103322218653) (lf 3260721)) (node (lf 8117414157133615939724) (lf 565315) (lf 531485236082032678) (lf 835591)) (node (lf 1315075283132653572) (lf 13758931085) (lf 132507192074417) (lf 109963645616186))) (node (node (lf 1302673) (lf 132503030833321) (lf 1008925627905540248) (lf 1157563658807279808)) (node (lf 17593863946260) (lf 1564735) (lf 52232909938719) (lf 3342663)) (node (lf 14966595743) (lf 98530627489893313900199942) (lf 68726792478765) (lf 10201382936)) (node (lf 127555698237576) (lf 62128917192781) (lf 1007667) (lf 123158187999296)))) (node (node (node (node (lf 4630683653) (lf 131954818023496) (lf 4630683653) (lf 4630683653)) (lf 129754989961356) (lf 5704933395) (lf 68727664902236)) (node (lf 11879456905) (lf 1507478) (lf 68725718605909) (lf 3244303)) (node (lf 50031738724379) (lf 12819325087) (lf 53332622934096) (lf 3342685)) (node (lf 53330676293657) (lf 8560262142083443753096) (lf 62129856929895) (lf 102265856147496))) (node (node (node (lf 79791760605864921497911300) (lf 17047347326) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040583343) (lf 120960776315076) (lf 69826438225983)) (node (lf 15944596496403) (lf 549473243359494170) (lf 105181121531399715324264476) (lf 3326241)) (node (lf 3394345040695296950284) (lf 106115691421857) (lf 9445746396616225063072) (lf 10200743943)) (node (lf 123708011454617) (lf 7315529805) (lf 62129856946257) (lf 109962706092076))) (node (node (node (lf 112711552966797) (lf 16107044966) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446929) (lf 123709622509781) (lf 141304359002305)) (node (lf 10256524826167014998022) (lf 139100906021021) (lf 139103053652125) (lf 3277107)) (node (lf 2214846487) (lf 5167980613) (lf 15638003880) (lf 85772107743256)) (node (lf 1324114368627269638) (lf 8707854109071898083468) (lf 132507057660081) (lf 117660227125306))) (node (node (lf 1695903) (lf 106114751733905) (lf 6241869907) (lf 3227907)) (node (lf 84122774184073) (lf 69823350956079) (lf 105785658223678075989245982) (lf 3260747)) (node (lf 12819095703) (lf 1646665) (lf 68727060930637) (lf 92369446043676)) (node (lf 58827831877675) (lf 62128917192721) (lf 974951) (lf 139650862661696))))) (node (node (node (node (node (lf 548869) (lf 15033172035) (lf 548869) (lf 548869)) (lf 59926403964965) (lf 123709085556937) (lf 8523849851)) (node (lf 2214731789) (lf 168229171781650) (lf 6376087579) (lf 3326211)) (node (lf 119307280490633) (lf 11732696719620923834398) (lf 123710025162911) (lf 3244369)) (node (lf 35736342749209) (lf 40136872591368) (lf 7315497005) (lf 109961632350236))) (node (node (node (lf 319495) (lf 14362001487) (lf 319495) (lf 319495)) (lf 4228259887) (lf 1744981) (lf 141304224653533)) (node (lf 7674638256168252833928) (lf 1515673) (lf 53332555767837) (lf 3326229)) (node (lf 120407194837147) (lf 17114325151) (lf 141302345490653) (lf 3342687)) (node (lf 123705863954589) (lf 876623) (lf 69826572574767) (lf 13892911144))) (node (node (node (lf 92369178460297) (lf 138552693194836) (lf 92369178460297) (lf 92369178460297)) (lf 62125695688745) (lf 1761367) (lf 572022031244836926)) (node (lf 46730922074117) (lf 104466222637210) (lf 121510733455517) (lf 3309863)) (node (lf 86322065875085) (lf 141300197695665) (lf 557092) (lf 12885426183)) (node (lf 8265006124671624773776) (lf 6241755149) (lf 508967238280806448) (lf 123156845821996))) (node (node (node (lf 647185) (lf 139654889193596) (lf 647185) (lf 647185)) (lf 106114751783085) (lf 119311441666201) (lf 141304224686273)) (node (lf 117658348617879) (lf 139101174472877) (lf 53332690034775) (lf 3178821)) (node (lf 6375596059) (lf 5704818693) (lf 549499634927362090) (lf 10201096216)) (node (lf 26391030841380) (lf 909391) (lf 9445818464107209818288) (lf 139650460008506)))) (node (node (node (node (lf 1409359877) (lf 17046683715) (lf 1409359877) (lf 1409359877)) (lf 216197523944275980) (lf 123709085524113) (lf 8523833451)) (node (lf 5435957257) (lf 12617973908) (lf 14832853147) (lf 3227913)) (node (lf 7969822186296669536392) (lf 106115691405471) (lf 140202699612319) (lf 3227987)) (node (lf 35736342732825) (lf 128106595147913) (lf 139104396091565) (lf 117658213859356))) (node (node (node (lf 40133852209157) (lf 835663) (lf 40133852209157) (lf 40133852209157)) (lf 7449468971) (lf 51132995510293) (lf 140754468831452)) (node (lf 5570207763) (lf 12953526441) (lf 68725718556749) (lf 3195163)) (node (lf 119859250970779) (lf 35738289045536) (lf 141302345490593) (lf 3244399)) (node (lf 88521223381137) (lf 1695949) (lf 110620845065368920025317422) (lf 11275124776))) (node (node (node (lf 24740957888517) (lf 131955757547606) (lf 24740957888517) (lf 24740957888517)) (lf 62125695672361) (lf 531476438915268630) (lf 140754603065566)) (node (lf 117108525703317) (lf 12953559227) (lf 123709890928797) (lf 3309867)) (node (lf 121506572181645) (lf 9445602264933595480224) (lf 64878568857670) (lf 14227767303)) (node (lf 3020234789) (lf 15906513101) (lf 141303419363565) (lf 139649520484396))) (node (node (lf 647199) (lf 132504104607919) (lf 123709622395033) (lf 1157564759124345024)) (node (lf 18143619751945) (lf 16980091037) (lf 53332690001951) (lf 3162439)) (node (lf 10805829787) (lf 14228750533) (lf 62129722712109) (lf 116558433779736)) (node (lf 128105521160329) (lf 1958095) (lf 974931) (lf 13893107776)))) (node (node (node (node (lf 2483134469) (lf 117661166649416) (lf 2483134469) (lf 2483134469)) (lf 103365905588364) (lf 8855446076609906966672) (lf 8255135803)) (node (lf 2951695242168969035784) (lf 12752191638) (lf 53332555817045) (lf 3326221)) (node (lf 17044376608787) (lf 140200686117039) (lf 53332690051153) (lf 3195229)) (node (lf 53330676293661) (lf 8560226109437932765320) (lf 131957301805228) (lf 138548935098396))) (node (node (node (lf 40134926082057) (lf 16912449615) (lf 40134926082057) (lf 40134926082057)) (lf 4058562945784431853606) (lf 50583239688212) (lf 139104060407996)) (node (lf 5570256915) (lf 1531963) (lf 105180088500219139439820828) (lf 3178785)) (node (lf 51129505521685) (lf 35738289045536) (lf 9445746397716005191840) (lf 3252619)) (node (lf 123708011454621) (lf 1679437) (lf 131957436039342) (lf 102266124582956))) (node (node (node (lf 95118293082253) (lf 131956428636256) (lf 95118293082253) (lf 95118293082253)) (lf 35737416572945) (lf 122060287959190) (lf 140203706269886)) (node (lf 17044108140563) (lf 16980091067) (lf 139103053717709) (lf 3309873)) (node (lf 8117414157133615890572) (lf 581699) (lf 132506789159081) (lf 16107044871)) (node (lf 56628003282983) (lf 15906611405) (lf 141303419363537) (lf 12482895930))) (node (node (lf 1433745) (lf 106114751766673) (lf 1008925627771322520) (lf 3162371)) (node (lf 13745371906056) (lf 35738356244527) (lf 69825364418591) (lf 3162443)) (node (lf 10671579287) (lf 98531217785703672605851654) (lf 8389533805) (lf 131951596797976)) (node (lf 1044936280432255112) (lf 62127843418129) (lf 679987) (lf 12885737536)))) (node (node (node (node (lf 4630814725) (lf 138551887888456) (lf 4630814725) (lf 4630814725)) (lf 1062952877965025420) (lf 6107619411) (lf 8389607532)) (node (lf 14026940553) (lf 12752191638) (lf 51133398294557) (lf 3260687)) (node (lf 50031738707987) (lf 17114325179) (lf 53332622934048) (lf 3211615)) (node (lf 53330676293649) (lf 647245) (lf 69826572574827) (lf 105564391079976))) (node (node (node (lf 92919001391241) (lf 117661971955796) (lf 92919001391241) (lf 92919001391241)) (lf 1450033) (lf 990910679573102740) (lf 572024230805094494)) (node (lf 46730922074131) (lf 549473243359428634) (lf 123709890978005) (lf 3309861)) (node (lf 414348759850500116) (lf 141300197744829) (lf 7315431461) (lf 10469212167)) (node (lf 123708011454609) (lf 5436448781) (lf 62129856946225) (lf 11543371820))) (node (node (node (lf 112160656195725) (lf 16912449638) (lf 112160656195725) (lf 112160656195725)) (lf 91880723694654925561987088) (lf 119311441764553) (lf 141304358904033)) (node (lf 10256777031044682629126) (lf 12953559213) (lf 8265136760400524181660) (lf 3211583)) (node (lf 4228128799) (lf 5704851525) (lf 7449976939) (lf 92369177608216)) (node (lf 1384489) (lf 1695823) (lf 141303419314353) (lf 123157785346106))) (node (node (lf 1695919) (lf 132504104607913) (lf 8255152219) (lf 3252619)) (node (lf 119307280507029) (lf 69823350956063) (lf 123710025195735) (lf 3293515)) (node (lf 14966579351) (lf 44535120453701) (lf 68727060930605) (lf 94568469331996)) (node (lf 1342130966160048171) (lf 101553310987325458780586000) (lf 974935) (lf 13422362691))))) (node (node (node (node (node (lf 548883) (lf 835651) (lf 548883) (lf 548883)) (lf 26941055082509) (lf 132506252353741) (lf 8389615723)) (node (lf 5435957261) (lf 12685090965) (lf 6107586587) (lf 3350935)) (node (lf 119309428072601) (lf 11732696719070832476190) (lf 140202833862815) (lf 3260753)) (node (lf 53328528793625) (lf 43985364631560) (lf 68726792233005) (lf 10469629980))) (node (node (node (lf 581639) (lf 14362992726) (lf 581639) (lf 581639)) (lf 7449485359) (lf 51132995625029) (lf 141304224653501)) (node (lf 1543675923) (lf 12953526441) (lf 68725987057741) (lf 3211543)) (node (lf 120409073885339) (lf 9371810785588751483038) (lf 123710025212065) (lf 3309933)) (node (lf 106113677910169) (lf 745539) (lf 69826438324327) (lf 116559507521576))) (node (node (node (lf 109961364504713) (lf 139652204838996) (lf 109961364504713) (lf 109961364504713)) (lf 62126769446959) (lf 531476438915366982) (lf 141304358887615)) (node (lf 46731190509573) (lf 104466222637210) (lf 139103053766813) (lf 3326247)) (node (lf 121506572230805) (lf 7121298999747529801888) (lf 7248314404) (lf 548871)) (node (lf 8265006124671624741008) (lf 3984911095072614285324) (lf 62129789599792) (lf 11543560236))) (node (node (lf 253959) (lf 132503030849709) (lf 123709622493385) (lf 141304224555201)) (node (lf 1253401) (lf 139101174472861) (lf 69825498701915) (lf 3195205)) (node (lf 4228112407) (lf 97926090784102505085681668) (lf 1941613) (lf 109961363914776)) (node (lf 22542538801160) (lf 1712335) (lf 9445818464106941382832) (lf 12885450816)))) (node (node (node (node (lf 2483101701) (lf 13422420040) (lf 2483101701) (lf 2483101701)) (lf 486415151055323172) (lf 132505178546321) (lf 8523833435)) (node (lf 3288604689) (lf 1507476) (lf 14967070875) (lf 3326217)) (node (lf 7969822190145161576584) (lf 12953575599) (lf 140202699579551) (lf 3277139)) (node (lf 53328528777241) (lf 128107668971721) (lf 132507057627309) (lf 123155772080156))) (node (node (node (lf 22541666230281) (lf 1695846) (lf 22541666230281) (lf 22541666230281)) (lf 4228243495) (lf 50583239802948) (lf 140754468831420)) (node (lf 1812127763) (lf 12953526425) (lf 51132995575837) (lf 3244315)) (node (lf 1286173) (lf 4362584112) (lf 141302345441489) (lf 3285391)) (node (lf 123705863938201) (lf 1794253) (lf 110621361578709332567638062) (lf 131952670539816))) (node (node (node (lf 42334217805837) (lf 138552827412566) (lf 42334217805837) (lf 42334217805837)) (lf 35737416605713) (lf 122610110881943) (lf 140754603065534)) (node (lf 14295441557) (lf 106115557187757) (lf 139103322218701) (lf 3326251)) (node (lf 8117288054694580748428) (lf 9445602264933327044768) (lf 64878568857638) (lf 14362001415)) (node (lf 2751766533) (lf 14832738501) (lf 132507192107217) (lf 105565599039546))) (node (node (lf 647215) (lf 106114751766697) (lf 1008925627905638552) (lf 1157564759124213952)) (node (lf 144128933447761928) (lf 139100905906333) (lf 69825498701855) (lf 3211591)) (node (lf 10805829783) (lf 1630279) (lf 8389501035) (lf 117657945423896)) (node (lf 101166882300040) (lf 1712209) (lf 974899) (lf 116561118134336)))) (node (node (node (node (lf 4630618117) (lf 123158724870216) (lf 4630618117) (lf 4630618117)) (lf 129754989985965) (lf 5839167571) (lf 2072701)) (node (lf 10805715085) (lf 1556664) (lf 68725987057755) (lf 3162383)) (node (lf 32437673631771) (lf 140200686117023) (lf 53332690051105) (lf 3244381)) (node (lf 35736342700049) (lf 8560262138234951729288) (lf 138554371571884) (lf 139648446742556))) (node (node (node (lf 79790579942186610048679940) (lf 16913129596) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819243183) (lf 121510599237781) (lf 2089087)) (node (lf 3025491222364862709779) (lf 279255615845777434) (lf 105181121531399715726917660) (lf 3211553)) (node (lf 51129505521677) (lf 4362469408) (lf 9445746397716005126304) (lf 3187075)) (node (lf 106113677861009) (lf 5436448837) (lf 139654017433774) (lf 105564659515436))) (node (node (node (lf 112710479126669) (lf 138553498501216) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446953) (lf 118761685827734) (lf 141304359002353)) (node (lf 47830433718291) (lf 103916399599773) (lf 121510330736797) (lf 3326257)) (node (lf 1302559) (lf 680003) (lf 16108036296) (lf 16912449543)) (node (lf 1324083581899038726) (lf 14832738445) (lf 132507057856721) (lf 13893058618))) (node (node (lf 1695889) (lf 132504104607917) (lf 1794139) (lf 3187075)) (node (lf 17593863946248) (lf 35738356244511) (lf 105784551419033653416149022) (lf 3195211)) (node (lf 12819095707) (lf 13826064583) (lf 7584194637) (lf 138548666662936)) (node (lf 1044936280432255112) (lf 62128917192777) (lf 67078128812082) (lf 131954281152576)))) (node (node (node (node (lf 2508919334607006007301) (lf 139651399532616) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1433647) (lf 5839151123) (lf 8389607516)) (node (lf 11879587985) (lf 1556630) (lf 68725718605853) (lf 3293455)) (node (lf 10404368998033204142098) (lf 140200551866543) (lf 53332622835744) (lf 3244383)) (node (lf 87046200935750735069642768) (lf 630851) (lf 62129856929839) (lf 11274838056))) (node (node (node (lf 110511187435657) (lf 123159530176596) (lf 110511187435657) (lf 110511187435657)) (lf 26941189365801) (lf 120960776315028) (lf 572024230805094462)) (node (lf 46731190509587) (lf 549471593488007194) (lf 139103322218715) (lf 3162407)) (node (lf 414348759850500108) (lf 141300197744817) (lf 884804) (lf 11274616839)) (node (lf 7084274890716363292816) (lf 6241755205) (lf 62129722499121) (lf 13892943916))) (node (node (node (lf 139271) (lf 17046683750) (lf 139271) (lf 139271)) (lf 91882494582086001678942224) (lf 119311441764505) (lf 141304358904001)) (node (lf 10671562903) (lf 12953559197) (lf 9298167940976811344028) (lf 3277119)) (node (lf 6375612447) (lf 4899512325) (lf 7315742763) (lf 94568200896536)) (node (lf 26940786663461) (lf 663631) (lf 9445818464107210014928) (lf 12483084346))) (node (node (lf 113261375897744) (lf 132503030800529) (lf 6241869851) (lf 3260675)) (node (lf 88520954929289) (lf 69823216705583) (lf 140202833862875) (lf 3342667)) (node (lf 1318945) (lf 40136939708425) (lf 62129722466349) (lf 102265050841116)) (node (lf 1342130966965370923) (lf 101553901283135817486237712) (lf 8523800679) (lf 1695811))))) (node (node (node (node (node (lf 1161964988953313284) (lf 16107044931) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 59926672416805) (lf 132505178579089) (lf 8389615707)) (node (lf 2214731785) (lf 12617973908) (lf 4501428942933745877018) (lf 3178761)) (node (lf 6789122479188201341064) (lf 12953575611) (lf 140202699612375) (lf 3293521)) (node (lf 53330676293663) (lf 43985364615176) (lf 110016824881924623630434348) (lf 13892812828))) (node (node (node (lf 1122313) (lf 15033172047) (lf 1122313) (lf 1122313)) (lf 3154468903) (lf 51132995624981) (lf 141304224522429)) (node (lf 1812111379) (lf 12953526425) (lf 53332555702301) (lf 3227927)) (node (lf 102265185861787) (lf 1581121) (lf 123710025179345) (lf 3162479)) (node (lf 123705863954585) (lf 876635) (lf 69826438324271) (lf 117659019165736))) (node (node (node (lf 1155085) (lf 123159664394326) (lf 1155085) (lf 1155085)) (lf 35737416605737) (lf 531476438915366934) (lf 141304358756543)) (node (lf 10182981046450943836164) (lf 12617998490) (lf 123709890928845) (lf 3195179)) (node (lf 88521223348365) (lf 9445602264933595545776) (lf 7248314404) (lf 13422362631)) (node (lf 8265006124671490523280) (lf 14027432133) (lf 62129655382064) (lf 131952938975276))) (node (node (lf 385031) (lf 106114751783081) (lf 123709622493337) (lf 141303419248833)) (node (lf 18143619768341) (lf 12684992669) (lf 53332690034719) (lf 3227973)) (node (lf 6375596055) (lf 117111747322053) (lf 7584194667) (lf 10201194520)) (node (lf 26391030841352) (lf 1695943) (lf 9445818463007429755056) (lf 109964048269376)))) (node (node (node (node (lf 4630585349) (lf 13893173320) (lf 4630585349) (lf 4630585349)) (lf 486415151055323148) (lf 132506252353681) (lf 8523833403)) (node (lf 5436088337) (lf 1540244) (lf 122060556427418) (lf 3178765)) (node (lf 7969822190145161560200) (lf 12953575583) (lf 9371950412022486253726) (lf 3293523)) (node (lf 35736342732817) (lf 8560262142083443769540) (lf 139104127393965) (lf 10469818396))) (node (node (node (lf 40133852274697) (lf 16107044943) (lf 40133852274697) (lf 40133852274697)) (lf 7449468967) (lf 50583239802900) (lf 140754468700348)) (node (lf 3422740499) (lf 12416524441) (lf 68725718556701) (lf 3277083)) (node (lf 18143888236565) (lf 4362584096) (lf 9445746397716005191888) (lf 3309935)) (node (lf 106113677893777) (lf 1794255) (lf 110621361574202983892762670) (lf 138549740404776))) (node (node (node (lf 9887797112474236461060) (lf 139652339056726) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 62126769446957) (lf 122060287959238) (lf 140754602934462)) (node (lf 14295474325) (lf 12685107373) (lf 123709890863261) (lf 3178801)) (node (lf 8117414157133615939732) (lf 9445602263833815416992) (lf 64878098825254) (lf 15033171975)) (node (lf 3020201989) (lf 15906480325) (lf 141303419363561) (lf 12482797626))) (node (node (lf 9961593105864873607174) (lf 97318390276241) (lf 977398781112287384) (lf 1157564758318907584)) (node (lf 144128933447761928) (lf 9298023808194401632412) (lf 69825364451415) (lf 3227975)) (node (lf 12819112095) (lf 56630687899719) (lf 7315742765) (lf 123155503644696)) (node (lf 127555698294953) (lf 53331750395977) (lf 1007699) (lf 117660629778496)))) (node (node (node (node (lf 2483200005) (lf 13422608456) (lf 2483200005) (lf 2483200005)) (lf 1062952877965025420) (lf 6107603027) (lf 68727732019293)) (node (lf 10805715081) (lf 12752191638) (lf 53332555816989) (lf 3211535)) (node (lf 32437539397651) (lf 12819325103) (lf 53332555735073) (lf 3277149)) (node (lf 53328528744465) (lf 8560262142083443769480) (lf 1957999) (lf 94569274638376))) (node (node (node (lf 79791760533807327459983364) (lf 17046683727) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040468655) (lf 119311307415701) (lf 69827243663455)) (node (lf 1220629) (lf 549473243359494186) (lf 105181121517887267174711324) (lf 3277089)) (node (lf 144131132739452940) (lf 106115691421873) (lf 9445746397715736690848) (lf 3219847)) (node (lf 123705863905425) (lf 6241787981) (lf 1974385) (lf 11543273516))) (node (node (node (lf 112711552868493) (lf 139653010145376) (lf 112711552868493) (lf 112711552868493)) (lf 62125695639569) (lf 122060220711062) (lf 141304359002337)) (node (lf 47830836387863) (lf 139100906021037) (lf 139103053717661) (lf 3195187)) (node (lf 2214846491) (lf 1613893) (lf 16108036264) (lf 17046683655)) (node (lf 1324114368224616454) (lf 15906480269) (lf 132507057856689) (lf 116560715481146))) (node (node (lf 1433759) (lf 132503030833297) (lf 6376104027) (lf 3195139)) (node (lf 17593863929864) (lf 69823350956091) (lf 105785658228184424664121374) (lf 3244363)) (node (lf 14966579355) (lf 14362984647) (lf 7584194605) (lf 139648178307096)) (node (lf 32438747504683) (lf 53331750363153) (lf 1040503) (lf 138551351017536)))) (node (node (node (node (lf 73735) (lf 14227767375) (lf 73735) (lf 73735)) (lf 3288719403) (lf 6107586579) (lf 68727664902236)) (node (lf 14027071633) (lf 1581241) (lf 53332555767885) (lf 3326223)) (node (lf 10404369013426501148690) (lf 140200551866527) (lf 53332488618016) (lf 3277151)) (node (lf 87046201075363972919820304) (lf 745549) (lf 69826572574823) (lf 109962437656616))) (node (node (node (lf 110512261177481) (lf 14227914836) (lf 110512261177481) (lf 110512261177481)) (lf 35737416622125) (lf 118761551593620) (lf 572024230804963390)) (node (lf 15944596496389) (lf 4501284809600976371738) (lf 123709890977949) (lf 3211559)) (node (lf 414348759850450956) (lf 141300197744801) (lf 884772) (lf 11543085063)) (node (lf 8264866511433774596240) (lf 7315497029) (lf 62129789829200) (lf 116559775957036))) (node (node (node (lf 253969) (lf 138554572243056) (lf 253969) (lf 253969)) (lf 91882494649641645491191824) (lf 123709622509769) (lf 141304358772929)) (node (lf 14429659287) (lf 16980123837) (lf 9298167940976408625308) (lf 3309887)) (node (lf 2080595991) (lf 5704884293) (lf 8255299691) (lf 102264782405656)) (node (lf 26940786663433) (lf 647239) (lf 9445818464107210014896) (lf 131953878499386))) (node (node (lf 1187857) (lf 132504104607889) (lf 6376087635) (lf 3285391)) (node (lf 119307817394327) (lf 69823216705567) (lf 123710025195679) (lf 3178833)) (node (lf 18144022470681) (lf 44535120437257) (lf 8389501005) (lf 105563585773596)) (node (lf 1417261) (lf 101553901350691461298487312) (lf 8523800663) (lf 14227767363))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146a432c24f0659 0x147a433c49709c6 0xec2434c3f1094e 0x1932435c4c509b2) (w 0x68c03e486d8b62 0xb5410b486f8362 0x1a5439a86ce90e3 0x21d6304861a90e7)) (q (w 0x18aa43bc2df0c59 0x1ccc37b48798992 0x21ee00383a90cf2 0xec243ec0b7051d) (w 0xec243fc4bd099a 0x19e2440c4c109a6 0x19ee00386798cf6 0x1bc33b87370d2d))) (q (q (w 0xa8c1464883800e 0x221e093848e910b 0xcba444c2ab068d 0xec0f6488b8326) (w 0x223e066828c911b 0x103c29a48918546 0x22560cc832e9127 0xa2a44bc0c90519)) (q (w 0xd5c2184899816e 0x227602980a29137 0x1a7a44fc4a90a35 0x1bc4342c06f0d0a) (w 0x1bc6029821a8d3f 0xa3a450c2d1051d 0x48416148a3819e 0x1a5439a8686914b)))) (q (q (q (w 0x1f2453c06f0072 0x12bc30e48a9836e 0x133c25f83b09157 0x22be0c58334915b) (w 0x13a428d48b1848e 0x22d606882969167 0xa6245bc2f10529 0x64c28d48b981a2)) (q (w 0x18ba45ec4a31177 0x220431748bf89ae 0x2306265843c9103 0xa5414c817901c5) (w 0x231639b86f49187 0x231e03783a90d2e 0x4a2464c5a10b32 0x9ec2f248cb82ee))) (q (q (w 0xab4157879a919b 0x234632b87f0919f 0xa22469c409072d 0x1cdc36348d585b6) (w 0x1ed413d87c68d8f 0x9b413887f491af 0x1cdc35548d791ae 0x236625184328d57)) (q (w 0xdaa46dc4150861 0x23761cb8395078e 0xa2246fc58b0c59 0xabc14448e185be) (w 0x239613381f491c7 0x238a473c26700f9 0xc3414948e985be 0x8d40b7807c91d7))))) (q (q (q (q (w 0xc2e185807c846b 0xa6a476c2a90531 0x128c09f48ef8622 0x5be0b7829291e3) (w 0x186a479c6090c39 0x23de30188f58b02 0x223a47cc2a903e1 0xba447148fb855e)) (q (w 0x23fe2d8807c91fb 0x18aa480c2e90511 0xdac481c3cf079a 0x241e1918296920b) (w 0x18aa0fac27103e9 0xa3a484c5650922 0xb8c316490b85d2 0x243e331890d8b16))) (q (q (w 0xc56189831500f9 0x7ca488c6590692 0xbc414949138aa6 0x1e5432b8880922b) (w 0x14e2440c78d0f26 0x10f248bc40908d6 0xabc44b491989ae 0x247617588e29237)) (q (w 0xa3248fc2f10661 0xbac3174921819e 0x18ba492c4d11247 0x15740fe492789a2) (w 0xb020fec20b0422 0xb64317420b863a 0xabc064828a863b 0x24ae130807c9253)))) (q (q (q (w 0xc2a496c4e90c7d 0x32c48c43098612 0xc2e280864e8197 0x154c0f8492f8cae) (w 0x24ce09282c69263 0x1f449ac3170581 0xb0a49bc2c70242 0xbac1444939859e)) (q (w 0xa2249ec2a11277 0x1bd41d4493f8542 0x250e32c862c9283 0x23824a2c59f0b7d) (w 0xaac14448e18556 0x48418c82c2928f 0x252633088de8633 0x3244a5c2eb051d))) (q (q (w 0x16c413485e4929b 0x2104330883c929f 0x17b42f8863e92a3 0x255630782b692a7) (w 0x190632185e90c81 0x190e1c1808b0701 0x14f24abc415088d 0x21c19949598ab6)) (q (w 0x1c40e3495b8112 0x5d409341c18382 0x2576301861a838f 0x9644afc3f90b8d) (w 0x258e39b867692c3 0x25962cf84e90c81 0x1bce33a86f30751 0x8de04e823700f9)))))) (q (q (q (q (q (w 0x1f24b3c5890761 0x1f2135c27f04d6 0x5f4197426984d2 0x25ae16f862e92d3) (w 0x186a4a1c2df1285 0x1cb436e496d8ae6 0x1bc18286dd8d36 0x67401983fa92df)) (q (w 0x1a5433a86b30dfe 0x78c0f4822d00de 0xb2c1444675811e 0x25ce245812892e3) (w 0xa624bac4c10881 0x69c454497781be 0x25e606880f09153 0xcc079497b8532))) (q (q (w 0x25fe0b9812a92fb 0x1be24c0c0590435 0x1c5c33fc3a90cfe 0x260e0e481e88df3) (w 0x179a4c2c5f910b9 0x3f40f649878aa6 0x262602c815281fb 0x6344c5c03301ed)) (q (w 0x263e06f8296931b 0x10ca4c8c24f0669 0xd6c46d499386b6 0x265e2bb853e932b) (w 0x3c24ccc4a31325 0x37c22a499b8332 0x267e0c5832e933b 0x263237bc6f70751)))) (q (q (q (w 0x105421749a18182 0x26960c983349347 0x1bc37f87350d29 0x26a606f810a934f) (w 0x4aa4d5c0590431 0x33c145417782ee 0x26be066828a935b 0x91c19a49b185be)) (q (w 0x26d61b7854a9367 0x1ba4dbc24f1349 0x33c3ca46978d2e 0x26ee0c6851e9373) (w 0x96c439c87300dd 0x9cc131807c84b7 0x26fe1b7854e937b 0x14f24e0c2e70511))) (q (q (w 0x17bc21749c386b6 0x271e250842e938b 0xa1a4e4c59910f5 0xfd428f49cb85ba) (w 0x273e178829c939b 0xe124e8c30d0529 0x119421d49d387ee 0x130424749d58996)) (q (w 0x5be0b6816e93af 0xa4a4ecc45b0879 0x116c48c49db82da 0x27762b286329233) (w 0xea24efc2cf051d 0xaac14346fd8dfa 0x278e254861c93c3 0xa9447549e58c12))))) (q (q (q (q (w 0x1a2e399868a91d7 0x1a373c7330dcd 0x18fa339c7350ce6 0x138c22249e78c06) (w 0xfc0f949e98836 0x114a4f6c27d13d7 0x193a4f7c0d109c2 0x180c30e49f18636)) (q (w 0x27d6188829493e7 0x137626f83ad09b9 0xa6a26fc3f50b8d 0x1054224429b81ba) (w 0x27e62f7842c93ef 0xf942f249fb8c3a 0xec05149fd87d6 0xc84191807c93ff))) (q (q (w 0x239a501c64f1403 0xc3403e48e784f2 0xf241c74a05861e 0x17dc4c24a07879a) (w 0x2826244844e930b 0x282e2f383d30761 0x27ca506c5810c41 0x10a42a14a0f8922)) (q (w 0x284620a842c8853 0x178a456c8ad0ef9 0x103444e4a138b1a 0x285624582c2913b) (w 0x227613a81af1139 0x1ba34dc72d0d35 0x165c2e246dd8dba 0xc244524a1787da)))) (q (q (q (w 0x9cc13182e100fa 0x1a5439a86b2914b 0x13bc4634a1980de 0xc6c1604a1b89e6) (w 0x21c60298870943b 0x7ba49bc2d5126d 0x180c30c4a1f8aa6 0x288e020810e9443)) (q (w 0x1142456c7d51159 0x159410a445181be 0x289e1548294944b 0xa5a514c4890c9d) (w 0x38414b4a2b854e 0xd240d0807c945b 0x1ada517c27904ce 0x1ca235bc6d10e5a))) (q (q (w 0xea42d586f50e6e 0x1c33c86ac8da3 0xd5c2164679823a 0x28c609282c48deb) (w 0x28ce13b826500f9 0x28d6204845f0a5d 0xc5c14a4a378a02 0x28ee32d830a9473)) (q (w 0x8d251ec4fd0c9d 0x128430c4235813a 0x29062cb854c947f 0x1a521c35b0705) (w 0x231438d46778cee 0x203a462c4f50752 0x1b741804a458726 0x17040b482570603))))))) (q (q (q (q (q (q (w 0x18f42e082430c76 0x1c4b186a48dbb 0x1a6e34d806e92c7 0x1532523c9c50c39) (w 0x19741a64a498b3e 0x285c29a4a4b8622 0x5144b94a178ca2 0x16d61f585b4828b)) (q (w 0x16ca287c3e90a1d 0xf9420945b387d6 0x10461f284108827 0x194a11bc3eb046d) (w 0x8406d49738636 0x10061ee840081b7 0xfea1ffc3dd07fd 0x941b843fb87ba))) (q (q (w 0xdce012837286e3 0xda01ac01f0069 0x7c01c4037803e 0xd961a883648073) (w 0x13d227bc3e109ed 0xf8427c44f587c2 0x16be1f185ae89f3 0xff22d5c3e30b55)) (q (w 0xf8c2d643fd87ba 0x10861aa84208b5b 0x3620ebc02303ad 0x8c0ea40d98042) (w 0x76601181d883ab 0x27b2472c2a511c9 0x7c45349ed8aa6 0x1b461f186d0914f)))) (q (q (q (w 0x19d24fec9fd1415 0x1a0c003467587ba 0x19f633e80068d07 0x1ba003c681000d) (w 0x1a5403746818d32 0x1be34e806e8d2b 0xa0a34cc6d70505 0x1bec1d442838db2)) (q (w 0x1a7638684208753 0x108236bc70b0841 0x1cd437544218e1e 0x1af639a86bc8db3) (w 0x1a52375c7350e4d 0x1cdc34846958e6a 0x1b9639b86e48d23 0x19da37dc7370e25))) (q (q (w 0x1cdc4a046778e6e 0x1a6639b86988e17 0x1a82377c7330ddd 0x1ccc35346a18e66) (w 0x1b0639986c08d4f 0x1c1236bc7330dad 0x1cb433e47058e5a 0x1c1e39087068cfb)) (q (w 0x1ba003c721000d 0x1c841d4406f8e42 0x108639084208753 0x1a4a346c6e10d19) (w 0x1b8435146938dc2 0x1ac637086b08d47 0x1b1235cc6e10d71 0x1b8436646c58dc2))))) (q (q (q (q (w 0x1b5637086d48d9b 0xdc2341c6e10d05 0xd4c1b9437186a6 0xdc61ef837086e7) (w 0xdd21b9c3df06e5 0xf9c1bb437587ce 0x1b863c3888086ef 0xb1a33ac15b0ce9)) (q (w 0x181437b448b8916 0x188430d849d0962 0xf4c1e784408e1b 0x7ae0f582948e1f) (w 0x1c4e01e840d0145 0x14cc29884090cd5 0xec13781ec8e43 0xa5406e831700fa))) (q (q (w 0x9bc49543178532 0x1cb634287228e4f 0x57423b84f5011a 0x279c197832d0c3a) (w 0x15a446347338c06 0x196c29c4735848a 0x1e744414737881e 0x64c09d48818f42)) (q (w 0x72c0f4492b8952 0x282e2b2853e9283 0x265a526c24f0b8d 0x72c29f49978396) (w 0x29460fb8882949f 0x294e17884e10c9d 0xcca52ac2470659 0x4ac0a84a5784aa)))) (q (q (q (w 0x296e1f888c694b3 0x1584037872f0b55 0x183c31e82bf0456 0x297e20c842e94bb) (w 0x259e3de89670f8d 0x298612480490421 0x3da531c03303d1 0x231a532c02d032e)) (q (w 0x18c2533c4e509da 0x29ae1718a698b16 0x150a536c0c10f25 0x1bbc1b94a6f86b6) (w 0x167c31e4a718d02 0x24b253ac5fd14e7 0x166c3854a778bfe 0x29ee1f6853494f3))) (q (q (w 0x1bf253ec2f70659 0x2a062498a7f893e 0x29d2541c3570a85 0x183c53b4a858c1e) (w 0x304251842e950f 0x6640c5878c9513 0x2a361ad83869517 0x29da547ca4f0ef5)) (q (w 0x1c22548c60f05ee 0x1bcc37f4a938d06 0xbec3404a9587fa 0x35433d4a9785f2) (w 0x8400f80f29533 0x2a7620a8a889537 0x2a7e06b80d51105 0xa72550c7eb0761)))))) (q (q (q (q (q (w 0x2a743e04aa381a2 0x26f2552c77b0f86 0x2a9e1a78349061e 0x13c0fc86f30d1d) (w 0x1e22554c211041a 0x165c3264aab9246 0x2abe2e082f1155b 0x123a558c2f7133d)) (q (w 0x4ec28d811109c2 0x18ca559c0c10946 0x293a55ac2e90b16 0xa7c1444ab78aca) (w 0x18fa55dc2df1573 0x159c2e04abd85fe 0x10ba560c59b157f 0x14fa561c4170926))) (q (q (w 0x17f431d4ac58ace 0x2dc1464ac78b3e 0x2b2e20a84311593 0x2a12566c30f04d5) (w 0xbdc31f4acf85ee 0x2b4e2ba86f695a3 0xec256ac96b0f35 0xd7c3854ad78f46)) (q (w 0x2b6e562854715b3 0x19dc56ec4190be9 0x150a570c1cd15bf 0x2b8456ccac515b2) (w 0x10c41b1867695c7 0x2b9e2f9828115cb 0x168c31e4ae395c6 0x29e2574c60f05fa)))) (q (q (q (w 0x29e62e385c107e2 0x2bae2b5857d0e15 0x19da576c24b14f2 0x2af2577c0bb0186) (w 0x24a578c60f09da 0x2bce016825707f2 0x18ea57ac3550be9 0x1a5a57bc3e307c2)) (q (w 0x28640cf4af995be 0x56c0ae863e95f7 0x183c0b38abc95fb 0x258e4b180da957b) (w 0x121a57fc4150832 0x2c0620b849309ca 0x2b8a579c19715e5 0x2c165778b039586))) (q (q (w 0x36c583c28115b9 0x90434d86a91613 0x664548899b0666 0x2c2e17b860f15ee) (w 0x2c3620b8477085d 0x13d44d183bd11b5 0x3c2587c70b0e3e 0xcca588c18302ce)) (q (w 0x3c2589c253032a 0x2c563078afd157a 0x2be258bc11d14b9 0x218258ccaf51536) (w 0x1fd258dc6590cc6 0x2c6e58d87f90caa 0x2c7612082f30659 0xa458fc0db01e5))))) (q (q (q (q (w 0x2c8e17a832e9643 0x95419a4b258306 0x2c0a594c199164f 0x2a6c34b860f0bee) (w 0xd541a884309657 0x183c57b8b2a965b 0x17dc5748b2d162a 0x126c5868486965f)) (q (w 0x2b8c598c4170232 0x183c54d8b2d15ee 0x1acc34b819f0bee 0x2bdc54d8ae90d2a) (w 0x1ace2fb8b150c1e 0x2b7e34b8b2d15bd 0x2b7c599c2810ced 0x2cbc35980f70052))) (q (q (w 0x183c57b8ae90d2e 0x17dc5968b151536 0x3cc01486768d67 0x105420c8adf81b6) (w 0x1aa434b8b2d0bea 0x183c57b8a9b0d36 0x1a5c57385f7162a 0x2c5454d860f15ee)) (q (w 0x19ea573c5f7165a 0x1ab4357867f06c2 0x17cc20c8a5d023a 0x16a42d38433085e) (w 0xbf431f863d0a2a 0x183c57b818d15ce 0x2b0c5968b151536 0x10542fa43618bee)))) (q (q (q (w 0x1a6c3548add01b6 0x2bdc34b8b3315ee 0x147a356cb2d0c1e 0x47424f88d9076a) (w 0x36c35286ab0e16 0x29765618b2d015a 0xa04217868314fd 0x169c52e82bf0be6)) (q (w 0xbf431e8a870456 0x3c407b80290d5a 0x183c57b8ac306c2 0x17dc5968b151536) (w 0x1994331885286c3 0x1fc433087f48d5b 0x1acc1b086ad8d5a 0x2b8435f81d886c3))) (q (q (w 0x1afa359cb2d0c1e 0x10c40ec801b0cee 0x167c35985f30502 0x2a6c0f385c503d2) (w 0x23c0468061165a 0x1862fb802d01ee 0xd861b08a650d5a 0x1a5c34d8511161d)) (q (w 0x16dc574859b0cde 0x17dc3078af70c6a 0x2c5454d8b0a8d5b 0x12d2359c2f71626) (w 0x105446d842f077a 0x1a6c388871f09ea 0x12d253fcb0d0d2a 0xef456ec67f0e2e)))))))) (q (q (q (q (q (q (q (w 0x2cb420a88db085e 0x10bc1de843095cf 0x17cc20c8b169617 0x1c6c355870b1616) (w 0x16a42d38ae709ea 0x2c3435686b314fe 0x18fc31e8b13133e 0x2cb41b0832705ee)) (q (w 0x183c57b8a9b162a 0xa0458c43618bee 0x127c28c46ad8002 0x2cb433b4b0f87e2) (w 0x17d420a8b211536 0x16fc2ae82ba962f 0x3dc0ec85170b32 0x474385802903ca))) (q (q (w 0x2c2c18186770036 0x17cc21784311512 0x2b0c59686ad162e 0x1aac03786df0d86) (w 0x2a6c34d86a90d2e 0x2c5e585870a8d5b 0x1a5c35685ef0c22 0x1ab654d8ac3165a)) (q (w 0x2c6641b86590fd1 0x7a2590c2810be9 0x2afa597c0290036 0x2cbc33d86f70b3a) (w 0x2cb42188b0b1642 0x2afe1218a9b1586 0x2cb437e8b2d0d05 0xba43da4b339586)))) (q (q (q (w 0x15942b5863305be 0x2cca59ac59d0b82 0x13e458f8b0f0052 0x2b0c55f84150832) (w 0x2afe38d86a51536 0xad42228a5d01e1 0x14ec2e385130a2e 0x8ac117837303c6)) (q (w 0x90c21782310b42 0x8b415a45138862 0x3c40f180ad044e 0x17142e085170a76) (w 0x90c218842f0a26 0x144e11785c4844f 0x90c01983f503ce 0x1bf411386828b43))) (q (q (w 0x17bc2188b0b165e 0x2cb43768abf0be2 0x16841218a9b1586 0x171c1df8432844f) (w 0x89c38583f1093e 0x2c6c3568243166a 0x89e5618b2d1632 0xff428e8a9909f1)) (q (w 0x16865618b2d1616 0x1ab620a841901b5 0x1bfc38f86a90b42 0x66434a869b0d02) (w 0xf741f0851c8b43 0x2a6c59485a0957f 0x3dc014898b1336 0xcca58fc199157e))))) (q (q (q (q (w 0x2cde1208b3385e6 0x89e1138199163e 0xaec0f085610b81 0x2cb443d8ac50ace) (w 0x2c7c308887a963f 0xff258fcb2d1636 0xccc12a8a939526 0x147428d849f163e)) (q (w 0x59c069815f0052 0x262c07880f702ca 0x2a6c113806b030a 0x78a113cac3165a) (w 0x17142e3822f0a76 0x14ec2e04b1f8486 0x90c116823103c6 0x145c0788a5d0572))) (q (q (w 0x2cb43858697163e 0x3ca52eca9b1586 0x158405685c103c2 0x159c33b82b70572) (w 0x1b7c1818a9b158a 0xc0e54d806f0d2e 0x297418182431669 0x17b458d8363165a)) (q (w 0x10c421785fb0bd2 0x1b7e11385eb1616 0x34452ec9cf0665 0x147259ac25501e2) (w 0x1bfc38f83fd09f2 0x262c59b86950d36 0x19543a94b398332 0x66459a8b390eae)))) (q (q (q (w 0x2c2c2fd8ac30dbe 0x2afa36fc2270bd6 0x2c6658c8b358332 0x3c40b2815f0571) (w 0x17b42f486df030a 0x19d2113cb19044e 0x16bc2e085c50a76 0x1c4439784b5074e)) (q (w 0x954179869500de 0x1a6c2ce867e8bd3 0xcb233ac4b50e2e 0x2c2c593818b0bd2) (w 0x17ac2fc842f0862 0x1a6a2f4ca9b04aa 0x1b7e25a8717163a 0x2c6617482eb0ef5))) (q (q (w 0x171c2b285770c66 0x19da59dc6ff07f6 0x2cbc17986971642 0x1b7c309832d04aa) (w 0x954596842f0862 0x1ab44be46df8316 0x1a5434d8b3b0d52 0x954593818b1536)) (q (w 0x2a6c59386df163a 0x1aa456f45e98bd2 0x2a6c17986970d36 0xedc1da84328d5b) (w 0xcb256fc5c70dbf 0x2c2c20a84190d5a 0x17a612a8b2d0bd2 0x1ab617a818314ad)))))) (q (q (q (q (q (w 0x2c861ee83e30b89 0x17a612a86ad0bd2 0x2cee32b865510a5 0x2cec430866110ad) (w 0x234646887f8967b 0x2cfe32c866510ad 0x2cf459f85e911a1 0x65407b4227844e)) (q (w 0x299459f88d11683 0x89e1b08227005a 0xa3a1b0c3fd0a3d 0x66419a82471632) (w 0x146a5a1c0c1016e 0xa7c1454b4589ce 0xb7c175877e968f 0x3045a1887d1693))) (q (q (w 0x8400f80f49687 0x2d36249851a9697 0x1e525a7c2250c79 0x2d464a5878d0cae) (w 0x2d245a9c2f714a9 0x3ac1994b559632 0x2d541474b5783d2 0x2dc0608b4316a2)) (q (w 0x145c19a4227844e 0x9542e38419085e 0xbd40c38a569687 0x18cc175875896a3) (w 0x2d0c21785650946 0x167437b4b438832 0x2d6633b867b0d2e 0x2d6e0f1800d03cd)))) (q (q (q (w 0x1c2c360859903b1 0x2d6c11786970d02 0x171c2e083f116b2 0xbac319856512c2) (w 0x1ce43b18ac31686 0x26943ac8b510ece 0x252a5a1c76104aa 0x26943ac8b43016e)) (q (w 0x1d843b7877304aa 0x1ddc32c86570caa 0x2b765858adc9687 0x1dc25a8cb0d085e) (w 0xec25aecb43159e 0x2ad43ae4b5f9302 0x2d0c5ae877316a6 0x29e41fc8696956b))) (q (q (w 0x2aec3b04a798b8e 0x2d760c8851e9687 0x2d1a5b0c9dd14f1 0x2ad45a14b6385be) (w 0x2ca43ef4227844e 0x1f8c32b86550fb6 0x7640f34ab58ebe 0x1c241fd803316cb)) (q (w 0x95454b86850d82 0xb45a04b6785f6 0x1b7c2cf8b6696d3 0xbe412a85c70b82) (w 0x2da43e9874113ba 0x2dae306863e96cf 0x168c34b8a7f0e16 0x171c2e086df0b36))))) (q (q (q (q (w 0x60c0c589dd0bee 0x19bc2888b6714ae 0x1f3c3a085b704aa 0x2da431a83270fa6) (w 0x162c52787b296cf 0x2d9c3ef86330aca 0x2ad63af8ab510fa 0x2d9e3d988b10ef9)) (q (w 0x1d7c55a82e905d6 0x2db60b280f0956b 0x1d045b04b6f830a 0xd125b0c7d30f9e) (w 0x27742e04b71853e 0x34c014868293bb 0x2c3c07880f70dfa 0x168c5b084ed030a))) (q (q (w 0x1f3c3a089dd0b36 0x24024eecac30fa6 0x277412587b3053e 0x1f8c33187df05be) (w 0x1f3433287db0cb2 0x2d1a4eec75f156a 0x277405b80c11692 0x89c3af8ab50f9a)) (q (w 0x27765458334844f 0x2ad612582550f69 0x128c28d84e10c95 0x27743fc8b49031a) (w 0x2c3e17582df0a22 0x2d622f4cb690bd1 0x126c3268a0100fe 0x268c06a80d7165e)))) (q (q (q (w 0x1fbc2fd895711b6 0x1fc429a84e10a02 0x17a43f587f91692 0xfb42cb8b0f0dbe) (w 0x2ad42e385c107ba 0x18ac16f82e90aca 0x17a65968a9b0c5e 0x220a587c1990669)) (q (w 0x1ab458e8335032a 0x2ad439d87810f0a 0xb7c17482eb1692 0x30405d80c30c5e) (w 0x2caa2f4c5e916c3 0x183c57b8061165a 0x2cae2fb8ae9162a 0x262c3858b3115f5))) (q (q (w 0x170436f83fb0b36 0x1a5c596860f0b8e 0x2bee54d86850e12 0x13d42cd8415162d) (w 0x2bdc31f863d161a 0x2bac57d4b17965a 0x2d5455a87b51662 0xbdc31782df05d2)) (q (w 0x1a5c5968b2b162e 0x2ba403086850e46 0x183c57b8b151536 0xb40f44aeb8bee) (w 0x17a45b08aea9657 0x2bae55983b08bd3 0x1f1c58c87bd0b12 0xba40cc89dd048e))))))) (q (q (q (q (q (q (w 0x2baa5b0c51105d6 0x2d243f58589031a 0x2bae16f8b610fea 0x159417582e9151d) (w 0x193c27e8966951f 0xbc412387cb0f86 0x2a3c0c5899f066a 0x293c3da4b6185d2)) (q (w 0xba416f8aeb16c2 0x2bae31585650c5e 0x2baa5b0c5fb12ad 0x2a3c31545e98bd2) (w 0x20c41d84a8f8c5e 0x2dce2c5858f15d7 0x8f431e822f03c5 0x3da5bac60f05fa))) (q (q (w 0x14d20c4c02d0312 0x2adc3154b77880a 0xba45aa8ab10f6a 0x1fd25aac62f05be) (w 0x7a25bccaa10b12 0x2d542f44b7b8492 0xbac5b387cc8bd3 0x17a431782df05d2)) (q (w 0x268c3b645e9844e 0xbc409881350616 0x1dbc52a83350422 0x15940e58247134a) (w 0x18ac3b0875d0eb2 0x18bc16f82e905d6 0x2d4c3ae41358eee 0x18bc16f82e90ec2)))) (q (q (q (w 0x89c2f4875f026a 0x20f45948840826b 0x196432b86550fda 0xdcc22484f4844f) (w 0xcc074811b0166 0x7ec14081e7057e 0x183c0e6867b03b2 0x1b1c34086c10dde)) (q (w 0x2ce34d871f0d2e 0x298c2a383b507f5 0x60c34a86ff0166 0x18fc2e38ac10a22) (w 0x2b3c33783331626 0x183c19382f704aa 0xec2059c5f715d2 0x2ae43f643739042))) (q (q (w 0x7fc2c588410166 0x159440f87ff0e96 0x1a02059c227108a 0xfc41fc83650dce) (w 0x92c2e38a63165e 0x198c41e884115e2 0x1fb45ba85470cca 0x2cc3df8b530396)) (q (w 0x21142fb881f0e96 0x2dc2059c565044e 0x2cc319454785e2 0x95419640b38fae) (w 0x1fb455a8a7c8bd3 0x89c42282df05d2 0x2d5617b8894956b 0x21044a886630fda))))) (q (q (q (q (w 0x2cc1138845156a 0x62c4c840b38fae 0x1efc4588788844f 0xb7c17482eb0fda) (w 0x1dac059876b0c5e 0x5d432940b3826a 0xf5c0a8812b0a0a 0x17042cb8591075a)) (q (w 0x16dc33586710aca 0xf5e41a83b0826b 0x1b7c33a8a5f16b1 0x12d233ac5c10b8e) (w 0x14ec37984330e22 0x2da433a85750ace 0x9540e6828f016e 0x2b6c11786968e23))) (q (q (w 0xfec2894ab58b82 0x15d438587010d2e 0x7a40168513956a 0x2b1455aca6303c6) (w 0xfea388c2550e22 0x171c11789a7934e 0xa0433d4adb8b82 0x16bc2fc85f516b3)) (q (w 0x8bc03786810e5e 0xa0408d80b48b5f 0xccc5ab867b01d2 0x1c0c37f869505e6) (w 0xb42d785c507f6 0x298c0f181e90052 0x184c1d3839f04aa 0x11d44d583b0816b)))) (q (q (q (w 0x20243aa81350e22 0x144435688351066 0x1e4c2db83270ce2 0x1f844218255115e) (w 0x10c209ac0b30eea 0x1bf434184190176 0x16be2ba85670a76 0x46c179822b057d)) (q (w 0x1bfc33d86950502 0xcc01683fb0e06 0x2d208dc613073e 0x144e28982bf882e) (w 0x1c46068829f11dd 0x3c24fac29f13e9 0x19a25abc0bb01a6 0x2d9e2db851113ea))) (q (q (w 0x1a0433a80bb0cf5 0x2df605d887a96e3 0x2dc21f9c06107e6 0x171c1f98afb0182) (w 0x17dc57481cd0b5e 0xfce5608ab51582 0x2c5455ac0b7168d 0x218c2fb83f316e3)) (q (w 0x11d45b388550cbe 0x20cc404875507ae 0x26243c94b7f8fee 0x105c5618a89016e) (w 0x167c0ec81e29313 0x2bec31d86c30a76 0x1842188a7f00de 0x1e4c02c8153016e)))))) (q (q (q (q (q (w 0x105c2fb8ae90c1e 0x1d54404883307e6 0x2e040608b309703 0x20cc404875507e6) (w 0x218c2fb8b710c1e 0x2dfc5b388550cbe 0x8521f9c7f70fc2 0x2ad40784b678476)) (q (w 0x2d9a5bfc1850e22 0xc0a2c8c5b70b22 0x2c1433d85ed0176 0x1bf456c8611039a) (w 0x1a5c2c883b31312 0x18d45bf86850d02 0x20243aa85110cd2 0x90c3fb85b71066))) (q (q (w 0x30c33d430384ae 0x1a5c57183b38176 0xecc58b45918d02 0x1a0434b871f0a8e) (w 0x17dc3078b710d36 0xc0c42a865f10c6 0xfcc11d824304ae 0x1f8441988090eaa)) (q (w 0x1dd442181350fee 0x15f456f41358166 0xfce2ce85c08607 0x4d42bec9970f91) (w 0x1641ec41358166 0x2ce432e87f68bdb 0x17dc2fd8b0b10c6 0x217c41987550bd6)))) (q (q (q (w 0xa42d049899586 0x262c07b82f315bf 0x664359899b0666 0x2d645704ae394ca) (w 0x18f413a8546960b 0x14fc2b7855b0f92 0x20242a1835f0dfa 0x2c1259cc60f1066)) (q (w 0x1a0434b8b39039a 0x20cc40487550d0a 0x16a442d4b398c1e 0x183c59c82fd0c7a) (w 0x2b8c3fb865d10c6 0x1d545618a651312 0x1c6a571c85f1066 0x2d4427a85f315c2))) (q (q (w 0x8bc2d38ae703c6 0x18fc31e8b0d14fe 0x2da42fb860f05ee 0x196c3fb8863115e) (w 0x1d5457188550cce 0x2b8642f88331012 0x2c4a571c1991665 0x21f45704ae7939e)) (q (w 0x6340784ae18eea 0x262c56f80f6961b 0x6644cd82410d66 0x151c5a746b394ca) (w 0x1974431860f1672 0x29944c486b30fee 0x217c41987551586 0x29fc31f4adf8476))))) (q (q (q (q (w 0x183c55882f71667 0x218c5b482410bee 0x2154333865b0fee 0x2b7c59cc8330eaa) (w 0x9044414adf90be 0x19743fb8b6784a6 0x20243aa85f710c6 0x7ea5b8c85f1066)) (q (w 0x1a0412482bb0ac2 0x18f433d82250d92 0x1974431860f0a8e 0x1d545b88b670fee) (w 0x8ec42f88331012 0x30c3c9814f0222 0x2b7c05b80c10176 0xcca2a3c77515c2))) (q (q (w 0x2c522b0c2f50306 0xedc54946c98bee 0x3dc28d851d0052 0x6145888b571316) (w 0x196c32e88550fee 0x20243aa86c910c6 0x216a56fc05f10be 0x10ac1b04ae18bf2)) (q (w 0x14f25b8c35f06b6 0x19ec3818b71144a 0x30c05d88090eaa 0x196c42a87c90476) (w 0x117c3904a2590be 0x13cc019884d1036 0x2af431f80f509c2 0x2894431866d0c1e)))) (q (q (q (w 0x60c2b08a5515c2 0x2b7c02f832705ea 0x2bc202fc7750a8e 0x197442a88630bee) (w 0x151c02f87f70cce 0x210c3f0813510be 0xb9c2be405f8166 0x9544578793026b)) (q (w 0x1fdc16d857c8a8f 0x196c43145478a8e 0xcb40cc82f710aa 0x2624359457d866a) (w 0x20cc3aa8b691672 0x1f241738a6d10be 0x151c42f857d048e 0x3dc0148afe8afb))) (q (q (w 0x6340608a8901e2 0x199c16e88550f26 0x151c42f857d0fee 0x218a2a3c8090eaa) (w 0x5fc36480f10e22 0x15f616e87930182 0x151c2be8b250fed 0x1dd442187e100be)) (q (w 0x2c1415f405f8166 0x1a5c3408b290b22 0x1bf215fcb690d5a 0x17bc30886131616) (w 0x105c0e680b48a8f 0x1a142a38591057e 0x2d65948b690d5a 0x79a15fc5af0ce9))))))))) (q (q (q (q (q (q (q (q (w 0x14ec2e08adb0236 0xe7c20b8431163e 0x78a08dc255057e 0x1ab408d8ac50a26) (w 0x46e5b48255115e 0x25f41ad8aff0861 0x7a208dc6ad0236 0x46c15fc029039a)) (q (w 0x2b845948255016a 0x217c41988090eaa 0x2cca05ac7750fc2 0x183c57482f71652) (w 0x1d545b480b50bee 0x95445786ad1066 0x2d63ba87e110be 0x46e5798ae31105))) (q (q (w 0x1ab441988090eaa 0x117c208451384aa 0x215428085350a66 0x1f2402c80530a26) (w 0x9544578793132e 0x17dc431804710be 0x46a208c5fb109a 0x46e06180bb04aa)) (q (w 0x144e2828175142d 0x65407a80d115cd 0x8744418591805a 0x20243aa851300fa) (w 0x2ec12a88351066 0x220a289c7750186 0x218c57482f71626 0x14c08d88550a26)))) (q (q (q (w 0x11c4cb84110f92 0x2ec061814f02a6 0x20243aa80b5016e 0x22bc3c986ad1066) (w 0x1dd43f0885f04aa 0x9544578793026a 0x1942023c77510be 0x2d628088931402)) (q (w 0xa42d0824115c5 0x6644cd898b01ee 0x2a644ab411b96d2 0x14d42708501109a) (w 0x2c14537881b0812 0x1a1434086970a8e 0x4d641988090eaa 0x13f403e805314b1))) (q (q (w 0xcc54644118a0a 0x144e1f684091036 0x236c1b18b1d0269 0x144c29a8501109a) (w 0x46c42a886316d2 0x20cc3f085b715c2 0x1dd402f80470eaa 0x2c2208dc0b31086)) (q (w 0x29fc354899b1522 0x18fc5588b690d36 0x206a09ac60f05ee 0xcc2d0c5350812) (w 0x8bc57181e710aa 0x18f427081350482 0x46c30782f70c7e 0x1f84419875515c2))))) (q (q (q (q (w 0x210c02f80470eea 0xdc42a7411b8166 0xff4381885b0dde 0x140429a41358b6e) (w 0x4d428e88550a26 0x21344c5854306be 0x35c0f081df15c2 0x1b2407880f710c6)) (q (w 0x46c58881830ac2 0x11c3ba87e116d2 0x46e059884300be 0xb409acaa301e9) (w 0x2b8c19982f11106 0x20cc40487550332 0x15863ba80c30176 0x255c06880e714b9))) (q (q (w 0x19d62708501109a 0x14d2356c1950d01 0x158442a86750a26 0x1d545708b670eea) (w 0x30c05d88331012 0xb9c43e45138eea 0x144c4318b530f92 0x2c943ba80c10f26)) (q (w 0x17c3f080470236 0x11e05987751086 0x1fda08dc29f0699 0xd22289c86313ea) (w 0x19d61888561853e 0x2c0a359c79305ba 0x18434b860f1012 0x17dc57487551066)))) (q (q (q (w 0x2c5c17885608e23 0x1a5c30787f70e22 0x2ba4030869b0e3e 0x158641987550bee) (w 0x2bb4385856b15f5 0x1f24598824b0606 0x158416e82db0f26 0x20243aa80610d2e)) (q (w 0x2ba430787f71066 0xa7c4e540618bee 0x1e4c05b87f70607 0x206a030c0610182) (w 0xcc299884d08be 0x215407a84e109e6 0x2af45788afd0c7e 0x17dc307806105fe))) (q (q (w 0x1dd4421885f0a26 0x144e33a87f680c3 0x13e41fe87050e3d 0x105428f851b0dbe) (w 0x2a24251818d1342 0x16822b0c1891586 0x9ac068817b12fa 0xc4414f811b052e)) (q (w 0xa44c145a1906a 0x15842d088548e0b 0x1fdc28982dd0f26 0x1aca289c8630b6e) (w 0x218c3fb85130182 0x144c2be86748a27 0x144e3fb877510c6 0xa7c1a78acd0691)))))) (q (q (q (q (q (w 0x3c40258afe8ac3 0x2a24251818d027e 0x2d640c48af88afb 0x21ea2d0c1890d02) (w 0x169c2f982811616 0xbf40fb863d056e 0x138444946b38c1e 0x1c461788a050c7e)) (q (w 0x236c59786b30b41 0x8ec1358a2d109a 0x15f442a87110236 0xb6c3c987c91662) (w 0x1d5414f856105ba 0x17dc41a88331012 0xb742b0411b8c1e 0x20d406087930afb))) (q (q (w 0x1b2408d45a18fee 0x18428987f70b42 0x1dd442187e1008e 0x2b8a023c05f0166) (w 0x236c06d405f848a 0x229c3538001001e 0x96419a40618d02 0x46e2cc854a8167)) (q (w 0x147427c80d51101 0x1c7c030802b07ea 0x2b0c39e87a10d36 0x17c0cc80f71336) (w 0x1ea40cc80b31646 0x2d0202fc7b10cae 0x18fc2888a7f12b6 0xbdc3648ab10cde)))) (q (q (q (w 0x18d42fb860f15d2 0x1ebc39e87a100be 0x1de202fc3270f5a 0x17c05b80c11296) (w 0x1eba02fc75b0f5e 0x17c3cd80619576 0x1ea45aa87b080bf 0x198c33086550f36)) (q (w 0x1e943ad87af00be 0x1e5c113877880bf 0x2b5431782e905d6 0x144e3ad805f0f5e) (w 0x2acc1788a3d0f51 0x1de456b818b133e 0x18bc31582eb0b12 0x248c3bc45a18f62))) (q (q (w 0x1eb456a85a11562 0x1e943ad87af0a26 0x17e023879900be 0x231a289c0b71135) (w 0x16863dd873f0f6e 0x1ace54d8b2d118d 0x16fa388c60912d9 0x10b2390c3dd07c6)) (q (w 0x1462440c35506a2 0x1862441c3dd07c2 0x1dea44dc4ab0af2 0x12ca4adc2dd05b6) (w 0x28b44de46f98df2 0x2084178829f068a 0x26262cd863c9307 0x1a1250bc0b70605))))) (q (q (q (q (w 0x17a512c1890d92 0xbdc31e4a5d8e22 0xb9c3e14a6d8bee 0xb9c3e34a8d8f1a) (w 0x196c41b4a998f22 0xf8c413882f14da 0x2af60ca83349567 0x2b363a78803118d)) (q (w 0x2b563a98807118d 0x2b6e3ab880b118d 0x231c39983530891 0x1d1422488c495bf) (w 0x18fc0738adf004a 0x2b6c2fb82f7065e 0x109c5668ad50cb6 0x2c9455985910d66))) (q (q (w 0x12841e084990ada 0x182458e861b0c3a 0x13d406a887a918b 0x3c407b863f0052) (w 0x17dc359819f05fa 0x1c6c37e86b90d92 0x2c1c33d46b98e16 0x13e2559c2bf0d93)) (q (w 0xff428f8519030a 0x264c38587010e36 0x2b5656189a314ca 0x2aca570c4170859) (w 0x1ae401680f7011a 0x2ace37b86b98bee 0x2acc05d80c30d05 0x2b8e3fc856d0dfa)))) (q (q (q (w 0xf0424c87f10cb6 0x186c30e84af0942 0x1fd43f487e50e86 0x215a462c609118a) (w 0x214c37b865d0d72 0x2cb454d8327104e 0x20bc55988608d73 0x2cb435c86670cbe)) (q (w 0x21ea35cc3271536 0x2b9e3a788271006 0x1d4c403882f10f5 0x2ec0618ae70cce) (w 0x97c0f346b98d72 0x7c011805d00ce 0x19e37e86d50d06 0x1ae21d4c3a90e49))) (q (q (w 0x12841e084990ada 0x231443a861d095e 0x15b430d46b98c12 0x279a462c6090e4b) (w 0x21142fb8ae785ee 0x125423b883d0cb6 0x1a141e088c50dfa 0x2c942c8861b0c3a)) (q (w 0x1d2c30487ed163a 0xd12462c81f0ffe 0x204444e829f140a 0x145407b80270066) (w 0x299434282fd0c7e 0x2bc440f88210e96 0x20ea44eca1704ea 0x18ec31e84e91306))))))) (q (q (q (q (q (q (w 0x18242b8855b0f7e 0x227616e889c9307 0x7dc0e48b59056d 0x31a0e4c2fd16ea) (w 0x3d40f480a5002e 0xb453281970492 0x22743df81c90d0a 0x260c37e86f70d46)) (q (w 0x12a424a878905ba 0x2bc443a861d0782 0x197441e88450bee 0x207c42088c50cce) (w 0x297435c874b0ffe 0x231a0e4c05f0c12 0xcb42ad8afd04a6 0x17dc17b8a6d065e))) (q (q (w 0x1c443b9865b0eee 0x12841e084990ede 0x182458e861b0c3a 0x1d843b387390ec6) (w 0x1a8e25089f28493 0x199c32e876f0eee 0x150a35cc7110ee6 0x92244ec363039a)) (q (w 0x17c0e4876b0d72 0x10c40ac8afe8393 0x9261ad897d1316 0x12ac0c18231118d) (w 0xcd419686050c0e 0x17042c8861b0c42 0x1f3c3a086b984aa 0x23163e6875f0fa6)))) (q (q (q (w 0x1f8c250865b0fb5 0x23143ef895d0c42 0x23160e487d700be 0x260e12082f90659) (w 0x231c0c182fb065d 0x1f8c52ec983142f 0x128424c87db0cb6 0x16443e987cf0e82)) (q (w 0x6645b88ad495db 0x196c38587db0e02 0x18744fd87e30c0e 0x15fc3ef8aed13e6) (w 0x1f4c3e785730ada 0x91c5874ad58b22 0x1f5c56a805e95db 0x23140e487cd0ebe))) (q (q (w 0x128432f87da918b 0x15cc4ae86210fc6 0x1f6c35187e295ab 0x2b543ef86670cba) (w 0x7243eb805f118a 0x2a8402c8a588393 0x115a462c4fd0a0a 0x25f41c280d106da)) (q (w 0x102423787e70066 0x231429a853307da 0x2b5643a805e918b 0x1284413856d1599) (w 0x3da579c4ab0932 0x9945af4af98652 0x102429a84fd0822 0x2cb454d8249101a))))) (q (q (q (q (w 0x1e142b2889d07b6 0xaea124c6b3105e 0x1b340f381fb0652 0x1bf400f80231696) (w 0x1e044634265918e 0x21f4124480d8e76 0x126425785730ada 0x2c745928af30956)) (q (w 0x15b42d042498b22 0x2032579c4ab0932 0x92417387850ada 0x164458e8b2515e6) (w 0x9262558499095e 0x1ed4173887d1189 0x9243fa877f0fe2 0x12bc56a85730392))) (q (q (w 0x2b7a124c05f0942 0x44407382650e8a 0x17dc17b814f065e 0x1acc56d80b7084e) (w 0x12842578609101a 0x2c742c884ab0932 0x29b441b414f964a 0x15b40a7426587c6)) (q (w 0x29b20a7c60904ca 0xb9c3ca880d0ab6 0x2c945798265029e 0x12bc3048591163a) (w 0x2b8a0a7c4ab0932 0x53c3f487e50e86 0x12bc56a86090492 0x17c25584990942)))) (q (q (q (w 0x53e02f8ad50b02 0x2274124c4190cf5 0x22041d98881085e 0x14ec04681e884cb) (w 0xece016843301ee 0x1872132c2650ded 0x53e02f8609029e 0x1e021f9c24307e5)) (q (w 0x9d4430480d8606 0xa7c33a834f0f96 0x29b641586b2918b 0xae256ac2250da1) (w 0x2acc4624adf82ae 0x256c5968a9b064e 0xf6c2b0882e918b 0x128424c88c51567))) (q (q (w 0x256c2bf856d0c12 0x992462c8750b02 0x10bc20b8b2d1536 0x1b42a58a6c84cb) (w 0x9941ef83e300d6 0x10bc1d985eb082e 0x21d42bf856d118a 0xece30488aa84cb)) (q (w 0x174032819f1695 0x1c2c37b86b50cf6 0x203406180bb064e 0x128424c8ab3016e) (w 0x16044ad857f0ada 0x8bc11281e280bb 0x21d402e861c833f 0x15cc1d982650c12)))))) (q (q (q (q (q (w 0x17c0e4814f10ea 0xa457c82be80bb 0xaec15e82810cf6 0x5c2a1414f83f6) (w 0xa040638019002f 0x11f40fd814f057a 0x15b42c088c7093a 0x1a841e087ff0c12)) (q (w 0x207c03786cb0d02 0x182430d861d0e96 0x1fb45928591163a 0x2a9a0a7c05d00be) (w 0x20842b04265853e 0x45c33d46b59082 0x7dc11e82bd0e0a 0x5541358a4a857b))) (q (q (w 0x1d2c5128685108a 0x5560c4881f1042 0x8f415e870516b1 0x1bf437b829f02aa) (w 0x1efc1e0849d0ae2 0xb7416d861d0f12 0x1ffc3a586090d6a 0x55643a8841103e)) (q (w 0x2e424e857110f5 0x1e243df83c1017e 0x1ad416e82db0c3a 0x1d2c304887502aa) (w 0x53c388881f0ffe 0x1760e4805f00ba 0x53e17a8adf065d 0x1db405a80e111fd)))) (q (q (q (w 0x1da414e80d116c2 0xbc417b877709ee 0x231c03f8253065a 0x1c6c3b78b1d0e72) (w 0x2d63b387630e16 0xcbc0fd81570575 0x1b3405a82f514aa 0x2c743b387630dfa)) (q (w 0x186c38887730ada 0x187425584990942 0x2d63b587610c12 0x5560ac81670a35) (w 0x1dcc1d9857d0eb1 0x2d43b4876b0e22 0x17602f81c900ba 0x23d205ac56d118d))) (q (q (w 0xc8414e41578c12 0x1404282841101c6 0x224c50141598faa 0x1df40e487d502b2) (w 0x1f54132415980ba 0xaf62b087de84cb 0x2972208c6750fc5 0x25b43ef457d8b22)) (q (w 0x15b42be87e302b2 0x1f343e987cf0e82 0x12bc25584990c36 0x1d7c30e84a10fb6) (w 0x1ad602e805f0fae 0x1ad4366c5810f65 0x1ad602e805f0c36 0x1df435a82e70d99))))) (q (q (q (q (w 0x17c30e861b095e 0x83a35ac05d0fae 0x60c02788c70452 0x91c19a832d0e0a) (w 0x1f7c0ac880d8f66 0x1f6c379868f0d72 0x188425784a10956 0x16443e987cf0e82)) (q (w 0x18143af87d70f9a 0x1ad430187e30c0e 0x2df20acc05d00be 0x27ec21783bf0032) (w 0x1d040ac86b98c2e 0x1d7c3eb87d30f9e 0x181c30285ef00ba 0x20320acc05f0d6a))) (q (q (w 0x1df437982e70d1e 0x1d0431084af0956 0x1ae42c887d30f9e 0x17bc302860702b2) (w 0x1d0402f87cd0d6a 0x1d7c3eb87d30f9e 0x2574208415980ba 0x1ecc2bd82bc8823)) (q (w 0x9963ea841104ca 0xaf606084af148d 0x56413282dd0efa 0x1d7c3eb81c900be) (w 0x209c566405d80ba 0x726250861c82b3 0x16142b884990df9 0x12bc4f942658d0a)))) (q (q (q (w 0x1ad608c8b008823 0xe3629a838d0a65 0x17f42e081dd0a99 0x111c073851a8d73) (w 0x10542ff84e9138e 0xfc4464480d8942 0x23162e385c107f2 0x262a464c255115d)) (q (w 0x1ac437e48ff8316 0xadc15c855d023a 0x15762c08a4e823b 0x1ac613a82db069d) (w 0x280e2ff84e90c75 0x277a512c5970a95 0x101c5094a5d819a 0x1b943444a1384ee))) (q (q (w 0x13c434046e586ca 0x107443d4a6d8dee 0xa8c14c4aa78836 0x2b362b78a4e9567) (w 0x2b7e01480bf01ed 0x2b8e25d84fd0a65 0xdc2579c3690871 0x27bc28d469f8d3e)) (q (w 0x27242a549ef81e2 0xdc433b86ec9393 0x74c34f49c99392 0x1bda34fc54d0a96) (w 0x1a5a57cc3710dde 0x4fc0b080510d22 0xd5c1c84afb8276 0x2c1616782889607)))))))) (q (q (q (q (q (q (q (w 0xdc2134c27d04d1 0x61c1974b178dda 0x2896512864a963f 0xda2591c90306d1) (w 0x230a1e6c43d079a 0x5c42874b2f8542 0x2ce6464877c9667 0x16ca43fc7d510fd)) (q (w 0x9e41a745b38472 0x6641994279835e 0x2d6617487b29683 0x18ba5b3c4e90a31) (w 0x15dc2e04b718982 0x1594175862c96eb 0x2dfe174862c96fb 0xfe452d4b818b16))) (q (q (w 0x2e0e306863a94b7 0x7b25c2c4c10879 0x231a5c3c0270476 0x9c5814b6b96d6) (w 0x18344634b898a86 0x19043058a669717 0x2b4a5c6c59f14ea 0x9141994ad38ace)) (q (w 0x10542224b8f85f2 0x2e2e3058b8a9723 0x2e4e34a868f009d 0x2e5614a82f10c81) (w 0x10e25cbc3f50a39 0x26f41a34b239646 0x2e6e16d8ab89733 0x14f248fc17d123d)))) (q (q (q (w 0x15cc4ae4b9d86ae 0x13a4275896e973f 0x157e2af85f49743 0x17fc5d1c59f1369) (w 0x17f42cf854a974b 0x36605280d8974f 0x227a5d4c0b713dd 0x166c4634bab831a)) (q (w 0x181430d4bad8b46 0x91439a88c7175f 0x2ebe2b48bae8e6b 0x231a5d8c3570881) (w 0x2e625d9c2f905f6 0x2e660d781a1140a 0x28925dac4910879 0x66c19a4a2589c2))) (q (q (w 0x66c4634bb784a6 0xbc40be83449773 0xf0424a86f69777 0x18725dec61d0c36) (w 0x2f0624a8bbf8c0e 0x19ea460c0cf1181 0x15cc2e04bc38172 0x2f1e1b789f6978b)) (q (w 0x146a5e4c56d10f5 0x2f360cc8bcb8942 0x13e25e7c71b09ed 0x186a5e8c67f0e3e) (w 0x241a5e9c6050ae2 0xc44328490781ba 0x2f5e35f81d497ab 0x48c2474bd98cee))))) (q (q (q (q (w 0x22c043851c8247 0x22404585c697b7 0x2f7e20485e497bb 0x2f8613d82ab03dd) (w 0x2f8e26c85890c65 0x21e25f2c45d1339 0x140422948798b16 0x43c0b6810a97cf)) (q (w 0xaa406e810c8217 0x2fa61788a2682db 0x19ce33986e306c9 0x2efa5f5c4910c61) (w 0x12bc4fd4bbf893a 0x19643274bed86b6 0x7b4020855497df 0x2dc5d84bf183de))) (q (q (w 0x2fd607d829897e7 0x2fde24b84e50a35 0x228a392c6050e49 0xc441a34bf985ce) (w 0x271430c4bfb8cba 0x2ffe3c383b097fb 0x2660f7809903e1 0x29d2600c4af1345)) (q (w 0x245431f4c03916e 0x301e0b980e2980b 0x192a604c36b071d 0xa1a605c3eb07d2) (w 0x17f45244c0d85ce 0x30461838346981f 0x1bf2609c483023d 0x93c3e246d58daa)))) (q (q (q (w 0x93c3df4c158fe6 0x167c5ca4c178fda 0x93c3e04b9589d2 0xf3c1b54c198fde) (w 0x307618d82949837 0xa2a60fc2d30585 0x16e45014c2185a2 0x13a430186190a32)) (q (w 0x180c53a4c238942 0x309e0c98758984b 0xbe4614c5a90c79 0x7542a84c2b8bfa) (w 0x231c34085a50d82 0x15ec4ae45518bfa 0x30be302887a985b 0x10fa618c3210529))) (q (q (w 0x64c28f43cd879a 0x16cc325443f8952 0x30d62218b2e9867 0x166461bc1f90ac5) (w 0x30ee18d864c9873 0x18ea61ec5b50bc9 0x5e414a4c3f8c06 0x17bc22241798532)) (q (w 0x21ea620c4e914ee 0x1dd2621c35906ba 0x1c945de4c4591ee 0xfdc0cd851e988f) (w 0x312e16982889893 0xd1a626c0c11331 0x28b403e4a2f945e 0x1144724c4f940a)))))) (q (q (q (q (q (w 0x124431948e580e6 0x314e45b8a8498a3 0x9e651782791409 0x28be27484e515f1) (w 0x18ba57cc8390761 0x9540f14c5585a6 0x31661b8811a98af 0x272620b84191391)) (q (w 0xec262dc7d50761 0x198c5354c5d8f7a 0x234659f88d094d7 0x2c024b3cb7312cd) (w 0x198c4b54b018c1a 0x1ad630986b4967f 0xc5a4edc32313b5 0x20dc56d43178552))) (q (q (w 0x2bfe0108afe95b7 0x19ca553c355154d 0xa9413c467386a2 0x317e152897084f3) (w 0x299a517c3e1145d 0x184c5984a6787c2 0x2d7e1738b5e9663 0x29b250dc3e11435)) (q (w 0x8454f4a6d87c2 0x296e1ee8a5a953f 0x2e625d6c3e31759 0xf845d04b9985c2) (w 0x17fe2ff8c409743 0x2d42620c3511885 0x2c844624b5187c2 0x29fe1f08a7e918b)))) (q (q (q (w 0x1b7239ac2590e69 0xd4443d46dd95ee 0x2bfe1aa8afe9887 0x2d42517c353145d) (w 0x13043154b51965a 0x318e2c683d698c3 0x308250cca190339 0xcc07a4c658192)) (q (w 0x15fc24a88c698cf 0x180c392895d0c3a 0x15fc252862098d3 0x1a6c35480da98d7) (w 0x31be05280f498db 0xc52638c5810c3d 0x31ce1a7834904fe 0x3d263ac06f0e5d))) (q (q (w 0x18ea63bc197005a 0x152a63cc63f0462 0xf1c21d4a2f945e 0x297e05d8a5e878f) (w 0x274a499c2d51265 0xf4c31749d38062 0x163c1d84c7b8c5a 0x24cc02c83b098fb)) (q (w 0x32063018a7698ff 0x84a641c3770721 0x229616a8c7f114a 0x1704642c59f10b5) (w 0x8642b28c7d10c6 0x8ec16a893318fe 0x287416a8c7f0426 0x31fc10c4c8785aa))))) (q (q (q (q (w 0x318c42f4c8985aa 0x24cc6438c8918fa 0x322617882c0990f 0x2114645c9c31039) (w 0x138428789e708be 0xec2646c5350a72 0x30943fa4c8f9266 0x2142612c7f30ff2)) (q (w 0xccc51f817d191a 0x180c53a883f130a 0x215c2508bfc9923 0x5f40a98c8d016e) (w 0x324442289850666 0x32340be83329923 0x17f43018a3f10a6 0x3244420885910c2))) (q (q (w 0xf4c1e5866b184a 0x84c10c823b0aca 0x18545fc8933114a 0xc6450e8c8f190e) (w 0x85a452c2d518fe 0x229210bca330b1a 0x323c18c82171912 0x170210bc2d518fe)) (q (w 0x1eac3d682d58b3e 0x28e403e43198f62 0x40c02148a582f2 0x40e169893e8087) (w 0xa8460583250529 0x238403d80790c4a 0x24ce32a8c0a80f7 0x1654081807b127d)))) (q (q (q (w 0x934463407b8756 0x1ee03d87a29473 0x20e2612c2cf058d 0x18243018c5b12e6) (w 0xebc1f483ab07d6 0x318c2b2861b18ff 0x1ec5b9c3af16e6 0xbdc197407b9062)) (q (w 0x2f52647c193191b 0x20e2648c3e907d6 0x20b2649c5f71266 0x2dcc4184c958bf2) (w 0x2dcc55b87bc96e7 0x198c43b407b80f6 0xc0a43bc07b1062 0x16043de4b738192))) (q (q (w 0x12a45b98bfe992f 0x146a64cc3af0756 0x2eee2748a771776 0x20d464ccc9913e5) (w 0x20a432e86631072 0x20e464c88289937 0x326c43b88351922 0x27cc41a4c999062)) (q (w 0x14d441c849110ee 0x326433381b91922 0x21de41883e507d2 0x1ef464888f71071) (w 0x20d2648c66704ea 0x199c2f18c911576 0x20c41f2807b07d6 0x32661818bfe9923))))))) (q (q (q (q (q (q (w 0x25f407a80b7031a 0x116c068880f0066 0xfa41d5844f08ae 0x326e3f583e7075e) (w 0x20d4250858117f9 0x326264ec8211576 0xebc1d580b70182 0x20843b48c9d1933)) (q (w 0xf6c5618066993b 0x20d42508a5f0ffa 0x1ef413a85e30cc6 0x20c41f2807b07d6) (w 0x15fc2b688990fd6 0x227441a8c7f147e 0x9d416d85e30cc6 0x208414f8c9d0f7a))) (q (q (w 0x20c41f283eb1936 0x1da4648882900f6 0xc0a033c7eb10ee 0xb7c3184c9b819e) (w 0x146c41a84910cc6 0x63403d88311756 0xfac32e8bd4993b 0x198c5f54bd587d2)) (q (w 0x203464c88351346 0x2ffc16e8c9b1042 0x1ec1d783ab193a 0x20c45ea883909d2) (w 0x32444148067104a 0x19e3f588770ed2 0xa2416d88f70f79 0x12a44f948778556)))) (q (q (q (w 0x1e8c43b87ea97ab 0x19743318839106a 0x19c3d1827b0bc6 0x20c41f283eb0fd6) (w 0x61c634406780f6 0xf6c19a89830336 0x9c43d187fd0e92 0x178c11d88f70f7a)) (q (w 0xf941f586350cda 0x1854193807b1062 0x208243bc51100ce 0x160425087bd17f2) (w 0x279430d861d17fe 0xfac63f89730faa 0x2fae1d783e90756 0x1284634c35b13f5))) (q (q (w 0x2fae5f588389923 0x228264cc19b0d09 0x21dc5f54c9d819e 0x8ec178832c90ef) (w 0xfac32d85e30ca2 0x1ec41883e507d2 0x22bc64e8bfe97d7 0x316c29884670ed2)) (q (w 0xcb419a82f702fa 0xebc1f283e90756 0x1ccc2ad8a1a993f 0x1d241ed863f0c7a) (w 0x328630e83c10ffa 0x2fe45ff8bbf0169 0x94c3de8ca105f6 0xebc1d58c9f048e))))) (q (q (q (q (w 0x20a43fe874907b6 0x186c30e83c10922 0xa1a05ac98318fe 0x32860648c9f8546) (w 0xb9c2b6857d0ed2 0xf043fe874907b6 0x31fc30e8beb1072 0x12645ff8c971052)) (q (w 0x20e405a8821095e 0xeac30d861d17d6 0x2d663f8829075e 0x15f613888f50f79) (w 0x7b25f5c2e70429 0x2fb441080cd008a 0x1ef41468beb17fe 0xa84407857d11ea))) (q (q (w 0xeac05a87a30aa6 0x325403d83af00ea 0x21dc0338c7f1062 0x15f60ed8558816b) (w 0xf9c1f48459089d 0xdc345868090ef 0x74c0078087030e 0x91c0f181e9066a)) (q (w 0x154c41687a30a86 0x21e3a483db06f2 0xbac2be88e30f45 0xebc1d589a517fe) (w 0xca40c38b6a8afb 0x1d243fe8a6707b6 0x325e169828a96d7 0x2dac19782f718b6)))) (q (q (q (w 0xd6c2b78821019a 0x20e42a1853f077e 0x178c3d18655055e 0x8ec123823f049a) (w 0x394043880f0afa 0xebc1f283ab07d6 0x20d464987bd00f6 0x21e0338831016a)) (q (w 0x316c2bec2d30581 0x19545b5c83905ee 0xcbc11d82f10bc6 0xf941d583eb066a) (w 0x324e03d8831075e 0xebc0c9891d17fd 0x324c0cc87690756 0x20a403380b5106a))) (q (q (w 0x1e8c0e580869947 0x324c0cc87691946 0x2d441a87bd1052 0x176c10a408780ce) (w 0xba403d88310c5a 0x21e05a8087106a 0x324e26882d90c61 0x29f462d82d30c59)) (q (w 0xebc1d589331072 0x20c433085e30476 0x21c1f2807b07d6 0x19e03380b5106a) (w 0xb64043c9a517fd 0xebc1d58a7d18b6 0x20a441c87eb0476 0x24ce644832c816b)))))) (q (q (w 0x19842f080b50476 0x177432a86630fd6 0x20c41f583e500f6 0x29f43ea40b580ce) (w 0x20e43f5823b016a 0x17842ee86630caa 0x1ec41883e507d6 0xa8c14440b580ce)) (q (w 0xeac173808694fb 0xbba043c23b075e 0x1fac1518087112e 0xd0433689730682) (w 0x20a41f483eb14fa 0xf9c1f4844e810f 0x1947 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1823994134176776196),(11,4563574789),(26,9740061028098951421956),(27,9740205143287027277828),(28,9740205152083120300036),(33,977373488116531337),(35,66498742336049359281422377),(46,66498742336053757865033769),(47,66498742336053757865033852),(48,106114147385384),(51,15638061168),(55,14942214005766452543494),(61,15906496624),(67,9482761484152002191513),(76,127555698237585),(89,62126769307665),(90,16980238448),(101,1139529467276009625),(108,1252017190694215701),(109,1252047977422446610),(126,6789194545579070529687),(129,16980074665),(133,7969822189595405746312),(141,531486885618180166),(142,1360493835177742709519972781484735790412169234),(145,999920078253449373),(154,104455752327176),(162,121506639339669),(167,549474892626935839),(170,53332488216599),(171,8389091373),(172,554629177676250378731163729936),(182,7969754636151153696904),(183,12349350047),(187,122610177753243),(188,1507487),(196,184663529318678545),(207,61026049794084),(224,1008911880453062808),(227,105015843979419),(228,68727664812117),(234,161631296618535),(235,161635054714919),(236,161635054764071),(245,128105856704649),(250,8892375579808234807432),(254,90067113599800497725014028),(261,140200350539951),(267,113262248435869),(275,508942495040905241),(282,113262516904097),(283,131403519107230),(292,14647097646127872262148),(301,1582186420220897410657437207363590),(306,170159296078386367733228142054230097788934),(308,1085480771773603998),(309,1085480772847411358),(316,9445660813378018680989),(321,219906218287122),(333,104465953972377),(350,68725181227033),(351,26391030734853),(362,572019282331623472),(384,193137991266184144307630505990),(385,12953297044),(388,927847638929727632),(389,1153061707440644286),(394,1148531167630712976),(395,927844339186737305),(396,9372026945721246023720),(398,1153060607593242781),(432,831929559901807477600748306448),(434,11953868503918762827780),(440,179226167279687),(441,119860996178004),(442,1638599),(443,1753287),(454,77379849651506592546889888),(468,13466600604851732316226),(473,68725181472797),(483,8117540287063730528404),(486,118761551626388),(491,138553096503420),(505,508966138701799465),(509,12396644407632368042000),(510,12396716465226405969936),(511,12396716473473078755344),(512,12396716473473078722576),(520,69827377668125),(521,1080987069898653840),(528,14942268070955837972498),(532,46734814511125),(543,563003285104500765),(552,999917878962077849),(581,121510733250747),(622,1135030266232471708),(623,508966138030923824),(634,12913153249393756520478),(635,12913288357932669026334),(636,12913288357382577635358),(647,1144036915530088606),(649,108311895253074),(675,123314971882583162079371284),(680,1416237531397263164851898029510793257877110790),(686,8388976681),(687,531485786106380338),(688,9445818446512137928864),(702,16980099259),(712,35736879570961),(720,425883413369146834369548369936),(725,13503521126143666995246),(726,13503584177088541573166),(727,18777556445963634359867078745394298884),(729,16108085439),(730,17047609518),(756,62126769553449),(758,71334740861516989100040349),(767,572010484829044798),(800,69826371108926),(801,40136872591377),(825,25390246441303524050518020),(826,1153061705292939424),(827,1769950938648330244),(828,222849155454322850919979466756),(829,1787965337157812228),(830,1805979735667294212),(831,14794766178158820032578),(832,14610172612439680614406),(833,1842008532686258180),(834,15089787958356128956422),(837,3252489),(838,3350793),(840,3219725),(841,3350797),(842,14351918195407746891782),(843,14462598659850004201478),(844,216057927589906),(845,14794640053176776130566),(846,14757800630218742456338),(847,19608344257925553685004196707114811398),(848,3252501),(849,69827377766485),(851,3252503),(853,3219739),(854,980472087565787576298069237766),(856,9445818439364708245664),(857,17614096571487847502423012084151386128),(858,4685909893919564849181),(859,2498849),(860,38387564232380474206789669),(862,3186983),(864,3252519),(866,3350823),(867,3219755),(868,982961267783904628111357034500),(870,837764097080401978),(872,277332120402588647808542720046),(874,11252991316006586122306),(875,14647120165776485146642),(876,3187015),(878,21103969179245190470663636961108238342),(879,46734680629268),(880,64382236572881537769144348),(882,9777152703221035737092),(883,3252549),(885,3187055),(887,3252551),(888,8707709976289488380049),(889,14352044320389790793794),(890,108308070047826),(891,14610298737421724516418),(892,2150173130585465956269840052797468),(893,3219805),(894,15053020595190753755202),(898,216197523877076997),(899,3318097),(901,14499618272979467206722),(902,14610384315710249123869),(903,130306423758996),(904,8389533755),(905,72845197015620544632070284),(912,7584186447),(914,1024107),(915,927838841628598430),(918,12949965645805820968966),(921,21104030026468862605362723652014292998),(922,20771479569277307081933198623699615750),(923,77077913344507014825640081),(1030,4686035998007800537113),(1074,62126769553453),(1075,436899197472735261),(1076,508960089374457885),(1077,139103053660317),(1078,1153061708514181295),(1079,1013423177534283933),(1080,8707705472689861009553),(1081,11252865191024542220294),(1082,8389492795),(1083,123709488275663),(1084,9445872508951267549357),(1085,262470492037476332790507159556),(1086,1540117),(1087,1139534415615443002),(1088,6174711875),(1089,6510313551),(1090,1253524),(1091,8191345281054069211292),(1092,9445602264933595480233),(1093,53330676531229),(1094,828759099802067089),(1095,14295695513),(1096,1745049),(1097,77380144799411771899379857),(1098,53330676531225),(1099,12349317273),(1100,12617973781),(1101,563017031214604365),(1102,5704589317),(1103,563003286043754525),(1104,12550643860),(1105,14295728285),(1106,113262248525968),(1107,193140408490553001469529890820),(1108,1013423177534283929),(1109,68727664713757),(1110,1013431424675954716),(1111,35737349365785),(1112,292758717542408217),(1113,572010485164728352),(1114,12752191511),(1115,1507391),(1116,1507351),(1117,436900847075991581),(1118,436900846606229533),(1119,1153060607123488925),(1120,123709555384477),(1121,14362804376),(1122,2292179711394543328832672076382214),(1123,2150158270771006118235229424582662),(1124,508942494772469785),(1125,122610177507483),(1126,77380144857964063808299177),(1127,101715093749800),(1128,1157564200911634496),(1129,72846340934460285912662152),(1130,12953518253),(1131,797230050293841964),(1132,436895897662758932),(1133,47834460618772),(1134,8560262144282467025032),(1135,1153060609002537133),(1136,16980123817),(1137,12617851033),(1138,8560190076241323565208),(1139,927847637990056094),(1140,139101174309017),(1141,106114617516182),(1142,11342651542),(1143,140200686059670),(1144,3579051173862111870988),(1145,8389361723),(1146,8389607469),(1147,8523849773),(1148,127554691473544),(1149,14295572633),(1150,139099832131737),(1151,2693517391279308349460),(1152,16980050093),(1153,140754468577477),(1154,140754468634821),(1155,140200081875097),(1156,140754467790941),(1157,16979959956),(1158,1153060609002578093),(1159,139104395731117),(1160,631425892194562421956713644176),(1161,8892235968219987648648),(1162,12349259839),(1163,77380144799410671112683673),(1164,9335020892328396300436),(1165,11342684313),(1166,139099563597977),(1167,105014165512240),(1168,14295695517),(1169,140754468700317),(1170,140754468741277),(1171,1153060607928795293),(1172,103365435695257),(1173,4612122903327317114900),(1174,4686022498754461622334),(1175,1148557008301646014),(1176,1085478023464296584),(1177,103366642901040),(1178,12617998511),(1179,927844339186638992),(1180,104466155413658),(1181,16980050077),(1182,16979927197),(1183,1540265),(1184,26391299301384),(1185,140204713017537),(1186,572019282331623504),(1187,12953551017),(1188,1139543211976917165),(1189,16979828884),(1190,16979828889),(1191,77380661380308926557708457),(1192,9482765981148183789652),(1193,69825297104947),(1194,571991241496346666),(1195,531476438915391510),(1196,7449960516),(1197,106115556016156),(1198,8523849836),(1199,508966138030718993),(1200,508966138030858257),(1201,25994340227052891329839108),(1202,4685981958111478079550),(1203,1139541012483276844),(1204,10805059646),(1205,140754468700353),(1206,8389607537),(1207,311984466277949301900057903110),(1208,12953542840),(1209,140203706269883),(1210,1139531116543770772),(1211,14429913241),(1212,83015275585556),(1213,101157217443860),(1214,328785314464317460),(1215,119859250946199),(1216,8707786544080424902813),(1217,69823350825001),(1218,2080887),(1219,77380144848943669944123561),(1220,4686022498755535527998),(1221,328785314934104084),(1222,3578997135614385790996),(1223,118210252177561),(1224,62126769414176),(1225,50583239729172),(1226,47834460659732),(1227,7583670313),(1228,436895897998303252),(1229,436884899660742676),(1230,118761685827737),(1231,35738288889881),(1232,3579051196402905620505),(1233,50583374045204),(1234,53330676416541),(1235,1947311891813782304172406491709446),(1236,7969961814927749578888),(1237,1062962224619167901),(1238,117110606332061),(1239,117110606332057),(1240,1139527816666611865),(1241,35737148137504),(1242,531485236082171977),(1243,508960088569258013),(1244,1144031413340717084),(1245,436899746758762521),(1246,927847637990088862),(1247,531481386717618214),(1248,12349448349),(1249,7248453705),(1250,67626139820052),(1251,563003285440184340),(1252,1315897791458709972967693498007826798248771588),(1253,106115221397652),(1254,508960090381426720),(1255,1228863),(1256,12953518255),(1257,436889300727308305),(1258,8301994210404001357972),(1259,1139532766214004890),(1260,990910129817329812),(1261,140200081891487),(1262,1008892082800427033),(1263,12550774932),(1264,106115489931412),(1265,68727664812061),(1266,68725986779165),(1267,572025880072405054),(1268,531478088451285062),(1269,8560194574893215719569),(1270,1085478023464296593),(1271,65289926796041414078832660),(1272,140754602934459),(1273,8523849820),(1274,2089153),(1275,531472590490353686),(1276,67626139820100),(1277,68725651447876),(1278,77380144830936419401334960),(1279,62870636635070971071570060),(1280,140201558532240),(1281,572024230268117079),(1282,113262651236496),(1283,8560284664479895593158),(1284,995415928669397190),(1285,1941540),(1286,8389361709),(1287,14832099453),(1288,50583374045252),(1289,9445818464105129156753),(1290,995415926924345531),(1291,172881056492390895521514969151974049710086),(1292,1947304454500553425822304321011718),(1293,2576128491667288936085706539925510),(1294,17114300603),(1295,1085478023464353961),(1296,69827377856604),(1297,65289410679062857581273236),(1298,9445881448522368933958),(1299,12752068761),(1300,1153061707172241598),(1301,106115624018070),(1302,118210252177567),(1303,2576158206762404706656200145076296),(1304,986392784616775837),(1305,1085480771773636766),(1306,77380144799411771899830473),(1307,77380661380305079072645321),(1308,144294678971646624732516993322805295824902),(1309,1148550411231879358),(1310,1153061707440677054),(1311,563017030879158357),(1312,131399559208998),(1313,46734143701000),(1314,70125372315537142977724488),(1315,68725651447828),(1316,572022031446237222),(1317,9408924951217289167008),(1318,508966136890007597),(1319,7248125993),(1320,12961311744027297408760744597151334404),(1321,140754601893951),(1322,35738289020969),(1323,508942496181854240),(1324,544759510679549847462653173900),(1325,2292174757820739162940200003551238),(1326,117110539133081),(1327,50583239335955),(1328,3984699404446899347473),(1329,328789163828871193),(1330,436871705521192977),(1331,2576128492272046993798200480104454),(1332,9445872508950931800237),(1333,1139543211641413805),(1334,8032096675049588280127517135863814),(1335,5704851492),(1336,252563344724350988826827685894),(1337,4686022498755535495230),(1338,572024230469492798),(1339,572024229395619902),(1340,172882219932017626141809767078320173989894),(1341,9445746397716004733009),(1342,1540249),(1343,20604981281222445425494349635869868038),(1344,123314344747336099095494722),(1345,1613860),(1346,572019281995743291),(1347,572010484828979259),(1348,436895898602283033),(1349,1008892082800304153),(1350,1008910226822627356),(1351,1153060607592046620),(1352,572010484829003835),(1353,2271830444867598520158666381901828),(1354,2271892346101135253292025345753104),(1355,119688341966159519812812806),(1356,1080967821934297116),(1357,1677885447),(1358,436896998315237401),(1359,215425143324316050159313223684),(1360,119860459208768),(1361,1556503),(1362,67707741879587684990943257),(1363,32039744327098153717252100),(1364,1204362755334259772948501501945650706158583812),(1365,9445872497405521985564),(1366,140754602672239),(1367,9445881445773925146672),(1368,571992890763616281),(1369,1253526),(1370,12953550869),(1371,15905169449),(1372,1581244),(1373,2072769),(1374,35737349333009),(1375,6510207008),(1376,69826572542000),(1377,53332421550100),(1378,7584178212),(1379,572024230469492830),(1380,1507349),(1381,101160908922948),(1382,7181017129),(1383,572019281995767867),(1384,4686022498754260115515),(1385,14610330273065281896514),(1386,277332120402588647808542720049),(1387,119860459012136),(1388,118781131146668675716104228),(1389,628911625031406149845175746576),(1390,168797668211071234014984479319514989953044),(1391,184665178854596613),(1392,50583642480708),(1393,77380661308244186231382176),(1394,118780098092961301709078534),(1395,4686036009553142227003),(1396,572022031445876783),(1397,131956026736752),(1398,436884901003075609),(1399,14499523684189595672582),(1400,572022030372134943),(1401,990910679573168328),(1402,67078128689202),(1403,69827176611919),(1404,139652608131198),(1405,1025940459859831862976757440235201404887678980),(1406,572024230804463647),(1407,382851600072499204),(1408,572010485097603098),(1409,7969930299079226622021),(1410,12550865069),(1411,549504031429976083),(1412,688331538433988636730353500183),(1413,46734747738132),(1414,436865108451442708),(1415,53330676416537),(1416,427877700808679444),(1417,292768063391211537),(1418,4686004451915929427988),(1419,215510050996295),(1420,139100904849436),(1421,1157564200911765568),(1422,35738087710761),(1423,53330676531231),(1424,7583948848),(1425,9445872497405791477960),(1426,35738087579673),(1427,62126769381408),(1428,508960088569225241),(1429,216195324518277137),(1430,5704802324),(1431,14362681496),(1432,409874299294556180),(1433,1144036915530088609),(1434,53331616079897),(1435,292766414526554144),(1436,56220806505173749917360153),(1437,1157565308946219104),(1438,1157564200911765600),(1439,139104395952321),(1440,436884902143983641),(1441,139098421985304),(1442,436899747496984607),(1443,12953550996),(1444,139100905013276),(1445,2147688455),(1446,436900847009046560),(1447,4686022498752112500783),(1448,307041169819196846699693965332),(1449,571992890763747369),(1450,572010483352559641),(1451,382823562593116179),(1452,1139514622056284204),(1453,26391030841349),(1454,436899746758762513),(1455,8707845100771185369245),(1456,51682885672982),(1457,16980123796),(1458,10847144908894574551048),(1459,572010485164728400),(1460,292756517445337105),(1461,628950012558776578367222718527),(1462,283744370790965268),(1463,436883800551792660),(1464,1153060607526346940),(1465,12953297049),(1466,62129789337645),(1467,77380144799411771899748512),(1468,9335119974268373172288),(1469,202684525636100104),(1470,140754468184173),(1471,140754468831405),(1472,140754468872365),(1473,572022031244836955),(1474,1139531116745236628),(1475,101166411554825),(1476,7969930299079225802761),(1477,2576170576490284032236265043787782),(1478,172882219830605574496700169146098136514566),(1479,572019279445483552),(1480,531476438915391558),(1481,1582216129874555527191914881269764),(1482,6788973838407111024727),(1483,508960090515644448),(1484,77378853383190530279874717),(1485,1581229),(1486,1613932),(1487,8523849841),(1488,240189082819596848264240037894),(1489,4686004481607575724105),(1490,572019281995948105),(1491,69826572509254),(1492,65289927030231347507757081),(1493,563003286043729945),(1494,2576145827663652890332513010057222),(1495,8389533803),(1496,120960574455877),(1497,21103644591356310488466182758950109190),(1498,118761551200349),(1499,53330676359185),(1500,144295842289536806560234485344763241545734),(1501,3914970574576625223016298763223127),(1502,119688268377364150849486914),(1503,8389353501),(1504,8389402715),(1505,119988322697587809748828164),(1506,68727060938800),(1507,4353895519991534002198),(1508,2535571098588731991607846312656900),(1509,563003286044188704),(1510,4612122919273994133529),(1511,14462814860124271362078),(1512,2555846082063747991168796903096350),(1513,8389484589),(1514,69827377766429),(1515,215507366379559),(1516,19948973304261589440970756),(1517,53332622319625),(1518,62129654865929),(1519,77380144857964064949215408),(1520,132506721984681),(1521,1139543210634739869),(1522,118211795796121),(1523,1148541614534877334),(1524,11342651455),(1525,129754184655005),(1526,68725181587485),(1527,1148557008100139198),(1528,1080965077451219097),(1529,120960573808661),(1530,119309360898197),(1531,572010485097168925),(1532,14295605405),(1533,9408924951217557668016),(1534,563009333223923732),(1535,119860458913820),(1536,562997787881611284),(1537,828732158612742247),(1538,6789077428896397181022),(1539,117658147291287),(1540,70125667485965818562945222),(1541,17181958351),(1542,101166680875156),(1543,69826572509222),(1544,9445602263834016809136),(1545,10404391531424638001170),(1546,864785694039261233),(1547,7822284272946888998961),(1548,7896071249241727221809),(1549,15906537669),(1550,17114292408),(1551,139100973129882),(1552,102816686514324),(1553,4686036006804564664405),(1554,12550774938),(1555,5756068751471416713240),(1556,4686022498754864070703),(1557,572024229798092847),(1558,69827377897517),(1559,2535605760909831982255543488135172),(1560,17114267823),(1561,1153061708447334591),(1562,11342643287),(1563,4501501009324950380589),(1564,36876406948854438727999533),(1565,140754603065531),(1566,77380624486820779138613422),(1567,572025880072536158),(1568,32039854985041848588976134),(1569,262470492037476334439774601220),(1570,1134990677504270360),(1571,14610384323408105685058),(1572,436899746289295377),(1573,16980074680),(1574,436895897998303257),(1575,7933027799333567053968),(1576,139104060145757),(1577,828732158008680507),(1578,140754468700347),(1579,508942494772543524),(1580,98531808239159261870604360),(1581,119860459159610),(1582,119860459044908),(1583,12953542825),(1584,1153060608667246805),(1585,9298244510966569345148),(1586,102816686514329),(1587,328785314934104086),(1588,68725651447881),(1589,8389402701),(1590,212949262507803467967247810566),(1591,144128933380644872),(1592,68727664771117),(1593,633902378027373624524971376800),(1594,13540261456164526620678),(1595,436871705521209361),(1596,572024230804963375),(1597,140754468577468),(1598,1139541012484047021),(1599,13892558971),(1600,572025878663061566),(1601,7969957324525483360392),(1602,1134976933408153711),(1603,927844339186638972),(1604,12617998399),(1605,1144024264971485269),(1606,69823350923296),(1607,572010483352559645),(1608,68725986992201),(1609,9445872506202488266909),(1610,1695863),(1611,139100771778708),(1612,1012664271464551554390421651462),(1613,14295769245),(1614,14295720093),(1615,12617719956),(1616,12617752729),(1617,14497276111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2292840,get4 s2292840 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2292840 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19c2ee80870bc1 0xfac1f2807b1062 0x5f42984087816a 0xfa44f983350922) (w 0x1fac11d8ca587ca 0x152a653c8351072 0x11141968ca98c72 0x8ec416841506de)) (q (w 0x178432d8839192a 0x20c42ee86670fd6 0x203c1f583e500f6 0x11842358821104a) (w 0x199c32d8ca708ce 0x19c2ee85e1010e 0xfac1f2807b1062 0x19f41414087816a))) (q (q (w 0x19f657786968507 0x18ec222836f0b55 0x11e423b8825101e 0x12cc43b8465074e) (w 0x1c2a2d5c5111042 0x1cc42d584990ada 0x2bf434286970e32 0x25742c883c10316)) (q (w 0x32944f983351306 0x8ec3fe874907b6 0x1fac64a80870ed2 0x196c41c86030cce) (w 0x1e8c05a88350bba 0xfac03385e104e2 0x203e03d883107ca 0x126438c87310b55)))) (q (q (q (w 0xbe42c288c70d0a 0x60c196895d17a6 0x27cc19a818b032a 0x180c40787bd194a) (w 0x325432d87eb1072 0x1ff43a483db0cce 0x19c2ee85e10476 0xfac1f2807b1062)) (q (w 0x21c3b480b5106a 0x16ae11d8b0e87b7 0x10c5ff898d1489 0xa2c64d80b7086e) (w 0xebc03a83e50756 0x10e3b487a307ce 0x10c4108581147d 0xd0c32e88390c06))) (q (q (w 0x16ac3f5827b0682 0x20a43b488350f7a 0x9d458787ea8087 0x1d641487690476) (w 0x328c410880d1049 0x2f545ff89cb019e 0x197441c83ab075e 0x16ac02187eb0686)) (q (w 0x17841ed882900ea 0x1ec41880670bba 0x2d441a83eb07ca 0x112a021c0870ed2) (w 0x5f402f406781a2 0x1ee16c82c080eb 0x21e1f483eb0ca5 0x327a05ac5e90085))))) (q (q (q (q (w 0x21c5b542d9819a 0xebc1d580b505e2 0x2ae43f540b5906a 0x1fac41a82df016a) (w 0xab44d740b5816a 0xd0e2bd861a8683 0x4aa1edc6531071 0x1e61d780790566)) (q (w 0x20e405a8b9f0085 0x316c1f483eb12e6 0x1e61d783ab00f2 0x1882095c22d03c5) (w 0x1ef21d5c5790962 0x10c55c82db0686 0xf6a1d7c0b518fe 0xbc449c87d505ee))) (q (q (w 0x186c2bd87bd065a 0x31fc03c83e907d6 0xebc3f58255016a 0xb9c65040798086) (w 0xebe2bc8620816b 0x25b21edc36f0889 0x1e8a1f2c04318fe 0x1aec0e8407980f2)) (q (w 0x1041e641d1800e 0x1e4152829487cf 0x1f54542882c87d3 0x10c1f482f1060e) (w 0x10de1fc8b5c87d7 0xfa41f583111071 0xbdc043883887d3 0x166c2b1408785e2)))) (q (q (q (w 0x15e61ab839287d7 0xcc22cdc1991321 0xa844804087810e 0x10c567882c8b57) (w 0x1da235dc7d50fd6 0x64c0cc8787129a 0x20e460586571052 0x93c15986bb010e)) (q (w 0xf9441a89010f7a 0x10c3f580790542 0x10c62587d48087 0xf9441a80790542) (w 0xb5c319404387d2 0x21e0ea854c80f3 0x2ffa1f2c0cd0879 0xfa626b84c109a6))) (q (q (w 0x1e4c26a84c307ad 0x1a9c06d46bb9086 0x146c1db851c8e33 0xe561ab83948e63) (w 0x2be23a4c3570875 0x12f45ff4769898a 0x1e8e25e8af88f0f 0x85a3dec62b099a)) (q (w 0x10c43742178086 0x1f6021807c8fab 0x24da184c0430611 0x10c48847eb8086) (w 0x203e02188a88ffb 0x28ca135c04304d5 0x10c18a48218086 0x20960218a00862b)))))) (q (q (q (q (q (w 0x281211ac0430469 0x10c1d848298086 0xc5e02183168763 0x26f2393c0430e4d) (w 0x10c2b0482d8086 0x20c60218b5e8ac3 0x2e62134c04304d1 0x10c13c48358086)) (q (w 0x20e60218c4e84f3 0x31ca437c043190d 0x10c63e48778086 0x239e02188e69153) (w 0x21aa452c0431149 0x1c9446340438086 0x147c23b84f890d7 0x24de39184f89223))) (q (q (w 0x31844b9c4d30761 0x130459149af8c56 0x272e0cc80f4937b 0xc2a500c4d31541) (w 0x2aa2502c5011866 0x301c1614a3388ea 0x2aa61ba844e948b 0x3d25aec0b701e1)) (q (w 0x237c3dc4b5f82ca 0x18bc262837291bf 0x215c268879496d7 0x20f426887889733) (w 0x30ce2d8807c9817 0x2094327864d0a1a 0x17e42fd88488a1b 0x282e5058632989f)))) (q (q (q (w 0x318632b865b10bd 0x1462639c4910c39 0xf1c29c4c7d87fa 0x134c2608af8878f) (w 0x108c1f486ba98ff 0x321e1de83808d77 0x2f7a64ac6550c5d 0x13ec57c4bdf8aa6)) (q (w 0x163c26c86329947 0x329e10b875e994b 0x2b52655c7590eba 0x6ac0874ad58ab6) (w 0x32b601e807c8357 0x289a0d5c03d0355 0x13141d84caf904a 0x1f44128a2c9963))) (q (q (w 0x37c2308be69967 0x32e22e80ca97cf 0x32d60da81a500f9 0x1e4a37ac4910de9) (w 0x25da170c7c905c2 0x1a8c3d24cb78552 0x32ee0c3851a9973 0x32f6319858b0cdd)) (q (w 0x1eca499c2471265 0x1f8265fc7c11522 0x18ba660c84d1522 0x330e2488cbd997a) (w 0x1a0454b82410665 0x1e2c548877c998b 0x944fb874c998f 0xf7c5384cc98042))))) (q (q (q (q (w 0x332e2748b9094e3 0x1a02666c2fb163d 0x2a5a667c181031e 0x8d40f64cd184a6) (w 0x335645c8b6099a7 0x2d8266bcb530fb5 0x26cc3e54cd981a2 0x1f0a66ec2e919b7)) (q (w 0x327c17482d319ae 0x14741298a9499bf 0x362670c3330e62 0x2e2c34d8b0b0d52) (w 0x1b42671c1870336 0x1cc4670824106de 0x2692368c3df0666 0x338c3684ce5848e))) (q (q (w 0x1904305860d0b52 0x1054274896514ee 0x112a368c3df06a6 0x1e0a4b2c021004a) (w 0x2ee44d94a7786de 0x85c3e44bb997a6 0x2004274844499c7 0x2862673c35306aa)) (q (w 0x33a6196832f04a6 0x1da245cc8b913ed 0x22dc52a4ceb98f6 0x32c663d8cb099db) (w 0x2aca677c2a31895 0x323c3ec4cf181be 0x25346778cf10f16 0x32fc6728cc699e7)))) (q (q (q (w 0x29f417482d319eb 0x33de4a68cf30886 0x33dc3518cf11099 0x3204368885a99f3) (w 0x33245b080d1122a 0x110c15180e51996 0x1b4667b8cf909d2 0x327a640cce50f7d)) (q (w 0x331c0668cf785a6 0x3202663c94d0f12 0x32fa640c0cd1202 0xba416989a5048e) (w 0xa8c6638c81193e 0x1f02640ccf30886 0x12a45dc878b05ce 0x27cc66684a5092a))) (q (q (w 0x180c0668c2b193e 0x208c40088491076 0x3204678884d0e9a 0x2edc4634bb98da2) (w 0x27cc2d284a5092a 0x20fc421881f187e 0x12544e988c6998f 0xdbc5e9858513a7)) (q (w 0x32fc30189f30c36 0x1f843e987dd0fa2 0x2a4422182d105ce 0x169425289d2997f) (w 0x1e0c61f89f306de 0x13a43c9878f0f0a 0x1f241678cc093a7 0x274c0c989b3113e))))))) (q (q (q (q (q (q (w 0x11a40668c9f197e 0x25944c18ccd198e 0x2ee4274844319ce 0x1e9a368c6d11902) (w 0x64c2518cf11166 0x2596368894d0ef2 0x1eba4e9cc650ef1 0x1b4421189651972)) (q (w 0x1ebc5ea877892cb 0x2a443cc82d305a2 0x117406687a7193e 0x117636889650f4a) (w 0x1f0c12389150659 0xa8c66f80fb1202 0x12bc650878c8da3 0xb4466b491593e6))) (q (q (w 0x12bc3c68915151a 0x1b46368885513e6 0xa8c368888f1079 0x31e222ec45d0f52) (w 0x2c04385869b0c16 0x4bc1da86a50d52 0x10b40aa80d90322 0x2d8428d8519085e)) (q (w 0x33c43f784e9082a 0x3944a6877f0946 0x4be3a187e50fd2 0x1fc409786a30fed) (w 0x223c3f6412f88ba 0x4be22e82a3025e 0x10bc05b8cdd0515 0x25343ca81930946)))) (q (q (q (w 0x30843f141918546 0xa8c30e845d8c12 0x94c5d046a590c6 0x227c19783350446) (w 0x1a943ca819313ca 0x218c25089c7016e 0x33c442784150322 0x1ec43fc88570eae)) (q (w 0x2112352c12f0323 0xa8c35286a9911e 0x183c568412f825e 0x30ac2d28a668d4b) (w 0x23b409746d18c7a 0x7ce13481f291db 0x301248ac6a31099 0x312a4b2c4450bde))) (q (q (w 0x1a8c3c949c78552 0xaa41464bb9917a 0x308663287e0980b 0x23b4640c0fb0519) (w 0x328613481ec91db 0x4be09782a911d9 0x7b2476ca1b158d 0x1ca42d64cb98e4e)) (q (w 0x331e2b98620997f 0x2d3266bc5770f95 0xfa43c44b4d89ca 0x337e048851c99bb) (w 0x1694463819b066a 0x12546158c3f199a 0x180c27489f3094a 0x183c17b892c99e7))))) (q (q (q (q (w 0x33d4496c7990f4e 0x25344bb828b05d2 0x2ee267cc2a3192e 0x25dc48a84e918ca) (w 0x20ec679884299f7 0x33ce40f874b0ffe 0x330267dc97719f6 0x2a443eb4cc18d46)) (q (w 0x2a464bb8cc11076 0x33061518cf919f6 0x2ee267cc2170f2d 0x33cc064891509d2) (w 0x33bc66082a312ee 0x29f41748cf4922b 0xa8c4bb892d129a 0xa8c48a8a91122a))) (q (q (w 0x24b612387b2922b 0x268a48ac8911229 0x3343bf87ed0946 0x33c43f780b70192) (w 0xcd248ac915110a 0x260c667832f19a2 0x2ee64bb88469523 0x24043198ab70f85)) (q (w 0x1244257885505a6 0x1e3441e8bb91346 0x1ea415180c9019a 0x2ee648a8885016e) (w 0xecc3e1890110a9 0x3343c6883d16a6 0x2ee43ed82a30192 0x24543d487f1110a)))) (q (q (q (w 0x2ee616787c8922b 0x25dc45e84e91091 0x334151878f107e 0x330644289150192) (w 0x2802668c165088d 0x33043f94a018982 0x245648a8851122a 0x18ca660c99d0fdd)) (q (w 0x19c4b24cf39402 0x1de42ae877a80cf 0xdbc274806692cb 0x33ee45b832e99eb) (w 0xdbc4084cfd8326 0xdbc0334cff8896 0x290e0138a429a03 0x340e31784c10761))) (q (q (w 0x26624abc95719fd 0x204c48d878b1592 0x32824ccc2a91076 0x33fe1548ab301ba) (w 0xaa413480dd0531 0x33d45ca88189a0b 0x1e3c4a6885a9a0f 0x146425184a11a13)) (q (w 0x20fc40b885907ea 0x33fc4cc84e91a0e 0x24541548375133a 0xdbc45c4999825e) (w 0x214441e8815108e 0x2454154899d1332 0x342245cc375025e 0x212a4cccc23117a)))))) (q (q (q (q (q (w 0x147c1da83631392 0x23742198553085e 0x1e2c05b81930946 0x212441d891b051a) (w 0xaa4411874d1002 0x23724cec37706f2 0xaa466a4c238aa6 0x2e544204cd589d2)) (q (w 0x216266ac2a919aa 0x13a466a883f1332 0x15dc3e14999933a 0x229411d826f0b82) (w 0x167c56787db03da 0x308c4cc885310a2 0x24541548cb706ee 0x265245cc8b9025e))) (q (q (w 0x223c45c4999816e 0xa3245cc9150552 0xaa407cc29901f2 0x1fd245cc9151172) (w 0x34043f38c23172a 0x32dc1bb87ef09d2 0xaa445c87f30fe2 0x33024cec12f122a)) (q (w 0x1043f3837519ea 0xaa409787f3133a 0x23ec45c87f1122a 0xfb4581412f922a) (w 0x64609781909173 0x2dc2174915980a 0x32dc4278415122a 0x215c48d87950946)))) (q (q (q (w 0xdd20c8c12f0322 0x644422438b8716 0x1ee2097c891025e 0xd8c2a1419186b6) (w 0x26760468cde922b 0x10b2581ca551519 0x2e2c5408519076a 0x32625cac19b0d0a)) (q (w 0x63c1994c05830e 0x13044b94c2384a6 0x33840c38b9492e7 0x182c30685a90b3e) (w 0x2e5631f86410bde 0xd7c1d4c3a90b0d 0xda2c3c53f0a86 0x18dc5174b5b96b6))) (q (q (w 0x9341994a2f8c16 0x16942c3819b1933 0x28bc31e8a750da2 0x13942a1835b06be) (w 0x1b4621585428b0f 0x29a2094c1750251 0xee41d44a2f85da 0xb0409482c68753)) (q (w 0x20243018af48253 0xf8c1f0864095eb 0xccc048851e9983 0x13b465d4cd58336) (w 0xd7c2c183c49977 0x15dc1fa8a4c99bf 0x6ac085807c949b 0xb5c65e41ab8192))))) (q (q (q (q (w 0x30360648c0c85af 0x338630684e50c7d 0xcca67ac86f0eb9 0x2d425c3c0f7170e) (w 0x273a5a8c5ef0c16 0x1a8c3ba49cf81a2 0x34262c786329a0f 0x2e2c4638bad0ac5)) (q (w 0x342e5f183b08ac7 0x972686c35f0865 0x332c06d487390e6 0x136a665c353000a) (w 0x85c3c64d0f942a 0x344e02481369a23 0x343e3178c7b1a1d 0x3da68ac6e706c9))) (q (q (w 0x169c37b40298052 0x1fac13b88708b4f 0x345e208878c90e3 0xf042ad849902b1) (w 0x28e65e98a389a33 0x346e26c84c51541 0xff401c868d0e11 0x3dc04586df06fe)) (q (w 0x2a82346c4330a3e 0x8b42a646df8b1e 0x347e52f86769a3b 0x1a14533870918f9) (w 0x2e562c38b9498fb 0x1dc2690c2d3051d 0x1d9c30a8a6f172a 0x4bc3b787390ec6)))) (q (q (q (w 0xbdc2be875e972b 0x2e560978b9505e2 0xbac613cc27065d 0x282e2488a0a9a47) (w 0x4bc3b78d23051d 0x1d7c1508c969a4b 0x4bc3ad8d2505ee 0x18fc2c387709a4b)) (q (w 0x1d9c30a842f0bde 0x282c05b87390ec6 0x40c3af45879a46 0x1d6c692858705ee) (w 0x161e097876f172a 0x1a32505caef1335 0x2e5646c80f7001e 0x3d4078800b114d))) (q (q (w 0xfe454b86a701b6 0x147c52f89cd09d2 0xbec0cc8b8f0a36 0x32f43db8a809a4b) (w 0x161a693c4910c16 0x91c4a04d29912a 0x34b61298b2a9a57 0x3da5a7cb4f10e5)) (q (w 0x15942a24d2f90fa 0x151607b842b0c66 0x1c24439803307f9 0x36c5054d318d0a) (w 0xbec54b86970d4e 0x2afc52f888105f2 0x282e0cc851b09d2 0x147c50580910669)))))))) (q (q (q (q (q (q (q (w 0x2d2c6948a0b8332 0x2bba699c5870332 0x127c69880f51996 0x17d2665cabf0d2e) (w 0x150c06d8425015e 0x3dc698851d09d2 0x127c12a887d01e2 0x1a146938a970d4e)) (q (w 0xbec17c8abf066a 0x6646998d291696 0x349e2c38d2d0b0e 0x161a696c8730669) (w 0x2242a24d31961e 0x2afc6938d2d1a62 0x6645a582f905f6 0x18bc33785b70b0e))) (q (q (w 0x15166948d330922 0xbc416087cf15dd 0xbec17c869705ee 0x260048b929a4f) (w 0x2b34696c93f0f31 0xbc469386b30582 0x127c17c82fb05ee 0x349e0cc8abf0926)) (q (w 0xa2c1508b2b0f31 0x2cae17b82f10582 0x2994696c2c11a59 0xbc46938b2b016e) (w 0xa841454b2b85ee 0x2cac1238d2c9a4f 0x151469982f705e2 0x34a42c381991696)))) (q (q (q (w 0x2cae67c87788a8b 0x32360cc8c8d0ef9 0x6645a58a0b065d 0x34a615088b499f3) (w 0xb4c64684a319f1 0x5e46504cf985d6 0x151467c85869943 0x2dc5888a7e8a8b)) (q (w 0x18541298241051e 0x1f0c2d587a90e9e 0x11a67cc60f0c7e 0x33e4199817d0086) (w 0x1e342c3812f0c2a 0x34443ed85ab0f52 0x1f6c17b85450f86 0x34b62a287c31a22))) (q (q (w 0x3ac56ecadd1389 0x17bc305860d03d2 0x7a43d44d318c7e 0x2d4461588509a67) (w 0x34c469980eb14fe 0x91c19981950306 0x200c41386150f52 0xb043ed4d318e9e)) (q (w 0x1ea46988b5305e2 0x15142c38d2d127e 0x2c4439684f49a5b 0x13d6199863f0482) (w 0x13d417d8719152d 0x13d60c580f10312 0x105c27a85ab0f51 0x297c21789c51346))))) (q (q (q (q (w 0x1d3c4138cbd0922 0x24fc3d444f58182 0x13d43e189b30e33 0x15142c38d2d0316) (w 0x1e3455887da8e5b 0x161c39682eb05a6 0x85c3ae45458a8a 0x1cb61dc851e8b0f)) (q (w 0x151465ec8951a0d 0x161c3ac4d2d825e 0x34ce5db8b8a9a63 0x127c665898b07f9) (w 0x17d405780da9997 0x150c21584251336 0x1c24665851d09d2 0x2c9c54b86850d4e))) (q (q (w 0x127c6998bb7066a 0xbec40488331416 0x10960cc8b4b05f2 0xff2215c56914b5) (w 0x1a9c38480db18ce 0xbe417d8a970d0a 0x36c5518c7681b7 0x2d3428f83b90856)) (q (w 0x2bdc4068a5f1102 0xbe417d82f1147e 0x36e25086030332 0x1862215c57f0c31) (w 0x36c21245698ada 0x1eba06dc1991696 0x36e06d84258d46 0x341c06d8aed0849)))) (q (q (q (w 0x36e09785451a5a 0x3dc212c0b71a4d 0x282e10b8792901b 0xbc452dc2a10529) (w 0x151406d8cbd169b 0x2a8c22340db825e 0xa6061802898cf 0x1f22636c02118d9)) (q (w 0x108c06d4cbd9382 0xcd206dc635064e 0x66407a8ccb83c2 0x22d66258775116a) (w 0x341e48089b30f65 0x22d43af87e10332 0x1eba45ac2f705e2 0x34ce6258d2d94b6))) (q (q (w 0xcd4646820511e1 0xa243d980b705d6 0x1f840cc85ab051a 0x22d4699875f0f32) (w 0x1dd245ac2f705e2 0x23c6193812f0afa 0x32360cc8ccb01ed 0x2dc06088a10f25)) (q (w 0xbc4478857d191a 0x228631a80db0d46 0x1a32665c2a10f5d 0x2b5a346c1991a4a) (w 0x1de43378589024a 0x1244251862f0c66 0x1e8407b800d0d1a 0x2d2c06d8635064e)))))) (q (q (q (q (q (w 0xa3c05b82a10332 0x228466582d3183e 0x1a8c45a82f111e2 0xc9c31a812f01b6) (w 0xa3c175877c801b 0x1e6464680b70182 0x343af87e10542 0xc9c09782f7116a)) (q (w 0x3635180db0c6a 0x1d72346c1cb0eb9 0x92466248a18b56 0x308c00d8cbb085e) (w 0x1ce446c81930946 0x92605b87670ec6 0x169a346c86f0d19 0x19dc33d869706be))) (q (q (w 0x10cc217801b0832 0x1d9c3b1873919aa 0x18f43ae8cc31586 0x2dc3078af114aa) (w 0x1dd40068d23051e 0x18d409780db0d46 0x1a343af45a7864e 0xa3c12487590b4e)) (q (w 0x1dd400680db1a46 0xc9c31a812f0d46 0x222c49e875881b7 0x1a8c3ba80db0eb6) (w 0xc9c31a812f001a 0x2152006c00d112a 0x34211854513e6 0x36e36883270c6a)))) (q (q (q (w 0x1264463856d0a7d 0x2da42a1835f0c3a 0x200c3a7882701b6 0x1dbc30182fb05f2) (w 0x34211854510aa 0x36e1938635025e 0x344420884f510a9 0x3417b87db0ede)) (q (w 0x9261938635025e 0x3412481cb0f85 0x345c42a40db81b6 0x151616982d10493) (w 0x3417b87db01b6 0x164468c861a81b7 0x1f6c4f98b251306 0x180c68b863d042e))) (q (q (w 0x4bc006876f01b6 0x1722d3c3270c6a 0x33e4021833302fa 0x13d43c68d110fb6) (w 0x108c3e185a710aa 0x343b780db03b6 0x29541938635025e 0xb9c12444f581b6)) (q (w 0x65434b424985d2 0x92452a87c28b4f 0x1c6400680db09ea 0x2a2c19740db801a) (w 0xbdc2a287da89eb 0x1a3611f8a388a8b 0x12ac24c832d164a 0x345c16887db13e6))))) (q (q (q (q (w 0x1f0c401874f104e 0x1dbc06d85450492 0x341938635025e 0xbac2a284f48493) (w 0x92442a812f0ede 0x3406d8635064e 0x1d7c167875c801b 0x9261698bb881b7)) (q (w 0x15161248b590fc1 0x12162428419023d 0x1b463cc82d10ef1 0x7ba437c4990c39) (w 0x154c0bc88b584d2 0x2d6620a83da91e3 0x15425dcc3530a95 0x13bc279857f0c86))) (q (q (w 0x1e2c1ad89c306de 0x30343e045518f02 0x154c4694c8d91ee 0x330e1bb884b11a7) (w 0x1e0c47b8c0d0f71 0x3356583887a998b 0x30ac33d8ccf0661 0x183c58381cf040e)) (q (w 0x150c4e1878b0f82 0x253448087d906b6 0x330442689c71002 0x26641464cf99992) (w 0x18de31b854a9333 0x217a67cc99919f1 0x11ac02088d314ea 0x3262688c3771036)))) (q (q (q (w 0xd7c2164c99831e 0x326450d8d17895a 0x18f4615863f0b4a 0x204c3c187b9082a) (w 0x330a68cc7fb0e8e 0x32644634a7394e6 0xa3405b8b0b0f22 0x13bc27988070f8e)) (q (w 0x30ac31f8a750b4a 0x10546648cc10c7a 0x11ac02088d314e6 0x34444a689011a32) (w 0xa52539c00d06ee 0x2374248838d19a6 0x19ac21180b7138a 0xe36235804111a6))) (q (q (w 0xe3408781b71149 0x217c2cf864109c2 0x1f84235804111a6 0x18d44bb83771036) (w 0x312c3e8438d8c1e 0x344660687c4914b 0x1e3a68cc78f11ee 0x180c4558c2d1a22)) (q (w 0x15dc45c85c6985b 0x24043e28c151596 0x234c42c8c2d10b6 0xddc424846b0082) (w 0xc9c0068977102e 0x19e31b8066902f 0x43a31bc24f16e9 0x18aa45cc1ad0192))))))) (q (q (q (q (q (q (w 0xddc1c948d3899a 0x9a44f5807c96eb 0x154c45a49eb8aa6 0x73c015801c916b) (w 0x2f1c426401d8096 0x33a2015c0d101be 0x2f1e4c1832f02ba 0x269e0168033134d)) (q (w 0x95462b81e903a6 0x3b655180ec982b 0x2eca616ca3107ad 0x14f262bc2551582) (w 0x16ec1964ce986a2 0x1ab60c186ac9a23 0x1e2a50cc15d1431 0x15944ae4d239382))) (q (q (w 0x260c34c86969a4b 0x13cc3404d338b22 0x34de268831c9a6b 0xec269cc2e91291) (w 0x18bc63d8d3b897a 0xba43dc4d3d85a6 0x350645487b89a7f 0x164a6a1c1ff0b25)) (q (w 0x351e3168d4598f6 0x7526a4c4d100e9 0x60c2d34d4b8d82 0x348e69187c08b4f) (w 0x10443e380b50f21 0x25b43d6855d0ee6 0x22642184d4d8c06 0x206c235838f06ae)))) (q (q (q (w 0x2e9c1b68415174a 0x353c4bb884c9a9f 0x17143f083ed0492 0x167c1518997159e) (w 0x1ebc42f877504aa 0x35362ab800d1a9a 0x1c942bf8499142d 0x180c30d89f30b22)) (q (w 0x10ae255842a942f 0x285a6a7c2170fbd 0x1d4c41788071856 0x285e3018b9f0f5a) (w 0x16bc20b84770859 0x2b1c17d8c150a76 0x30526a8c3b914ea 0x16bc33d85a716ae))) (q (q (w 0x354430686f70e16 0x17142e081d30772 0x167c44e8a491582 0x2024419885f04aa) (w 0x3428887af0eaa 0x29fa50bcd4d142e 0x16444648c158cfa 0x29d45638c2b05f6)) (q (w 0x7c0458c56958f 0x1bf436281d903ce 0x288467485c70932 0x2b0417c82550ae6) (w 0x124453d41d984aa 0x5f42b98a210b8e 0x76431f833309c2 0x18d4193866b001a))))) (q (q (q (q (w 0x180c44d825515ee 0x76650b87ab142e 0x18fa44dc03901e9 0xbdc6a74a7b978e) (w 0x285c0ec8858978f 0x76450b885a83b3 0x285e2f78adc83b3 0x18f431f85a314fd)) (q (w 0x182c3068a1695bb 0x315e05e867a942f 0x30326a6c8e31a61 0x10445c4d4f8542) (w 0x18f4688861a9173 0x1cd455e4d118c06 0x354e06889f69aa3 0xcca4e0c2a11381))) (q (q (w 0xa326aac19504b2 0x98403e4d578542 0x2f1c47b87c684c3 0x2f1e5cf84110f22) (w 0x89451c808d10e5 0x18f4196832f09e6 0x1264255860313ce 0x89439944f393e6)) (q (w 0x3428884f3065a 0x2f1c279c6030c7a 0x20bc3a981d903b6 0xa2251ccb9f100e) (w 0x167c31b8bc78492 0xbdc3f082a910b6 0xdbc1c64d598eea 0x321431e884d00ce)))) (q (q (q (w 0x3442d82af12ee 0x217c3ba8d59064e 0x22e21c6c1d91472 0xbc469648b988d6) (w 0x22645a84c8583b6 0xcbc127818b0492 0x3040784b51865a 0x2d443f04d598316)) (q (w 0x167c53a8acf0c82 0xe34642800d0a22 0x7641508a3910be 0x2e2a0ecca3910b6) (w 0x2c4456e4a399616 0x28e256eca170c7e 0x63c19a4a398bde 0x3216070807c96a3))) (q (q (w 0x2eb4463856b0b81 0x10544d18b0b0936 0x315e0628c569ab7 0x3576178857d03b1) (w 0x1f4c6ad89010f65 0x2a5c62b87410f9e 0x1f3c3e982fb05f2 0x263c3ec82550e82)) (q (w 0xbdc178875f0546 0x315c0c78d0698af 0x35743cc875f0546 0xfea62bc2f703b2) (w 0x341e2e085c50772 0x1a5437f859f1746 0x1f741278335031e 0x16ac4bb87b30fb2)))))) (q (q (q (q (q (w 0x1d7c3e987410552 0x342888c570206 0xbec17c82f703b2 0x75452487709747) (w 0x9540f34a498d82 0x315e00f80230e7a 0x1df26adc4cd0f0d 0x7646ae875f129a)) (q (w 0x1a025d1cba305ee 0x96412281811492 0x1d9c39c832d065e 0xa8c4804a498bd2) (w 0x292467781d89abb 0x219467a4cef9746 0xda267ac7590c2a 0x162c6314d5f87a2))) (q (q (w 0x278616d89e098c7 0x26fa6b0c2cf0429 0x9453849bf8c02 0x2d663008b5894e3) (w 0x21da652c2ed1949 0x131c1e348778cba 0x1760ed805c878f 0x26d261cc6111871)) (q (w 0x18044ab4d638c02 0x26040800892af 0x34f21d4c3dd0751 0x198446f4d658cc2) (w 0x2f1e1518bc691bf 0x23724d3c01f134d 0xd7400e48dd91f6 0x285e3018a16803b)))) (q (q (q (w 0x31f24e4c5eb1391 0x15ac61c48839106 0x2600f80089873 0x237200fc3dd134d) (w 0x2fc00e48dd8082 0x2fe20a89c8803b 0x7646778ba319e9 0x2e8c52449a78b6e)) (q (w 0x23450c49c98b6e 0x18fc50cc32f065a 0x183c3b3873915d2 0x2e8c4d389c90ebe) (w 0x269e00685110b6e 0x9541278d5d0f2d 0x2e8c19685b703b2 0x1f124e4c5b7134e))) (q (q (w 0x7642d587b3159e 0x2e8c196824f0b6e 0x2e8e2cf86369493 0x27242db89c703b1) (w 0x16dc52449a7934e 0x28424d3c9a71392 0x15d429e49c986be 0x32b41c84a4986be)) (q (w 0x269e2fb89a698fb 0x16dc677c5f703b1 0x2e2c43e8b6899eb 0x17042e28ac70772) (w 0x33d430a859f1772 0xbe417d800d0a22 0x2b1e12a89a71642 0x2c86178857d19e9))))) (q (q (q (q (w 0x1f7456382eb1671 0x269c67a8b210e82 0x2b1e2fb85e905ee 0x28e2590c2d31911) (w 0x355453a86411622 0x1eac2cf829d05e2 0x2d2c5c78ac70f42 0x3440608b2d0316)) (q (w 0xa5a53ac9a71ab2 0x2c4606882f10542 0x29d667a810314e9 0x2cac2b2824f0631) (w 0x18d43bc84d10c66 0x29d449f82d30b6e 0xb4c2fb800d158e 0x185456e431999ea))) (q (q (w 0x3304006851119ea 0x2cb44d385f71aaa 0x21f453ac9a71536 0x16ac4c887b295bb) (w 0x62c5588b398f32 0xc644d38ac719ea 0xbac17b8adc934f 0x2b1c67a87790f32)) (q (w 0x1df2563c9a70632 0x2c6256ec2f7127a 0x2dc6938d5590ca 0x269c5638add14ea) (w 0x31b218cccf50632 0x29f20afc15f015a 0xa8c14a49a7859e 0x2b1e2bf853c94eb)))) (q (q (q (w 0xbdc3af855d0b0d 0x1ce4006851114f6 0x180c45587590ece 0x35343af45878bee) (w 0x160417b80db1156 0x17dc18c861b09e6 0x180c3b187670e72 0x161e3ba85870eb6)) (q (w 0x29bc0f4818f006d 0x22740e582471366 0x2f1c36487e099eb 0x2a44345889d19ea) (w 0x2bdc45588090eaa 0x33d45e346c98bee 0x1d544198a910d16 0x1b2430786030fc2))) (q (q (w 0xb3c16889648d93 0x94011854e92cb 0xb444b287929523 0x259636481db14fa) (w 0x1df42ae8c0d0f65 0x2a4453d82f70fc2 0x34288896515ee 0x1e4a4b2c6c90bee)) (q (w 0x259430786031842 0x33e453946c98d92 0x22dc4b2c5f719e2 0x330a539c4110f5e) (w 0x30863d388130082 0x2376235855311b9 0x237440d836f00cd 0x1ebc6788377109a))))))))) (q (q (q (q (q (q (q (q (w 0x2d62033c5f70c06 0x31942a8c78b0aa2 0xddc66488dd198a 0x30ac57b89d319e2) (w 0x19c53985f7001a 0x1b242fb800d071a 0xbdc27949d38b0e 0x1e8439e879d0f32)) (q (w 0x2862632c5f70632 0x32345ac836f1952 0x30ac6628cc90aa2 0x17dc006851115ee) (w 0x3194678837711ba 0x341c6806714e6 0x161c4e986c90bee 0xac52181068aa3))) (q (q (w 0x22e4426881b06de 0x1e4c67880c9035a 0x19c53985510f5e 0xe3400685870d92) (w 0x104468c402b8bee 0x1eaa033c85b0ee2 0x18ca083c5f7102e 0xbdc653438d9152)) (q (w 0x135426183b08aa3 0x26fc61581d48987 0x161e2c58c9289ab 0x17b2364c25316a1) (w 0x11122f6c4050b1a 0x2eca222c4770836 0x357c0a948178afe 0x274e16889ac9173)))) (q (q (q (w 0x2602521c58d0bcd 0x26065188c2d18c6 0x17d2539cb03051d 0x1bfc1ff4b039a66) (w 0xb3c1604c2d8d2a 0x2e765ce843898cb 0x3ca490c2a11241 0x15c437e4c8d9546)) (q (w 0x2b522b8c4950b0a 0x25744f983c108ee 0xb0c603829c95ab 0x29a61748a688587) (w 0x26b245fc2eb117d 0x10d431749ad85d6 0xae2649c2d3192e 0x183c08a84ed12a6))) (q (q (w 0xb44167877a92a7 0x1de41738796992f 0x5662bf8158994f 0xec2654c24f0f59) (w 0x331621c8cc386ce 0x287a67ac9730c5d 0xb4c3194d198476 0x35361ab85409a67)) (q (w 0x359e28e873107f9 0x35a601582a31889 0x1e2a6b5c2a3131d 0x210a6b6c7d905a2) (w 0x35ac3ec4d6f91ee 0x23dc42d4d718ebe 0x35a66b78d691ae7 0x1d7c3ba84111a61))))) (q (q (q (q (w 0x104464b4d3185ee 0x1f741518bc70512 0xbdc69882a30056 0x1f5c4d387be978f) (w 0x35a417b8bc70ed6 0x34c62088774978f 0xae151802b00cd 0x1daa033c04103e9)) (q (w 0x18d4193812f001a 0x16241d841f58bee 0x1d7c6b287729aeb 0xc645e382f703ea) (w 0xa8c4cc87d09aef 0x1e641b688dc9333 0x5f427089b31722 0x29a448b852f0f66))) (q (q (w 0x1f7c20486610bee 0x21fc23583190afa 0x15f46b889990afa 0x26660e5854290ff) (w 0xbc40fa887f1aed 0x1f5a43fcbc705ee 0xbc45e382f70afa 0x29ec279487f90fe)) (q (w 0x144430185f70632 0x1d8c39c887f03ea 0xac69887750ece 0x13ce67187928057) (w 0x2bf412e86b70339 0xcb41978225011a 0x81c537419d8c7a 0x2f7c3b246b79386)))) (q (q (q (w 0x165c11d875b0d6e 0x183c31e832d16a6 0x359469c875f0eba 0xc643b986610bee) (w 0x1d9e015887f03ea 0x337a5e3c9010f8d 0x28e45c581310266 0x17dc67c89650802)) (q (w 0x1a5437f82a3100e 0x21640c083190ea6 0xcb41978cf1047e 0x2f1c52a8c990f5a) (w 0x1444151894d0f22 0x1d9c66086150632 0x4c643f81f50056 0x15940ee8a410bbd))) (q (q (w 0x77611d89c314de 0xcb2200cd3f11bd 0x17dc2ac840103ba 0x178a0eec1db0cc2) (w 0x1384320859712ce 0x5f448b8537097a 0x1984196832f0476 0x774200c40908d6)) (q (w 0x1f120eeca550632 0x2b2c3e048df9a72 0x295446f4a3986b6 0x33c451c41dd83ba) (w 0x237e15186b71aba 0x22943078965020d 0x41e15186150f3e 0x25dc61089c91715)))))) (q (q (q (q (q (w 0x154c31f873d0f3a 0x12f429b89fd09c2 0x11ac204823f0922 0x237c0838401122e) (w 0x8ec0be818f0302 0xc64151832d065e 0x7743308cc10bee 0x33e446e8782820f)) (q (w 0x1de4678878f06ee 0x18542fb82a3129a 0x7d409881dd020e 0xae3b3802b10fe) (w 0x27f2083c49915c1 0x6044634131897a 0xcbc4c18bbf0afe 0x308c301861b0e4a))) (q (q (w 0x17a44a4884083bb 0x1efc0ee884305d2 0x207c43f81f514aa 0x77601587ff0e96) (w 0x180c200c96d1081 0x204426a883e8ecf 0x3442452c6c51076 0x229437e48df8bee)) (q (w 0x27cc2bf856d093a 0x180c3ff881f0c36 0x19e2a98066914b 0x33c44524917855e) (w 0x237c42087a5122e 0x22964218d6f0f7e 0x30ac64c86c11a69 0x237440884d51a02)))) (q (q (q (w 0x33c441d883f06ee 0x21043a5881f0bee 0x183c3d282af10ca 0x1e9447182d30fae) (w 0x23f43df44d5914a 0x77445287a509aa 0xac3b5887f03ea 0x210c3018a7a83bb)) (q (w 0x1d2c40f887f0a22 0xac2fb81f503ba 0x25442c387be89ab 0x95412387d71082) (w 0x144453d832d0c1e 0x1d2c40f887f03ea 0xac2fb81dd0f12 0x17dc0ce44d589aa))) (q (q (w 0x7d42888d6911be 0x180c26a81dd10fe 0x1e9448e802b1086 0x1dac0ee878909aa) (w 0x1d14385419d8056 0x41c5e4853c83bb 0x161e25f83d689ab 0x1eba40fc2a11169)) (q (w 0xfc051487f927e 0x23760a0828e914b 0x14247ec9490fbd 0x1a4409b813b0786) (w 0xbec60f86970222 0x304197802905e2 0x1e442c889830316 0x1d4c41782170f5a))))) (q (q (q (q (w 0x3418c81ff1292 0x1eb21e1c2d30bee 0x359416987c71266 0x17dc00683190786) (w 0x31ec69b87868787 0x1e423c3c6610c5e 0x5f402f84d11292 0x23f417b8ab1065e)) (q (w 0x23f630a80e505d2 0x2ac419a892d0f31 0x1d44d9492d8316 0x18543be87b309a2) (w 0xcbc6a4877a80eb 0x185403a82f716a6 0xbdc4b4805e80eb 0x1d43bc879909a2))) (q (q (w 0x23f430a80e5125a 0x3418c84230786 0x2c8419740758bee 0x29fc31f43c38316) (w 0x2bbc47ec5f7142e 0x2340c1892d8b4e 0x2c84196832f047e 0x201c3a9882f0f8e)) (q (w 0xb4c2d583c30f0e 0x17dc00685110632 0xcba1e1c0750c2a 0x1d40c58d591622) (w 0x89421288fc8f0f 0x1e4430782eb0c7a 0x185440387530fbe 0x24ce04685f71982)))) (q (q (q (w 0x1ecc39f860f169d 0x25266608b191292 0x23f66608b2d11f9 0x22024b2c2eb1a4d) (w 0x2bbc1ce83a5096a 0x18542d386fb11fa 0x24cc4a4823f1982 0xcbc04681830a22)) (q (w 0xcb418c800d03b6 0xf0c03a878715ba 0x2dc4b2439d8bee 0x1e1c1ce8a9b0e76) (w 0x2b408f407580ea 0x2bec028849b026e 0x1a54347869b0d5e 0x2c2c242813a823f))) (q (q (w 0xa408f439d895a 0x1abc1ce8d591366 0xcd407b80890d36 0x1d4208883305f2) (w 0x30419782fb1696 0x332c149411f8316 0xcbc06882f1023e 0x1d40c584111ab2)) (q (w 0x1e4c4c087c8823f 0x1c94359439d992e 0x144450b886f074b 0x2cb417c82fb001a) (w 0x17dc19a80f70112 0x2bda1e1c9f30956 0x7641ce83c30c06 0xbc4159811f00ea))))))) (q (q (q (q (q (q (w 0x12162fb83350476 0x12b617d85f71605 0xbec18c88730566 0x180c05d8b4b05f2) (w 0x12141ce89f3084e 0x47c17883350476 0x17dc03a81d90566 0x1de43f58796896b)) (q (w 0x12d2347c07f0b22 0x8ec1ce860315ee 0x1a3c03a81d9066a 0x17dc159811f05e2) (w 0xbe417d83a4873b 0x27cc25584990d1e 0x1d4159811f09e6 0x54c02c8ad6874b))) (q (q (w 0x12d63bc87971462 0x12d4256802303cd 0x2dc05d80eb084e 0x180c1948c97074a) (w 0x5f427989f30922 0xacc08f82f1073a 0x13cc3018af700ea 0xacc08f80750bee)) (q (w 0x27cc132895c873b 0x9343d787a10f3a 0x1d419a8b4b1366 0x7f2132c2f905f6) (w 0x236c63643a58396 0x24000801501e6 0x19da00ac3a5009e 0x5458584190e0a)))) (q (q (q (w 0x169c57786c70d22 0x1d43aa88090f5e 0xbe417d82b3023e 0xe741328329032a) (w 0x20ca00ac39d11ee 0x1212132caf70c06 0x1d41328015084a 0xacc08f8c970bee)) (q (w 0xe9639285a0873b 0x15941d282711ac1 0x27cc4ae84990956 0x7641ce819509e6) (w 0x99400a82f905f6 0xacc08f85f700ea 0x540ed8d2d11ee 0xbc42fb807504ca))) (q (q (w 0x358447b85a0802b 0x12ac2b282250ab6 0x27cc4ae863d0932 0xcb4046823b0c06) (w 0x17dc00a832f0306 0x2dc6658286823f 0x282c3e4823f11fa 0x234006851103b6)) (q (w 0xb443aa8183065a 0xcbc0c5811f0f26 0x76603a85f7002a 0x7643d789831259) (w 0x144408f87551012 0x23403a8265001a 0xcbc0c1818b065a 0x21ea00ac5f7002a))))) (q (q (q (q (w 0x99405d80c30e4a 0x12643e787410bee 0x1d43f089f30956 0x21aa08fc01505ee) (w 0x99408f83c3032a 0x1d0417c82fb0bee 0x12ac24c84110f9e 0x5417b87e113e6)) (q (w 0x1d1436a411f80ea 0x23dc0ecc87304ba 0x12ac112855b00ba 0x257431e84910932) (w 0x108c072860313e6 0x5403a82650632 0x60c0be832d011a 0x9762fb811f065e))) (q (q (w 0x183c31e82251259 0x14443aa87e11012 0x5403a8265001a 0x60c0c5832d011a) (w 0x9742fb811f065e 0x1d6303886e802b 0xeba046c9df0f89 0x325c160411f8956)) (q (w 0x21ea132c2f104bb 0x15fc310431980ea 0x231c1d2c4ab073b 0xcd21d7c0750e4a) (w 0xaf413243c38446 0x25bc0ee86da84cb 0x28ec3c641dd860a 0xb446b687950f22)))) (q (q (q (w 0x128416083058566 0x7740b2816916c2 0x1d415982f10956 0x2c18c442597a6) (w 0xd4407a80f114be 0x7744fd806502ca 0x2f4c21286210b0a 0xb02032c2b300ea)) (q (w 0x93403241dd85a2 0xcd41328015049e 0x161431040658786 0x19615e806484cb) (w 0x13a15ec2310b81 0x4e107820d0026 0x231a027c4ab04c9 0x4a107c8010e9a))) (q (q (w 0x2f4c02786fd0d26 0x15ec4b7822900ea 0xb4418287810e76 0xacc17880151912) (w 0x6640ca81830316 0x4a132c0650652 0x1e0437e86930b02 0x25bc11482c105a2)) (q (w 0x332403a8bd3009e 0x5413284430bf6 0x60c0c582b305e2 0x4e0328329032a) (w 0x3a607380e91919 0x1940c5801304b9 0x1234465401385e2 0x8a632782c900cb)))))) (q (q (q (q (q (w 0x170a132c5fb1721 0x4ea182c24f0af6 0x4440c580c1095e 0x16840ee89390f0a) (w 0xc2c32d882f060a 0x1ac03183e307ba 0xe8c1d0839b00da 0xf7c1f082651046)) (q (w 0x209a031c015106e 0x4c1788063166a 0x133c02a8a588027 0x1ae13488a480c7) (w 0x2ebc08f8d51118d 0x2af4463406d80ea 0x30ca182cbd30d1a 0x196c327864d0a0a))) (q (q (w 0x1f4c3a0806c8633 0x2a8c5b0439b8f9e 0xe8e32783a189c2 0x1fc18c839b0fbd) (w 0x1d04178801512de 0x1e621cdc0130fa6 0x196c3ef8b2714b6 0x5a45b087d90616)) (q (w 0x4c178815b02ca 0x174035879887bb 0xdbc02a817d0fa2 0x22b462d83350efa) (w 0x138445782650fba 0x28f4038840f0fb2 0x196c18c830b0c9e 0x1f7a212c42301ca)))) (q (q (q (w 0x8c41118425178a 0xbc400983dd0736 0x34404580f48737 0x1534116829d12de) (w 0x194c2cb87dd0bf2 0x147c5e684e102d2 0xe6c3ed81990942 0xbc400a87410fa6)) (q (w 0x154c3ce408b8026 0x1cdc439846f0d1a 0x8b603f85b700ba 0x8b40d88781075d) (w 0x179c03a807f0846 0x8b6207865b0476 0xe6e1ef8b911045 0xec43d3805500d5))) (q (q (w 0x17b456b405580e2 0xc1415083570f2e 0x39c1a9829711b6 0x1545b0826501a2) (w 0x1560be8075081e 0x1e2c3bc8d2916c1 0x17439b846f00aa 0xe6c116833502fa)) (q (w 0x186c24884ab0aca 0x313c66483b30c3a 0xc2c3278a3d09c2 0x108c072865b0632) (w 0x94c1d740558c12 0x201c52d87ad00d7 0x31b41c0889a845b 0xc00283510d0e))))) (q (q (q (q (w 0x2c9c2de869506a6 0x110c116825900da 0xc4b6882e8007 0x154304861b1696) (w 0x25b4417822c8007 0x18240018c4f1992 0x1eb2001c33500aa 0x1874248805d14b6)) (q (w 0x1824072896d0846 0xe001817d00aa 0x209c52d806b0f51 0x1ea2002c74f1006) (w 0xcd40be805d14b6 0x187424884a1000a 0xc304842301ca 0xbc404582f305ea))) (q (q (w 0x1ac3d840058026 0x202c41b875714b6 0x17452d87b080ab 0x108c02a833502fa) (w 0x1f8c304861d0922 0xbcc17a801501ca 0xbc400a80050fc6 0x133c44940058026)) (q (w 0x23d43cb40138faa 0x1e843ce806c80ab 0x208c107406b98ae 0x5940b48b6080db) (w 0x83e0ad8b6c8117 0x290a116c3e10735 0x3252132c40704ee 0x1f641698c7b1a76)))) (q (q (q (w 0x3184185884d1096 0x31ec28383b08737 0x195416983dd8c9e 0x10c26d442590aa) (w 0x28541d844278a0e 0x19541698c9518f6 0x109a242c84d0fb2 0xb4c327862f18f6)) (q (w 0xf0c4b744278caa 0x1d540cc8b6916de 0x540028d2d1066 0x108c212842705e2) (w 0x1e4a1e1c00505e2 0xf0c060857d03ba 0x1df21e1c00505e2 0x316c63d82eb117a))) (q (q (w 0x195432784e10a0e 0x12141e187db0fc2 0x1f1a1e1c00505e2 0x10963d68ca51366) (w 0x1f7a213c4a30275 0xe6c1e1885f0afa 0x21321cdc2f1000a 0x22bc3c943c38afa)) (q (w 0xb0412482d1049e 0xbc41e1830b0cae 0x166c12443c3800a 0x1417888550582) (w 0x121659387a88493 0xe6c1e18b210491 0x6645938b388493 0x1f843ec892f0fb6)))))))) (q (q (q (q (q (q (w 0xe6c00282f10492 0xe6e593887e8493 0x341c6368aef12f9 0x1ebc02f849114be) (w 0x169c34a86ff14b6 0xe6c0be81950652 0x20cc3aa842301ca 0x165c1858c611012)) (q (w 0x213442a85010ca6 0x34b21cdc2f1000a 0x1c1468f43c3964e 0x296c3d7805f0922) (w 0x169c3c982e70f92 0xf0c0be818b0652 0x21541858c610736 0x1d54178842301ca))) (q (q (w 0x1442688091066 0x2dc4bc829c8737 0x17a1e1c2f1051e 0xf0a256c1c109ba) (w 0x91c3e484ad05ce 0x39452d87af066a 0x141788423064e 0xbd41cd81990a22)) (q (w 0xe6e12482b305e6 0xf0e3c984cf10a9 0xec21eecb3b07b9 0x19545f18c951452) (w 0x109621283b0895b 0x17c25ac8dd091d 0x12b421284c50a0e 0x28a426d442585d6)))) (q (q (q (w 0x356226dc92f18f6 0x3045b4813b02be 0x195441787910f5a 0x124452d842309b6) (w 0x1ea44d987c289b7 0x189c32784e10a36 0x17c24884db05d2 0xc9c07284250382)) (q (w 0x24bc15980050846 0x109617882f314b6 0x66454582eb07b9 0xf76178892f084a) (w 0x3c412c815f084d 0x9660608199134a 0x32941d885070969 0x39402f89910f2e))) (q (q (w 0x10c1758b270846 0x109412c8778884b 0x2c9c52d87a1090a 0x966178892f000a) (w 0x19da212c417085d 0x17c2488a5f057e 0xbac2d3893f0f52 0x2a2c401874f104e)) (q (w 0x9640be81990652 0x1421180e507ba 0xbc449782f30566 0x12b2124c39b0492) (w 0x1624469425985d6 0xf7632a8a3d0762 0x1e2c1ee88bd108d 0x195432784e104b2))))) (q (q (q (q (w 0x12b632b892687bb 0x1e9c12782a11a45 0x211c0cc8b27066a 0x212c09682eb095a) (w 0x16ac60c44b587ba 0x62c59383350f4e 0xf7442584b50f16 0xbc4193839b0492)) (q (w 0xe6e63083a28493 0xe5c42d836f1035 0x193c32985cf0ba6 0x3d4270836d004e) (w 0x6644e78b6113ee 0x3941cd885508da 0x17ec22182f10846 0x32f21eec00510be))) (q (q (w 0x2c9c19a8ccb049e 0x7760ee87e0896b 0x3052059c1950165 0x77426dc00505e6) (w 0x2024419875505e2 0x77605980050f26 0x1e4c0ee81990969 0x22c5518d5916c2)) (q (w 0x92400282f107ba 0xf761698d0e83bb 0x266c07a80890cf9 0x66419a82231546) (w 0x22c403882f10a6 0x12b417882591992 0x96622185fb05d6 0x12d61758cb11245)))) (q (q (q (w 0x229a074c0e90909 0x3dc46d800f132a 0x2afc593822310fa 0xa840748199161e) (w 0x22c17880d1052e 0x136c3ed40e98166 0x21f44cd43e187c2 0x27dc1a9807b07c2)) (q (w 0x96405980e916c2 0xbac256808b1992 0xbc42fd8443025a 0x2cec54487908117) (w 0xbc41d184150caa 0x3a632b83a28167 0x16ac2428a890ef1 0x2c9c19a824f154a))) (q (q (w 0x22c05980e91516 0x77420a844305e2 0xaf44b7408b8492 0x3a602186328167) (w 0x17d20eec3f90a3d 0x195451742498c22 0xf862c48bfe84b3 0x12160448247114d)) (q (w 0x12b63178c7b0f45 0xf740928c7b15f1 0x57a092cc1f05a6 0x356409d813f0102) (w 0x218a040c0c10316 0x22c00a80050f7a 0x16244c8886082bf 0x159451a8c8a87bb)))))) (q (q (q (q (q (w 0xf744c888611946 0x54002808b10c6 0x12b431482e90f96 0x1e540c5884f02be) (w 0x540028863124a 0x20407b415f8116 0x12443ca80818182 0x20dc316862b05d6)) (q (w 0x1f8c17988570332 0x14431815f024a 0x54045842305e2 0x31b42a38b0687bb) (w 0x266c07b80890d0a 0x202c41b8757066a 0xbcc0cc808b002a 0x162c66d44ad85ea))) (q (q (w 0x12b226dcb2710c2 0xbac4c287950182 0xf7426d87b1127e 0x218c09287e30332) (w 0x215c21182f1000a 0x49600a808b02be 0x1e545cc82eb0c65 0x356469487b082bf)) (q (w 0xbc459e815f1192 0x22c00a800510c6 0x1da4319415f824a 0x1443182eb17c6) (w 0x57c288866f002a 0xf7609283270116 0x307c3f182f30101 0x30425184270222)))) (q (q (q (w 0x57c0cc83dd0f2a 0x14431883705e2 0x2ca040c08b002a 0xca402f8b3d0566) (w 0x5f40c181950332 0x39449f87b109b6 0x159441b87570846 0x49404086230c4a)) (q (w 0x22c00a800510c6 0xbac67589228103 0x54002808b10c6 0x18cc26c87688167) (w 0x1e54002886305d6 0x136a092c08b002a 0x24fc3d8805f02fa 0x2cc092862300f6))) (q (q (w 0x108c072879505d6 0x54002886305e2 0x12444d1407b8116 0x18ba092c6330167) (w 0x22c43180810166 0x2cf20afc015000a 0x16ac54487cb1322 0x4940af84db0f62)) (q (w 0x5420a800510c6 0x3040c580810116 0x3044d1412580f6 0x15e21eec08102bf) (w 0x154c07b88db004e 0xddc4ca881d0812 0x293c3d844278886 0x18ac2b28427095b))))) (q (q (q (q (w 0x12442518857167a 0x1f2c4c8886107ba 0x62c060812505d2 0x54002886300f6) (w 0x1a32002c0810116 0xcb4027c04f00ea 0x47c03a873480f7 0xec42678b768103)) (q (w 0x6c403183b08117 0x28f42828a1d0632 0x31cc02e411f8c9e 0x1f543048b2f0f4e) (w 0xc6c19085010fb2 0x224c25f808a824b 0xc8441287d50117 0x39408f81250633))) (q (q (w 0x17a43d3411f8846 0x1eb2092cb2f1096 0xeb403143dd927e 0x18c25f83b080c7) (w 0xc8c41287d500ba 0x492213c31b0642 0x14072811f140a 0x4963888798823f)) (q (w 0x24fc00288651656 0x2c7400144db87ba 0x17a450e87df164a 0x136c213800509b6) (w 0x108c072811f0cb6 0x47e12083ae8007 0x60c0ca893f0ef2 0x1cec3c2832f065a)))) (q (q (q (w 0xe00280030f02 0x47a213c0051129 0xcbc19685910306 0x209c401811f800a) (w 0x109c00187190e9e 0x18c27e83b08007 0xc8c18d8319104a 0x14197817d0746)) (q (w 0x136e49f87788747 0xf74122893f00d5 0x1ac32d83a280d7 0xcbc0c1832d09b6) (w 0x1f4c463406b800a 0x22041df86050c12 0x1244508861d0c42 0x110c664842300ba))) (q (w 0xb0a122c5fb00ea 0x1ac12082450636 0x5f4196844301ca 0x1419781950306) (w 0xd7 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,631406244161139202498712797209),(2,46733606772761),(3,1823994134176776196),(4,23576857594766550171230217),(6,1008876143438897217),(9,633898146196781227154322202769),(10,69824693149721),(11,4563574789),(14,328787513756033029),(15,237708971094752496350132379657),(20,382828510462550021),(21,954832945695694872),(26,9740061028098951421956),(27,9740205143287027277828),(28,9740205152083120300036),(33,16980353181),(35,66498742336049359281422377),(39,2535511673839626063104054663561222),(42,774711503274065960),(46,8117522257818525302825),(47,66498742336053757865033852),(48,106114147385384),(49,557134982063489902666826621073),(50,14966554779),(51,8892235968219786322073),(53,5172571578772979978996153470648345),(54,529870376669163829950157144080),(55,14942214005766452543494),(58,8389353557),(60,1139540462862295213),(61,2535511673839626063111201489141766),(62,11678236816),(64,2535581000597888955095215088320518),(67,10847217000577298186280),(69,77380144799411767872823441),(70,102814270144556),(76,127555698237585),(89,121501874036756),(90,11611119769),(95,18777434739126007594125980238786641924),(101,1139528917520195737),(108,1252017190694215701),(109,851263896349409304),(116,139104060145821),(118,855701523064324104),(124,12349284489),(126,6789194545579070529687),(129,16980074665),(131,68725584339012),(133,7969822189595405746312),(141,531486885618180166),(142,1360493835177742709519972781484735790412169234),(143,309510702373001228405719638022),(145,999920078253449373),(146,837761898057179176),(148,119859385426076),(149,283753167957860388),(151,1144037463540572278),(152,633901773564580928395096490160),(154,104455752327176),(162,121506639339669),(167,549474892626935839),(170,53332488216599),(171,8389091373),(172,4543569269174935246670225842880528),(175,414379000178384921),(182,7969754636151153696904),(183,12349350047),(187,122610177753243),(188,1507487),(196,184663529318678545),(200,900814489178906668),(206,116556755902488),(207,61026049794084),(213,65289410679065606159016072),(224,1008911880453062808),(227,105015843979419),(228,68727664812117),(232,19948899517284195091136516),(234,161631296618535),(235,161635054714919),(236,152464114477134587713085217838070407348240),(238,508960090381090833),(245,128105856704649),(249,8892375579807966281864),(250,1008922873286893592),(254,90067113599800497725014028),(261,140200350539951),(263,34636696854548),(267,12550774941),(275,508942495040905241),(276,1153061705091604636),(278,117655663714383),(282,12819243169),(283,131403519107230),(290,30907796463907432397016206528074727440),(292,531483585405214770),(300,9408979020803512574109),(301,1582186420220897410657437207363590),(302,104466154356764),(304,797232253143072912),(306,9445818460806594273425),(308,132503030800542),(309,132504104607902),(316,1153027620096778397),(321,2435231454546802819076),(333,104465953972377),(350,508966135749017647),(351,26391030734853),(353,963874786479923352),(362,572019282331623472),(363,76776124606957525323440301),(364,14295728281),(368,9298028311789867204636),(384,193137991266184144307630505990),(385,12953297044),(386,170156138857637947955733449976270035296262),(388,106115691405456),(389,1153061707440644286),(394,140200686117008),(395,102815948415129),(396,77380661380305079206666397),(398,1153060607593242781),(416,117110941909145),(417,68727664943149),(432,831929559901807477600748306448),(434,11953868503918762827780),(440,179226167279687),(441,119860996178004),(442,1638599),(443,1753287),(453,15637995657),(454,1139531666635063469),(458,8560262138234951237701),(461,77077322891017885623967829),(462,8389361741),(464,122608297893973),(466,8389304397),(468,307042983687591156904517713964),(469,68727060668445),(471,309510702373001217959620902918),(472,1786060),(473,68725181472797),(481,9298154421375527026716),(483,77379554463064067738435732),(486,118761551626388),(491,138553096503420),(493,4353895523839958990921),(496,9335137999113988309020),(498,120960776315033),(499,7969952799482157629577),(500,139103053717532),(501,4686022496006420914218),(505,508966138701799465),(509,12396644407632368042000),(510,12396716465226405969936),(511,12396716473473078755344),(512,1080980467191070804),(520,69827377668125),(521,1080987069898653840),(528,14942268070955837972498),(530,50583642480660),(531,53332018733081),(532,46734814511125),(533,68727664713805),(539,508960090381066257),(543,563003285104500765),(546,531475889428029510),(552,999917878962077849),(558,76773578654494591523201147),(578,1582206232097339944674742583238660),(581,121510733250747),(598,1144006672785440813),(602,17181941917),(609,14832803997),(618,2535511673839995011505671773405188),(621,103364562321436),(623,508966138030923824),(634,1008892082800541721),(635,12913288357932669026334),(636,12913288357382577635358),(646,1153061708514386064),(647,1144036915530088606),(649,108311895253074),(674,103912170799148),(680,52291834660588823316520984),(686,8388976681),(687,531485786106380338),(688,1153054008711544992),(689,1416251145682946386775314644444687924121960454),(692,68727664894044),(696,1010196855010560369844457848877),(702,16980099259),(707,9298172444575498739836),(712,35736879570961),(717,508960088569258009),(720,425883413369146834369548369936),(725,16979959977),(726,13503584177088541573166),(727,18777556445963634359867078745394298884),(729,16108085439),(730,17047609518),(756,62126769553449),(767,572010484829044798),(795,62129789476909),(800,69826371108926),(801,40136872591377),(825,25390246441303524050518020),(826,1153061705292939424),(827,1769950938648330244),(828,222849155454322850919979466756),(829,1787965337157812228),(831,14794766178158820032578),(832,14610172612439680614406),(833,1842008532686258180),(834,15089787958356128956422),(837,3252489),(838,20771013044145257318815120054573842438),(840,3219725),(841,3350797),(842,14351918195407746891782),(843,14462598659850004201478),(844,216057927589906),(845,14794640053176776130566),(846,14757800630218742456338),(847,19608344257925553685004196707114811398),(848,3252501),(849,69827377766485),(850,572022030170857531),(851,3252503),(852,1144015470690549844),(853,3219739),(854,119686534126683053747281926),(856,9445818439364708245664),(857,17614096571487847502423012084151386128),(858,4685909893919564849181),(859,46734143529005),(860,38387564232380474206789669),(861,121510330073116),(862,3186983),(864,3252519),(866,3350823),(867,3219755),(868,35736879603729),(870,837764097080401978),(872,851272692442398748),(875,14647120165776485146642),(876,3187015),(878,21103969179245190470663636961108238342),(879,9335119974268373672000),(880,64382236572881537769144348),(882,9777152703221035737092),(883,3252549),(885,3187055),(887,3252551),(888,8707709976289488380049),(889,14352044320389790793794),(890,121509256011858),(891,14610298737421724516418),(892,2150173130585465956269840052797468),(893,3219805),(894,15053020595190753755202),(899,3318097),(901,14499618272979467206722),(902,14610384315710249123869),(903,130306423758996),(904,8389533755),(905,72845197015620544632070284),(908,123157919563816),(912,7584186447),(914,1024107),(915,97318390276254),(918,490945691871977504),(920,53332622811168),(921,21104030026468862605362723652014292998),(922,20771479569277307081933198623699615750),(932,990910679572709445),(947,1080980467325313108),(1002,123706736386205),(1022,77078355922232001445494928),(1030,846769640825888776),(1031,123706736386201),(1035,172884213794315996039977930067153019600902),(1039,132504641413278),(1040,132503030833310),(1042,17114325136),(1044,12953575568),(1046,106114751766686),(1048,1062969370639442077),(1050,9445602261634053841053),(1052,968380035106193552),(1074,62126769553453),(1075,436899197472735261),(1076,508960089374457885),(1078,1153061708514181295),(1080,1085497265119142045),(1081,2271823009066154195719340926566406),(1082,8389492795),(1083,9408924951217557668000),(1084,9445872508951267549357),(1085,262470492037476332790507159556),(1087,138551082582056),(1088,6174711875),(1089,1416249784221313715604778705854924835998793734),(1090,1253524),(1091,8191345281054069211292),(1092,9445602264933595480233),(1093,53330676531229),(1094,828759099802067089),(1095,14295695513),(1096,1745049),(1098,53330676531225),(1099,12349317273),(1100,12617973781),(1102,5704589317),(1103,563003286043754525),(1104,1139503624658190360),(1105,14295728285),(1107,193140408490553001469529890820),(1108,139104127500461),(1109,68727664713757),(1111,35737349365785),(1112,292758717542408217),(1113,572010485164728352),(1114,1085478023464296606),(1115,1507391),(1116,66498299663746579853189268),(1117,436900847075991581),(1118,436900846606229533),(1119,140754468642973),(1120,123709555384477),(1121,14362804376),(1122,2292179711394543328832672076382214),(1123,2150158270771006118235229424582662),(1124,508942494772469785),(1126,77380144857964063808299177),(1127,101715093749800),(1128,1157564200911634496),(1130,12953518253),(1131,797230050293841964),(1132,436895897662758932),(1133,47834460618772),(1135,572025879736623166),(1136,16980123817),(1137,12617851033),(1138,8560190076241323565208),(1139,106114751733918),(1140,139101174309017),(1141,106114617516182),(1142,172883715414947219040473273012710898008070),(1143,140200686059670),(1144,132504641536169),(1145,8389361723),(1146,8389607469),(1147,8523849773),(1148,127554691473544),(1149,14295572633),(1151,2693517391279308349460),(1152,16980050093),(1153,140754468577477),(1154,140754468634821),(1155,140200081875097),(1156,140754467790941),(1157,16979959956),(1158,1153060609002578093),(1159,139104395731117),(1160,866596112242180292797012377630),(1161,8892235968219987648648),(1162,5704548357),(1163,1085478022726099097),(1164,9335020892328396300436),(1165,11342684313),(1166,139099563597977),(1167,105014165512240),(1168,14295572637),(1169,140754468700317),(1170,140754468741277),(1172,103365435695257),(1173,4612122903327317114900),(1176,1085478023464296584),(1178,12617998511),(1179,15053110669932885622814),(1180,104466155413658),(1181,16980050077),(1182,16979927197),(1183,1540265),(1184,26391299301384),(1185,140204713017537),(1186,572019282331623504),(1187,12953551017),(1189,16979828884),(1190,16979828889),(1191,77380661380308926557708457),(1192,9482765981148183789652),(1193,4685909877974901186589),(1194,571991241496346666),(1195,7822320263809481760790),(1196,7449960516),(1197,106115556016156),(1198,8523849836),(1199,508966138030718993),(1200,508966138030858257),(1201,25994340227052891329839108),(1203,1139541012483276844),(1204,10805059646),(1205,140754468700353),(1206,8389607537),(1207,311984466277949301900057903110),(1208,12953542840),(1209,16980353237),(1210,1139531116543770772),(1211,14429913241),(1212,83015275585556),(1213,101157217443860),(1214,328785314464317460),(1215,119859250946199),(1217,69823350825001),(1219,77380144848943669944123561),(1220,4686022498755535527998),(1221,328785314934104084),(1222,3578997135614385790996),(1223,118210252177561),(1224,62126769414176),(1225,50583239729172),(1226,47834460659732),(1227,7583670313),(1228,4563771433),(1230,53332622581777),(1231,35738288889881),(1232,3579051196402905620505),(1233,50583374045204),(1234,53330676416541),(1235,12550774937),(1236,7969961814927749578888),(1237,1062962224619167901),(1238,139102516609181),(1239,140754468831445),(1240,1139527816666611865),(1241,35737148137504),(1242,531485236082171977),(1243,508960088569258013),(1244,1144031413340717084),(1245,436899746758762521),(1246,9445872496856035664072),(1247,56630687899686),(1248,11611218077),(1249,7248453705),(1250,67626139820052),(1251,139100771655833),(1253,436884899660742664),(1254,508960090381426720),(1256,12953518255),(1257,117110539223197),(1258,8301994210404001357972),(1259,1139532766214004890),(1260,990910129817329812),(1261,140200081891487),(1262,1008892082800427033),(1263,12550774932),(1264,106114483298452),(1265,68727664812061),(1266,68725986779165),(1267,572025880072405054),(1268,531478088451285062),(1269,8892235968219853430942),(1270,1085478023464296593),(1271,65289926796041414078832660),(1272,140754602934459),(1273,8523849820),(1274,2089153),(1275,531472590490353686),(1276,67626139820100),(1277,68725651447876),(1278,77380144830936419401334960),(1279,62870636635070971071570060),(1280,1139532216055365696),(1281,572024230268117079),(1283,8560284664479895593158),(1284,995415928669397190),(1286,8389361709),(1287,14832099453),(1288,50583374045252),(1289,9445818464105129156753),(1292,1947346554134476421414485649195014),(1293,2576128491667288936085706539925510),(1294,17114300603),(1295,1085478023464353961),(1296,69827377856604),(1297,65289410679062857581273236),(1298,9445881448522368933958),(1299,12752068761),(1300,1153061707172241598),(1301,106115624018070),(1302,118210252177567),(1304,986392784616775837),(1305,2442078614183127664873103229049369857051721732),(1307,77380661380305079072645321),(1309,1148550411231879358),(1310,1153061707440677054),(1311,563017030879158357),(1314,7896062250843532099735),(1315,68725651447828),(1316,7583998029),(1317,9408924951217289167008),(1318,508960089106292781),(1319,7248125993),(1320,12961311744027297408760744597151334404),(1321,140754601893951),(1322,35738289020969),(1323,508942496181854240),(1325,1556649),(1326,117110539133081),(1327,50583239335955),(1328,3984699404446899347473),(1329,328789163828871193),(1330,436871705521192977),(1331,2576128492272046993798200480104454),(1332,1153060609002799277),(1333,1139543211641413805),(1334,8032096675049588280127517135863814),(1335,5704851492),(1336,3763460089245669244944),(1337,67705306567046354327379996),(1338,1556633),(1339,7379400247656378327068),(1340,172882219932017626141809767078320173989894),(1342,1540249),(1344,123314344747336099095494722),(1345,1613860),(1346,572019281995743291),(1347,572010484828979259),(1348,436895898602283033),(1349,1008892082800304153),(1350,1008910226822627356),(1351,1153060607592046620),(1352,7919689735),(1353,2271830444867598520158666381901828),(1354,2271892346101135253292025345753104),(1355,119688341966159519812812806),(1356,1080967821934297116),(1357,1677885447),(1358,436896998315237401),(1359,215425143324316050159313223684),(1360,119860459208768),(1363,32039744327098153717252100),(1364,122060287959240),(1365,9445872497405521985564),(1366,140754602672239),(1367,9445881445773925146672),(1368,571992890763616281),(1369,1253526),(1370,12953550869),(1371,15905169449),(1372,1581244),(1373,2072769),(1375,6510207008),(1376,69826572542000),(1377,53332421550100),(1378,7584178212),(1379,8389238852),(1380,1507349),(1381,101160908922948),(1382,7181017129),(1383,572019281995767867),(1384,4686022498754260115515),(1385,14610330273065281896514),(1386,314474553042920175137133707313),(1387,119860459012136),(1388,118781131146668675716104228),(1389,628911625031406149845175746576),(1391,184665178854596613),(1393,77380661308244186231382176),(1394,118780098092961301709078534),(1395,4686036009553142227003),(1396,572022031445876783),(1397,131956026736752),(1398,436884901003075609),(1399,14499523684189595672582),(1400,572022030372134943),(1401,990910679573168328),(1402,1134976933005123634),(1404,139652608131198),(1406,572024230804463647),(1407,382851600072499204),(1408,572010485097603098),(1410,12550865069),(1411,549504031429976083),(1412,688331538433988636730353500183),(1413,46734747738132),(1414,436865108451442708),(1415,53330676416537),(1417,292768063391211537),(1418,4686004451915929427988),(1419,215510050996295),(1420,139100904849436),(1421,1157564200911765568),(1422,35738087710761),(1423,53330676531231),(1424,16980074559),(1425,9445872497405791477960),(1426,35738087579673),(1427,62126769381408),(1428,508960088569225241),(1429,842265492248133660),(1431,14362681496),(1432,409874299294556180),(1433,1144036915530088609),(1435,292766414526554144),(1437,1157565308946219104),(1438,1157564200911765600),(1439,139104395952321),(1440,436884902143983641),(1441,139098421985304),(1442,436899747496984607),(1443,12953550996),(1444,139100905013276),(1445,2147688455),(1446,1384511),(1448,35737349365777),(1449,571992890763747369),(1450,572010483352559641),(1451,382823562593116179),(1452,463922444504834121),(1453,653654103178505948025053118473),(1454,81915763957782),(1455,283744370790965256),(1456,51682885672982),(1457,16980123796),(1458,10847144908894574551048),(1459,572010485164728400),(1460,292756517445337105),(1461,77380587462712848020643924),(1464,1153060607526346940),(1465,12953297049),(1466,8560253134884189012104),(1468,9335119974268373172288),(1469,202684525636100104),(1470,140754468184173),(1471,140754468831405),(1472,140754468872365),(1473,572022031244836955),(1474,1139531116745236628),(1475,55616822994537918652162068),(1476,7969930299079225802761),(1477,2576170576490284032236265043787782),(1478,172882219830605574496700169146098136514566),(1479,572019279445483552),(1480,531476438915391558),(1481,1582216129874555527191914881269764),(1482,2271870063785038429046003443376148),(1483,508960090515644448),(1485,1581229),(1486,120960776314988),(1487,8523849841),(1488,240189082819596848264240037894),(1489,572019281995767853),(1490,572019281995948105),(1491,69826572509254),(1492,65289927030231347507757081),(1493,563003286043729945),(1494,2576145827663652890332513010057222),(1495,8389533803),(1496,120960574455877),(1497,21103644591356310488466182758950109190),(1498,118761551200349),(1499,53330676359185),(1500,64878568857667),(1501,3914970574576625223016298763223127),(1502,119688268377364150849486914),(1503,8389353501),(1504,8389402715),(1505,119988322697587809748828164),(1507,1139542659469017132),(1509,563003286044188704),(1511,14462814860124271362078),(1512,2555846082063747991168796903096350),(1513,8389484589),(1514,69827377766429),(1515,215507366379559),(1516,19948973304261589440970756),(1517,53332622319625),(1518,62129654865929),(1520,132506721984681),(1522,118211795796121),(1523,140202833797273),(1524,11342651455),(1525,129754184655005),(1526,68725181587485),(1527,1148557008100139198),(1528,1080965077451219097),(1529,120960573808661),(1530,119309360898197),(1531,572010485097168925),(1532,14295605405),(1533,9408924951217557668016),(1534,563009333223923732),(1535,119860458913820),(1536,562997787881611284),(1537,828732158612742247),(1538,123616244075262640916799494),(1539,117658147291287),(1540,70125667485965818562945222),(1541,9335047913369357680668),(1542,101166680875161),(1543,69826572509222),(1544,9445602263834016809136),(1545,10404391531424638001170),(1547,7822284272946888998961),(1549,15906537669),(1550,17114292408),(1551,139100973129882),(1554,12550774938),(1555,5756068751471416950808),(1556,4686022498754864070703),(1557,572024229798092847),(1558,2271867584580155762065474714730502),(1559,2535605760909831982255543488135172),(1560,17114267823),(1562,11342643287),(1563,4501501009324950380589),(1564,508965588677648429),(1565,140754603065531),(1566,77380624486820779138613422),(1567,572025880072536158),(1568,32039854985041848588976134),(1569,262470492037476334439774601220),(1570,1134990677504270360),(1571,14610384323408105685058),(1572,436899746289295377),(1573,16980074680),(1574,436895897998303257),(1576,139104060145757),(1577,828732158008680507),(1578,140754468700347),(1579,92366560567303),(1580,98531808239159261870604360),(1582,119860459044908),(1583,12953542825),(1584,1157565307067269232),(1585,1085497816955330684),(1586,12752216237),(1587,855748806695379026),(1588,68725651447881),(1589,8389402701),(1590,25994783020972103023345680),(1591,144128933380644872),(1592,68727664771117),(1594,13540261456164526620678),(1595,436871705521209361),(1596,572024230804963375),(1597,140754468577468),(1598,534852968530387177594783252633),(1599,1144053408405823614),(1600,119309360898199),(1601,7969957324525483360392),(1602,118209178165392),(1603,418878750978547782),(1604,12617998399),(1607,572010483352559645),(1608,68725986992201),(1609,9445872495756322496696),(1610,1148557009375428796),(1611,103916398542876),(1612,292768063659679761),(1613,14295769245),(1614,14295720093),(1615,12617719956),(1616,132503500562568),(1618,139101979648157),(1619,851272691502874652),(1620,8855193795855399624744),(1621,684579032150540312),(1622,905319193217540233),(1623,140199075192976),(1625,1148536114828918928),(1626,106114550341785),(1627,14429790361),(1628,828757450534666376),(1629,572010485164548127),(1631,14462814868921438257198),(1633,119861063262405),(1634,990911779286196425),(1635,8389533788),(1636,117655663714311),(1637,138550881255464),(1638,69825498456095),(1639,119686534126683053747314694),(1640,4353854987594686259231),(1641,860288695240237192),(1642,166077403320514070565952274164960676855812),(1643,1144008871808737389),(1644,83019436843093),(1646,1139532212229275676),(1648,572022030372397118),(1650,436884901003075613),(1651,963840147165290563),(1652,884803),(1654,101159432200233),(1655,1135039056016220225),(1656,1761433),(1657,9335115467919967354944),(1658,140754468643004),(1659,139100771524756),(1661,12348563488),(1662,101161579847709),(1663,132502493798536),(1664,55615273706749051450089545),(1665,1153060607123620028),(1666,132503030800537),(1668,1139531665762648237),(1669,1139543211507155101),(1670,50583239761940),(1673,1660351097766599098385),(1674,14647093138680357363716),(1675,46734747738141),(1676,1085478023464296497),(1677,1139532214645792832),(1678,531485236081975343),(1680,16980074644),(1682,15905841277),(1683,12617851028),(1685,35737148137480),(1687,103356240699400),(1689,139104060407995),(1694,140754468741307),(1696,9335119974268909715500),(1697,131957301805101),(1698,9445872508402316837036),(1699,1153060608935428268),(1701,218256145448999),(1702,13221330980),(1703,95119098486937),(1705,680108420758151238),(1706,9334903743753375694876),(1707,1384596),(1709,1139534415615197212),(1710,16979959961),(1711,13423386765),(1712,129754922877101),(1713,60480052453449),(1715,101553901355202207348424720),(1717,14429962393),(1718,963874229877948444),(1719,1135023662853423149),(1720,855786189553614872),(1721,138546988761133),(1722,139104396091610)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2292840 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9043e182170489 0x209c3c68719009e 0x60c0ca806b1006 0x3324197832d02fa) (w 0x109c00184430bf6 0x161a001c00501ca 0x20943ea805d0026 0x318418583210636)) (q (w 0x4e28085e910be 0x4c035c89510a9 0x4e002842301ca 0x2094031858700b9) (w 0x5f41cd83230636 0x21fc21185e9065e 0x4c426800501ca 0xc3c9806b10fe))) (q (q (w 0x21943ef4003800a 0xd8c33c40138f66 0x140418c864e80c7 0x1f6c6b6830b8cb6) (w 0x38a1cdc2d1084e 0xa8432782970a0a 0x196c0728a3b0f4e 0xf762b2861a8747)) (q (w 0x103c3d382690bc6 0xc6441285010c92 0xc6632d83a30646 0x182418c81571519) (w 0x4a18cc4270736 0x2a621cdc00502ae 0x4c1cd860912da 0xb9c16880050632)))) (q (q (q (w 0x1f4c02787b28027 0x39c4fb43198f9e 0x8fc34686b306a6 0x60c03a8cc917a6) (w 0x39e221822d032a 0x12ac0738b2f194d 0x60c18c86090c3a 0x17ec664832f065a)) (q (w 0x1407280130886 0x2952009c2e705a2 0xc2c54c40e7800a 0x17a421380e7151a) (w 0x29543e040e7800a 0x39e00282e701ce 0x5f40c182410489 0x39c2c8832f065a))) (q (q (w 0x1407282d10026 0xa0403184308027 0xadc15d80b70be6 0x21cc150821f051a) (w 0x1874248805d0ef2 0x13c64b877d0c12 0x5f40c181950102 0x1e14197832d00ea)) (q (w 0x39400987810e76 0x22a009c0050846 0x1ac3ea85010cb6 0x13e618884d1966) (w 0x13e027886510bd 0x13a031caef15c9 0x1e4c17387c9186a 0x1ebc66580e5000a))))) (q (q (q (q (w 0x1f2452a80030026 0xc009879305ce 0x196c51b4003800a 0x13e01f83928027) (w 0xd6c4e189090865 0x4c13e813080d7 0x102432b894f1966 0xfc5ba40818aa6)) (q (w 0x16245ff8a3d104a 0x236c24883570c56 0x154c040878b1346 0x20620486570542) (w 0x2ffa009cd5b0025 0x16240e582471466 0x18bc3158b190aca 0x10544d18b0b0922))) (q (q (w 0x2da444e80130f16 0x20469e87790efa 0x1e143c0806b0f06 0x2a3a009c657124a) (w 0x355c3bc8d5b0cae 0x195c4928013016e 0x355426d40138006 0x1400987910bd2)) (q (w 0x4e0018657124a 0x2cea040c4b50005 0x225438c408b912a 0xbac040808b0bd2) (w 0x13d40098003000a 0x8ca001c0050026 0x127c686401383ee 0x22e002832e8103)))) (q (q (q (w 0xe00180e78316 0x230a098c40d130d 0xa8414c41f78a0e 0x8b60608c00843f) (w 0x14045818300f5 0xc40588370eae 0x24fc17387cb002a 0xc00a80e70f2a)) (q (w 0x20dc3ab811e80f7 0x1ec400a80031016 0x1ee00a800300f6 0x218c49e80e70f29) (w 0x39e00a800300f6 0x2cf40c589250f29 0x54213808b10ae 0x218c00285e90006))) (q (q (w 0xc07387b100f6 0x12445fe4003802a 0x5611f8484800b 0x1ee3bc85ab0ef5) (w 0x1e62045c31b0af9 0x48a073c7b30b56 0xedc37c411f8a16 0x1bdc3038bbc8247)) (q (w 0xc2e2c08842848b 0x7ba18cc4c115ad 0x275a130c09904c2 0xe6e27e8a3d038e) (w 0x2daa1d1c50713ad 0x2b5a213c2ed194a 0xc2c30d448589a6 0xa8460e87d70c12)))))) (q (q (q (q (q (w 0xc2e00188430f7e 0x127e3048c1d0fad 0x112225ac2a11839 0x16b226dc35306aa) (w 0x230226ec3e318ea 0x332c14644f388b2 0x142e0ad8b5e89eb 0x4ba2a3c29f0529)) (q (w 0x1f322bcc1b7196a 0x16163fb87b502ae 0x1dd227ac1cb09e9 0x1824366458795da) (w 0x1eba2d3c61d0c42 0x169c42a87c90b0e 0x125458e85a08b0f 0x1ecc5928591094a))) (q (q (w 0x16863ae87c30f92 0x1e643d7860900a9 0x91c0cc875c80ab 0x154196832f14e6) (w 0x38c14e858505e2 0x33c5fc82a1025a 0xec202acc9b0546 0x327402a411f823e)) (q (w 0x10f42388367023e 0xa8c26180cf0882 0x47e1238ca880ab 0xd9e3ae88950f85) (w 0x29543ad88950f51 0x15743cd436786ce 0x173e3fb87b50b87 0x1e642e9c1570f5d)))) (q (q (q (w 0x161c39285a08bdb 0x5322c3c7c90f2e 0xcd40be829d12fe 0x161c1b382f1048e) (w 0x173c2c385ed0b9e 0x32745fc8369075a 0x110421e845b1abe 0x130c64d80cf00aa)) (q (w 0x1fda02ac2a30542 0x160429f414d8b86 0x55c2ae879886cf 0x2a0c4ea44c38542) (w 0x13d41238a631036 0x53426187af0eea 0x15415182a1019e 0x27543dc414d9936))) (q (q (w 0x7342a1835706ba 0x106c23b8447153e 0x15fc37c8b1d0b22 0x18242d3861b0ada) (w 0x1eec3cb87b30bf6 0x1d743da87c90f6e 0x4b4211814d0f82 0xa8c1508c9b019e)) (q (w 0x2fe402a84f30a22 0xbac4514055993a 0x33c1468055029b 0x7360e5879a80ab) (w 0x205c30d44c38f6a 0x13ce30186c9177e 0x25ba27ac0b901ed 0x147c55f81690122))))) (q (q (q (q (w 0x88c5a589e51756 0x66425489f3161e 0x2ac05485f48b0f 0x3c407a800b018e) (w 0x19041118b8a8017 0xeb42ca40c78c76 0x169e1d685928b43 0xbf415b822b0c79)) (q (w 0xa544f688248457 0x188425286f68b9f 0x189664e87588c47 0xcb44ae85bb15a9) (w 0x180c2fb89e70c7a 0x1c0a33cc2f70b77 0x18142b4467d8dce 0x1a1e2bd86208ad3))) (q (q (w 0x1f9a347cd1b0efd 0x293c3cd46af86b6 0x1b5636f87b48d9b 0xeac463873516a1) (w 0xcc236dcbaf177e 0x20a41a64705849e 0x3741878a2a8e33 0x45408b8a508e6b)) (q (w 0x45630782b912aa 0x5da1b5c3d106d5 0x7e41f54177891a 0x76c2e143d18c1e) (w 0x2fe43da43eb8fee 0xd6c26a43eb87d6 0x2440f445c38856 0x1cde0cb802d0a3e)))) (q (q (q (w 0x220c53381851795 0x88c09547458942 0x1cdc3a2819f0c7a 0x15cc2e184d50a76) (w 0x297c44e842b0ad2 0x17dc301812f0ec2 0x1d0c3f487e50ff2 0xfac3f684a10a22)) (q (w 0x3ac1b0412b8fee 0x21ec33d8ac30e06 0x170e39b8a5f03d2 0x3ac56189a317a1) (w 0x2a4c3a2c5190a3e 0x1a42e1822103ca 0x1a6250873714be 0x1a54383818506c1))) (q (q (w 0x1d121b0c6cf0da6 0x2d122e1c51f030a 0x1bfc561869501d6 0x7a42e183fd152a) (w 0x1cdc034836104be 0x128452f84d50a76 0x1d0c3f487e50ec2 0x7fc1f587ed0fee)) (q (w 0x1a605a812b0c6a 0x4ae1f5889d0fd9 0x15b4095857f00d1 0x32443fb85730fee) (w 0x1a63fb83eb0fda 0x1fdc03485810f69 0xfac3f684a10c42 0x33c69340698fee))))))) (q (q (q (q (q (q (w 0xf1c57183b08257 0x2174197865b02fa 0x119c06688050b76 0xd86330887884bf) (w 0x1dc21e3cbf90f1d 0x231c59282f504be 0x182458e861b0afe 0x1c9441588050ea2)) (q (w 0x13cc50e885c84bf 0x3343b8818b065e 0x97c3ee82cf13be 0x1d443648725177e) (w 0x21641e3882b100a 0x161c52e877084bf 0x21444f287dd065e 0x4f21e3cb2704be))) (q (q (w 0x88c02888c702c2 0x1b2419a832f113a 0x18842bf86fd0d26 0x1d441e3883f095e) (w 0x1c940ff882b100a 0x269c3ee43c7977e 0xb3c64f43eb8766 0x170e30e86090fba)) (q (w 0x97c46385730579 0x1d4419685c30962 0x2efc392882b100a 0x20fc0c98851019a) (w 0x1dc40c7818107d6 0x97a15ec3c70316 0xfac41f82bd04aa 0x62c0c9877110a2)))) (q (q (q (w 0x15743e2425f878e 0x15c430d425f84be 0x145c09142bd8c3a 0x186c31085c70c0e) (w 0x1dc2091c57b175e 0x33c064883f0006 0xfae173828e878f 0xaa42b8c88d195d)) (q (w 0x1b3e41282948b87 0xaa4369c5c304de 0x25344d2878e8e0f 0x1fcc42c82550ce2) (w 0x254a39bc8510f56 0x29f43b842ff85fe 0x1d363f987458006 0xa341e3825f0f1d))) (q (q (w 0x1eac39b865510b6 0xc3b882a30a22 0x9f40f647378fe6 0xa8c28886150ce2) (w 0xc3b88caf0076 0x1c12338c7370fe6 0x1cde0c9829505e2 0x19543e2878f10b2)) (q (w 0x19c442d82e9129a 0xc3b882a30e9a 0x25ec3b846718fe6 0xa3415080b7019a) (w 0x20fc02a878f0326 0x1d3615087f30ce2 0x216c2c3c5871115 0x1dc459388590caa))))) (q (q (q (q (w 0x64c14680cd0ed3 0x1da23c2c0550f1e 0x1e3c0c987850546 0x20fc3a687ab00aa) (w 0xcc2338c7f30ce2 0xa542e182f10476 0xa8c0c9825f0f56 0x22123a6c7f310b6)) (q (w 0x225c3c747698192 0x1e3a3a6c2a30e9a 0xc41f858700aa 0x1fcc42d874d0ee2) (w 0xba467287c48e9b 0x1543c787ab19ea 0x275a3c2c003107e 0xa540fb8323024e))) (q (q (w 0xa844d785890762 0x22c001883f00aa 0x7de42e87710f0a 0x1f140fb89b710b1) (w 0x1543c787850b56 0x21743b88003107e 0x24044d987c483ef 0x21623c2c2a30f56)) (q (w 0xa541788ca10e0a 0x25343c782a30326 0x16ac3e28caf0076 0x25343c781930f0a) (w 0x2174338874d03ee 0x323c3ee41f78fe6 0xa844d6878f1896 0x14442fb800d107e)))) (q (q (q (w 0x4a2338c7f303ee 0x1f7417482d70982 0x4b44d98ab10f8a 0x20fc09787710332) (w 0x18d433887ab001a 0x7dc2fb87f30a22 0x28c4685866e8e9b 0x2d043ee82f1063a)) (q (w 0xfac3e2824716a6 0x1e3c06782eb09ae 0x1dc4006883f0e9a 0x18d428885f7025e) (w 0x19c43d587f303ee 0x1e3c64e87dc863b 0xc7442d85870cf2 0x34097883f0ee2))) (q (q (w 0x14440fb86350bee 0x2320fbc7f3100a 0xf0411182fb060a 0xcd41978bbf12ba) (w 0x32743c7818b13e6 0x20143a886790fba 0x2363f9885d1056 0xc165588d210fb9)) (q (w 0x1e3a18ec5651a99 0x23442d83051296 0x1dc2046c7f310ba 0x2162046c08d110a) (w 0xb041b082f114ae 0x26cc3ee87c505a6 0x217412f885b1562 0x7dc42887ab0316)))))) (q (q (q (q (q (w 0x3343b883c70f1e 0x2e1a182c7f3011a 0x3c4068829305e2 0xc1415083618ee2) (w 0x3343c787710316 0x1fcc04680b7078e 0xae001802a811b 0x21743f9808d107e)) (q (w 0xc163878368811b 0x195c1cd43c78882 0x334233843a8737 0x162442c82270ee2) (w 0xec21f5c4c9079e 0xba43e283eb0736 0x195c317862b05a6 0x7dc42887f30992))) (q (q (w 0xe6e04680550f1e 0x3343b8818b06c1 0x1eac150828d016e 0x1e3c1cd885b04be) (w 0xd8604687f300aa 0x1dc415186d30119 0x1fcc1b0883f0006 0xe6c12f87aa8737)) (q (w 0x20fa12fc85b0fe6 0xe6e3f983610e8a 0x1e3c1cd825f05dd 0x212456489a284bf) (w 0x12bc12f831b1ad6 0x1dc4151808d0f1e 0x216c1b0883f0006 0x1dc415188970fe6)))) (q (q (q (w 0x1fcc1b0883f0006 0x240467687c484bf 0x1dc4151825f0f56 0xd8441f87f30006) (w 0x28405985388737 0x170c14c80b701f6 0x212412f8657051a 0xe6c618880f195e)) (q (w 0xc3b882a3011a 0x21443f98361107e 0x24141c8425f83ee 0x21445f3825e8737) (w 0xc3b8808d03ee 0x2363f98361107e 0x35ca0fbc5810a79 0x23416d87c505be))) (q (q (w 0x97c4fa885c84bf 0x2ae4046425f811a 0xc3c473408d84be 0x26ea12fc34f0692) (w 0x125430c43618946 0x195431543eb8c0e 0x1b4e02089128ce3 0x103403985531879)) (q (w 0x1d1626089668e1f 0xd241a7827f0611 0xd2413983088e9b 0x31c2e04273869e) (w 0xec36740c7975a 0x12a431047518552 0x1e1625088f28ee3 0xb023c3c8290529))))) (q (q (q (q (w 0x95c2e3478f8612 0xc445f747a187f2 0x1eae11c85b48f47 0xa6a1a1c6090685) (w 0x25aa19bc8e7066e 0x6c29e46598cb2 0x126421247bb8a7e 0x1f162b989c28f7b)) (q (w 0xc4e2d883130ca1 0x13e2a9840d009d 0x103608882f1183d 0x1f4e2768afd0a35) (w 0x2102010c02112c5 0x297c43d47d58ae6 0xcb23eec89d0f7a 0x26c23f4c2f3047e))) (q (q (w 0xf4c21c47eb855a 0x85c09443cf879e 0x3ce06a80f28253 0x239a3f9c0dd00f9) (w 0xa6e158833d0536 0xd241a7827f1051 0xc3465a427f854e 0x23aa19ec27f068e)) (q (w 0x3f61588cb501fa 0xac617a8181065d 0x193a400c45b0871 0x238442a41c7838e) (w 0xe8c28381c6900b 0x25cc31585890762 0x2cbc42a8b3b10a6 0x1fc43b78003107a)))) (q (q (q (w 0xa2417582d3100a 0x2ac442b43a390aa 0xbac3ed878d0746 0x1dbc42a828905a6) (w 0xe8e15088050fe2 0x20f442a82eb0255 0x20143f8876f0006 0x203e2fc808c8257)) (q (w 0x1dbc127812b13b9 0x4ae1d188050fe2 0x215409585ab0f85 0xe8e49d88548257) (w 0x75c0fc859d0465 0x1b04385869b06de 0x1c7438d871f102a 0x6041ab84f70722))) (q (q (w 0xcc459888db1616 0x17ec20a8b6113ee 0x284423837710a6 0x37c07d823b1a0a) (w 0x1fc01d82f101a2 0x32bc14a82990b86 0x33441e81f510ae 0x200c413828d016e)) (q (w 0x20143f881db0e9e 0x39415783a30f1a 0xba43e182d30fb6 0x4ae42a812b11c6) (w 0x32740ebca8b1365 0x1dbc41e8b530fb6 0x215c2fb812f001a 0x3609587a9064e)))))))) (q (q (q (q (q (q (q (w 0x1543b780031079 0x1ea2097c855129a 0x34097812b03ae 0x4be1518cec801b) (w 0x4ac3d4800d0ede 0x75e17482d8801b 0x1dbc0facd5d10a9 0x343e1883d0006)) (q (w 0xc6c26082d68467 0xba419382c10252 0x8cc42a800d0f86 0x2ac44648b3c85af) (w 0xba4067878d19ea 0x1dbc48588550f86 0x8cc00687c30f52 0xb5c3ed88550256))) (q (q (w 0x3600687c303ea 0x343f88abb10a9 0x4ae1af853c801b 0x69619e81a504d5) (w 0x16b20fac4af18e1 0x6d418a42338462 0x345216bc877068e 0xeac386801b095e)) (q (w 0xcf629e853f0c42 0xfea1d1c2dd127d 0xeae1da83650cfa 0x1f6a1fdc55317c1) (w 0x186c42b8609096a 0x343e1858111ee 0x12d42ae87a8896b 0x267a25ac00d0f86)))) (q (q (q (w 0xa8427bc29505e2 0x123a33ec78d0b3b 0x2fe425a444d889a 0x201610b84b48f87) (w 0xc41e87c30cf9 0x19f447d876e8cfb 0x343c683b3107a 0x1dbc25a8d4f0fb6)) (q (w 0x2fb440a47c38cfa 0x353c48b883d0f1a 0x1dbc25a800d14ba 0x331a40bc7c30cfa) (w 0x20f43c68823895e 0x1dbc25a8a5d1a9e 0x205c42987c30cfa 0xaac46a467d801a))) (q (q (w 0x12d433e87f10f87 0x205e5cd84b48cfb 0x20ae13682db1111 0x152c37b822f1a95) (w 0xb5a08dc11b0a9e 0xefc61742d78cba 0x1d430e80c5017a 0x1d3c52389fb0c42)) (q (w 0x3425788271006 0x15a43ee43bf907a 0x1c9444e887a8fbb 0x187403a84ab160e) (w 0x1d3c40287db0c12 0x17e400688271006 0x1e3441e867d0f52 0x1dba1dfc08d077e))))) (q (q (q (q (w 0x20143c688c914ba 0x19f43d483bf096a 0x20ce44883be905f 0x1e3441988c90edd) (w 0x237a41bc67d0f52 0xefc02a885705ee 0x20bc3ed8837001a 0x20bc40b87f0905f)) (q (w 0x20de16d8b46905f 0x182415881590c35 0x1ea43928bbf0d92 0x1f6a0acc00d0cfa) (w 0x904178815918ca 0x2a2c0acc335065e 0xefc25a80550f1a 0x27ca41ec67d0f52))) (q (q (w 0x20fe00683bf176a 0x1fc43b7883d10ae 0x215c2778ae69093 0x1a5c2bf883d0e16) (w 0x182458e8b250c36 0x1c9441388030e9e 0x19f43d4800d0b22 0x20f442b48518bf2)) (q (w 0x1e34545832f09e6 0x1c9442887db100a 0x1fc4424845b108e 0xefc41388030e9e) (w 0x1dbc33e87a9001a 0x1f6e25a8885106e 0x1e343b7818b02b1 0xefc25a80cf019a)))) (q (q (q (w 0x205c3f8867d0f52 0xe1a3c6c7db02b3 0x1ccc1ab82fb185a 0x15fc24884430882) (w 0x20fc4ae89f308e2 0x164442b86031856 0xcc41b87f1107a 0x12d4413874f0ede)) (q (w 0x20543d4800d105e 0x1e3433e85f902b2 0x360468833077e 0x1a320acc8b90881) (w 0x27cc24a84a5199a 0x12d631c851a877f 0x2102311c7250c45 0xf8c2a5467d982e))) (q (q (w 0xcc1c243df87be 0x1196232800c87c7 0x32332c6650019 0x197c00641b38366) (w 0x195e32b800c8cbf 0x32330c6610019 0x119c00644c98992 0x199e333800c88cf)) (q (w 0x32290c5210019 0x6c400644d189a2 0x6b60d6800c8363 0x32265c4cb0019) (w 0x100c006465b8cb6 0x1336266800c8807 0x32267c4cf0019 0x101400644c7898e)))))) (q (q (q (q (q (w 0x148e291800c880b 0x32280c5010019 0x13fc00644fd89fa 0x1416282800c89ff) (w 0x32295c52b0019 0x149400645038a06 0x1026204800c8a4b 0x32205c40b0019)) (q (w 0x14a4006452d8a5a 0x103e207800c8a53 0x32293c5270019 0x117c006446b88d6) (w 0x1186230800c88bf 0x3222cc4590019 0x12ec00641b98372 0x12f625e800c8977))) (q (q (w 0x3225fc4bf0019 0x6a400644fb89f6 0x69e0d3800c8353 0x320d1c1a30019) (w 0x6dc00641bb8376 0x14e629c800c836f 0x32297c52f0019 0x14d400645338a66)) (q (w 0x14c6298800c8a6b 0x702006c5370019 0x144420941c18a22 0x14de288866e8827) (w 0x712238c51108e1 0x14440e141c58a22 0x6fe28881be8387 0x11ca236c51108d9)))) (q (q (q (w 0x144433644738a22 0x144628886688cdb 0x15e2334c4c91815 0x1974189457980e6) (w 0x97e152825e8627 0x69232ec60107b5 0x8c5ec41a5854e 0x8ae307822a8047)) (q (w 0xcf2153c5fd1a01 0x1c84063433d8ae6 0x17f625e83b0818f 0x6e429c466f899a) (w 0x1324317468d88d6 0x1cce337896a8e43 0x17f63178c7b0bf9 0x1d3e06684c90879))) (q (q (w 0xd1a3b7c4c912d5 0x6ec135878d9052 0x179a3d4c5610352 0x19943b747db8812) (w 0x2342fc83de8fe3 0x14cc04f852e87bf 0x201625d83b09007 0x131c2974815898e)) (q (w 0x20142974817880a 0x239c01f81ec900b 0xa8414a81791052 0x102c0dd800c904f) (w 0x20ce2308450905f 0x1c6c3778c590e15 0x1bbe27c83df0e3a 0x1ed238ec5011065))))) (q (q (q (q (w 0x862419c75d0006 0x5f402e88378296 0x8ec10b82e7066a 0x324211875b17d6) (w 0x20f6173893f0006 0x85c41fc8750ebd 0x20f42b280c90006 0xbd4462808c908f)) (q (w 0x17c12a817d0666 0x1d7c39c87630eb6 0x195c3b988a108ea 0x10c49182591152) (w 0x20f42b288470eea 0xc0ce8777042e 0x96606488330846 0x20f606489c11065))) (q (q (w 0x1fda074c2e701d1 0x3a62b280e90ae6 0x50c0a58509091d 0xb9c10a82191042) (w 0x52e4d583b08287 0xb9c07487f50286 0xb9c0a540e98aca 0xd8c66a41438aca)) (q (w 0x15b42bf85fb0862 0x10543f287430c12 0x18cc3fb414b87be 0x50c23a88370296) (w 0x2dc2b280e90fde 0x3a610b87cd05ce 0x3dc1f9802d0d2d 0x35c1b1806310f6)))) (q (q (q (w 0x3c421883bd01aa 0x1fd41ef84151346 0x18cc02f858b02fa 0x2dc21186150086) (w 0x3243b0874305ce 0x3a43cd82170fca 0x51c10c406388ea 0xb410e8a9e8287)) (q (w 0x6c407880f700fa 0xd8c02e817d0346 0x18c0348431097e 0x85c3f280b70846) (w 0x3243b084150f36 0x185402f406387be 0x32425f805c8297 0x52a1f9c79b042e))) (q (q (w 0x1a40a5c2170086 0x1e6c064842307e6 0x71404e821287e7 0x51c0a4848f02e2) (w 0x13ec24741c58282 0xfcc0a48141038a 0xb9c06480630fde 0x1fd416a87f880c7)) (q (w 0x194c295864c8293 0x8d411b808d0292 0x68c109823b1042 0x51e0a380e905ce) (w 0x1e6c0a186df00d1 0x18e03182e7028e 0x1fdc211800500b9 0x108c07480630296))))))) (q (q (q (q (q (q (w 0x1e6c10b80c9016e 0x3244198259107a 0xd3c187882c800b 0x3a641a80638692) (w 0x11ac0a1c40b0721 0x268c46d84a306ae 0x5260d2827e828f 0x14e20a5c1bb1051)) (q (w 0xf7c45341a5880a 0x8de1ef896e838b 0x1a0212cc3df0e19 0xf7c37b427f87be) (w 0xfce1ef869485ab 0x1a5a037c3df00dd 0xf7c34d450987be 0x194e1ef86848a57))) (q (q (w 0x1c2a340c3df0df9 0xf7c33f468587be 0x1a561ef86f28cff 0x2b6234bc3df0d65) (w 0xf7c37c469b87be 0x1bce1ef8c428d67 0x2a5a37bc3df118d 0xf7c53c46f987be)) (q (w 0x16be1ef85ae8dfb 0x2a7a34fc3df0d3d 0xf7c08e470b87be 0x1c361ef8aa6823b) (w 0x2e3241ac3df1725 0xf7c540483787be 0x211e1ef8c40907b 0x96a424c3df188d)))) (q (q (q (w 0xf7c05f425b87be 0x21461ef8cce817f 0x3012180c3df0601 0xf7c5c5485387be) (w 0x261ef800890ab 0x21ca42bc3df18d9 0xf7c2b1485987be 0x216e1ef8a188ac7)) (q (w 0x2eca356c3df0d59 0xf7c616485d87be 0xebe1ef83ae90d7 0x21ea0ecc3df03b1) (w 0xf7c26a486f87be 0x561ef801489ab 0x1b6a279c3df09e5 0xf7c54a46db87be))) (q (q (w 0x21e61ef8ad290e7 0xaf2091c3df0245 0xf7c08a42bd87be 0xcf61ef833c822b) (w 0x1f7208dc3df0235 0xf7c1df47dd87be 0x9161ef8244877f 0x9fa1efc3df0c45)) (q (w 0xeec00446238cf6 0xbd40f482110b8e 0x261238b1d065a 0x170409182310db5) (w 0x48e19a815b0af6 0x11dc0ae82530ded 0x56e4f3832d065e 0xb5201cc6e50071))))) (q (q (q (q (w 0x18b22bdc3650dce 0x1fe416f86e5956e 0x24343e5487b8006 0xc3fc8b1b10f6) (w 0x534422487b90c2 0x2e6c3fc487d90f6 0x6cc2b0487f8f96 0xab4146488985ba)) (q (w 0x12f41b9488d819a 0x225e39284f29127 0x1e2244dc6690c5d 0x269431688a185d6) (w 0x237c42048a58aca 0x179c32285e0914f 0x22a6280864e8c8b 0x224a3edc5530fb5))) (q (q (w 0x22e631588ad899a 0x224a460c8e91085 0x226a449c62f18f6 0x254444948c78cae) (w 0x14ac016819c9127 0x18fc63c81e905f6 0x91c2fb874b0396 0x1c5c57684b88a57)) (q (w 0xe7c096819d0a56 0xdca295c4770c1a 0x31543eb48cb8b12 0x2aac421819d1562) (w 0x31ec1b948d39086 0x123409448db9086 0xb3c46d448d859e 0x6a40dd807c91b7)))) (q (q (q (w 0x237e41085e291bb 0x12364f8848d1849 0x15942c5895d1085 0xcd411d8d6091fb) (w 0x1dac3c4818b11fa 0x21141678a7d042e 0x225c4cf48fd891a 0x236c245862e9213)) (q (w 0x23f43b382cf1086 0x20b2245c48d108a 0xa7c139834702de 0x1fb4139c307059e) (w 0xa7c074448b8916 0x21d43eb40e985ce 0x2323b3c48b091b 0x357442148db9806))) (q (q (w 0x2aec46487ec91fb 0x16ac3d288fd0ed6 0x210421387891086 0x109e3b388430b16) (w 0x2dfa3b3c61511f9 0x21d44214427884e 0x109e24587d7084e 0x113a47ec19d1089)) (q (w 0x15cc213490d8a02 0x6742b888449227 0x23f22b8c2710ed6 0x23f63b5840f195e) (w 0x11bc4ed817b0a65 0x30c4659829700fa 0x2ac44cf884505e2 0x1f5c15088fd01ca)))))) (q (q (q (q (q (w 0x1bda47ec40f0916 0x2c7436489258e4a 0x1ffc47e87a5124f 0x279448988410e96) (w 0xb9c3c48bbf0562 0x182430e83c10922 0x23f6213848b0fae 0xac43a587ff124d)) (q (w 0x182430e83c1177e 0xbc40f58ca0924f 0x9c42b885e7133e 0x23f449387a50542) (w 0x109c2b2848b0fae 0x244c42082e70f12 0x23f613889868ae3 0x249e19185050c9d))) (q (q (w 0x194c1e087250d01 0x1b24496cbbf0c3a 0x23f43d282b1163a 0x109c2b2874b0ffe) (w 0x1e2424587d70c12 0x15c4489884105ce 0x23f44f2840891fb 0x1e2448988410ae2)) (q (w 0x15c624587d705ce 0x20c247ec2f5163d 0x1bdc19a84750476 0x174592859102fa) (w 0x1d2c3ff80b50ed6 0x15942b687d7163a 0x182430e83c10922 0x15c449f87a5084e)))) (q (q (q (w 0x249205ac48b0fae 0xac43648831977e 0x18741e080b50f12 0x1ffc49f87a5163a) (w 0x1f5c30484270e96 0x1e9205ac5710916 0x2d43f64571927e 0x20a44f281ba816b)) (q (w 0x18c3ea8275068e 0xb6c074829f0f12 0x109c24587d7016a 0x2d45bf8842816b) (w 0x1bda05ac4270aca 0x1bf4128856303f2 0x15dc5788ae917ee 0x35144a1442790d2))) (q (q (w 0x210c21388450917 0x1efc3a587ff0686 0x6fa213c841016a 0xc444ed8347013a) (w 0x17dc422829f0cea 0x26dc0c687ed084e 0x210405a87bf025a 0x293c3d241bf8ed6)) (q (w 0x166c3f6857704f2 0x6fc3c480b50f7e 0x210a0dfc8410ed6 0xd0c42280b50916) (w 0x9e642080b50f7e 0x210a213c60f12d9 0x9e4213848b9576 0x72c00442799082))))) (q (q (q (q (w 0x15dc3c489290f4a 0x26cc47187a48013 0x9e43f680090326 0x210405a87bf037e) (w 0x238c09787a48013 0x2d43df88af0ed6 0x9e617b8864837f 0x6fc1a1889b1085)) (q (w 0x2d43df87ed0cfa 0xeaa0dfc0091082 0x171c5ee800f06fe 0x72c12581e90a82) (w 0x6a447345638aee 0x166e15583470692 0x19d605a85630f7d 0x21ba2cdc59b0f4a))) (q (q (w 0x19d208cc1170232 0x97a33ac8410012 0x1e9437ec8290376 0x6fc33a88410b36) (w 0x228418540098012 0x6fe3d280b5115e 0xeac1bc85550131 0x14fc29e85c7039e)) (q (w 0xabc657807f0aee 0x9e442281bf0ed6 0x2d43df87ed0cfa 0x2663d280091082) (w 0x26416f83431085 0x2442080b50f7e 0x18dc55688448133 0x210c16f87ed159e)))) (q (q (q (w 0x2d43df808d0686 0x1e240c98332837f 0xb7c17587ed0cfa 0x6fc38882f11086) (w 0x210404c8009016a 0xb7c2ae88428133 0x21145578a54837f 0x92c0df87ed04f2)) (q (w 0x1efc2bb80090132 0x2112004c841016a 0x2664208b9f0452 0xbc418d88a71089) (w 0xb2c42187ed0132 0x243eb82d305a2 0x23dc62588428133 0x1efc1508a1d108a))) (q (q (w 0x2d404c80090fae 0x31c295851a837f 0xfc431c82fb0f12 0x2d044db89610332) (w 0x17dc0ce856311ee 0x17042cb8c3b108a 0x19f40df87a50b8e 0x15dc3a587ff0fda)) (q (w 0x1f5c42080b50f7e 0x265c3d240c78012 0x30441a4816f11ce 0x2640638307053e) (w 0x1f5c42080b50f7e 0xd742a140098012 0xb7c6b74099839e 0x1fb40dfc149018f))))))))) (q (q (q (q (q (q (q (q (w 0x2d43df876b033a 0x13a415342298012 0x1efc47b848a8497 0x18e44cf4279816a) (w 0xa9e12582a70cd2 0xc2e0e5824714c5 0x234c15382a10f4a 0x1fb42a588f71086)) (q (w 0x2d43df822904f2 0x1daa114c36f0bf2 0xa8c153c7a50616 0x7e426e430b8542) (w 0x17bc15c82b702c6 0x112403f822f0be6 0xbc4412854b12ae 0xa6414a87d701a2))) (q (q (w 0x17e43a589bf183a 0xc2c422836f06f2 0x242db80b50f7e 0x27d43f641638452) (w 0x58e114884502c6 0x14040dd83131071 0x210c3c4860913c6 0xb2c16f82dd0fae)) (q (w 0x3841358bfb1496 0x9e4422422991de 0x58c41d80090452 0x1e2455887d68453) (w 0x9e614482eb05a6 0x210c11487ed033a 0x141c0e3848e856f 0x11ca0e3c8cb0c52)))) (q (q (q (w 0x1224504845701be 0x22ec28040df897a 0x4044ff42b989c2 0x1dac13e8d5708a2) (w 0xf5452a899f0f4a 0x193c1b982f10792 0x18ac24880df0572 0xbac1698789038e)) (q (w 0xadc422850d0512 0x2405a87bf1086 0x58c41d837906ea 0x211206fc2290fda) (w 0x160447b861b093e 0x37e05a87bf01be 0xa8415182a70fd9 0x2d43df80df053e))) (q (q (w 0x154c13d89fc81bf 0x2d42ae87be8203 0x3424481010f4a 0x11ac20481b90a72) (w 0x40600480df1022 0x40442182df1125 0x7a2080c0090b6e 0x13341b941639712)) (q (w 0x3429c84891086 0x37c408840908d6 0x14e42488a0d0012 0x102423580b50f7e) (w 0x71e00480df1022 0x1f42d888250c99 0x21140e381a7036e 0x2408087ed033a))))) (q (q (q (q (w 0x2df429f410181ca 0xb5a0e3c3270386 0x1fb4156826b05be 0x4040048843038e) (w 0x71e05a87bf0396 0x8a615682df0ff9 0xa9e12388a50a7d 0x210c0e382290fda)) (q (w 0x72c08080730aba 0xa9a0e3c0b50f7e 0x8a605a87bf0396 0x1fb415682df10ed) (w 0x40400488430452 0x2d43df81cb06ce 0x6d44d987ec8203 0x71c03e810102fa))) (q (q (w 0x7ca080c0b50f7e 0x1e942a982af0082 0x37c40880090202 0x40415189068203) (w 0x2d40df87be8203 0x3940ce87ed0012 0xd1a080c101108a 0x1efc13d8829018e)) (q (w 0x31e1508009016a 0x1fb447b82791085 0x1dac05a87bf018e 0x31e42282a10202) (w 0x31c0dac27d0e1d 0x1e9406f88110012 0x204415085ce818f 0x31c3d2800901be)))) (q (q (q (w 0x72c1b3848a8013 0x31e00480b50f7e 0x15942c088b91085 0x2d43df8009149e) (w 0x31c3f68247161e 0x1efc080876b0012 0x147a004c08d016a 0x6b408740b590e6)) (q (w 0x30440b7826a818f 0x40614f82cb0ac2 0x1f20b7c4c51245 0xfb429741bf8362) (w 0x48c19641c789c2 0x7ce20483908247 0x1324315422986ee 0xa9e2648b2284f3))) (q (q (w 0x270a15bc685197d 0x31443742b98b02 0x10b421984170832 0xc2e4bb884e85af) (w 0x1f2a189c2af0bf6 0x12bc3ca8d4f03ee 0x23ec422835b13f6 0xf26330862a86e7)) (q (w 0x218416b84910946 0x15942bb85830ade 0xbac3e587951386 0xdcc43188e305d2) (w 0x2114405875706b6 0x335c59e437391f6 0x218c471862b05d2 0x211424884af0946)))))) (q (q (q (q (q (w 0x21ba1eac56511f6 0x26a222bc5830ade 0x105405b884f08c6 0xabc1ea842d0866) (w 0x11ce02088fb108a 0x1f2c2c0891d10c5 0x11cc3ca448b9a9e 0xdcc40e853d0916)) (q (w 0x218c22e8a3e88e7 0xabc064848b123a 0x218222ec8fb108a 0x16042b987cb122e) (w 0x2dc6ab448b8c42 0x1e5425189a3093f 0x11ac231884f08ba 0xdcc40e88fb108a))) (q (q (w 0xe4467883768a57 0x1fe40c9851f07da 0x11cc1ab804111d2 0x14ac22e87950946) (w 0x23ec4228373103a 0x10bc20c886e8ac3 0x1d5c05b84250b37 0x27843e545cf9016)) (q (w 0x18842bc85810386 0x15a42e7810b021e 0x1e54251856110c6 0x10418982af08ba) (w 0x2114239836306be 0xdcc40e852b11f6 0x154c20483988627 0x1f2c5f4870488bb)))) (q (q (q (w 0x122c43188e305d2 0x43c0be81b90ff2 0xc4c22e8861055e 0x14ac020847306ae) (w 0x232245c373103a 0x2dc2178561817e 0xd7c40587570916 0x218447d884506c6)) (q (w 0xd5c295831308ba 0xdcc40e804108e6 0x31e06480c68917 0x171c1f689771905) (w 0x1fe417487cb049e 0xf5443188e911c6 0x31c3ca848b095e 0x14ac189845d10c2))) (q (q (w 0x2114157847306ae 0xdcc40e804111f6 0x25642dc84dc818f 0x190c1c08167045e) (w 0x27dc4df854b1386 0xc4e1b7835b16b2 0x1f2a1b9c6670d61 0x22d21a1cb9b0686)) (q (w 0x10242f285b500ee 0x199c13d82a10aa6 0xa8406388c287ab 0x131c2ca445d8886) (w 0x116414a83390a72 0xa840fa88450512 0x11ce33387cb0c2a 0x103c2ea88e51071))))) (q (q (q (q (w 0xf5415080c708e6 0xd343d585e287ab 0xf543c381bb081e 0x199c3e1845d109e) (w 0xa841a1886104f6 0x1e543f189e50c12 0x2aec3fc43438ff2 0x218c62f834287ab)) (q (w 0x1fe41d187f907aa 0xbc44bc82928687 0x2dc0c582a1133e 0x21146ab80cf0f2a) (w 0xd0c06387770006 0xd0e63f8632818f 0x1ec443e894d0eed 0x21ba1eac5b7018e))) (q (q (w 0x14f444e845d86be 0x31c3d844738ad2 0x6a447383468917 0xa94332825f0dfa) (w 0x16e6274899c8a57 0x14722e7c08f0a31 0x217a041c083010a 0x23043b5408585d6)) (q (w 0x104234810e8bab 0xb4c16f87cc8bcb 0x173e2e7851a8c53 0x233c3b082ab0eb5) (w 0x99e1338cb48ceb 0x1dfa312c6250ed5 0x11ac511406980d2 0x1ac620485388cfb)))) (q (q (q (w 0x102423746fd88ca 0x18aa237c5350a66 0x102c006431d863a 0x20944544705836e) (w 0x2baa382c5010e0a 0x193a387c4cd097a 0x1c3c31747ab904a 0x20e6189808c8ffb)) (q (w 0x21de0db81a700f9 0x18ca43ec4591219 0x7fc2d3489b8992 0x3f401d87188b4f) (w 0x289a38cc2a903da 0xa6c0f6803b1052 0x99c07e429b8552 0xaa419b871881fb))) (q (q (w 0x3f614d80fd04be 0x97e020846b0219 0x32bc40e888f0339 0x1f9c15480e50076) (w 0x32ba133ccff01fa 0x23b214dc5c304fa 0xee4047856b10aa 0xbec2e283350b82)) (q (w 0x1ee4432824f05f2 0x1d1c56787d1062e 0x32dc409859f0ff6 0x99c40c80fd0fce) (w 0xaa42aa81f0811f 0x23c40e875104ce 0x39447d819c811f 0x99e07e87ef109e))))))) (q (q (q (q (q (q (w 0x99c657803b11f1 0x1c1e3838266866f 0x7b40508c810721 0x1041bb8caf0532) (w 0x99c2db83370aaa 0xa6c13343378552 0x14f219bc3371096 0x1f041ab884b0aee)) (q (w 0x1d4465083370e0e 0x99e65b82670552 0xad615a85f10575 0x2aca19bc4090a61) (w 0x2fd414640dd81ba 0x15e40e145558546 0x155c1ab81f28387 0x2e8445e41f38a86))) (q (q (w 0x218c3ca89e51116 0x94c3e58901181a 0x15e63ab82470482 0xc2c2f8c2a31595) (w 0x354a383c2a306b6 0x6dc0a1810d06da 0x2182086c07d195a 0xbc407c85e90452)) (q (w 0xd5c53a8cf10546 0x2074678884f0be2 0x3e63d885550e0e 0xbc418585790659) (w 0x1ec415180f914ea 0x8a62bf86f681f3 0x3e615180f90d51 0x14d2185cb190f25)))) (q (q (q (w 0x2f1a2aac4fd097a 0x16822bcc255048e 0x5cc24745f192ea 0x20a419d81b482e7) (w 0x1c1e46e834c8d53 0x197c38347198cce 0x1d1e26084388e0f 0x197434280d7179d)) (q (w 0x1d461b784450892 0x10c23fdc59f0119 0xa3405b84150322 0xdd4445871c8323) (w 0x6443e0898f05e2 0xa8c14680050ef6 0x108c01587cb1066 0x29f441941918f6a))) (q (q (w 0x228653a88329027 0x18240d581c908d5 0xc6c3d987c905de 0x241c4508321195a) (w 0x108c409802b0f96 0x6ae41982a30f6a 0xa3405b8377028d 0x209415189770f82)) (q (w 0x241c4508321195a 0x20cc15181ab1632 0x108c409802b0f96 0x56a0a3c1910f6a) (w 0x6464f988971306 0x7841bb81f3072d 0x242411b850b004e 0x94c3e38409133e))))) (q (q (q (q (w 0x110c4578b270482 0x62c3cb87b70e7e 0x6ae159858708ca 0x1f2c0e4c65b1151) (w 0xcbc3e382f11212 0x161c3db873f067a 0x6ac3e083790316 0x1d7409682ef0357)) (q (w 0x1ed40a387bf1122 0x56a0f9c7970f92 0x30ac4f985a50782 0x17dc33c861b0c7a) (w 0x1ecc3e5860f05ee 0x7cc3bd8c9700aa 0x51c3df87b70e7e 0x7ce3cb87b50f92))) (q (q (w 0x11dc1e085a50d09 0x27cc31e863f0a12 0x2c74592859112ba 0x1cfc3d982f70cf2) (w 0x180c2fb87b50f6e 0x1efa11bc7c90f96 0x7ce0f981471146 0x24b20d5c1ab0f2d)) (q (w 0xcd417a82f304a6 0x1edc39f861b065e 0x6ac3d986090f6a 0x1e5c0f9877b0316) (w 0x51c3df88910eba 0xbba0d5c7b50f92 0x1efc0d5893f1242 0x207c3e341f3828e)))) (q (q (q (w 0x7cc64b833d02f2 0x1f240d582a1127e 0x33ea0d5c3790f6e 0x167458c41f38542) (w 0x31721cbc75d127e 0x13dc3bd459d89a6 0x19e63df875d135a 0x228a409c18b15bd)) (q (w 0xcd2419c77b1632 0x3c40c4870b0482 0x22860c5828f016e 0x1324452c4650879) (w 0x2c9405c8622914f 0x904129870b01e2 0xa143d988a7134a 0x62c3db873f05a6))) (q (q (w 0x19e43ae87b71142 0x22441cb88330f2e 0x6ac0a387bf0f6a 0xe5c3cb875d1026) (w 0x6ac41987b51122 0x204e3e081470f7e 0xb04032829108a5 0x2ac43d982d3058e)) (q (w 0x1d143164065825a 0x16723a2c655192a 0x1d14142843d170a 0x2c9c3e380650f96) (w 0xe5c3cb881308b6 0x6ac419818b0cf2 0x51c3df88910eba 0x90442b40658f6a)))))) (q (q (q (q (q (w 0xcbc05c80f50a16 0x263401986c9134a 0x1dec0c58d570f2e 0x87a0d5c44300aa) (w 0x262c078879701a2 0x1dec0c581ab016e 0x2f943ae887d00aa 0xf1a0d5c7b906ea)) (q (w 0x1c8413c88c3050a 0x263210fc4c90cae 0x2cbc1e68797016e 0x1dec072821f08e2) (w 0x6ae3dc81ab00aa 0x6ac1cbc8910eb9 0x2ac416987b28357 0x51c3df8833051e))) (q (q (w 0x40c3cb43c78f6a 0x62c558898b0f66 0xf1c05b80cf0ef6 0x1940d587cb0f72) (w 0xe5c0a387bf0f6a 0x1efa081c1470f7e 0x2320d5c1471122 0x1ca42d683979ac6)) (q (w 0x1edc2bf85730d0a 0x12c43a8808c878f 0xf1c30d86210bde 0x2efc39287b70bf6) (w 0x11642808aa8878f 0x1ee41e387c1079b 0x88c3e580550ef6 0x62c0328335133e)))) (q (q (q (w 0x1f2c02a877b0b0e 0x6ac3ae81470f7e 0xf1e3da81030f92 0x267c2cecc9d0ef5) (w 0x1cfc44b859c8cf3 0x8dc3df86790f6e 0x1ed41e38635028e 0x6ac3ae81030f92)) (q (w 0x3dc5f98386846f 0xcd442c802f0122 0xbec17c818b0db6 0x1edc39f8679192e) (w 0x1e5c4f98491127e 0x11dc2ad86b28b3b 0x2ac44f3863d112a 0xf042ce87b305ee))) (q (q (w 0x180c11b89f312ba 0x6ac3ae83c70bee 0x1943dc81030f92 0x1ed43db81470f7e) (w 0x153c11781d480cb 0x89419641038a96 0x22409a41478462 0x8de22c84388357)) (q (w 0x2e9c29e837b0b7d 0x51c2d643c78b3e 0x167633387da828f 0x1f1c3e08ae91435) (w 0x14d4401840f08b2 0x27942ad84910782 0xcec3e4895d0c3a 0x1edc39f82df0672))))) (q (q (q (q (w 0x18fc270863d00fe 0x2ae417885f70c1e 0x20a43df8c9b0ef6 0xc443e583070f66) (w 0xce6032854700ca 0x19219dc1a904d5 0x22ac3e446799572 0x183c33c895b1576)) (q (w 0xc4418387cb0f66 0xce619c8065052a 0xf40868513021d 0xf620a846b00e6) (w 0x199c1a4833b068d 0x144e2b4886e8677 0x19619c829f00c9 0xce6204846b0019))) (q (q (w 0x19e620c8ac709a9 0x1cfe302860705a9 0x15a430c857f0d01 0x1d4633286308e8b) (w 0x18843928bbf0451 0xabc2f242298d92 0x33421d45e5819a 0x6400780f68877)) (q (w 0x2d6c0f3475d86ca 0x7760cd81dc83cf 0x21ca3bdc4590879 0x191c29840918122) (w 0x15cc29e46478a72 0x1ece25489ba8f2f 0x1404454882f0629 0x2b0c437431588be)))) (q (q (q (w 0x293c4a387a48f6b 0x1943f682e50aee 0x2104331800885cb 0xb9645187ed05ca) (w 0xb923dbc25112bd 0xdec1d542e585d6 0x14dc2e085bf04a2 0x16dc31a859f174e)) (q (w 0x6344bd42518aee 0x94429e43ab91a2 0x15dc1d5808d0f76 0x1d84172877f00ca) (w 0x7c42ed81ec84a3 0x150c2c1857a83e3 0x293c566898d15be 0x9c0f8879b0986))) (q (q (w 0x6343f2806501ee 0x19843b0818d17ee 0x33412887f51636 0xb943bf80b7050a) (w 0x7c66ab84c2804f 0x9c0f88bb10a85 0x68c0df40278c4e 0x105c24d842c837f)) (q (w 0xd6c44082d683e3 0x1a12128c5830ade 0x16b426e872909ce 0x153c2a5822f14ce) (w 0x29c22b42d79522 0x82409e813f0906 0xb5c1bd8543039e 0x160c2b785f91522)))))))) (q (q (q (q (q (q (w 0x5a431c84dc8413 0x150c11782070662 0xd4c1a88bb90a9e 0x64c28f851b0412) (w 0x31242b78a91149a 0x5343ff42098bf2 0x202410488810f02 0xbdc3e7414d8b02)) (q (w 0x19c46998331018e 0x1e740a684910a2e 0x150c1c081cb040e 0xd4c1a888071012) (w 0x5362c08565149a 0x8262a182070669 0x8c468e42e58a7a 0x1d6432a88be8463))) (q (q (w 0x1dcc3ba876b0eee 0xe06490875886a7 0x8c419643ab8ed6 0x17e454885090907) (w 0xeaa261c19b030e 0x32c3d243ab84ce 0x1ebc3d3875b0ef2 0x124c21640cb8756)) (q (w 0x32c1b789e88757 0x1a1433b841f0756 0xb940c981990986 0x16042b78583029a) (w 0x14f40e581cf040e 0x5362fc8a910a86 0x12dc1988c4910b9 0x1ca438b88530b5a)))) (q (q (q (w 0xb96342867f0d02 0x1bc224816707b5 0x40c01186c3083a 0xdbc2a5822f1522) (w 0x12d42ff43318bf2 0x1c5c42985ad096e 0x1a1433f86810e52 0x107e1178bd6883b)) (q (w 0x1bec25b8c490661 0x27a44df835d083e 0xd6c1ac836f0a96 0x2b342fc814d06a2) (w 0xd445488a4d083a 0x27a40a6835906b6 0x26fc1b7854b045e 0x1b04081441d8bf2))) (q (q (w 0x15742c083df083f 0x17e41b789e9083a 0xada1efc14d06a2 0x160447b83eb0e4a) (w 0x12dc65d86f6856f 0x1ca438b824d0b5a 0xb96342867f05ca 0x147420ec169065d)) (q (w 0x17e40c3810306f6 0xfdc5ed80928893 0x1424041824d0336 0x1afc38d844909f2) (w 0x40a041c5f91522 0x13e428c809386f6 0x194c13f87230d82 0x11266248a910b4a))))) (q (q (q (q (w 0x11240c3841d0a35 0xf7c04186fb096e 0xd6415b82e50b4a 0x2a440a6835106b6) (w 0x1422041ca4d0bf2 0x1472172c1870336 0x10760b480938126 0xfdc224c4770a39)) (q (w 0x1be42d643f79892 0x17e420e44b58e56 0x137431c8092883b 0x2a4425a86c1083a) (w 0x24e2fc83f7074e 0xe9e0a68a4d065e 0x20c1d381990195 0xd6415b83df06b6))) (q (q (w 0x20e526814d06a2 0x20d43638b5303f9 0x14740c382e509ba 0x1524018837f05ae) (w 0x2b3412381e31282 0x2a4452680830396 0xd741ac83510bf2 0x13945c14031829a)) (q (w 0x120423d85188107 0x11fc23c851883fb 0x61c4298936856f 0x182c25b851f0a32) (w 0x1bec0fe86850c0a 0xdf4695808683fb 0x17e40a680310a96 0x2f4c4e580ca810f)))) (q (q (q (w 0x108434280b10197 0x112428f40b1856e 0x61c0cd827e856f 0x2bc0658681056e) (w 0x1b1405885f50cee 0x7f404386c30d82 0xd641ad83511522 0x34ac1bd83df06ba)) (q (w 0x534018854b06fa 0xdf46958bd70bf2 0x17e4018854b0a9a 0x8fc2414031829a) (w 0x152a018c5f90062 0x2694018408786f6 0x147431c84f88163 0x26fc2a6837b074e))) (q (q (w 0x64c4d9814d0a9e 0x8fc32987230062 0x17e454880b1049a 0xc40c989b303aa) (w 0x8fc126827f0d82 0x32e2fc8a910162 0x17e415b8093010d 0x2ac2af8684810f)) (q (w 0x8c09b86bf0152 0x8ca011c20503aa 0x14fc2b786850e52 0xdec2a7854b0046) (w 0x33340b481610a3a 0xd4452680870196 0x26cc0a6835d06b2 0x8fc01881930bf2)))))) (q (q (q (q (q (w 0x8e018888b0162 0x26fc2a685a509f1 0x194c39186f703aa 0x17e4548827f0d82) (w 0x15bc2c186848063 0x1dac22c876c810f 0x1d6c5f287a48127 0xdd41788a5b0f4e)) (q (w 0x13243308b228153 0x1ec422c88f70f5e 0xf5a058c7a5023e 0x3c405b843d098e) (w 0x113c22a84fb01a2 0x10f2065c459054e 0x115429180d116ba 0xdd422c80cb089e))) (q (q (w 0x210c33080de8197 0xde447b80cb1082 0xde405880c70046 0x113a058c24f0046) (w 0x72442040cb88b2 0xdd405885010196 0xbc4127802306f2 0x37e16987208163)) (q (w 0x2a40588b4d0f4d 0xde44d98335065e 0x2a435b83348153 0x108c01583128153) (w 0x201c19840b19522 0x26fc19a8991049a 0x53605489b30132 0x150c0c3c3510661)))) (q (q (q (w 0x2a44d989bf0132 0xcc20e4c335049a 0x9340e4820719d2 0x2644d989bf066a) (w 0xbec31f41c98152 0x21c2d684f10c1a 0x152c29f886b0ade 0x8fc1b785f91522)) (q (w 0x1bfc375870106a2 0x8c127835907fe 0x29b420d865c83ab 0xd44344868b010e) (w 0x1bda0fec56f06b2 0x1974225841b01ae 0x13c404340d786de 0x286c0a384dd0e52))) (q (q (w 0x15bc0fe803501ae 0x2a442a5853f070a 0x93c123836f0bf2 0xd741ac8351047e) (w 0x26fa01ac54303aa 0x73c103853d030e 0x197201ac247006a 0xd5426d806f02ce)) (q (w 0x2a4408183310d86 0xdbc2fc854b045e 0xdbc32189bf0396 0x2fa043c0990a86) (w 0x19205fc35b06be 0x337431740d785c6 0x297c1f58472828f 0x181c23941678942))))) (q (q (q (q (w 0x31e444141878c32 0x1a4c34041d58b9e 0x141447341fd80a2 0x18ec24881c6840f) (w 0x71e30186190b7e 0x192119c8030f55 0x28945ac42a784ea 0x10b216bc60106de)) (q (w 0x227433c42e38cf2 0xd6c44e82e286ab 0x31e42e7850885c7 0xc5632f831486ff) (w 0x195c22783890a5d 0xe1626484390a02 0x33421c4c8770019 0x81c32743a789d6))) (q (q (w 0x13445ff42078e0e 0x13341e143df87ae 0x21a437b43c387be 0x1db4001883a87bf) (w 0x106e204868c87ef 0xd2a20ec4bf0785 0x1a7a13ac275059a 0xfd41fc84e909da)) (q (w 0xe9c58b42cd8b3e 0x182c42a854b0d0a 0x190431d81d30bde 0xfc404182cd181e) (w 0xb362cf83f507f2 0xe221d3c4d30ce1 0x17e42a543898812 0x112605e84568843)))) (q (q (q (w 0x8962e382250b7d 0x1d7a21fc3f5087d 0x64c19782f705a6 0xd5c3a3444b8eee) (w 0x1594227c3b10a7a 0x1156264889b1a12 0x642239c4c70761 0x6462b6857f0bee)) (q (w 0x192094c12900c9 0x11fe264866114d2 0xcc2240c90100c9 0x1d7c4df82f71932) (w 0x24c64987590eca 0x1d1c067828508ca 0x6c1ab81cb0be2 0x14fc29e80650762))) (w 0x1c842b2858b0b12 0x108c3b1866104f2 0x1b833a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,5704785945),(2,864777450117832748),(3,1823994134176776196),(4,17181605972),(5,683379778276838079292363710486),(6,9445732883617782431840),(9,33247747701406211737231398),(10,21763063050494030152540164),(11,4563574789),(13,626470503267416412698404462616),(14,328787513756033029),(15,237708971094752496350132379657),(16,3173137234747667398660),(17,463924092832587821),(19,636377652609953857037566378048),(20,382828510462550021),(21,116556756066369),(24,17115737497495318127789815954596413456),(26,31133049917344036925317136),(27,9740205143287027277828),(28,207996898847158481117142654980),(30,33400585753651654000619397882621648981),(33,16980353181),(35,66498742336049359281422377),(39,8892235975917911220369),(42,17114505373),(46,8117522257818525302825),(47,66498742336053757865033852),(48,106114147385384),(49,9445602263833815392416),(50,1409068),(51,8892235968219786322073),(52,9298023757608678400028),(53,1153060598532612116),(54,529870376669163829950157144080),(55,1823983139865886726),(58,8389353557),(60,1139540462862295213),(61,1139496470584819740),(62,11678236816),(64,53332018831380),(65,572022031244861531),(66,1080967824954851440),(67,463918595274473517),(69,17114833083),(70,102),(71,900812844475146312),(72,277330608654923735874344075313),(73,8006571527915635900440),(76,4899315717),(84,3800416628888658354208),(88,4353895519991534002241),(89,121501874036756),(90,18611342116594985533689393480256978960),(95,279805581854671348065726676996),(99,17047036030),(101,999917329072046176),(107,139101174472748),(108,1252017190694215701),(109,851263896349409304),(110,1302681),(111,1153060607123480672),(115,1139512964198793256),(116,140750441783453),(118,855701523064324104),(121,391826912818913288),(124,1144006674597527617),(126,12953395353),(128,140753663172795),(129,1324123168545751080),(131,68725584339012),(133,7969822189595405746312),(134,294037365848892825287949805487543343046741),(138,21102833225641778864699472766532894724),(140,262466260354309242285340016644),(141,292188005226188503087149760552),(142,166075907614465590813080524401325675610130),(143,1080956273908129837),(145,309519165075099459694927126534),(146,837761898057179176),(148,119859385425964),(149,7248453709),(151,84117001969705),(152,77380144848939819975647377),(154,104455752327176),(161,65289410742128094764662880),(162,121506639339669),(163,9445872479809577844764),(164,1153054008711544985),(165,106115691192416),(166,8854901066278740795424),(167,549474892626935839),(170,53332488216599),(171,8389091373),(172,66498779292603295183642772),(173,1416267480898418142244565332929374266451107846),(175,414379000178384921),(177,65289669010057018581786660),(179,309517654397525856267113013254),(182,7969754636151153696904),(183,140754468692125),(185,999920078253449367),(187,14966800539),(188,1507487),(195,309517654213058415530017439750),(196,184663529318678545),(200,314474552932037028367055429638),(206,116556755902488),(207,61026049794084),(209,88521357631584),(210,77380144776890474221011040),(211,88521357598816),(212,106113677910112),(213,855710869382963217),(214,88521223381088),(216,88521223315552),(217,106113677893728),(218,9445877012549283946641),(219,88520954880096),(220,106113677860960),(221,106113677795424),(223,95668317429856),(224,864779649611399265),(225,628931574336877928096916750433),(226,21762362033678585266511876),(227,5192831687019805903079042255257696),(228,463910898156019744),(230,864783491727204389),(232,19948899517284195091136516),(234,11602029752403040810052932383283328903455107694598),(235,139102516519065),(236,18611342099258987767647473687058432016),(238,508960090381361169),(243,79791760641907464358526992),(245,128105856704649),(248,50033483874333),(249,11341930528),(250,563017029335228445),(251,8389165101),(254,262470491963644308404633182212),(259,633902376256414130906074521696),(260,490929747141173280),(261,140200350539951),(263,34636696854548),(267,12550774941),(271,77078356016821338589298784),(274,62129655382063),(275,508942495040905241),(276,2535529001373361620523076334886918),(277,572022027821924399),(278,562997787881611289),(280,64878098767919),(281,9445881505704826306656),(282,12819243169),(283,990910129817288800),(290,14610384314612012646466),(292,531483585405214770),(293,6788973832909150150729),(296,32946623168254311089283078),(300,1783494179163750429),(301,158471136067117589551607054342),(302,104466154356764),(303,60755311598650549368701024),(304,1044936280230928542),(306,9445818460806594273425),(307,11342651478),(308,132503030800542),(309,132504104607902),(313,140750441898157),(314,77380144655278989422993568),(316,1153060608667197536),(319,1783450743219552262),(321,2435231454546802819076),(333,140203907162265),(339,132504104607788),(344,35738087579677),(346,34088820228122),(347,53332421509152),(348,68725181587501),(350,15053106181177134825517),(351,26391030734853),(353,963874786479923352),(358,2576158207668988363872333965107206),(362,1783483732595408962),(363,9445881440274957901897),(364,14295728281),(368,9298028311789867204636),(369,37782326446712829197492230),(370,14462684238689358585862),(383,572010482949677085),(384,19345137664821423367127046),(385,12953297044),(386,1067470223098552468),(388,106115691405456),(389,851266099801849884),(393,38085517213380810537246726),(394,1148536115969925216),(395,102815948415129),(396,9335047913926361940008),(398,1153060607593324580),(411,72845971977060813584466016),(412,77380144785889424118587488),(413,8892199942722308997216),(414,563012080660660253),(416,117110941909145),(417,9372085529906844762238),(425,45943830283370415528312856),(426,37782068183285849229959174),(432,436895898468065305),(434,11953868503918762827780),(435,8388976676),(437,14228693133),(440,179226167279687),(441,8892199939422767284320),(442,1638599),(443,1753287),(447,7951019038278024659525579240095750),(448,959359639563239448),(450,77078356025829638228484192),(452,633898146086073738915277381728),(453,15637995657),(454,1139531666635063469),(458,8560262138234951237701),(459,7382687817),(461,633901772642153643369880404104),(462,8389361741),(464,122608297893973),(465,12953395357),(466,8389304397),(467,9408979020804586643661),(468,307042983687591156904517713964),(469,436899197338927172),(471,37782068106712558520631302),(472,1786060),(473,68725181472797),(479,314474552489315170598563192838),(481,995415372738592796),(483,572019282331623497),(484,1139543212715376736),(486,1148536116775288928),(487,130306625151181),(488,4685981960860928008237),(490,1144053409747542142),(491,138553096503420),(493,4353895523839958990921),(494,15905824890),(495,153825244086824916331017965802918521208838),(496,9335137999113988309020),(497,360328107062009881),(498,120960776315033),(499,7969952799482157629577),(500,139103053717532),(501,68726725288027),(505,1751925545827958790),(507,963886878691082305),(509,132504641609897),(510,12396716465226405969936),(511,12396716473473078755344),(512,1080980467191070804),(513,114912724066400),(514,132505178579040),(516,132505178546272),(517,114912455172192),(518,139100770787355),(519,132505178087520),(520,69827377668125),(521,1080978823225409633),(525,77380144776882227078439008),(526,995381837633945628),(527,1787993930164912168),(528,7382818886),(530,50583642480660),(531,69827377897531),(532,46734814511125),(533,68727664713805),(539,508960090381066257),(541,990910679573102745),(543,4612194978516494196765),(546,531475889428029510),(548,2211005501697212284366259415465988),(549,628950011488617665280302358552),(550,8117553800062038130839),(551,1139529467276394604),(552,999917878962077849),(554,9335025395927151386720),(555,32946549295694228356120580),(556,119311441764448),(558,262470492295699224625049288708),(559,119311441666144),(560,119311441272928),(562,119311307448416),(563,119311307055200),(565,119310501748832),(566,977398781111894113),(567,5192893612737263701714228334493792),(568,977398780306587745),(569,121510666346592),(575,1139543211170857004),(576,16980049964),(578,9335047916675744989224),(581,17046683688),(582,954865383973421140),(591,1384469),(598,1144006672785440813),(605,121510733455456),(606,139103053766752),(607,121510732996704),(611,121510330736736),(612,139103053717600),(613,121510330343520),(614,139103053652064),(615,121509793472608),(618,309510702299223259858348326916),(622,311994743918519630106273644550),(623,508966138030923824),(633,2576175536712552971684041631965190),(634,144131132672335880),(635,101159432069145),(637,122610245099616),(638,140202699612256),(639,122610244640864),(640,140202699579488),(641,122609976205408),(642,140202699120736),(644,1765436344710070278),(645,34636696854536),(646,1153061708514386064),(647,1144036915530088606),(648,1157564759124344929),(649,309512818435952448320290471940),(656,122610379333728),(658,122610378874976),(659,122610110832736),(660,122609573568608),(661,1139516821214666848),(662,141301808504928),(663,9445732885817342951520),(664,8191345279406278180960),(665,9445732885817342558304),(666,9445732885816805687392),(667,1157564758318645345),(668,9445723876418527690848),(674,103912170799148),(675,1581246),(680,52291834660588823316520984),(682,77380661434344975260450912),(686,8388976681),(688,279800141614664582391478140932),(689,508959540088512553),(692,8389484636),(696,116560849698856),(700,9335133466367034269737),(701,262470492258837264976979705860),(702,16980099259),(706,1135012671697289280),(707,563003284097572889),(712,35736879570961),(717,2150163226158272805040534035939332),(718,72846488400313838470504544),(720,138554371694764),(723,131957301927981),(725,16979959977),(726,13503584177088541573166),(727,2292182183345170155885572508401668),(729,16108085439),(730,17047609518),(732,572010484828872721),(733,4686036000755170156606),(737,140199545086105),(743,53332622934033),(745,1134999469033889832),(746,7822288774897987125272),(754,959377232891216025),(756,62126769553449),(758,1135009371953405992),(766,140754468438112),(785,19948973259214048160956420),(786,842256698839367704),(788,139100905013306),(795,62129789476909),(800,69826371108926),(802,77077913394053207259865264),(803,77077138540716923630649440),(809,1841997538375368710),(811,141304359002208),(812,140204712886465),(813,141304358903904),(814,463922444504809545),(815,141304358510688),(816,141304224686176),(818,141304224292960),(819,141303418986592),(820,1139532208202743836),(822,1157564759123951713),(823,16980353120),(824,1148557009375559900),(825,25390246441303524050518020),(826,101709120864280),(827,1769950938648330244),(829,1787965337157812228),(830,60755311598650549368684640),(831,1806001730732261442),(832,1837526928123854914),(833,1842008532686258180),(834,1769972933713297474),(835,68727060791341),(837,3252489),(839,1139532214645030940),(840,3219725),(842,1751958535203815490),(843,2150158272886626212480041504374800),(844,216057927589906),(845,14499649798177328480292),(846,14757800630218742456338),(847,2393596711172552913025347923083270),(848,3252501),(849,69827377766485),(850,572022030170857531),(851,3252503),(852,76775681781502121390612649),(853,3219739),(854,14610114065644726198278),(855,900825484295184448),(856,77380144776890473952575584),(857,262472305979671137239836409884),(858,4685909893919564849181),(860,38387564232380474206789669),(861,121510330073116),(862,3186983),(868,35736879603729),(870,864783494680150061),(871,17114267792),(872,851272692442398748),(873,8892235968219987648665),(874,9335119974268372779052),(875,14647120165776485146642),(876,3187015),(877,309519164411012158995187343366),(878,21103969179245190470663636961108238342),(879,9335119974268373672000),(880,64382236572881537769144348),(882,1153060605444595753),(883,3252549),(887,171521921333258142670706696674483775225886),(888,8707709976289488380049),(889,32039854976032446888329220),(890,121509256011858),(891,262470491963644309505084358662),(892,14610393299268996825094),(894,77380144776888824685133920),(898,77380661267709589554667616),(901,26296571754015242508697604),(902,3911101602428839051268),(903,1139542661952045152),(904,8389533755),(905,72845197015620544632070284),(908,72844901930778955745706080),(910,1148536115768270944),(912,1153060607123488864),(914,1024107),(915,97318390276254),(918,490945691871977504),(920,53332622811168),(921,140754468479072),(922,12953313433),(923,6788910779213684252701),(927,1783494180170465346),(930,15053106181176799477826),(931,1139531116745236676),(932,990910679572709445),(934,77380144655277889911455904),(935,1139529467275976800),(936,9335115471768325161056),(942,97926090784102505085403161),(947,1139527265568366676),(948,1286297),(951,1153060607123529824),(952,68726725287965),(957,990910129816895584),(962,68725986992187),(963,12953518224),(966,9445602263833815416976),(967,106115490078864),(971,8389533764),(976,508966138030661649),(977,140204712902849),(980,9445818439364976771168),(981,140754602934416),(985,563003285104205849),(986,2150175604047176297870384611508228),(987,508966138030694417),(989,884741),(990,68725584338964),(993,12953428137),(994,68727060734025),(1001,4686022498754461663263),(1002,1080980467190964308),(1005,77380144848939819975647328),(1006,2535529007116165182134178736668678),(1012,35738087710765),(1013,139102516682905),(1016,139102516682848),(1017,95667780509840),(1021,8523751535),(1022,9445872508399027880032),(1024,990910129817329860),(1025,9445732885817342435424),(1026,77379443782599625682813024),(1030,846769640825888776),(1031,119),(1034,14832803936),(1035,77380144785897674012991584),(1039,132504641413278),(1040,132503030833310),(1041,68727060733981),(1042,17114325136),(1043,13490462889),(1044,12953575568),(1045,1153027620231028905),(1046,106114751766686),(1048,309507981847095146486241034246),(1051,21103786600415719469222205375257903110),(1052,4649110979165297385478),(1054,15053020599040051159106),(1055,837753101964115992),(1059,3911115107729693360134),(1060,1783494180103528514),(1064,14610114065644726231046),(1065,15089873537195483340806),(1066,314473947251642101741538902022),(1067,3173047162755119988752),(1068,277313379838514095941922979846),(1069,237713201929364838273316487174),(1070,2576128490155725788161253572739078),(1074,62126769553453),(1075,436899197472735261),(1076,508960089374457885),(1078,1153061708514181295),(1079,32039854976030797620887556),(1080,1085497265119142045),(1081,277330608654923735874344075280),(1082,8389492795),(1083,95668317397088),(1084,1783487582161289282),(1085,76776124165545381031387161),(1086,1148536116775272544),(1087,139646432968748),(1088,6174711875),(1089,1416249784221313715604778705854924835998793734),(1090,1253524),(1091,8191345281054069211292),(1092,1153054008711290976),(1093,53330676531229),(1094,14295769241),(1095,14295695513),(1096,1745049),(1097,9335007367779645653076),(1098,53330676531225),(1100,12617973781),(1101,1139540462392541280),(1102,5704589317),(1103,563003286043754525),(1105,14295728285),(1106,990909029499961440),(1108,1153061706769350752),(1110,1139532215987470420),(1111,35737349365785),(1112,292758717542408217),(1113,572010485164728352),(1114,1085478023464296606),(1115,1507391),(1118,436900846606229533),(1121,14362804376),(1122,2292179711394543328832672076382214),(1123,9408978991658132209692),(1124,508942494772469785),(1126,77380144857964063808299177),(1127,101715093749800),(1128,1157564200911634496),(1130,12953518253),(1131,797230050293841964),(1132,436895897662758932),(1133,101163593580657),(1134,106114550341728),(1135,77380144857966262831390878),(1136,16980123817),(1137,12617851033),(1141,106114617516182),(1143,140200686059670),(1144,132504641536169),(1145,8389361723),(1146,8389607469),(1147,8523849773),(1149,14295572633),(1150,53330676506655),(1151,2693517391279308349460),(1153,140754468577477),(1154,140754468634821),(1155,140200081875097),(1157,16979959956),(1159,139104395731117),(1160,866596112242180292797012377630),(1162,5704548357),(1163,1085478022726099097),(1164,9335020892328396300436),(1165,11342684313),(1167,105014165512240),(1171,140754602418272),(1173,4612122903327317114900),(1176,1085478023464296584),(1178,12617998511),(1180,104466155413658),(1182,16979927197),(1183,1540265),(1184,26391299301384),(1185,140204713017537),(1186,572019282331623504),(1187,12953551017),(1190,16979828889),(1192,9482765981148183789652),(1195,7822320263809481760790),(1197,106115556016156),(1198,8523849836),(1200,508966138030858257),(1204,10805059646),(1205,140754468700353),(1206,8389607537),(1208,12953542840),(1209,16980353237),(1210,1139531116543770772),(1211,14429913241),(1214,328785314464317460),(1217,69823350825001),(1220,4686022498755535527998),(1221,328785314934104084),(1222,3578997135614385790996),(1224,62126769414176),(1225,50583239729172),(1226,47834460659732),(1227,7583670313),(1228,4563771433),(1231,35738288889881),(1232,3579051196402905620505),(1233,50583374045204),(1234,53330676416541),(1241,35737148137504),(1242,531485236082171977),(1243,508960088569258013),(1244,1144031413340717084),(1246,9445872496856035664072),(1249,7248453705),(1250,67626139820052),(1251,139100771655833),(1254,508960090381426720),(1256,12953518255),(1257,117110539223197),(1260,990910129817329812),(1263,12550774932),(1265,68727664812061),(1266,68725986779165),(1268,531478088451285062),(1269,8892235968219853430942),(1271,65289926796041414078832660),(1273,8523849820),(1274,2089153),(1276,67626139820100),(1277,68725651447876),(1280,1139532216055365696),(1281,572024230268117079),(1283,8560284664479895593158),(1286,8389361709),(1287,14832099453),(1288,50583374045252),(1289,9445818464105129156753),(1293,2576128491667288936085706539925510),(1294,17114300603),(1295,1085478023464353961),(1296,69827377856604),(1299,12752068761),(1300,1153061707172241598),(1302,118210252177567),(1311,563017030879158357),(1314,7896062250843532099735),(1316,7583998029),(1319,7248125993),(1321,140754601893951),(1322,35738289020969),(1323,508942496181854240),(1326,117110539133081),(1327,50583239335955),(1328,3984699404446899347473),(1330,436871705521192977),(1333,1139543211641413805),(1335,5704851492),(1336,3763460089245669244944),(1338,1556633),(1339,7379400247656378327068),(1346,572019281995743291),(1347,572010484828979259),(1348,436895898602283033),(1352,7919689735),(1356,1080967821934297116),(1357,1677885447),(1358,436896998315237401),(1360,119860459208768),(1368,571992890763616281),(1370,12953550869),(1371,15905169449),(1372,1581244),(1373,2072769),(1376,69826572542000),(1377,53332421550100),(1378,7584178212),(1380,1507349),(1382,7181017129),(1383,572019281995767867),(1384,4686022498754260115515),(1387,119860459012136),(1389,628911625031406149845175746576),(1391,184665178854596613),(1396,572022031445876783),(1398,436884901003075609),(1399,14499523684189595672582),(1400,572022030372134943),(1401,990910679573168328),(1402,1134976933005123634),(1404,139652608131198),(1407,382851600072499204),(1408,572010485097603098),(1410,12550865069),(1411,549504031429976083),(1412,688331538433988636730353500183),(1413,46734747738132),(1414,436865108451442708),(1415,53330676416537),(1417,292768063391211537),(1418,4686004451915929427988),(1420,139100904849436),(1421,1157564200911765568),(1422,35738087710761),(1424,16980074559),(1426,35738087579673),(1427,62126769381408),(1428,508960088569225241),(1429,842265492248133660),(1431,14362681496),(1432,409874299294556180),(1433,1144036915530088609),(1435,292766414526554144),(1438,1157564200911765600),(1439,139104395952321),(1440,436884902143983641),(1441,139098421985304),(1444,139100905013276),(1445,2147688455),(1449,571992890763747369),(1450,572010483352559641),(1451,382823562593116179),(1456,51682885672982),(1457,16980123796),(1458,10847144908894574551048),(1459,572010485164728400),(1460,292756517445337105),(1464,1153060607526346940),(1465,12953297049),(1468,9335119974268373172288),(1469,202684525636100104),(1471,140754468831405),(1472,140754468872365),(1474,1139531116745236628),(1479,572019279445483552),(1480,531476438915391558),(1482,2271870063785038429046003443376148),(1483,508960090515644448),(1485,1581229),(1486,120960776314988),(1487,8523849841),(1489,572019281995767853),(1490,572019281995948105),(1491,69826572509254),(1492,65289927030231347507757081),(1494,2576145827663652890332513010057222),(1499,53330676359185),(1500,64878568857667),(1501,3914970574576625223016298763223127),(1503,8389353501),(1504,8389402715),(1505,119988322697587809748828164),(1507,1139542659469017132),(1513,8389484589),(1514,69827377766429),(1518,62129654865929),(1528,1080965077451219097),(1531,572010485097168925),(1532,14295605405),(1534,563009333223923732),(1535,119860458913820),(1539,117658147291287),(1540,70125667485965818562945222),(1542,101166680875161),(1543,69826572509222),(1545,10404391531424638001170),(1549,15906537669),(1550,17114292408),(1555,5756068751471416950808),(1556,4686022498754864070703),(1557,572024229798092847),(1560,17114267823),(1563,4501501009324950380589),(1564,508965588677648429),(1565,140754603065531),(1566,77380624486820779138613422),(1567,572025880072536158),(1570,1134990677504270360),(1572,436899746289295377),(1573,16980074680),(1574,436895897998303257),(1576,139104060145757),(1577,828732158008680507),(1578,140754468700347),(1579,92366560567303),(1583,12953542825),(1585,1085497816955330684),(1587,855748806695379026),(1588,68725651447881),(1589,8389402701),(1591,144128933380644872),(1595,436871705521209361),(1597,140754468577468),(1598,534852968530387177594783252633),(1599,1144053408405823614),(1602,118209178165392),(1603,418878750978547782),(1604,12617998399),(1607,572010483352559645),(1608,68725986992201),(1610,1148557009375428796),(1611,103916398542876),(1613,14295769245),(1615,12617719956),(1616,132503500562568),(1619,851272691502874652),(1621,684579032150540312),(1622,905319193217540233),(1623,140199075192976),(1627,14429790361),(1628,828757450534666376),(1629,572010485164548127),(1633,119861063262405),(1634,990911779286196425),(1635,8389533788),(1637,138550881255464),(1638,69825498456095),(1641,860288695240237192),(1644,83019436843093),(1648,572022030372397118),(1650,436884901003075613),(1651,963840147165290563),(1654,101159432200233),(1655,1135039056016220225),(1656,1761433),(1657,9335115467919967354944),(1659,139100771524756),(1662,101161579847709),(1665,1153060607123620028),(1668,1139531665762648237),(1673,1660351097766599098385),(1674,14647093138680357363716),(1675,46734747738141),(1676,1085478023464296497),(1682,15905841277),(1683,12617851028),(1685,35737148137480),(1687,103356240699400),(1689,139104060407995),(1696,9335119974268909715500),(1697,131957301805101),(1699,1153060608935428268),(1707,1384596),(1710,16979959961),(1711,13423386765),(1712,129754922877101),(1713,60480052453449),(1715,101553901355202207348424720),(1717,14429962393),(1720,855786189553614872),(1722,139104396091610)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2292840 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11940498ba50ec9 0x1d7c03282d308aa 0x1dcc2cf8acf0c6e 0x2340ce84230036) (w 0x1bda049cc450037 0x1d8c0c0818f0ada 0x12744ae83c10e72 0x6c3ba86030c3a)) (q (w 0x1ce43b181908303 0x24fa0c7c01b0eea 0xbdc0c7875b01b6 0x24c4ae8181065e) (w 0x16ea06dc01b0eea 0x6063018c2b05f2 0x15442fb885b0c7d 0x1d8c0c080db0eb2))) (q (q (w 0x24c03286030e72 0xcd200dc01b0eea 0x180c1df82bd10a6 0x156c61f40938302) (w 0xcd40cd851510ba 0x36e25285f7065a 0x17dc19485150c7d 0x63c2a8832e831f)) (q (w 0x1d64049806501b6 0x278c5e0861d12ba 0x180c00d87390ec6 0x1d64590888a8127) (w 0xb4c0ce828f019e 0x36e00d80930eea 0x18d4175844b0eb1 0x63e04987750036)))) (q (q (q (w 0x1d7c17b888b0035 0x24640ac419181b6 0x2a1c197876d02fa 0x6443ac84d7019e) (w 0x36c3af82f7031e 0x67400d80930eea 0x36e48580648127 0x10aa0acc0431929)) (q (w 0x1920c7c35f13f2 0x284c0324191842e 0xaf62c489428337 0xaf41d88a290cb1) (w 0x19bc33842bd8622 0x5f46b180a88663 0x192c2cb85cd0a6a 0x1941d884fd097a))) (q (q (w 0x1d84046858b0b12 0x1db2054c331057a 0x193445485971ac6 0xa8404b8ca0877f) (w 0x191432485590a6a 0x1604032882111be 0xc8c30e861b0922 0x186c2b28825081e)) (q (w 0xde418d875f0c12 0x2341df80a90eea 0x146425486248153 0x165c270842106f6) (w 0x21d43af8c3b0c9e 0x7021bdc9c30a7a 0xa940f580a310e2 0x101c13280570ab2))))) (q (q (q (q (w 0x321428388210762 0xa5414e876d01c2 0x165c2d8842106de 0x2341bc8c3b0c9e) (w 0x1543b540578152 0x1d7c4f287590f0a 0x160403280570383 0x2a4046837b0aca)) (q (w 0x15c18d81c080af 0xbb437840578152 0x209413b8c270383 0x8c032858b05e2) (w 0x2a404682bd0ec2 0x1daa0f5c0570eea 0x7041d38759117a 0x143428382770762))) (q (q (w 0x165c210836f0eda 0x162c327864d09c2 0xaf43b0802300ca 0x15c3ba80a9011a) (w 0x2a63b2805783d6 0x17241d884fd0c95 0x19bc33086710b12 0x19842e6864a8383)) (q (w 0x7ae2c483b109fa 0x25c1bb8c1b0725 0x1d94412846508be 0x15540e080570c9e) (w 0x13f40f586610a5e 0x19bc1e485890762 0x6c399876080af 0x15e33080570eee)))) (q (q (q (w 0x19943bb801b0ec1 0x6c5a141c18cae 0x70417485fc8037 0x9960e085fc83d7) (w 0x1d8215ec66f0c55 0x19413282df10ca 0xbb602b877303d6 0x164c4818237165d)) (q (w 0x7ac02b84c904f2 0xbc4176437b8382 0x364059805e874f 0x214414b86a70542) (w 0x2d8419a80d102fa 0x2ce3b687390ed6 0x108c1bd85630eb5 0xbb417a82f30166))) (q (q (w 0x93c17587590c2a 0xe9c454864f09c2 0xb7c3b082d30ebe 0x1dcc0f5806504ca) (w 0x70400d877700ae 0x195440f80a88037 0x15e15082950646 0x64c02b89910ee5)) (q (w 0x16ac032893d0eb2 0x15e00d80930eee 0x6a054c2eb02b1 0x2e0403240b399ca) (w 0x2a43ac80b301b3 0x2a604987770caa 0x2c9c0be804300bd 0x1d6c05487730c2a)))))) (q (q (q (q (q (w 0x1ddc02a82b300ae 0x1d7a021c7590126 0x1d641758043143a 0x9544d280930eee) (w 0x15c3ad80a90ee6 0xa943c340438036 0x15e65c806480ab 0x2d0a02fc97312d5)) (q (w 0x1a6c28440438086 0x2ce17480648153 0x14f20acc0930ec1 0x1c220e0c35b04a2) (w 0x126c34b41eb8ca6 0x3040c4842f1616 0x2edc1e086f684a3 0x99630d8bc10c3a))) (q (q (w 0x1472176ca770f15 0x69c287437b9222 0x33437e852f170a 0x102423586610992) (w 0xdce1b98064834f 0x2dfc31784bd0dbd 0x3343bd43a785d2 0xf063058988877f)) (q (w 0x9fc00c80a70cf5 0x1f4c56183ab0b9e 0x17dc31d85a31602 0x6620b84e50c1a) (w 0x1dd2053c2670f35 0x84c03243ab8086 0xdc42d684208427 0x101e16f852a8793)))) (q (q (q (w 0x112e22c85010a65 0x21454c81570fbd 0xc420893f13a6 0x1dcc15083a30fea) (w 0x1dca042c12d1236 0x2143c888fb09ee 0xecc42f43a38fea 0x120e04287910fbe)) (q (w 0x3ec050870f0c8d 0x355c2e18299052a 0x120c6188877195e 0xc015877310c2) (w 0xa843fa83a31082 0x120e0c981f28747 0x1fd41d180850f22 0xc4461882068747))) (q (q (w 0x192103c65f054a 0x23845cd885f11ee 0x81e1d1820710c2 0xe8c47089e510bd) (w 0x1f7c0428791040e 0xe8e1508c4b040f 0x81a24dcd6100c9 0xef468a449d98be)) (q (w 0x73c29e82590c42 0x1941b3814d0b02 0xc0c5893f059e 0x1e44403849d0fea) (w 0xe8c42f8207010a 0x96633d873e829b 0x19218bc317040d 0x5343b983170b02))))) (q (q (q (q (w 0xe8e2578620862f 0x2143c880cd1082 0xa3418b814d0ee6 0x2160a68773055e) (w 0x217a18bcb0500c9 0x1dcc1038085138e 0x312a042c08d029a 0x85c02e414d8556)) (q (w 0x124425787910366 0x1fd407280850f5a 0x192103c8410006 0x8c400942179736) (w 0x4e0cf823d03a6 0x67e042855d0f59 0x144a11ec3030fe9 0x2dc10387bd14be))) (q (q (w 0x1444301842b047a 0x1d4c07489f510c2 0x19444e8615100e 0x210400187f5033e) (w 0x2182074c0850f5a 0x344586419f8822 0x20640cf88ef062a 0x12bc11682e31096)) (q (w 0x1d4c07487910182 0xc3fa829f100e 0x3a604287ad1082 0x67e0018abb0fe9) (w 0x2102103c02d16f5 0x3a6074885f033e 0x199459e802b0fe9 0x15e44d2419f9082)))) (q (q (q (w 0x8f64a682a30f22 0x2143d680e90ee6 0x2042cd4303833e 0x2dc2518acd1586) (w 0x2dcc5b18791178e 0x2143d688070ea6 0x227418187f5055a 0x3a43b98841033e)) (q (w 0x1eb20cfc0850f5a 0x2aec3fa8085047a 0x1c1211ec0e90ee6 0xa8c367430388d6) (w 0xc0c1bb81630816 0x72c537881908d6 0x1ff41748065023e 0x1dcc420802b10c2))) (q (q (w 0x67c04287ad01d2 0x1c3c4b542e9847a 0x67c11e82e90fea 0x8f61568288833f) (w 0xb9401b824103d1 0xd8c342868b0a3e 0x1d412288730a76 0x324431089fb176e)) (q (w 0xde2508569031e 0x2143d688070ea6 0xb6c11e407590be 0x18842c0818f80ca) (w 0x1d43fa87730942 0x15740c7407590be 0x1dcc42f80850f5a 0x12bc6068790847b))))))) (q (q (q (q (q (q (w 0x432122c2a300ca 0xd6c40c846b1862 0x212c2fd8a1106ae 0xa8c483824519e2) (w 0x218404287ad0aba 0x1dcc11e87f519de 0x3a40cf807510be 0x235403240759082)) (q (w 0x43616d806481d3 0x19211ec2e700c9 0x9bc032424584e2 0x9c6167806484df) (w 0x192167c58b00c9 0x7fc17742db8b1a 0x86e10d806485cf 0x19210ac21500c9))) (q (q (w 0x16403242e98b1e 0x86610c806480b3 0x1652136c26d00c9 0x98c03242ef83fe) (w 0x9de13b806484c7 0x192029c05300c9 0x2084032430393be 0x10ae5358064862b)) (q (w 0x19224ec82d00c9 0x2fe403244b594ba 0x134649c80648987 0x19226bcc6300c9) (w 0x1e403244db8b56 0x139e6ae806480f3 0x192275c91700c9 0x7fc2c2426184c2)))) (q (q (q (w 0xe361c6806489e3 0x19227cc1ff0b41 0x243c032450d9056 0x18e03180648a27) (w 0x19228ac72700c9 0x3424032427384e6 0x14663e180648a2f 0x192291c8df00c9)) (q (w 0x19c03245498ece 0x153e0ff8d4680cf 0x192013c1ff004d 0x115403241ff84ea) (w 0xe9e1d3806484eb 0x1d2032c1d700c9 0x143bf41d78846 0xd8c05f40058766))) (q (q (w 0x32bc13785c2817f 0x4343e6426f818e 0x2f4217445584e2 0x2143d645518832) (w 0x2ae055869c8aab 0x13e0988c1b009d 0x4c63b280031021 0x156e3ba80031085)) (q (w 0x157e4248c6b0e7d 0xc2618481bb0e99 0x101440b8b330a71 0x15e621c8369075a) (w 0x12bc219835f0fb9 0x218c40587570182 0x31c3d885b710f6 0x161444487948b0b))))) (q (q (q (q (w 0x211400187f90cce 0x1fe44d984c28b0b 0x161406387b11936 0x8a42588ada8b17) (w 0xb02114c80b0eae 0x2c943f1858d84e2 0x267c17887250452 0xcd41208591177e)) (q (w 0x31c3d8858b0f2a 0x1c82114c2170ff2 0x11fc431458f8166 0x1a12114c5850452) (w 0xbcc284804d03f2 0x2984108820d05ea 0x2be423a82470656 0x15942c487f90396))) (q (q (w 0x132413c87e312d6 0x202c3ab866101be 0x1e542c280c70f62 0x8a206fc2290b16) (w 0x1ec406f88630aba 0x2d8c3fc40df818e 0xcc4c58d2b016e 0x12b20fcc0c70f62)) (q (w 0x2e4078420d818e 0x19cc2a1421181aa 0x31fc21c42298422 0x213c22d854306ae) (w 0x72c3ab881d0452 0x16dc43d88450b06 0x218c1ea879515be 0x31c3d8820d0b02)))) (q (q (q (w 0x8342c0886303f2 0x27bc22d881c83f3 0x2dc06d420d9316 0x125c433884f041a) (w 0xf5443d8795108a 0x37c06387b10b6e 0x2f04431420d83f2 0xdea106c0df041a)) (q (w 0x262c078887301a6 0x21bc05c821114ca 0x218c1ea879515be 0x1c7c06387b10eae) (w 0x16dc06f820d0cfe 0x130c3ca40d39016 0x2114069887f0b0e 0x21ba069c0df03f2))) (q (q (w 0xa443184a114be 0x1d5c10680d310f6 0x37c06387b11016 0x12842b440298b6e) (w 0x31c3d8887b10c6 0x1102069c5b701be 0xd5c24884a91372 0x37c2b6853d0ad2)) (q (w 0xd0a106c0d3108a 0x218a114c0b3059e 0x34c4228229041a 0xed429e40d383f2) (w 0x129428f83b9041b 0x8a6069802901be 0x129c28f83a90419 0x8a443183d50f2a)))))) (q (q (q (q (q (w 0x7e40698029073e 0xa640585b701be 0x62c468876f0ff1 0xa41ea8795031a) (w 0x211443d848a81a7 0x3ca069c5b701a6 0xc1c0ff40df8172 0x1e542ae84c281e7)) (q (w 0x7e6001818b108a 0x5f414f855d06e5 0x31c3d881f90ff2 0x7e601480d310c6) (w 0x1fe20ffcc9b1089 0x1a0c3a2420d9936 0x2114250889d14be 0x6443f18609041a))) (q (q (w 0x7fa106c80b0eae 0x1d5c106858102ce 0x1e520b3c7f91016 0x6643fc818d1936) (w 0x7a4110850883ff 0x3ac29d81e515de 0x7fc42287bd020e 0x202c3ab816707d6)) (q (w 0x65c0cc818d0f2a 0x218c0fc8029030a 0x1202014c48b01a6 0x142c37b40d38556) (w 0x77c2b38575106e 0x74c2e2894504ae 0x167c60782cd0106 0x27d43ca40838bf2)))) (q (q (q (w 0x1604153821481d7 0x41e2b28abb0f26 0x1e4c08385730f21 0x160408641079576) (w 0x41e55d8793020e 0x2aec3c9895d01d5 0x199c20d40eb820e 0x59e18d825c820f)) (q (w 0x1dfc211802b0f2a 0x35ac3c5418581d6 0x17d408e841505e2 0x1d642fc8781029e) (w 0x476075877f0006 0x1e0439d856d10dd 0x10c20a7c4990956 0x17cc0a78363002e))) (q (q (w 0x12642558b07023a 0x17e430b81850efa 0x59c3be40178b02 0x1e542c0861d0c12) (w 0x3ac3bf84230056 0x30743be4017802e 0xac3ca801710ea 0xa8c075877f0846)) (q (w 0x3ac3bf80030eb2 0x47601e807c802f 0x193c14984e119b1 0xf6493803d104a) (w 0x2c9c190886d0f21 0x14e20a7c17d10ee 0x13f41e18bff0806 0x1e4c32b83210c9e))))) (q (q (q (q (w 0x50c37a853882cf 0x59c03e8cad0816 0x1e2c1bb8415029e 0xc3ac846b0e0a) (w 0xac3ca8657124e 0x1dfc00b87930846 0xb5c3c5414381d6 0x50c3c183750e3a)) (q (w 0x1fc3f485088287 0x142203fc4db195e 0x1fc3bc8bb7163a 0x1d6203fc8fd0e76) (w 0x3ac3bf8003025e 0x1d6415187790902 0x1dfc00b87930006 0x30e4342412f81d6))) (q (q (w 0x2c2c561829b0f22 0x99c20a8885016e 0x1e0403f812f09b6 0xc3ac808b0efa) (w 0x1dfc211802b0f2a 0x1fe00b879301d6 0x3401e84e112ad 0x221405080d101f6)) (q (w 0x32bc43b85c30532 0x17e421182671862 0x1dfc00187590546 0x5c3c9865701d6) (w 0x22c0a187788117 0xc3ac807f0cae 0xac3ca80170f26 0x5e075877f0846)))) (q (q (q (w 0x1e5203fc2450fb5 0x5c046408b943a 0x185425e83c2802f 0x184c22e85428143) (w 0xde001803681d7 0x165c2f1840f1051 0x2f045db86f681f7 0xb4c00b8146825f)) (q (w 0x51e1ed87828287 0x111435983b7190d 0x59e1278122829f 0x2e9c22c846505d9) (w 0x2343ca853704ea 0x231c3c880170f12 0x50e00b82d30286 0x187430483030ef9))) (q (q (w 0x8ec24d877c830b 0x66430e83350c12 0x15940c280cd0eb2 0x18843bf80170f12) (w 0x1d641788894830b 0x1df413884b50582 0x5c3c4861b0c12 0x127c07b41e58efe)) (q (w 0x99442c87790112 0x2c3c005823102ca 0x17e439d8199112a 0x1a842b98017011a) (w 0x1c940f286170abe 0x2e3c081850efe 0x59600b88910f11 0x852005c00b0eb2)))))))) (q (q (q (q (q (q (q (w 0xc2c14741858aca 0x83c46241e58016 0x14fc3c881e114ae 0x18cc23a8565059e) (w 0x2343c0873b071a 0x3dc005830b0f26 0x3343ac80b70332 0x1dfc00b878903ca)) (q (w 0x2c3c9807b0d76 0x1e42005c0170f12 0x18c43be8661159e 0x19a43bf808d00f2) (w 0x5c3c48b190dc2 0x1df203dc6150016 0xb3c3c88143159e 0x185458c86e100f6))) (q (q (w 0x1dfc04680170f12 0x1b9c356407b8016 0x1c2c4be80f106ca 0x1e2c49f877916d2) (w 0x186424883bd046e 0x1e0439d86031856 0x14f41ab87bb0016 0xc0c05b81650eb2)) (q (w 0x1e4c04688750efa 0x5c3c4877f00f6 0x1e4c43a877d0116 0x319c3c5408b80f6) (w 0xaec43e82f10287 0x1b2c21081fb06da 0x137423b847908fa 0x2c9458e86b300de)))) (q (q (q (w 0x1df430485910c3a 0x1cec49f8779143a 0x1e2404685f90f02 0x15cc3bf800b002e) (w 0x1e4c045857f0ada 0x27ca037c79500f6 0x1e0439d82f702b6 0x22c2bf856d0bf2)) (q (w 0x1bc04686031856 0x1dfc03d87930eb2 0x56e0b2893f0ef2 0x116422982910581) (w 0x18fc2708a1b0f16 0x17e43c0873b1626 0x15fc2b682890016 0x2343018c2b0116))) (q (q (w 0x1ec3c9875900de 0x59449f87790efe 0x5c3c4815b0efa 0x1be0ad877d1912) (w 0x112c37e81470f15 0x196c2fc80170f12 0xdb443e81428117 0x10142f185970842)) (q (w 0xcd4178823b17fe 0x196c045817d065e 0x11e423a8ad10f2a 0x1e4424886b308ee) (w 0x15942b9857f0c3a 0x1c943be88750c12 0x1ec3c9806f04e2 0x5c3c487810016))))) (q (q (q (q (w 0x2e04685f90efe 0x1e4a037c3e10c55 0x2c32d806f11ea 0x1c5468a853c80f7) (w 0x14fc0b381cf0972 0x1cec03d87910aee 0x2c3bf80170f02 0x11ec1cf84750922)) (q (w 0x14f40e7867280f7 0x19c43c8408b8a7e 0x2bc04585650aee 0x1ec24a8793088e) (w 0x5c39d878b07b6 0x11dc1cf84910016 0x11ec04685f90bea 0x19c43c9407b88f2))) (q (q (w 0x2be00585650b02 0x1e4a037c65500dd 0x1244057806f0c36 0x59a037c47b08ea) (w 0x2c00b87810e76 0xe141ba41438efe 0x33120a3c87d08b2 0x51c011878308b6)) (q (w 0x2c23a849100f6 0x5c3c4877f011a 0x1bc3c881430f26 0x15dc057879080df) (w 0x2244597407b8016 0x1c545e984b6815f 0xef41b2857b0dce 0x14f40adc1cf0287)))) (q (q (q (w 0x5c3c080230a7e 0x596005808d0efe 0x1e2c38a8a77083d 0x50c11b84b306f2) (w 0x14f43dd8357077a 0x5c3c48781149e 0x1244005808d0bf2 0x1244037807b02ca)) (q (w 0x293c057877880df 0x1e4c334814700f6 0x2c00b8789141a 0x2bc3c4414380de) (w 0x2c5278779002e 0x2c01187831002 0x14f41ab80170f12 0x1aec046877f0286))) (q (q (w 0x1e24005806f141a 0x1aec03d40af802e 0x1e240378a0d015e 0x70a037c00b002e) (w 0xabc2f280410216 0x1df203dc0cd08d2 0x1ec3bc8b5319ee 0x23dc3c985f9019a)) (q (w 0x1e0c3c4806f0f2a 0x1dfc00580170046 0x1b9c37c407b811a 0x2d0410385830eba) (w 0x72c52782471332 0x1df2057c1990046 0x2b44085c2f10afa 0x1a5430684e519c2)))))) (q (q (q (q (q (w 0x1e4c2fc87810dc6 0x234037879511ee 0x2c2b785830efe 0x50c3ae82088287) (w 0x23401180170b06 0x1ec3ac81990016 0x2c3c3ac41438efe 0x3da0b2c77f00f6)) (q (w 0x14240e2867718de 0x59411f824d199a 0x66405781430f76 0x1cec011807b0eb2) (w 0x2c04680170f02 0x1ee3bf806f0f2a 0xbdc3308c550ef9 0x19a4127832f0f22))) (q (q (w 0x2c47b879300f6 0x5c3bf806f0f2a 0x42a057c77f066a 0x2c47b879305ee) (w 0x42e3bf806f0f2a 0x13843c584590a65 0x42c2fc8641136a 0x19a43c486fd0f06)) (q (w 0x2e8c3c88661002e 0x2c47b8793011a 0x5f43bf806f0f2a 0xc20a1c07b015e) (w 0x13bc0ca835907c6 0x1e2c3ac808706de 0x14d422c846707da 0x1e04270815d0a66)))) (q (q (q (w 0x19a43c486fd0f06 0x2e8c3c88661002e 0x1dfc00588f70f26 0x16a403d80af02fa) (w 0x23403787950286 0x1c84169877c8063 0x1e24018863f0c1e 0x198408585f9002e)) (q (w 0x1ec0468ba30f22 0x1e5400588f70f26 0xcea005c77f00de 0x2ae2018c6670612) (w 0x27d4005406f92b6 0x2c47b821680f7 0x2a057c07b0f2a 0x1aec317410b928e))) (q (q (w 0x1e4c33180170f12 0x2bc3c98b490016 0x23200bc00b064e 0x293c3bc40af8106) (w 0x5c3c885770216 0xb7c4ae87928217 0x1e4400585770216 0x2e005806f002e)) (q (w 0x2e005807b0f29 0x5e2b984af030d 0x218c14f855d01d1 0x1ee5b9800a80df) (w 0x2a085c0c701f1 0x1ec446481438986 0x1ddc0148861018e 0xa443089970216))))) (q (q (q (q (w 0x31c3d8810b0eee 0x42e26685168053 0x211400180f90eed 0x2a014c0c70052) (w 0x2aec03740f98366 0xa43fc80c70f62 0x1be05b8b628053 0x43c084803b0fe5)) (q (w 0x132c005403b90ee 0x4260c8800a818f 0x11ac020816d0239 0x65c5ee80f682bb) (w 0x5b60d6800a82cb 0xec20c3c2e915ad 0xc6c2c641ad89fa 0x1ebc22b84e68367))) (q (q (w 0x7c406280bd095e 0xd6c4ca89c3085a 0x70e20a873d0f3a 0x21e1ad80870119) (w 0x3244d184a30015 0x160413841c5816e 0x12843c286210f32 0x222c529851a83cb)) (q (w 0x7a60c984a30caa 0xa40f4811f1349 0xbac3cd800b0056 0x7943d782df0166) (w 0x1da400541e58f4a 0x1e640ab810c83d3 0x1e6c16f87af0596 0x7e62578a0c83e3)))) (q (q (q (w 0x7e400582d10bd9 0x70c3ad41f98c2a 0x2c0f8879f0006 0x70e0fc87af05d6) (w 0xa8c01e81b70d9d 0xc3ad81c30bf6 0x7c401580290cae 0xf60fc87af0846)) (q (w 0x11220e1c905071d 0x2664e1806b0132 0xf601e842303c9 0x9c43d783b30f31) (w 0xf601e80b3194e 0x1e9c0018cf10eb5 0x174a01ec1f1007a 0x2c65386d105d6))) (q (q (w 0x7e6448875a83cb 0x7920fdc3e50eb5 0x13846b341ff991e 0x194c17887090c9e) (w 0x93c32a82b11116 0x2694126823f023e 0x47e0c9873d06f2 0x47c3cf80230119)) (q (w 0x7fc01481e50166 0x47c4f287ae823f 0x6ac42c411f83ca 0xb9c0c588af0357) (w 0xbc41598327025a 0x1ebc17a82f30db6 0x7e439e879d03ca 0x7e20ffc03d0f4a))))))) (q (q (q (q (q (q (w 0xf43d281ff133e 0x72404641ff83ca 0x1e7c0ff80b30413 0x119c3ad818b08ca) (w 0x79408f803d0f4a 0x132411381fa841b 0x7fc059820d0aaa 0xf43d281e5023e)) (q (w 0x15942c4844e83f7 0x8340fd866104f2 0xf43d2811f03fe 0xf444887a4823f) (w 0x1d6c0c5820883f7 0x1e6413881e503f6 0x14f20fdc79f023e 0xd9c25881cf0af6))) (q (q (w 0x2efc5e98581141a 0xf4106c79d03ff 0xb4c3d7827103ca 0x7ec1bc811f0f32) (w 0x47e4fa8028807b 0xa2401ec03d03e1 0x7c6451800a83cb 0x1e6c00185870f4a)) (q (w 0x1ebc3ad803d053e 0x33e067800a83f7 0x1072034c0690f35 0x13345504221825a) (w 0x119410f4229897a 0x51e3308009028e 0x119c0db88ad0a69 0x51e4128661028e)))) (q (q (q (w 0x6c0db866f0a69 0x209433081470006 0x18ac4438b78828f 0x198411480710b6e) (w 0x8a429a81bf0636 0x19844128073028e 0x1eaa038c6610c9e 0x1c63308071081e)) (q (w 0x35d403885210ce1 0x8ca038c07109fa 0x19841d884fd097a 0x51e2c4807180e2) (w 0x6de3cd80030f49 0x51c03884cd0ce1 0xcc42c481ad0f46 0x51e0608b3080e3))) (q (q (w 0x1bca0d6c56f0a7d 0x29ba10fc35f06c6 0x33c43f742318396 0x162433082bc8467) (w 0x73c22b425d8762 0x1d0c3f285430a7a 0x9d603b81bc84cb 0x5ae0b58171091d)) (q (w 0x3fe07f81050525 0x10543f383db0119 0xdb45c841058fde 0x243f781050386) (w 0x13ec1f285f7033a 0x39407f852f09c2 0x176411a80710052 0x198425e862b0bae))))) (q (q (q (q (w 0x5ac0de40ff84ba 0x97425e816f01fe 0x1b3204ec09d0cc2 0x5bc00580d91162) (w 0x13fc134803d0aca 0x27431585d90a6a 0x198412e84bd0c5e 0x674082800881ff)) (q (w 0x3fc00d846708d6 0x14e429a84e109f6 0x12f404e862b0bb2 0xa42fb866104ba) (w 0x293c01e409d80e2 0x18ac2b2862f01b2 0x3fe12e8661097a 0xabc36980990fcd))) (q (q (w 0x243f2874301fe 0x1c40148475033a 0x5bc00580d9013a 0x26600d825d0cc2) (w 0x119c1df81a70af1 0x12f4038801b0132 0x73204cc66104ba 0x3fe072853f165e)) (q (w 0x62c55882090fa1 0x1b3207fc02901fe 0x1cc4f5803d1366 0x10f427f8285037a) (w 0x1bf4232817d0a5e 0x36403880ff0812 0x15940b7800b18aa 0x97425e862f0c56)))) (q (q (q (w 0x3fe04c80e50cc2 0xa844ca88b50fcd 0x13fc0b7800b0182 0x2401587ef0d9a) (w 0x18ac2b2809901fe 0x198425e802901b2 0x9d2082c07104ba 0x1b342a98c3d036a)) (q (w 0x27403587e70812 0x304315856501b2 0x414237816f0016 0x1c401480090056) (w 0x3fc330825d097a 0x49a035c09901ca 0x5d414e407198aa 0x13ec247807101c2))) (q (q (w 0x97425e816f00d6 0x7433d406b8cc2 0x15642f340718502 0x12f44b5806a8133) (w 0xe42035c66104ba 0x1fda04ec3771986 0x100c1d840ff8ab6 0xf3401441058a5e)) (q (w 0xc6165803082d7 0x2a0b7c2210015 0x13ec2984175898a 0xa7c33387a8834f) (w 0x70e2b78c36836b 0x2a0f5c1eb07f9 0x124c00c415382a6 0x82628080288033)))))) (q (q (q (q (q (w 0x232110c1910fad 0x196c014425d9522 0xcd411d821484eb 0x9c40c8800b0316) (w 0x2432d8029033a 0x210c30183dd00ea 0x2432d802900d6 0x2164196428580ea)) (q (w 0xcbc0c081950306 0x1f5c17b87ff0e96 0x18d430a866b0b6e 0x6060ce83270012) (w 0x3940c0896900b9 0x183c30e8491033a 0x25420c0c7d705ee 0x24196889504aa))) (q (q (w 0x60e42187d705ee 0x60c3d2886509b5 0xacc004895105ee 0x6720c1c19d1086) (w 0x60e17b8183112a 0x15020cac4db0f49 0x215a148c3b50772 0xcc4c580f5014a)) (q (w 0xa4e0f08d2e81eb 0xa4c14880f507f9 0x32ec28f83f30dfe 0x66431984911166) (w 0x94c03a8951059e 0x1d2c12a82470482 0x210c1698009033a 0x2d0207ac1830fae)))) (q (q (q (w 0x210c169819d1912 0xa4607a81830fae 0x62c199840d0271 0xa3c05b81910016) (w 0x15d42e383b70776 0x7c076429b85a6 0xccc5c782f105f6 0x2dc0c8800b0316)) (q (w 0x224c2b1829b051e 0x67407a82d30522 0x7e42181830fae 0x171c2b2866f0c65) (w 0x3d41488893003e 0x210c0c187d705a6 0x60c3eb82d30ae2 0xa140c0401f9086))) (q (q (w 0x2433585b70cda 0xc9c00f86150c6a 0x3b447b801e81db 0x22440687a4803f) (w 0x2f0463586f70b22 0xbd41798b0f0e4a 0x8f40cc87ff0e96 0xa432d85870016)) (q (w 0x6641978009003e 0x2400f80290cb6 0x196c2c3800b0442 0x226004801f0052) (w 0x7c076c31b0051 0x1f5424682710582 0x1d7429e40898112 0xbcc1f883f30dc6))))) (q (q (q (q (w 0x2d042e384df05ea 0x6544b0819904aa 0x2432b87d70e96 0x2c3a07ac01f0052) (w 0x18cc248851f0b7a 0x2432b81990166 0x3d42b2801f0052 0x295c0ca40f59086)) (q (w 0x3d41698c890332 0x2207ac84300ea 0xa407a81818cae 0x2207ac843003e) (w 0x210c07a81838caa 0x22600f80290112 0x2243b5801f04dd 0x2c7447e812e81eb))) (q (q (w 0x1f5c43a857f0ada 0x195432d88430322 0xa43ff874b0012 0x4be07a87a5003e) (w 0x2efc3928c6b03f9 0x46495813d0022 0x222c17884d10222 0x12a40c987ff0d92)) (q (w 0x44447987d68223 0x195432d88430952 0xa4097800b0012 0x3d607a87a5003e) (w 0x1f5443a81b30fad 0x3d400f80291086 0x226044876b0a92 0x22207ac94d0015)))) (q (q (q (w 0xaa439b4111932e 0x22400f80290302 0x602097c1110f4a 0xa4097876b161e) (w 0x4be044824f003e 0x2c088893d0f49 0x17ec1334111825e 0x1ffc3a58122825f)) (q (w 0x2240888843049e 0xa432d80088223 0x48e0888075003e 0x28345e081ff02b5) (w 0x4f62c081f70a7e 0x8c09e81831085 0x7c01487ff0246 0x23408880750112))) (q (q (w 0x226168800a803f 0x1a92088c20b0051 0x63409f41238bee 0x19944b5413d8182) (w 0x4fc025811882b7 0x195c014413b8276 0x6062698516827f 0x2e9c04641838762)) (q (w 0x12ec1eb4025804a 0x38428184528323 0x65627e802881c3 0x10ea0cec1bf0015) (w 0x9a42ac41b388ce 0x1fb20dfc5e30bba 0xac00f41f7803e 0xae06b82e0803f))))))))) (q (q (q (q (q (q (q (q (w 0x8520adc4bd02b5 0x17540fb41fd846a 0x82e13d859c83ff 0xf420cfc06b033d) (w 0x180c31e42158ad6 0x3e00780388443 0xe2201cc3110d51 0xd442bd423588d6)) (q (w 0xee154803a84d3 0x4f20e1c6110385 0x108c013413d8946 0xd61268034804f) (w 0xc4a137c5f70c75 0x180405842858c02 0x13e13e804e8163 0xdfa13eca910d3d))) (q (q (w 0x21dc08e42918fa6 0xa6e32a8028823b 0xa214ec6490051 0xc4401442bb8b62) (w 0xb362838028857b 0xa2168c3230051 0xc7c01442d78642 0xba6282802885c3)) (q (w 0xa2176c6510051 0x193c01442f38c9a 0xa632580288607 0x16d2184c6350a1d) (w 0x18d4335430b8c6a 0xc4e31a83248623 0x14da18dc6350a21 0x484005431f8c6a)))) (q (q (q (w 0xc8626c800a8243 0x2a02cc0590015 0xb7400540c98192 0xbae175800a85bb) (w 0x2a0d7c1af0015 0x14c00541418282 0x6860d0800a80a7 0x2a191c4bf0015)) (q (w 0x6c40054325899e 0x68e0d1800a8363 0x2a11ec23d0015 0x4b4093400b82a2) (w 0x16e096805a824f 0xb9a0a8c12d0379 0x165c1cb412d825a 0x11942938098837b))) (q (q (w 0xa42d983028133 0x102c02980a285cf 0xb0201fc1b1007e 0xb5c14a40a381da) (w 0xd0e500862a8663 0xa521bdc3cf15e5 0x484162437f81da 0xe0e1b78382858b)) (q (w 0x2a21c2c0c70879 0x3040a38189162a 0x118c1bb40a995d2 0x116410484528713) (w 0x1fd403587f6871b 0x1140398312871f 0xc5c0f6829502f2 0x4243e640458542))))) (q (q (q (q (w 0x334122804483db 0x1f3421387f6808b 0x1fd415083170902 0x128c0e04045808a) (w 0x130418e89748627 0x1341ac83c4863b 0x5ca026c583094e 0x324143417382f6)) (q (w 0xa1e16e81b482f7 0x1c6429282bb05d9 0xaf633382bd069a 0x23321cbc2750051) (w 0xe7e2a984090cce 0xea607c82dd069d 0x1fda1dbc8dd06e5 0x18842ad43bb9442))) (q (q (w 0x1f34304861e877b 0x1fdc510830301da 0xec424484bb077a 0x172c1e985650922) (w 0x18843fb43bd80d6 0xefe2b2849100d6 0x206a1e1c4910c41 0x135c24482351386)) (q (w 0x2400f82bb0786 0xef403585cb0aca 0xef61de8891077e 0xef41dfc10d0369) (w 0xef603583d305de 0xf0e0ac80030775 0xf4c03582ef077d 0xf1610480ca85df)))) (q (q (q (w 0x210a1e6c2090051 0xa21e7c81b1386 0xf4c1de83b10912 0xb5c17943bd84ea) (w 0x83610687ae87a3 0x124403582ef0785 0x210a1e1c3bd0aca 0x124403583c31442)) (q (w 0xf0e25d83bd0aca 0x12ec2b2806b079d 0xef42b284911442 0xf3c0dc8338879f) (w 0x7c244806b0fee 0x28841e183bd0976 0xce61de85650922 0x7c19c86670775))) (q (q (w 0x1594248806b0976 0xce61e983b1077a 0x151a0c8c4c70321 0x7c3fb830b0472) (w 0x51c3f043bb8846 0x1cd4080886f0eea 0x15441dd85e304d6 0x150c2b7858306c6)) (q (w 0x1fdc4048755149e 0x1ebc0e58423003e 0x7c3fb86670416 0x102403583390922) (w 0x58a135c16f0846 0x1dd4210846b06da 0x109439480c10b5a 0x160c0e9886f0cee)))))) (q (q (q (q (q (w 0x293c44e8acd03c6 0x154c11d87af0396 0x1d542db85dd0bc6 0x154413a84091012) (w 0x9ac035816f011a 0x30220e9c4910672 0x57c42641e3940e 0x57e235845f0eea)) (q (w 0x91c3fb829f0579 0x17443d781cb02c6 0xdb40af81e30aa6 0x9ac0e985970842) (w 0x234035849102de 0x210a0afc4230812 0x1ac0af81918322 0x206c118819082bf))) (q (q (w 0x57e0af806b0f5e 0x178c24483090539 0x7a0c8c339001a 0x17943ba41d3911e) (w 0xa3a135c17d0316 0xcda14ec0cf0112 0x217c0be8465018e 0x2a14197889509c2)) (q (w 0xa743f082f70246 0x48e47d808d0eea 0xc5c5d18a1f10bd 0xbdc11d8ccb0fc2) (w 0x48c135832f066a 0x48e00f81db011a 0x54c11e80350119 0x1dec220884d1abe)))) (q (q (q (w 0x22540c580c7019e 0xcbc0be881b0eea 0x7c47d801f0246 0x7242a2893e806b) (w 0xd417b808d0652 0xa7201ac1231036 0x1f840e987750316 0x332c19a832d05ee)) (q (w 0xd600f803503b6 0xa3a091c2a303a5 0x267c0a14153847a 0xcc695801f05ee) (w 0xd43d781230eea 0x2dc47f80ce83a7 0x74c2a2828e84d7 0x1dd413580331a56))) (q (q (w 0x7c01a87af0246 0x1bfc31c8d6683a7 0xbe42fb83f304fa 0xafc010429d85f6) (w 0x2da463b8253014a 0x20243aa808d053a 0x1d5405782fb0332 0x27a442e40a59012)) (q (w 0x9541fc8ac114e2 0xbec17c85f70106 0x2c3c12981ea853b 0x13a428e8731053a) (w 0x225417c82fb014a 0x29640487550332 0xb0214ec75d0a85 0x1f8417882470a8a))))) (q (q (q (q (w 0xddc0b142bd85ee 0xb0c457808882c7 0xbdc3f082bd0886 0xaf63d7877505e2) (w 0x126a15fc0cf0709 0x267c15f42c18aca 0x29415e84650eea 0xaf63ba881b0f5e)) (q (w 0xccc3f082f10b19 0x95415f818b1562 0xb0e23284230ac6 0xbe606780c713b1) (w 0xa3c0a281a70251 0xc5410982c7012a 0x151449a80e100fa 0x62c55889b30fc2))) (q (q (w 0xaf4204884d05f2 0x29423282c310be 0xd43d7801f0eea 0xd609181d31036) (w 0x1f7a052c065003d 0x11a43a741238ac6 0xb6400f4145803e 0xbac672803c834f)) (q (w 0x2960528145034e 0x2cc17588b10079 0xc7a0a2c0a50126 0x12443178633059e) (w 0x24c0cc832713de 0x215c0008014834f 0x222c126823f05f6 0x3dc07881a7134a)))) (q (q (q (w 0x116c14780b7019e 0x6049819906f2 0x4a416784c100f1 0x20c42589b3002b) (w 0x17dc67387a70fb2 0x404981991696 0x2340a280a5003e 0x6052809316aa)) (q (w 0x16e411f82fb03d5 0xb3c0f889a51116 0x18bc319831f0b6e 0x22cc28e87310922) (w 0x6645a5800109d2 0x24c1bc801f064e 0x601a8145014a 0x159426484651739))) (q (q (w 0x400f81451136 0x2e8c0464001806a 0x296035808509b6 0x2120a2c2eb03e1) (w 0x6644c883351a32 0x136c15088fb0126 0xd400f8001014a 0x2145d28d708003)) (q (w 0x8c0e4806b0316 0x136c046857d0fa2 0x401a82f705e2 0xbac0678d268047) (w 0x8e01a801f0046 0x24a052c145003d 0x48a0d3c0cd04d6 0x2cc4d9819300d6))))))) (q (q (q (q (q (q (w 0x1f443cc81a7051e 0x29417b801f0846 0xd401182f10afa 0x69c40c40238002) (w 0x62c3198a57059e 0xb6409480930982 0xb4c011801f01b6 0x8c52a8001006a)) (q (w 0x1ac1278554814b 0x5406dc88b065a 0xb4c00f8023014a 0x6046814015806a) (w 0x1e7c5d287a68247 0x132411b84db011a 0x542aa8123063e 0x29406d818106d2))) (q (q (w 0xd400f832705a6 0x39a00ac0230002 0x2bcc23380931562 0x60c00f84c9075a) (w 0x36c44580b3003e 0x1ac2f488188127 0x69c14740a59116 0x24c52a80b3014a)) (q (w 0x401a801f002a 0xc1431940158046 0x33c17583e90882 0xd40008015003e) (w 0x5647d81588003 0x18ba011c3b504d1 0x11641bd403585d6 0x29607e87748127)))) (q (q (q (w 0xae01580530f1d 0x1082091c0331281 0xfbc026418386e2 0x69e0c688b2809b) (w 0x7520e4c18d0a35 0xbc417941d38fa6 0x9ae64b82c483ab 0xec206cc29b01b1)) (q (w 0x18bc15ecc7b02ea 0xb16170826a8587 0x24fa163c2710145 0x5e413042e184e2) (w 0x22405141798542 0xa5e076829684c3 0x23720e2c1c50519 0x98e1a3834904c6))) (q (q (w 0x6840d7849d0f19 0x64429c41a180c6 0x18c0a582628323 0xec16b8a2680c7) (w 0x52e17482348077 0x1f20d7c0c9193d 0x98e11e8111058a 0xd2146c3250761)) (q (w 0x1c82162c13f0142 0x206a17bc13f05d6 0x7da17cc06b0462 0x42402e43058286) (w 0x1f34002828e862f 0x68c0d8807d0222 0x108c3108491062e 0x7da192c23d0ae6))))) (q (q (q (q (w 0x8f4192832783e2 0x2a82192c1e90fea 0x65415d852305b6 0xa36191828c8653) (w 0xa3c05b83550861 0xd6c11e87e50e86 0xec402c800a8647 0x14d40ca810902ee)) (q (w 0xf4202cc23d04ea 0x68c0d8807d0576 0xc8c3f3840900b2 0x8f41938275051a) (w 0x16616287f7064a 0xeba0bbc8751955 0xcbc19a82f504a6 0x1f410e81110ebe))) (q (q (w 0xc5c0be81a30362 0x1ce407f828d047a 0x108c001801b0ec6 0x1660f48059060a) (w 0x162088c01b0ee9 0xb143fb41b18aba 0x4fc39041b18362 0xbdc2b1885e843b)) (q (w 0x1574088800303ee 0xa360d881e900b2 0x33c09188a51035 0x7dc063828d00d6) (w 0x91c2ae81110006 0x1660f480590362 0x7c2063c21d0f5d 0x1643ad81b7007a)))) (q (q (q (w 0x11ac358405983d2 0x52e03b814a8363 0x148c15d837718f9 0x1fd419c84090296) (w 0x15743f3846b002e 0x2f4508835706b6 0x1d0c67887ef1346 0x1640fb84af0fca)) (q (w 0x14bc1948876843b 0x1fd420481b10296 0x15743f3801708d6 0x268c05e8a1106b6) (w 0x1d0c10e8cf10fde 0x1640fb84af0fca 0x268c05e80168363 0x9d43fa8233095e))) (q (q (w 0x1f943a181f70362 0x10f440a801780b2 0x5e00b80cd08ce 0x114a0d8c57317f9) (w 0x340be80f101a2 0x1d0c17187e70812 0x1fd44d187ef0fca 0xb8c3f3845f0362)) (q (w 0x1fbc10487e50e86 0x6c43fa82751346 0x28a0d8c4af0182 0x21d410ec7cd08aa) (w 0x15cc3b081b10ac6 0x16400b82338fea 0xb8e16d83b0851b 0x262c0be81a515e5)))))) (q (q (q (q (q (w 0xc8e3f3843d016e 0x65418a82e30131 0x6f41cb409985d2 0x20543f383230132) (w 0x6c40fb828d0fde 0x26602c80170ec2 0x2720cdc19b0761 0x5c40ca8151012e)) (q (w 0x119420486fd0a5e 0x7dc2ae88150132 0x16400b87610362 0x200c0a84099851a) (w 0xec425d81730a66 0x8241c68459102e 0x7dc1468099013b 0x5c3b080590362))) (q (q (w 0x330c16d83d88133 0x5440ca80950762 0x25637e840902e2 0x5c04c82750465) (w 0x265c1d3401780b2 0x1fdc03587f5027e 0x3b41644017802e 0x182416387d08133)) (q (w 0x12bc634855d0c3a 0xe441b5871282a3 0x152c656807d06da 0x148c2cb82bb10ee) (w 0x18842b28581062a 0x10240a5808d0bf2 0x208c03a815108d6 0x5460fb8059095e)))) (q (q (q (w 0x18b431784bd1a81 0x29d20b8c81b0166 0x5ce12a832d05e2 0x94c0f083ff070d) (w 0x19ec38181d50656 0x2f406281330a86 0xd6c4ca81bd1422 0x105468b88090eaa)) (q (w 0x135c0ca852e8267 0xa8c08e41b1877a 0x148a08ec5fb0576 0x91c0b141b18362) (w 0x52c08e81b10396 0x4cc40d846b0812 0x8d41ba411d909a 0x118410482bb08a2))) (q (q (w 0x67c03a811d079a 0x5c02c815102e6 0x5cc03a411d83ee 0x47600b811d04ea) (w 0x4ce00188230221 0x2f4062835f04b1 0xfdc4d18a110c3a 0x12bc00187390ec6)) (q (w 0xcbc1788302817b 0x82422f800d02fa 0x31a4098840904ea 0x4cc3b98111095e) (w 0x7dc001811d00b2 0x47408880bd002e 0x5c02c81f70006 0x316258839c817b))))) (q (q (q (q (w 0x4763e787410ded 0x4d20a8c8910179 0x11cc04a41358066 0x6541cb4095832a) (w 0xb5c168807d0336 0x5ce40b880482c7 0x5ca0b1c16305e5 0x2562328409012a)) (q (w 0x16320b9c7110ebd 0x23240b980ed0ac6 0x2c7441841738846 0x3143af86c90562) (w 0x66e3b18739058e 0xbd42b68bbf0ded 0x1824062832f0c36 0x1bdc0ef850a833f))) (q (q (w 0x2345488bb90a9a 0x2efc39282f30b2e 0x904062832f05e2 0x66c0c5833504a6) (w 0x203c00b815100b2 0x16343ef419b8aba 0x90412982f1033e 0x1d4c4038335065e)) (q (w 0x9d43b9818b1366 0x54402c81730336 0x163a0b9c017017a 0x58c42f419b827e) (w 0x5442c781111192 0x5cc05e8059002e 0x6f404a817082c7 0x217c04e884d02c6)))) (q (q (q (w 0x2f402c858f1192 0x5440b98111002e 0x9d4464885e812b 0x5c02c8095027e) (w 0x2560a881730222 0x5cc04a88b10221 0x5e02c801702a2 0x268a04ac4bd15ad)) (q (w 0xf467887a71132 0xb6205ec4af0546 0x2f40fb8151807a 0x18ba05ec01700b2) (w 0x4fc01e810b012a 0x25600b80bd0f5e 0x6aa05ec2c70249 0x267c11182f105ea))) (q (q (w 0x2f41638799115e 0x2543ad818b0e7a 0x31c00b879b00b2 0x2543ad81b7007a) (w 0xe8c0fb4095802e 0x2f604a858100b2 0x108c39e879d02cd 0xcbc0de81d4818f)) (q (w 0x2740c587a7041a 0x31c2aa81510eb6 0x185400b879b00b2 0x16605e8423012a) (w 0x16413a80c70aa9 0x25400b879b017a 0x4fc01e854e80b3 0x5c02c87af00d6)))))))) (q (q (q (q (q (q (w 0x233c33e4017812a 0x1660ed816d0192 0x8f4693800503d9 0x24fa04ac1f7002e) (w 0x208c04a40bd847a 0x29a064c1f7018f 0x42e257835b1422 0x42c3b080c10865)) (q (w 0x49625781db06b6 0x268c297845f0fdd 0x1d8455080c1032a 0x1fc275833905b6) (w 0x1fd409287e70812 0x25425780170192 0x31c042409583ee 0x7dc00b809504ea))) (q (q (w 0x12bc0608bfc812b 0x17ec05340c78ae6 0x4960678d568193 0x5a0b1c017012a) (w 0x115449f416791f6 0x5ce2b9887502db 0x1fd413a809d165d 0x5c04a816702e6)) (q (w 0xe2c02b409582c6 0x1164070851503de 0xe9a02bcb2f078a 0x25604a87f7027e) (w 0x34412f85290735 0x13845c8844706da 0x27620a804108d6 0x164068c4af0d0d)))) (q (q (q (w 0x1fdc04287c50fce 0x5c04a813f04ea 0x1d0c41c87e682c7 0x1fd40a588b482cf) (w 0x59c1bc8059067a 0xaa40ed80c90fca 0x7dc00b816304ce 0x1f9c04e82e680b3)) (q (w 0x1ac04285771386 0xaa413380590fee 0x76c064809502c6 0xea02cc1f7002e) (w 0x5c02c8467019a 0x25413084f08077 0x68c174846e80b3 0x52e1688a2c8193))) (q (q (w 0x1620b1ca45052d 0x2cbc00b4059858a 0x301c14b41678076 0x7d430487cd0132) (w 0xae440f87e68133 0x31c3fa80990296 0x1fda04cc7610542 0x1640fb80990452)) (q (w 0x31e00b80950076 0xf2c29a809719a5 0xa84063862b1a86 0xc0c11c82d100fa) (w 0x1ac0b38209079a 0x5c0fb80990fee 0x25e02c803b012a 0xa2404cc37f0259))))) (q (q (q (q (w 0x25400b80c78542 0x4141bd412d80b2 0x169c597820908b2 0x4b403584c904f2) (w 0xec04a8017012e 0xec09f80c68077 0xee00b809500b2 0xabc02cc23d02f5)) (q (w 0x25e058808c812b 0x1fc058c08f0119 0x1fc2b2862080ff 0x12bc6348cc7010a) (w 0xaa40ae407f812a 0x5c2063c87704ce 0xaa419880c7012e 0x7dc03f82670bf6))) (q (q (w 0x3b41d0830280ff 0xc2b988750ebe 0xa144788130820b 0x41404282a1011a) (w 0x1fc088873907ee 0x25203fc1f70006 0x25c40d41059046 0x17ec0828331018e)) (q (w 0xfa04bc2a904ce 0x208c13582630a2a 0x21d4098875f01da 0x25c08885731386) (w 0xc03f8275010a 0xec65b803f83ee 0x14c109407f802e 0x145403e8133047a)))) (q (q (q (w 0xfc150814b0662 0x1fc01d81f7002e 0x12bc0ce8534812f 0x4c42078c690922) (w 0x52c19889eb00fa 0x25c04282750542 0xfc104807f0222 0xec0fb8003002e)) (q (w 0x17ec06380b0807f 0xae4154833104ce 0x31c40d407f802e 0x21341548331010e) (w 0x32dc00b807f025e 0x1fe01f81f7002e 0x1d7c076808902c5 0x21e4b688230c12))) (q (q (w 0x124425780c900f9 0x9d41bb8621009e 0xa841988087010a 0x5c15c81310b02) (w 0x7dc01f80030222 0x1d7a027c03b00fe 0xc088826102ae 0x52c40f808501a2)) (q (w 0xae4098804f0542 0x5c01f807f0222 0xfe01d81f70006 0x7dc00184e70035) (w 0x23a027c03f0076 0xa4270808d0cba 0x247c1764029882a 0xa404e846b001a)))))) (q (q (q (q (w 0x18dc1f68597055e 0x4fc13385fb0b8e 0x15dc0fb80030036 0x214027803b049e) (w 0x3600b803f00d6 0x119c06688150879 0xa8402b4029801a 0x340b588c2807f)) (q (w 0x13e01480170542 0x119415f8099127d 0xa401f82a1009e 0xcf2014c00d002e) (w 0x6a01fc79706a2 0xbdc0cd88fb044e 0x34014806b010a 0x3608f80170076))) (q (q (w 0xd2a00bc4c70349 0x295a00dc0f912b6 0x1bdc172851b02d2 0x1a1434581e7045e) (w 0xfac0ee85c10e7e 0x315c4408569147e 0x12843e28573074a 0x279410e402984aa)) (q (w 0x1fdc01dc0690aba 0xda027c79b001a 0xc542b2849b0e82 0x1e142ae80dd0c42) (w 0xa403a84a11102 0x15c39c803680af 0xa625080291102 0x33b41518cfd00b1)))) (q (q (q (w 0x3401480ff0546 0x792014c04f03ee 0xa6014875b0546 0x157430e860908a9) (w 0x1d8425482a30512 0x34034879b0fee 0x1bdc0b08010806f 0xcd45db8c6b0482)) (q (w 0x64c4458bbf0ad2 0x224401440118952 0x15740088142809f 0x3402787630e72) (w 0x1dd2008c0370052 0xa40fc8011009e 0xa601d800c8023 0x3457680030609))) (q (q (w 0x15a4011853c806f 0xa2011c3eb0a3e 0x3201bc011006e 0x16043b8403b8b0e) (w 0xa401d8036809f 0x50c07f40298022 0x340cc89b301ca 0xde01480110fee)) (q (w 0x4d414e84a70e59 0xa4c373803b8a7e 0x164458e82f104fe 0x1f8444582b1066a) (w 0x66400187550146 0x57801a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8523841601),(1,5704785945),(2,58033937034232852793221164),(3,1823994134176776196),(4,17181605972),(5,8117414157133414498332),(6,1032288),(7,25390246441303525526994953),(8,1135012670488952856),(9,35667111973648964379811876),(10,959372285088620568),(11,77380144758874426444087392),(12,38387564173824331994382342),(13,77378373754329411734568988),(14,328787513756033029),(15,14228119617),(16,3173137234747667398660),(17,309517654397557391362189688836),(18,8523751431),(19,77682818922113507938271277),(20,9298023796645502623785),(21,7121285463106096824348),(24,1085473625619234912),(26,140754468700188),(27,9298023796645501935644),(28,8892235973168796770473),(29,6571971158117620025189889854382105),(30,12684951592),(31,68727060627485),(33,16979787800),(34,527422910110863643129395281964),(35,66498742336049359281422377),(38,436891499951923229),(39,68725986664477),(41,79724055724060),(42,12953395344),(43,623978603962491534785850351641),(45,112159850864669),(46,8117522257818525302825),(47,140754468643009),(48,106114147385384),(49,9445602263833814761516),(50,139102516355116),(51,8892235968219517755436),(53,16980516960),(54,529870376669163829950157144080),(55,16980123669),(56,8052297371844901792977595096309766),(58,16107864176),(60,1139540462862295084),(61,12953264156),(64,53332018831380),(65,314470925933356867733220958214),(66,16107511920),(69,32644096524912528040542214),(70,102),(72,277330608654923735874344075313),(73,8744747601068144787552),(74,92919000563740),(80,139103052759068),(81,12617998462),(82,1135013220311859224),(83,864775246866546728),(84,172883050800897321917289828391706620534790),(85,14757800630218742456341),(87,38387564173810585145909254),(89,16980090924),(90,18611342116594985533689393480256978960),(94,11341758492),(95,34155954816244061043179526),(98,8389238813),(101,999917329072046176),(103,14295408668),(105,139101174308908),(107,139101174472748),(108,139104395182124),(109,9334345269360692887581),(111,391829112177713160),(112,118761685508192),(115,1139512964198793256),(116,12953518124),(117,2494998850229592865524560578002948),(121,9445818439364909465644),(122,16979795996),(124,106113677393948),(125,633898146602478984690291040352),(126,12953395353),(128,140753663172795),(129,1324123168545751080),(131,8892321545959897243744),(132,12549718044),(133,475415221110255149659380318237),(134,12953559084),(136,83571205996568),(138,21102833225641778864699472766532894724),(140,262466260354309242285340016644),(141,292188005226188503087149760552),(142,460545734469137488663927832592),(143,1581182),(144,102815008776220),(145,328789164097347609),(146,14295572508),(147,102265185853469),(148,119859385425964),(149,7248453709),(152,954873082366459969),(157,17614137114020506693974370136973541382),(158,436895895045480460),(160,88521089130524),(161,14294548508),(162,16980287516),(163,409874299294556185),(164,1153054008711544985),(165,118209849319550),(166,139101174456489),(167,19608263110958094480606956787748847644),(168,117109263900712),(169,9932472348),(170,53332488216599),(172,105563317854232),(173,139102919336032),(175,8892326031412951777325),(178,4169450602746106511377),(182,92913027989548),(183,121504357154844),(186,139103053766684),(187,5608373207737705922584),(188,15570640940),(192,1139527817471950892),(193,1468233958575226952),(194,103365905063980),(195,9335119974266762002472),(196,184663529318678545),(199,12953264172),(200,42540184460686570162833477593562595424),(208,9445602263833814335516),(211,4685909894469454635033),(212,106113677910112),(214,7181017124),(215,12617719836),(217,990909029164458080),(218,132504104697952),(219,954868685393428505),(220,106113677860960),(221,106113677795424),(223,77380144857966262831612062),(224,3394583755666078539782),(225,60480320659501),(226,828746450585968725),(227,5192831687019805903079042255257696),(228,436900847075696665),(230,864783491727204389),(232,19948899517284195091136516),(233,1416263397510136817633414597568765735285047302),(235,16107044949),(236,18611342099258987767647473687058432016),(241,70125851971423153459634374),(244,1253404),(245,277323052352001761485994983430),(248,14295728156),(249,11341930528),(251,14228652116),(252,117109262975000),(253,9297992271449855631400),(254,1062954528037675052),(255,954856038057279512),(259,202684525636165649),(261,8892393603553935302752),(263,34636696854548),(264,391830761713639443),(266,572019282264154157),(267,1581100),(268,129754989690924),(269,1062952877964754988),(271,3911115114326763126790),(272,572025880072536126),(274,62129655382063),(277,572022027821924399),(278,562997787881611289),(280,46734143496233),(283,990910129817288800),(286,12683935772),(290,132503030800428),(292,531483585405214770),(293,6788973832909150150729),(296,262468981027640645361804222489),(301,158471136067117589551607054342),(302,966663),(305,842252303611559964),(306,7083955085658621845522),(307,11342651478),(308,32039855012065095822385156),(310,106114751733804),(311,69827176546398),(312,12685107244),(313,140750441898028),(315,132503030603820),(318,292187098531805775515789541392),(319,1783450743219552262),(321,2435231454546802819076),(322,4649043425170886828038),(323,132504103944220),(328,970583378696047932070993559558),(329,6936196470639004221465),(333,141304224686206),(339,132504104607788),(346,34088820228122),(347,53332421509152),(348,68725181587501),(350,1153060607660359708),(351,118761550774300),(352,102816149250092),(353,140754468438044),(358,122610245099646),(359,139104396091436),(362,1783483732595408962),(366,12953559068),(368,12550742060),(373,16980090908),(375,1085497817156821088),(380,72845159887910027653390377),(383,572010482949677085),(384,19345137664821423367127046),(388,1004422578033639551),(389,16040444031),(392,1157563658807017599),(393,3579051196403174055942),(394,132503030710316),(395,66498742218951363674841116),(396,9335047913926361940008),(397,1157563658806485089),(398,9445872496855833804836),(399,1157557058515492961),(400,139103053651996),(403,105565733421084),(412,132507057758304),(413,8892199942722308997216),(416,117110941909145),(417,9445872506201683001408),(425,45943830283370415528312856),(432,436895898468065305),(434,11953868503918762827780),(435,8388976676),(440,179226167279687),(441,8892199939421894344748),(442,1638599),(443,1753287),(448,959359639563239448),(449,463918595274473480),(452,119310502125721),(455,864759305693036608),(458,8560262138234951237701),(463,8892402610753190043744),(468,9445602261634254635036),(469,10201563160),(473,68725181472797),(475,8892199939422833868844),(479,132504103944236),(480,572022031446270014),(483,572019282331623497),(484,7424169089927421309075449264537646),(491,138553096503420),(495,153825244086824916331017965802918521208838),(498,120960776315033),(499,7969952799482157629577),(509,132504641609897),(510,12396716465226405969936),(512,1080980467191070804),(515,139101174308960),(516,132505178546272),(519,132505178087520),(520,69827377668125),(521,1080978823225409633),(532,46734814511125),(533,1139543211641413676),(539,508960090381066257),(543,4612194978516494196765),(550,8117553800062038130839),(554,103908144267308),(556,119311441764448),(562,119311307448416),(563,119311307055200),(566,977398781111894113),(568,977398780306587745),(577,92915242639389),(578,9335047916675744989224),(589,129754922876972),(590,106114751643692),(612,139103053717600),(618,309510702299223259858348326916),(621,16979927084),(627,16979796012),(633,2576175536712552971684041631965190),(634,144131132672335880),(635,101159432069145),(636,138554371694637),(637,122610245099616),(644,1765436344710070278),(646,1153027620230996012),(649,139104395730988),(651,1139531665762648108),(652,12953395244),(661,1139516821214666848),(662,141301808504928),(663,9445732885817342951520),(666,9445732885816805687392),(674,103912170799148),(680,50583239368723),(682,16107044904),(688,279800141614664582391478140932),(692,8389484636),(707,563003284097572889),(712,35736879570961),(727,2292182183345170155885572508401668),(743,53332622934033),(785,19948973259214048160956420),(786,842256698839367704),(788,139100905013306),(809,1841997538375368710),(814,463922444504809545),(818,141304224292960),(819,141303418986592),(823,16980353120),(825,25390246441303524050518020),(826,101709120864280),(827,1769950938648330244),(831,1806001730732261442),(832,1837526928123854914),(833,1842008532686258180),(834,1769972933713297474),(839,1139532214645030940),(840,3219725),(843,2150158272886626212480041504374800),(844,216057927589906),(845,14499649798177328480292),(849,69827377766485),(851,3252503),(853,3219739),(855,900825484295184448),(858,4685909893919564849181),(860,38387564232380474206789669),(862,3186983),(868,35736879603729),(874,9335119974268372779052),(875,14647120165776485146642),(876,3187015),(878,21103969179245190470663636961108238342),(882,1153060605444595753),(883,3252549),(887,171521921333258142670706696674483775225886),(889,32039854976032446888329220),(891,262470491963644309505084358662),(894,77380144776888824685133920),(902,3911101602428839051268),(908,72844901930778955745706080),(914,1024107),(931,1139531116745236676),(932,990910679572709445),(936,9335115471768325161056),(952,68726725287965),(962,68725986992187),(976,508966138030661649),(985,563003285104205849),(986,2150175604047176297870384611508228),(987,508966138030694417),(990,68725584338964),(1001,4686022498754461663263),(1002,1080980467190964308),(1013,139102516682905),(1016,139102516682848),(1021,8523751535),(1039,132504641413278),(1041,68727060733981),(1043,13490462889),(1044,12953575568),(1054,15053020599040051159106),(1055,837753101964115992),(1059,3911115107729693360134),(1066,314473947251642101741538902022),(1070,2576128490155725788161253572739078),(1076,508960089374457885),(1079,32039854976030797620887556),(1081,277330608654923735874344075280),(1084,1783487582161289282),(1088,6174711875),(1089,1416249784221313715604778705854924835998793734),(1093,53330676531229),(1094,14295769241),(1095,14295695513),(1102,5704589317),(1103,563003286043754525),(1111,35737349365785),(1114,1085478023464296606),(1115,1507391),(1118,436900846606229533),(1127,101715093749800),(1131,797230050293841964),(1132,436895897662758932),(1133,101163593580657),(1134,106114550341728),(1136,16980123817),(1137,12617851033),(1141,106114617516182),(1144,132504641536169),(1145,8389361723),(1147,8523849773),(1149,14295572633),(1162,5704548357),(1176,1085478023464296584),(1183,1540265),(1187,12953551017),(1197,106115556016156),(1198,8523849836),(1200,508966138030858257),(1205,140754468700353),(1208,12953542840),(1211,14429913241),(1214,328785314464317460),(1217,69823350825001),(1221,328785314934104084),(1222,3578997135614385790996),(1225,50583239729172),(1227,7583670313),(1231,35738288889881),(1232,3579051196402905620505),(1234,53330676416541),(1243,508960088569258013),(1246,9445872496856035664072),(1249,7248453705),(1250,67626139820052),(1254,508960090381426720),(1256,12953518255),(1266,68725986779165),(1273,8523849820),(1280,1139532216055365696),(1281,572024230268117079),(1287,14832099453),(1288,50583374045252),(1296,69827377856604),(1316,7583998029),(1319,7248125993),(1327,50583239335955),(1330,436871705521192977),(1335,5704851492),(1347,572010484828979259),(1348,436895898602283033),(1352,7919689735),(1357,1677885447),(1358,436896998315237401),(1368,571992890763616281),(1370,12953550869),(1371,15905169449),(1372,1581244),(1373,2072769),(1376,69826572542000),(1377,53332421550100),(1378,7584178212),(1380,1507349),(1382,7181017129),(1387,119860459012136),(1391,184665178854596613),(1396,572022031445876783),(1398,436884901003075609),(1400,572022030372134943),(1402,1134976933005123634),(1407,382851600072499204),(1411,549504031429976083),(1412,688331538433988636730353500183),(1418,4686004451915929427988),(1421,1157564200911765568),(1422,35738087710761),(1426,35738087579673),(1428,508960088569225241),(1429,842265492248133660),(1431,14362681496),(1435,292766414526554144),(1439,139104395952321),(1444,139100905013276),(1445,2147688455),(1451,382823562593116179),(1457,16980123796),(1458,10847144908894574551048),(1459,572010485164728400),(1464,1153060607526346940),(1468,9335119974268373172288),(1482,2271870063785038429046003443376148),(1483,508960090515644448),(1487,8523849841),(1492,65289927030231347507757081),(1494,2576145827663652890332513010057222),(1501,3914970574576625223016298763223127),(1503,8389353501),(1504,8389402715),(1505,119988322697587809748828164),(1514,69827377766429),(1528,1080965077451219097),(1531,572010485097168925),(1540,70125667485965818562945222),(1545,10404391531424638001170),(1556,4686022498754864070703),(1557,572024229798092847),(1572,436899746289295377),(1574,436895897998303257),(1576,139104060145757),(1577,828732158008680507),(1583,12953542825),(1595,436871705521209361),(1597,140754468577468),(1608,68725986992201),(1615,12617719956),(1633,119861063262405),(1635,8389533788),(1637,138550881255464),(1650,436884901003075613),(1656,1761433),(1657,9335115467919967354944),(1673,1660351097766599098385),(1682,15905841277),(1683,12617851028),(1689,139104060407995),(1707,1384596),(1711,13423386765),(1713,60480052453449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2292840 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xee0cc80030075 0xec0f084f50ced 0xbc413f85090dce 0xcbc2c88b25163a) (w 0x2b7c02b8545066a 0x340cc88090eaa 0xdc01480110fee 0xa43fb803719ca)) (q (w 0x161c0674029801a 0x6dc01e81fb0516 0x394014879b0f5e 0xd2008c00d0022) (w 0x6ba014cb1b0d1e 0xd63b080111692 0x1d8401bc4e70021 0x1bb427183c880af))) (q (q (w 0x19dc20b84870e5e 0x1544075886f000e 0x17e444e81190026 0x18b4314808d0462) (w 0x160c2bb856f1636 0x1d0c2518a4f0aca 0xd402b81cd0fca 0xd0a003c011001a)) (q (w 0xc744cb803596f2 0x7dc0668c9f004e 0x1d8402b81cd000e 0x6bc02140078022) (w 0x9544d280110166 0x3421180d900ea 0x7c2013c0070022 0x19402140578166)))) (q (q (q (w 0x9e008802703ee 0xbac03a829b0585 0x33c64f83528087 0xbac4cb80430846) (w 0x339400880270c2a 0x1e0068007004e 0x145c604809f0825 0xbac00685b7062e)) (q (w 0x104c04d8394804f 0x124419081e31422 0xa141bb87e7004e 0x11b43f7808d0aae) (w 0x7dc07287430b6e 0x9e0088007001a 0xb342478141051d 0xbac18b86330daa))) (q (q (w 0x1c07280270d1e 0x1bbc04640278022 0x3c40e485eb02aa 0x2a742518a891586) (w 0x63443480c11342 0x1c00681f7004e 0x2dc4c540278fca 0x159429e8673051e)) (q (w 0x1d0c1088a010c66 0x6344348adf0846 0x116c5d4828e8087 0x1660c689cd0fce) (w 0x2dc22d898b0fcd 0x14f41ab828f0e8e 0x124431985650daa 0x2cc02187ef00b2))))) (q (q (q (q (w 0x440138145031a 0x345948007001a 0x3643fa4027800e 0xa4c374803a8087) (w 0x2694364865305e2 0x2d2c59b8b251116 0x28c3ef403b8332 0x36405980570076)) (q (w 0x9c021800303ee 0x9e0038011001a 0x62456181ad0169 0xd7c25189a1031a) (w 0xee0e580c10a86 0x4ea021cb1b0dc9 0x10c31481ad031a 0x304251854306be))) (q (q (w 0x1f943a181cb0052 0x18b45b88b788053 0x7dc55b83428087 0x265c5768b1b0052) (w 0x440068007004e 0x1c01b875a800f 0x93c4d281ae804f 0x5a40f54029807a)) (q (w 0x36c1af88bd0a3e 0x8fc12681c10a7a 0x2b5c0ba8193134a 0x18bc63d85650922) (w 0xa42aa829b0c5a 0x1e6c39e81f7007a 0x2dc463d8ad68053 0x9c0fc8028806f)))) (q (q (q (w 0x1c008800d0eb6 0xdf42fc811a804f 0x2dc07b808d001e 0x258423a853d051e) (w 0xc3ce8565030e 0x3642aa803d0332 0xc6431940038f36 0x6042aa88690006)) (q (w 0x440cc80d900ae 0x3401381b7007a 0x7c2001c0070f36 0x1e6c0db803d136e) (w 0x155414d80368053 0x6dc01e80030052 0x340088007004e 0x1e467888e8007))) (q (q (w 0x1fdc05e89e502d9 0x1882008c003001a 0x331a013c1f70942 0x9a014c0950952) (w 0x189441f40378ae6 0x49202bc573087e 0xdc2118057007e 0x4400680030052)) (q (w 0x147c5e080908053 0x12844408193134a 0x86c0298262806f 0xdc04a823d0ebe) (w 0x21412287851922 0x9c2b2856d0afe 0x1dc404a403783ee 0xfc3b88176807f)))))) (q (q (q (q (q (w 0x88c0b481d8807f 0x222c44f8c491782 0x14e2548193134a 0xfc2b6857f012a) (w 0x15fc029838103b6 0xfe0ed803f0ada 0x125430282690a79 0x154c0bc4053894a)) (q (w 0x21401f88fb0eca 0xc0068029006e 0x71413340298022 0xa43ba8003055e) (w 0x1dd201bc1f7001a 0xc014803711f6 0xc2c380bc8053 0xde008800d0052))) (q (q (w 0xdc05e8ccb09ed 0xc0ed80110052 0xa605988e28023 0xde08180d506e1) (w 0x4600884db0005 0x9a01fc14b1169 0x3409287f70b02 0x14a02bc0030022)) (q (w 0xd9c30d8621039e 0x7dc15c813080a7 0x16040294059824a 0x1641bc80270846) (w 0x6640f940278b02 0x15c0f480270eea 0x9e0088003001a 0x9c00182eb127d)))) (q (q (q (w 0xe641c48392804f 0x15e47d81f680a7 0x3401384830005 0x104498808480b3) (w 0x16400181db119e 0x2cbc01f800280cb 0x19400180850542 0x2fc564842e807f)) (q (w 0x15c2bb84a30a7a 0x15e3f28743055e 0xda032c0bf1511 0x1b8c07786d90d7a) (w 0x22c1b2800f0172 0x14f443487b700ca 0x15dc0c6853f039e 0x15c3b0400f8bf2))) (q (q (w 0x1f943a181db001e 0xfc01bc08d06f2 0x9c0088003001a 0xc4c006403f80b2) (w 0x1f9c3a180270022 0x1a02bc059007e 0x15941a1400783b6 0x15c00381f680cb)) (q (w 0x2de2003c00300b2 0x49c3158439089a 0xa840a582991402 0x10c169853d06ae) (w 0xd2021c0850536 0x7dc0218471137a 0x21414d8761189a 0x3402787f70006))))) (q (q (q (q (w 0x9c01f87e7000e 0x7dc03280590022 0x13c3fb829b189a 0x1d840018085001a) (w 0x9c01f87e7000e 0x2fc2003c0590022 0x44c09b4035855e 0xadc42386f70172)) (q (w 0x81401a8761031a 0x171c11285990476 0x13429e87b70b7e 0x16dc3f287430a7e) (w 0x2343f383f50aee 0x9c02c803f000e 0x47c00680030022 0x3042a887b48007))) (q (q (w 0x251c3d740078946 0x5a415a400d85ba 0x166410081190dee 0x16fc2e382250fc2) (w 0x25c45cb82b70f6e 0x14fc1fa801d009a 0x1ebc0c6800f0556 0x15dc3aa87751012)) (q (w 0x4e40568c12801f 0x1c0434886ab00a2 0x554011857f07fa 0x2b7c4c68a6501e2) (w 0x63444f84a911e6 0x198c0a440118f66 0x9e2c1812a8047 0x9f201ac60d10dd)))) (q (q (q (w 0x74c44184e90b52 0xa01ac0350fa6 0x70a01fc58112ba 0x154443740438b4a) (w 0xc25186b5113a 0x1bdc08b8d12809f 0x17d411586d70156 0x183c16a867f00e2)) (q (w 0x92c02680430006 0x1fdc07a81588087 0x1ec026c0030002 0x198c15e896a80a3) (w 0x13416e80510eea 0x15946288a5e809b 0x6b448a853f10de 0x732028c7430fca))) (q (q (w 0x2b0c0284057927e 0x14fc2c182eb016e 0x4c583862280a3 0xd2009c60f15e2) (w 0x1f34699849114be 0x349c3cd82070026 0x15bc48a8a6f00a2 0x17dc29f85650b06)) (q (w 0x15c3a187e50006 0x1fdc026808d05d6 0xbac19380030002 0x4e00180010fee) (w 0xfc00982dd1571 0xfb45b380a68027 0x2c1c132835700a6 0xc4c3f384a30d6a))))))) (q (q (q (q (q (q (w 0x108c00f85f70e86 0x154c02080030c1e 0x1d0c18987e703b6 0xd60018423003e) (w 0x227456686f30a85 0x73435a80270aa2 0x128c3148035007a 0x108c00f80130e86)) (q (w 0x2dc3da40358006 0x2b3464f87430fca 0x1e6c0138551113a 0x128c0ac803511c6) (w 0xc211801f0026 0x21cc31c81c2806b 0x12c02485f3022a 0x4f454483610a36))) (q (q (w 0xc4c25186b5004e 0x108c00f87e50e86 0xd4314818d0006 0xc211801f0026) (w 0x6342518b948083 0x10449f40498182 0x10401d879a8083 0x7c3f28013006a)) (q (w 0x1fda01ac0030846 0x108c00f803511ee 0x2b3402740358006 0x1f843aa8809004e) (w 0x10616582df007a 0x74c2e7860d10e5 0x33c442684e916ce 0x1ebc1898027159a)))) (q (q (q (w 0x10401187551012 0x128c00185f701fa 0xfc1d580350026 0x220401d8048804f) (w 0x9e01380130946 0xc013801503fd 0x5447080a4802b 0x1fbc45b8a86802b)) (q (w 0xa8c64f89770c52 0x7dc3fb8159019a 0xd601380030002 0x150a01dc1f90f49) (w 0x11a40e984910e92 0x14fc40d85a50b06 0x2134274824b04de 0x1f84066860f12ee))) (q (q (w 0xb7c3aa88091086 0x9c00185f70596 0x210a020c2ad0396 0x9c02080230682) (w 0x1dd4331805e8047 0x8c04640418ed6 0x5401a80410076 0xa844784015804e)) (q (w 0x8c02187e68047 0xc2fb8af117ee 0xa843a187e5031a 0xa841448629011a) (w 0xc00080130fee 0x206a01ac015004e 0x1f8457883fb0086 0x2fdc470880918be))))) (q (q (q (q (w 0x63400185f71522 0x4c01a808d0556 0x263201ac015004e 0x160c16a82691786) (w 0xee5668a4f0a86 0x7343cd8adf17ee 0x401387e50e86 0x4c00a818d0006)) (q (w 0x198c4214041806a 0x121459f40438012 0x1263d78b3f0982 0x2b7c2a183510075) (w 0xc2fb8a9117ee 0xee04681cb031a 0xd402080430092 0xfc0138013002a))) (q (q (w 0x217c3f580748027 0x4c00180010fea 0x1d40678b62802b 0x1fd400a87730076) (w 0x1554001800110be 0xfc00980750846 0x1ebc08382f88027 0xe3c08880fd02be)) (q (w 0xc009806b0002 0x9e06683e6802b 0x57c08383690365 0x33400b810f004e) (w 0xab400a804308ce 0xe3c33381110372 0x5600980030002 0xe438c8077103d)))) (q (q (q (w 0x9e0da82ab04f6 0x15bc10181190569 0xbc429e85430b06 0x1541ad80730e32) (w 0x1d54013881b003a 0x1ac01887e11012 0x199c13d83a9002a 0xc000838f0556)) (q (w 0x8dc184401d8026 0x1bf42978cc30352 0x82c177846509f2 0x199c03580030812) (w 0x5c1eb40278026 0x32c02a84fb0376 0x5e333806b08b2 0xc27c830b037d))) (q (q (w 0x14d421a8d568063 0x103c0c880310612 0xd34414830f061a 0x199c13d806b0006) (w 0x23aa018c0130556 0xc40d488dd01c6 0x540728375002e 0xe3c00e8043004e)) (q (w 0x5e00980030002 0x183c0a38b0710dd 0x160c08082870fc2 0x41c786670a7e) (w 0x22740e588090eaa 0x5400185f7159a 0x4c03580170f5e 0x237414f89d0803b)))))) (q (q (q (q (q (w 0x5c0af86670dfa 0x41c7801d0086 0x2132013c0130006 0x177c11b85971ac6) (w 0x48c2b283570476 0x206c2ac853f0a86 0x540af8667004e 0x1ac00b87af0396)) (q (w 0x41c7801d0086 0x5604680130006 0x5403a87f110bd 0x4c0018001071e) (w 0x564cb8013807e 0x5e00982150005 0x7647180371691 0x5c5748bf707bd))) (q (q (w 0x2d24314818d05fe 0x740ac87b70512 0x1d0c3f3879b0542 0x4c2fb85770fca) (w 0x5e55d80030002 0x23407e800f0019 0x4c00b87f70f5e 0x3e00a80030002)) (q (w 0x14fc02b8c530c51 0xa843fb80130aee 0x23400180010f36 0x540078406802b) (w 0x3c413881a801f 0x265c00a8061002a 0x15dc1e3400f8026 0x3c04680130006)))) (q (q (q (w 0xa43fb400f807e 0x5626d87f68027 0x3c2894017801e 0x741fd881a803b) (w 0x61200ec555002e 0x7400b89c3021a 0x1e6a00bc00f11ae 0x3c00b87af0a26)) (q (w 0x5e2aa8003003e 0x5c421851303ed 0xa00bc555001e 0x3c28c401d8d46) (w 0xe3c014c7af004f 0x155403580030002 0x355c02280028063 0xbc3e84035801e))) (q (q (w 0x267c17d811d01ee 0xd4615818b1562 0x18745df87250962 0x3c05e8d57016e) (w 0xb8400181590c06 0x9c018808d001e 0xde2cb8182805f 0x23ec2aa8023005d)) (q (w 0xbe00782168047 0x3846af83150435 0x3c22c84390126 0x8ec16087988073) (w 0xafc4578ab10c36 0xee0018603001e 0x178201fc0230062 0xa020c5df0a5a))))) (q (q (q (q (w 0x22bc0a740439a4a 0x10411d85f713e6 0x165c2d2803f0086 0x108c2ac836f1ac6) (w 0xf401c87a70f3a 0xc4017879b141e 0x15543ad879f0006 0xf9201cc08d0046)) (q (w 0xe4233803d941e 0x1e6a01cc0030062 0x8c3ad802f0076 0x54401c84650062) (w 0x3c07440238046 0xe606b852a8063 0x201ac0270069 0xc01a803b973e))) (q (q (w 0x400a40358046 0x560018027001e 0x17dc23287fb038d 0x16dc30a83110ae6) (w 0xd401180150006 0xec3cd4015804e 0xc0118015005e 0x167c35c853e802b)) (q (w 0x9e04680238006 0xeb409440358ae6 0x2342b280228077 0xe3c00a86330047) (w 0x1fdc00780b30992 0xfe01780030002 0x16a020c015006a 0x159424d821904ee)))) (q (q (q (w 0xec21c83570a7a 0x16a4110403b801e 0x1bda021c5f705fa 0x10c022c189162a) (w 0x1c940628bbf011a 0x1d0c3fa803b0f9a 0x10f405b80410fca 0xfc00181590bee)) (q (w 0x47201dc015005e 0xbec2b2823b0936 0x2efc2c88983066a 0x267c4ae8725018a) (w 0x3c01d8ab10316 0xbc01f800302b2 0x2dc022403b802a 0x31439287e50e86))) (q (q (w 0xec22a8043177e 0xc0ac85f7001e 0x10f400a802f007e 0x1d042794041811a) (w 0x104558899f0f9e 0x3c01d82710e4a 0xbc01f800302b2 0xc01f8a0f002a)) (q (w 0xee001803f007a 0xd6438684ef0cb9 0xe0c2d2835d108e 0x23401980031ac6) (w 0x11943f3803301be 0x5643a184590fde 0xc017803b08ce 0x1a6457a4033802a)))))))) (q (q (q (q (q (q (w 0x1b442e85090422 0x1c945df8b4b05f6 0x267c2c88983018a 0x17dc30a8ab10316) (w 0x119c0ac80330006 0x54017803b08b2 0x50a00ac003007e 0x5600a8033801e)) (q (w 0xc00a841103ed 0x2bfc56082508077 0x2c5407b80f103c2 0x1f340be80a915d2) (w 0x1d0c3f285f7008e 0x7dc060889d003e 0x215201ec00302b2 0x2eb436e85c10486))) (q (q (w 0x21ba01fc7430fca 0x5fc1078b570782 0xd7c01f80c10bee 0x159436a853d08ea) (w 0x3c01e82b300f2 0x1fdc3a187e50bee 0xe3c0608189113a 0x540fb801f0076)) (q (w 0x158201ec00302b2 0x1abc3a187e506f2 0x124421784331492 0xe3c060889d007a) (w 0x540fb801f0076 0x1e6a01ec00302b2 0x1fdc01e803f89b6 0xc00f800f0076)))) (q (q (q (w 0x1ef4437403b802a 0x10a414185f4807b 0xc30185f7007a 0x14ec257889d0aa2) (w 0x1d0c3f2855109aa 0xecc44e857f0ada 0x7dc2578003003e 0xe3c2578a21002a)) (q (w 0xc00a801f03ee 0x10627387f6807b 0x7c007803d1046 0xec00a81f70006) (w 0x19c4118554807b 0x19d4009810b0fce 0xf43cd80e5001e 0xc00a801f03ee))) (q (q (w 0xab401840138076 0xd3a01dc0130063 0xaac086850d03fa 0xa4009403d84da) (w 0x1d4406981868053 0xe7a021c10d02b6 0x155419d83b70472 0xa43378042808b)) (q (w 0x1552014c013001e 0x3044c94049877e 0x199c01e875b0f3e 0x28842b285730aaa) (w 0x12bc0098003001e 0xda01ec03b0052 0x1a142f1808d0dda 0x1ef415386670812))))) (q (q (q (q (w 0x15fc2aa8881045a 0x28842b285730ada 0xc009800f0182 0xf41bc8029095e) (w 0x19d44118044806f 0x5400f80370eb6 0x3c086803b0006 0xa601e80290026)) (q (w 0xa54183833f008d 0x4c007810d00c6 0x124401d8029002a 0xa014c013053e) (w 0xa44e2829f11b6 0xec08880c10026 0xde1df80748053 0x4c00a800f0052))) (q (q (w 0x5400780371046 0xe43d240298026 0x4c00780150052 0x243338400806f) (w 0xdc42186030026 0x9c0018029002a 0x210c33387d51082 0x5400980090cca)) (q (w 0x3600680138052 0x4c00680a10085 0x1240018b9f001e 0x2f43cd400d801e) (w 0x7c0068013001e 0x11a006c003002a 0x4c07c801502de 0x4840054027801a)))) (q (q (q (w 0xa7c1a2802b093a 0x3e44ad830702de 0xc4009800f004e 0x9e00680350017) (w 0x6c17880fb0441 0x1d419c82a70cce 0x3c2fb801500ba 0xc006801301f2)) (q (w 0x1d2005c0270016 0x9c00582ad06e6 0x3c00a801301f2 0x3c33380f28017) (w 0x5403a801301f2 0x18ca005c00b004e 0x8c00982eb0142 0x7c006838f0fee))) (q (q (w 0x6e0058003002a 0x3c002801302a5 0x5400f801b0f9a 0x3c084800b0006) (w 0x28402e40058026 0x1f52005c1f701f2 0x12440048a210cce 0xc005884300ba)) (q (w 0x5400281f701f2 0x3c084800d0026 0x1ec0fb400b8026 0x2c0098015000a) (w 0x9f2005c01d000b 0x87c2a1400d8b4a 0xc40204013958a 0xc211801f001e)))))) (q (q (q (q (q (w 0x5600583ab0016 0x1424016825716c9 0x20434b401b8d7e 0x2ec14087a10492) (w 0x1a6c33b85af0832 0x22745748af10036 0x1400a80830032 0x1f8200dc0030bee)) (q (w 0x3c001831b04e6 0x6c55d800b000a 0x2aec404401b8b6e 0x1bc54d401d8016) (w 0x2c00e801b0eaa 0x1d0c057401b802a 0x108c00f801b0fca 0x6e00a8003000a))) (q (q (w 0x68200ec14d1655 0xc18d87af054a 0x6c2db800b000a 0x39a011c00f12b6) (w 0x64009401d803a 0x5405d8003000a 0x5406180bb03a2 0x1bda009c01b001e)) (q (w 0x7c007825b1582 0x2ba400c801b0846 0xc2fb800515e2 0x13a43538b08804f) (w 0x59428e80f110f2 0x20401383f9032e 0x183c00c80150026 0x6c011801d15e2)))) (q (q (q (w 0xc2fb8005001e 0x88c56080068027 0x9c5d6863d0602 0x271443483630fa6) (w 0x63406088d9086e 0x7c00c80130946 0xc2fb80050846 0x1e0018025002a)) (q (w 0x4e40484db0f39 0x1c00f803f0fed 0x108c005801b0026 0x75a003c003001e) (w 0x4e003800f0a26 0x2eec00cc5a51079 0x6e00180051406 0x29944be800d0d01))) (q (q (w 0x2ad401080811586 0x23458386830036 0x25c43f0860f15e2 0x1ec3ba889d053e) (w 0x1c00b885f054e 0x17dc00284230016 0x4c007895b0006 0x3600185f704ba)) (q (w 0x2c007818f0ee9 0x3c427680208037 0x63406081a70a36 0x128c2a8801b003b) (w 0x1c00b800d113a 0xc00284230016 0x1244215400d8026 0x3440488071102))))) (q (q (q (q (w 0x360058007001e 0x13a450180190521 0x227458386770d06 0x1f343078743011a) (w 0x1c00b800f0212 0x1f942fb80050016 0xc211801f001a 0x142417e8c288027)) (q (w 0x19dc009802118ee 0x183c578808d160e 0x5444e81090f9a 0x1f942fb8005002e) (w 0x2c001801f0e86 0x3c2118007001a 0x139c00e81588027 0x4c2518551113a))) (q (q (w 0x5c00687e50fee 0x108c00f800b000e 0x1e002800f0006 0x2e00180010fed) (w 0xbc003803303ed 0x2fdc05c886e801b 0x6340088adf1696 0x12a46638007001e)) (q (w 0xee40028003001a 0x12a43d98a210ad2 0x460018005001a 0x27943cd82e10f99) (w 0x14006800f0022 0x33ca008c00302b2 0x3c3fb87f5059e 0x3c00887f70166)))) (q (q (q (w 0x18b45b886d48027 0x2cc00985b7063e 0xc01780110fee 0x1f5a008c005001e) (w 0xc4f28a210582 0x142548007001e 0x210c18d82a7001a 0x3c00480050006)) (q (w 0x2aec003801103ee 0x26003801103ee 0x2f540054011911a 0x14007800309ce) (w 0x2e0048011001a 0x2c003803103ed 0x2f5400040078012 0x60028003001a))) (w 0x1c00782170fc9 0x2 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h50 h52 h58 h60 h64 h81 h90 h91 h105 h122 h123 h125
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) 60) u64 64)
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
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have good : Claims4 f s2292840 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4087,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1077,Z2036,(R u57 Z3013 57)⟩,⟨(R u7 Z335 7),(R u57 Z1254 57),(R u37 Z2290 37),Z3325⟩,⟨Z585,(R Z1574 u27 27),Z2414,Z3690⟩,⟨Z761,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u50 Z2771 50),Z3966⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4115,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1135 7),Z2086,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z370 71),(R u91 (R u90 Z1422 90) 91),Z2341,Z3415⟩,⟨Z628,(R u91 Z1597 91),Z2462,Z3756⟩,⟨Z787,(R u37 Z1879 37),Z2813,Z3988⟩⟩,⟨⟨⟨Z187,Z4136,Z187,Z187⟩,Z1187,(R (R Z2168 u105 105) u122 122),(R (R Z3235 u64 64) u191 191)⟩,⟨Z453,(R (R (R Z1495 u85 85) u89 89) u125 125),Z2361,Z3501⟩,⟨Z679,Z1647,(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z3907⟩,⟨Z807,(R u37 Z1913 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4009⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4164,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1209,Z2256,Z3304⟩,⟨(R u91 Z538 91),Z1540,Z2382,Z3613⟩,⟨(R u7 Z719 7),Z1730,(R u37 Z2716 37),Z3945⟩,⟨Z982,(R u37 (R u7 Z1973 7) 37),Z2908,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4099,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1095,Z2054,(R u57 Z3112 57)⟩,⟨(R u7 Z340 7),(R (R u90 (R (R Z1336 u82 82) u89 89) 90) u122 122),(R u101 Z2304 101),Z3352⟩,⟨Z595,Z1581,Z2421,Z3696⟩,⟨Z769,Z1845,Z2793,Z3971⟩⟩,⟨⟨⟨Z155,Z4119,Z155,Z155⟩,(R u7 Z1143 7),Z2126,Z3204⟩,⟨(R u1 Z395 1),(R u91 Z1428 91),Z2345,Z3427⟩,⟨(R (R Z647 u69 69) u73 73),Z1614,Z2470,Z3820⟩,⟨Z794,(R u37 (R Z1888 u5 5) 37),Z2824,Z3992⟩⟩,⟨⟨⟨Z261,(R Z4142 u115 115),Z261,Z261⟩,Z1194,(R (R Z2194 u44 44) u171 171),Z3257⟩,⟨(R u90 Z478 90),(R (R (R Z1499 u85 85) u89 89) u125 125),Z2367,Z3521⟩,⟨Z691,Z1655,Z2613,Z3918⟩,⟨Z876,(R u101 Z1933 101),Z2886,Z4015⟩⟩,⟨⟨(R u7 Z314 7),Z1215,Z2264,(R Z3311 u124 124)⟩,⟨Z551,(R u90 Z1544 90),Z2388,Z3641⟩,⟨(R u7 Z725 7),(R (R (R Z1761 u66 66) u97 97) u114 114),Z2755,Z3950⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 (R u71 Z1999 71) 101),(R u57 Z2919 57),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4105,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1102 u30 30) u150 150),Z2060,(R u57 Z3123 57)⟩,⟨(R u7 Z344 7),(R u91 Z1373 91),Z2329,Z3373⟩,⟨Z599,(R u91 Z1586 91),Z2435,Z3742⟩,⟨Z773,Z1866,(R (R Z2800 u114 114) u117 117),Z3976⟩⟩,⟨⟨⟨Z160,Z4125,Z160,Z160⟩,(R u7 Z1149 7),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3208 u125 125)⟩,⟨(R u1 Z402 1),Z1437,Z2349,Z3449⟩,⟨Z663,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2483,Z3825⟩,⟨Z799,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2841,Z3998⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4148 u115 115),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1198,(R Z2218 u105 105),(R Z3262 u123 123)⟩,⟨Z493,(R u90 Z1532 90),Z2371,Z3548⟩,⟨Z702,(R u37 (R u1 Z1666 1) 37),(R (R Z2620 u49 49) u179 179),(R Z3929 u115 115)⟩,⟨(R (R Z885 u17 17) u26 26),(R u101 Z1938 101),Z2892,Z4053⟩⟩,⟨⟨(R u71 Z320 71),Z1221,(R Z2274 u124 124),(R Z3316 u124 124)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1553,Z2395,Z3651⟩,⟨(R u71 Z740 71),Z1787,Z2762,(R Z3955 u115 115)⟩,⟨(R (R Z1020 u82 82) u83 83),Z2025,(R u57 Z2925 57),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4110,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1127 u82 82) u85 85),(R u57 Z2074 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z366 71),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),Z2335,Z3385⟩,⟨Z609,(R u91 Z1591 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3749⟩,⟨Z777,Z1870,Z2807,Z3983⟩⟩,⟨⟨⟨Z164,Z4131,Z164,Z164⟩,(R u71 Z1175 71),(R (R Z2164 u105 105) u122 122),Z3231⟩,⟨Z441,(R (R Z1470 u30 30) u157 157),Z2355,Z3475⟩,⟨(R Z674 u142 142),Z1635,Z2487,Z3895⟩,⟨Z803,(R u37 Z1908 37),Z2862,Z4005⟩⟩,⟨⟨⟨Z293,(R Z4158 u115 115),Z293,Z293⟩,Z1202,Z2250,Z3294⟩,⟨(R Z514 u27 27),Z1536,Z2375,Z3559⟩,⟨(R u7 Z710 7),(R u50 Z1724 50),(R (R (R Z2697 u114 114) u115 115) u124 124),Z3939⟩,⟨(R (R Z943 u17 17) u27 27),Z1957,Z2901,Z4057⟩⟩,⟨⟨(R u71 Z331 71),Z1225,(R u37 Z2281 37),Z3321⟩,⟨Z574,Z1562,Z2408,Z3666⟩,⟨(R u71 Z748 71),Z1818,Z2767,Z3960⟩,⟨Z1032,Z2031,(R u60 (R u57 Z3001 57) 60),Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4089,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1083,Z2048,(R u57 Z3106 57)⟩,⟨(R u7 Z336 7),(R (R (R Z1256 u17 17) u26 26) u27 27),(R u37 Z2291 37),Z3327⟩,⟨Z587,(R Z1578 u27 27),Z2415,Z3691⟩,⟨Z764,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u50 Z2772 50),Z3968⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4116,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1137 7),Z2117,Z3198⟩,⟨Z386,(R u91 (R u90 Z1423 90) 91),Z2342,Z3420⟩,⟨Z629,(R u91 Z1598 91),Z2464,Z3757⟩,⟨Z788,(R u37 Z1880 37),Z2815,Z3989⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4138,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1189,Z2170,(R (R Z3236 u64 64) u191 191)⟩,⟨Z455,(R (R Z1496 u89 89) u125 125),Z2362,Z3505⟩,⟨Z683,Z1650,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3909⟩,⟨Z808,(R u37 Z1914 37),(R (R Z2883 u64 64) u184 184),Z4010⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4167,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1210,Z2258,Z3305⟩,⟨(R (R Z541 u67 67) u73 73),Z1541,Z2383,Z3632⟩,⟨(R u7 Z720 7),(R u50 Z1732 50),(R (R Z2722 u49 49) u181 181),Z3946⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u37 (R u7 Z1974 7) 37),Z2909,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4101,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1097 u30 30) u150 150),Z2055,(R u57 Z3116 57)⟩,⟨(R u7 Z341 7),(R (R u90 (R Z1337 u89 89) 90) u122 122),(R u101 Z2311 101),Z3353⟩,⟨Z596,Z1582,Z2424,Z3701⟩,⟨Z770,Z1854,Z2794,Z3972⟩⟩,⟨⟨⟨Z156,(R Z4122 u115 115),Z156,Z156⟩,(R u7 Z1145 7),Z2135,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u1 Z396 1),(R u90 Z1431 90),Z2346,Z3443⟩,⟨(R (R Z651 u69 69) u73 73),(R (R (R Z1627 u28 28) u30 30) u160 160),Z2471,Z3821⟩,⟨Z795,(R u101 Z1889 101),Z2829,(R Z3994 u115 115)⟩⟩,⟨⟨⟨Z264,Z4143,Z264,Z264⟩,Z1195,(R (R Z2195 u44 44) u171 171),(R (R Z3258 u123 123) u125 125)⟩,⟨Z479,(R u90 Z1527 90),Z2368,Z3524⟩,⟨Z696,Z1656,(R (R (R Z2615 u49 49) u52 52) u179 179),Z3921⟩,⟨(R u50 Z877 50),(R u101 Z1934 101),Z2887,Z4016⟩⟩,⟨⟨(R u7 Z315 7),Z1217,Z2267,(R Z3312 u124 124)⟩,⟨Z557,(R u90 Z1545 90),Z2389,Z3642⟩,⟨(R u71 Z733 71),(R (R (R Z1763 u66 66) u97 97) u114 114),Z2757,Z3951⟩,⟨Z1016,(R u101 (R u71 Z2000 71) 101),(R u57 Z2921 57),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4106,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1123 u82 82) u85 85),Z2061,(R u57 Z3124 57)⟩,⟨(R Z360 u136 136),(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2330,Z3380⟩,⟨Z600,Z1588,Z2437,Z3743⟩,⟨Z774,Z1867,(R (R Z2802 u114 114) u117 117),Z3978⟩⟩,⟨⟨⟨Z161,Z4128,Z161,Z161⟩,(R Z1151 u151 151),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u1 Z405 1),Z1447,Z2351,Z3469⟩,⟨Z665,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2484,Z3854⟩,⟨Z800,Z1905,(R (R Z2855 u115 115) u117 117),Z4001⟩⟩,⟨⟨⟨Z287,Z4149,Z287,Z287⟩,Z1199,(R (R Z2219 u105 105) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨Z494,(R u90 Z1533 90),Z2372,Z3550⟩,⟨Z704,(R u37 (R u1 Z1672 1) 37),Z2692,Z3931⟩,⟨Z924,(R u101 Z1939 101),Z2893,Z4054⟩⟩,⟨⟨(R u71 Z321 71),Z1222,(R Z2275 u124 124),Z3317⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1555,Z2401,Z3661⟩,⟨(R u71 Z742 71),Z1788,(R u50 Z2764 50),Z3956⟩,⟨(R Z1021 u83 83),Z2027,(R u57 Z2928 57),(R Z4074 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4112,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1128 u82 82),(R u57 Z2076 57),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z367 71),(R (R u91 (R Z1392 u83 83) 91) u123 123),Z2336,Z3386⟩,⟨Z618,(R u91 Z1592 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3752⟩,⟨Z778,(R u37 Z1873 37),Z2808,Z3984⟩⟩,⟨⟨⟨Z184,Z4132,Z184,Z184⟩,Z1182,(R Z2165 u105 105),(R (R Z3232 u64 64) u191 191)⟩,⟨Z444,(R (R Z1471 u30 30) u157 157),Z2356,Z3495⟩,⟨(R (R Z675 u30 30) u142 142),Z1636,(R u50 Z2560 50),Z3897⟩,⟨Z804,(R u37 Z1909 37),Z2863,Z4006⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4160 u115 115),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1203,Z2251,Z3298⟩,⟨(R Z519 u27 27),(R u90 Z1537 90),Z2377,Z3608⟩,⟨(R u7 Z713 7),(R u50 Z1726 50),(R u37 Z2703 37),Z3940⟩,⟨Z970,Z1958,Z2903,Z4058⟩⟩,⟨⟨(R u71 Z332 71),Z1226,(R u37 Z2284 37),Z3322⟩,⟨Z576,Z1563,Z2409,Z3668⟩,⟨(R u71 Z749 71),Z1819,Z2768,Z3961⟩,⟨(R (R Z1046 u5 5) u17 17),Z2033,(R u60 (R u57 Z3002 57) 60),Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4093 u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1088,Z2051,(R u57 Z3110 57)⟩,⟨(R u7 Z338 7),(R u90 Z1326 90),(R u37 Z2294 37),Z3328⟩,⟨Z591,(R Z1579 u27 27),Z2418,Z3692⟩,⟨Z765,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2773,Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4117,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1139 7),Z2122,Z3199⟩,⟨(R u1 Z389 1),(R u91 Z1425 91),Z2343,Z3424⟩,⟨Z635,Z1603,Z2465,Z3816⟩,⟨Z790,(R u37 Z1882 37),Z2817,Z3990⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4139,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1191,(R (R Z2191 u44 44) u171 171),Z3246⟩,⟨Z458,(R (R Z1497 u85 85) u125 125),Z2365,Z3506⟩,⟨Z685,Z1653,(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z3911⟩,⟨Z809,(R Z1931 u166 166),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4012 u115 115)⟩⟩,⟨⟨(R u7 Z311 7),Z1212,Z2260,Z3306⟩,⟨Z546,Z1542,Z2385,Z3633⟩,⟨(R u7 Z722 7),Z1734,Z2753,Z3948⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 (R u71 Z1988 71) 101),Z2910,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4103,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1098 u30 30) u150 150),Z2056,(R u57 Z3117 57)⟩,⟨(R u7 Z342 7),(R (R u90 (R (R Z1338 u82 82) u89 89) 90) u122 122),(R u101 Z2317 101),Z3359⟩,⟨Z597,(R u91 Z1584 91),Z2427,Z3703⟩,⟨Z771,Z1861,Z2795,Z3973⟩⟩,⟨⟨⟨Z158,(R Z4123 u115 115),Z158,Z158⟩,(R u7 Z1146 7),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u1 Z398 1),(R u90 Z1432 90),Z2347,Z3445⟩,⟨Z652,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2478,Z3823⟩,⟨Z797,(R u101 Z1891 101),Z2830,Z3995⟩⟩,⟨⟨⟨Z267,Z4145,Z267,Z267⟩,Z1196,Z2203,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u90 Z482 90),Z1528,Z2369,Z3525⟩,⟨Z700,Z1657,(R (R (R Z2616 u49 49) u52 52) u179 179),Z3923⟩,⟨(R u50 Z880 50),(R u101 Z1936 101),Z2888,Z4050⟩⟩,⟨⟨(R u7 Z316 7),Z1219,(R Z2272 u124 124),(R Z3313 u124 124)⟩,⟨(R (R Z567 u28 28) u140 140),Z1546,Z2392,Z3644⟩,⟨(R u71 Z736 71),Z1765,(R u50 Z2758 50),Z3952⟩,⟨(R (R Z1017 u82 82) u83 83),Z2011,(R u57 Z2922 57),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4107,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1124 u82 82) u85 85),(R u57 Z2067 57),Z3158⟩,⟨(R u71 Z362 71),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z2332,Z3382⟩,⟨Z602,Z1589,Z2439,Z3745⟩,⟨Z775,Z1868,(R (R Z2804 u114 114) u117 117),Z3979⟩⟩,⟨⟨⟨Z162,Z4129,Z162,Z162⟩,(R u71 Z1163 71),Z2156,Z3211⟩,⟨(R Z410 u137 137),(R (R Z1468 u30 30) u157 157),Z2353,Z3470⟩,⟨Z667,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2485,Z3866⟩,⟨Z801,(R u37 Z1906 37),(R (R Z2858 u115 115) u117 117),Z4002⟩⟩,⟨⟨⟨Z288,Z4151,Z288,Z288⟩,Z1200,(R (R Z2220 u105 105) u123 123),Z3292⟩,⟨Z497,Z1534,Z2373,Z3551⟩,⟨Z705,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2694 u114 114) u115 115) u124 124),Z3935⟩,⟨(R (R Z938 u17 17) u27 27),(R u101 Z1940 101),Z2897,Z4055⟩⟩,⟨⟨(R u71 Z322 71),Z1223,Z2276,Z3318⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1556,Z2404,Z3663⟩,⟨(R u71 Z745 71),(R (R (R Z1814 u67 67) u97 97) u115 115),(R u50 Z2765 50),Z3958⟩,⟨(R Z1022 u82 82),Z2028,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185),Z4075⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4113,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1129,(R u57 Z2080 57),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z368 71),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),Z2339,Z3388⟩,⟨(R Z621 u5 5),Z1594,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3753⟩,⟨Z780,(R u37 Z1874 37),Z2810,Z3985⟩⟩,⟨⟨⟨Z185,Z4133,Z185,Z185⟩,Z1183,(R (R Z2166 u105 105) u122 122),(R (R Z3233 u64 64) u191 191)⟩,⟨Z447,(R (R Z1472 u30 30) u157 157),Z2358,Z3498⟩,⟨(R (R Z676 u30 30) u142 142),Z1641,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3899⟩,⟨Z805,(R u37 Z1910 37),Z2875,Z4007⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4161 u115 115),(R u7 Z303 7),(R u7 Z303 7)⟩,Z1205,Z2253,Z3299⟩,⟨(R u91 Z525 91),(R u90 Z1538 90),Z2378,Z3610⟩,⟨(R u7 Z714 7),(R u50 Z1728 50),(R u37 Z2710 37),Z3941⟩,⟨Z971,(R u37 (R u7 Z1962 7) 37),Z2906,(R Z4060 u115 115)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1227,(R u37 Z2285 37),Z3323⟩,⟨Z577,Z1568,Z2411,Z3670⟩,⟨Z758,Z1822,Z2769,Z3964⟩,⟨(R (R Z1049 u5 5) u17 17),Z2034,(R u57 Z3010 57),Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4095,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,Z1089,Z2053,(R u57 Z3111 57)⟩,⟨(R u7 Z339 7),(R u90 (R (R Z1335 u82 82) u89 89) 90),(R Z2299 u173 173),Z3351⟩,⟨Z593,(R u91 Z1580 91),Z2420,Z3694⟩,⟨Z768,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2777,Z3970⟩⟩,⟨⟨⟨Z141,Z4118,Z141,Z141⟩,(R u7 Z1141 7),Z2124,Z3200⟩,⟨(R u1 Z392 1),(R u91 Z1426 91),Z2344,Z3425⟩,⟨(R (R Z646 u69 69) u73 73),Z1606,Z2466,Z3818⟩,⟨Z791,(R u37 Z1885 37),Z2821,Z3991⟩⟩,⟨⟨⟨Z247,Z4140,Z247,Z247⟩,Z1193,(R (R Z2193 u44 44) u171 171),Z3247⟩,⟨(R Z465 u26 26),(R (R (R Z1498 u85 85) u89 89) u125 125),Z2366,Z3519⟩,⟨Z689,Z1654,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3915⟩,⟨Z810,(R u101 Z1932 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4013⟩⟩,⟨⟨(R u7 Z312 7),Z1213,Z2262,Z3310⟩,⟨Z547,(R u90 Z1543 90),Z2386,Z3635⟩,⟨(R u7 Z723 7),Z1749,(R u50 Z2754 50),Z3949⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 (R u71 Z1997 71) 101),Z2911,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4104,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1100 u30 30) u150 150),Z2057,(R u57 Z3118 57)⟩,⟨(R u7 Z343 7),(R (R u90 (R (R Z1339 u82 82) u89 89) 90) u122 122),(R (R Z2325 u105 105) u125 125),Z3372⟩,⟨Z598,(R u91 Z1585 91),Z2434,Z3704⟩,⟨Z772,Z1865,Z2799,(R Z3975 u115 115)⟩⟩,⟨⟨⟨Z159,Z4124,Z159,Z159⟩,(R u7 Z1148 7),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3207 u122 122) u125 125)⟩,⟨(R u1 Z401 1),(R u90 Z1434 90),Z2348,Z3446⟩,⟨Z653,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2482,Z3824⟩,⟨Z798,(R u101 Z1895 101),Z2832,Z3997⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4146,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1197,(R (R Z2217 u105 105) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u90 Z485 90),(R u90 Z1531 90),Z2370,Z3545⟩,⟨Z701,Z1658,(R (R (R Z2618 u49 49) u52 52) u179 179),Z3925⟩,⟨(R u50 Z883 50),(R u101 Z1937 101),Z2890,Z4051⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1220,(R Z2273 u124 124),(R Z3315 u124 124)⟩,⟨(R (R Z568 u44 44) u140 140),Z1550,Z2394,Z3645⟩,⟨(R u71 Z739 71),Z1773,(R u50 Z2760 50),Z3953⟩,⟨(R (R Z1018 u82 82) u83 83),Z2022,(R u57 Z2924 57),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4109 u115 115),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1126 u85 85),(R u57 Z2070 57),Z3166⟩,⟨(R u71 Z365 71),(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2333,Z3384⟩,⟨Z605,(R u91 Z1590 91),Z2450,Z3746⟩,⟨Z776,Z1869,Z2806,Z3980⟩⟩,⟨⟨⟨Z163,Z4130,Z163,Z163⟩,(R u71 Z1165 71),Z2158,Z3225⟩,⟨Z440,(R (R Z1469 u30 30) u157 157),Z2354,Z3472⟩,⟨(R (R Z673 u30 30) u142 142),Z1634,Z2486,Z3868⟩,⟨Z802,(R u37 Z1907 37),Z2859,Z4003⟩⟩,⟨⟨⟨Z289,Z4152,Z289,Z289⟩,Z1201,(R (R Z2222 u105 105) u123 123),Z3293⟩,⟨Z500,Z1535,Z2374,Z3555⟩,⟨(R u7 Z707 7),Z1712,(R (R (R Z2695 u114 114) u115 115) u124 124),Z3937⟩,⟨(R (R Z941 u17 17) u27 27),(R u101 Z1941 101),Z2898,Z4056⟩⟩,⟨⟨(R u71 Z330 71),Z1224,(R u37 Z2278 37),Z3319⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1557,Z2406,Z3665⟩,⟨(R u71 Z746 71),(R (R (R Z1817 u67 67) u97 97) u115 115),(R u50 Z2766 50),Z3959⟩,⟨Z1025,Z2029,(R u60 (R u57 Z3000 57) 60),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4114,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1132 7),(R u57 Z2083 57),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u71 Z369 71),(R u91 (R u90 Z1421 90) 91),Z2340,Z3390⟩,⟨(R Z625 u5 5),Z1595,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3754⟩,⟨Z782,(R u37 Z1875 37),Z2811,Z3987⟩⟩,⟨⟨⟨Z186,(R Z4135 u115 115),Z186,Z186⟩,Z1184,(R (R Z2167 u105 105) u122 122),(R (R Z3234 u64 64) u191 191)⟩,⟨Z451,(R Z1473 u157 157),Z2359,Z3500⟩,⟨(R (R Z678 u30 30) u142 142),Z1642,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3901⟩,⟨Z806,(R u37 Z1911 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4008⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4163,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1206,Z2254,Z3300⟩,⟨(R u91 Z529 91),(R u90 Z1539 90),Z2381,Z3611⟩,⟨(R u7 Z716 7),(R u50 Z1729 50),(R u37 Z2714 37),Z3944⟩,⟨Z976,(R u37 (R u7 Z1971 7) 37),Z2907,Z4061⟩⟩,⟨⟨Z334,Z1228,(R u37 Z2287 37),Z3324⟩,⟨Z579,Z1569,Z2412,Z3689⟩,⟨Z759,Z1831,(R u50 Z2770 50),Z3965⟩,⟨Z1076,Z2035,(R u57 Z3011 57),Z4085⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
