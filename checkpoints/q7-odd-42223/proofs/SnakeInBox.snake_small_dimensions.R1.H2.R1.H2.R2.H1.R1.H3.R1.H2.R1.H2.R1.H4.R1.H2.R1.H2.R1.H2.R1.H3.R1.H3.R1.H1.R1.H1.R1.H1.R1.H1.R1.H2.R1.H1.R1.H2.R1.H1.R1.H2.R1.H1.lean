import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2472780 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 162730271342600) (lf 139103322218701) (lf 3162443)) (node (lf 1695919) (lf 103916265447589) (lf 7449976939) (lf 10470088732)) (node (lf 119307817394327) (lf 69823350956091) (lf 140754200232120) (lf 11543371820)) (node (lf 88521357631641) (lf 1679437) (lf 3326223) (lf 1695830))) (node (node (lf 11074117765) (lf 1053944579064430763) (lf 123710025179297) (lf 3342685)) (node (lf 14027202705) (lf 105015777091751) (lf 8389501005) (lf 1835015)) (node (lf 102815008792731) (lf 140200551866543) (lf 141304224522429) (lf 15033860148)) (node (lf 6644129827) (lf 15906611405) (lf 3277089) (lf 2031702))) (node (node (lf 1677795333) (lf 7449468971) (lf 1876069) (lf 3211631)) (node (lf 99516339658901) (lf 136351858458776) (lf 1135037413527748780) (lf 102264782405656)) (node (lf 121508719763613) (lf 1613893) (lf 140754603065566) (lf 138550679928886)) (node (lf 6778298373) (lf 114912791199888) (lf 3391789) (lf 17047683198))) (node (node (lf 95118293049477) (lf 3691421747) (lf 1612349146651181126) (lf 3375485)) (node (lf 47832446984211) (lf 139100906021045) (lf 7449976913) (lf 10469507100)) (node (lf 10671579287) (lf 5973352517) (lf 3260675) (lf 704576)) (node (lf 1368103) (lf 5973401625) (lf 3391803) (lf 1368103)))) (node (node (node (lf 10872733828) (lf 32438747504683) (lf 14832738461) (lf 3293515)) (node (lf 2214731789) (lf 846777897163456660) (lf 15906726059) (lf 12080701492)) (node (lf 119309428072601) (lf 69823350956079) (lf 8389615707) (lf 125355869110316)) (node (lf 123705863938201) (lf 6241755205) (lf 3277077) (lf 15302516836))) (node (node (lf 7231862348606289805445) (lf 1351139264859291684) (lf 9445746397716005191888) (lf 3228003)) (node (lf 1812127763) (lf 855785096552431766) (lf 59930162339885) (lf 15435874311)) (node (lf 18143888236565) (lf 860289795624386718) (lf 140754468700348) (lf 138550545711156)) (node (lf 93469629776035) (lf 663631) (lf 3227943) (lf 15436873830))) (node (node (lf 139273) (lf 11879702695) (lf 1603340847750594596) (lf 3408241)) (node (lf 12147957909) (lf 11585104751532957909034) (lf 7449960495) (lf 13892780056)) (node (lf 8117414157133615890572) (lf 15369609413) (lf 141304359002361) (lf 12482895930)) (node (lf 88255274414894044026257412) (lf 1810629) (lf 3375413) (lf 88255274414894044026257412))) (node (node (lf 647185) (lf 3959873587) (lf 131407277777063) (lf 3473789)) (node (lf 100066162565254) (lf 103915996946589) (lf 202317522370640) (lf 10469687324)) (node (lf 14966579351) (lf 1477229061658427460) (lf 3350935) (lf 2031680)) (node (lf 6912663591) (lf 136904298930329) (lf 3375425) (lf 6912663591)))) (node (node (node (lf 4630585349) (lf 96218878664867) (lf 69825364451415) (lf 3408215)) (node (lf 5436088337) (lf 103366241058964) (lf 7315742821) (lf 12483354682)) (node (lf 7969822186296669536392) (lf 69823216705591) (lf 2072701) (lf 139649520484396)) (node (lf 1008894837821505680) (lf 6241755149) (lf 3473689) (lf 2031823))) (node (node (lf 319495) (lf 130304812884133) (lf 9445746397715736690848) (lf 3457381)) (node (lf 29138736029715) (lf 104465886920854) (lf 139104127639725) (lf 16912449543)) (node (lf 18143888187405) (lf 21475369022) (lf 69826438225983) (lf 12214362166)) (node (lf 6778298403) (lf 1712335) (lf 3424553) (lf 126459138850916))) (node (node (lf 83572078723204) (lf 12819226795) (lf 130307766132901) (lf 3539313)) (node (lf 12147925125) (lf 105015911211163) (lf 110621361574202983892762670) (lf 126454038577176)) (node (lf 4228128799) (lf 1630279) (lf 141304291885304) (lf 125356808634426)) (node (lf 99517413499013) (lf 120960776175764) (lf 3522869) (lf 99517413499013))) (node (node (lf 1187975) (lf 3959840787) (lf 1071984270166769830) (lf 3408255)) (node (lf 48929945329673) (lf 851282596235411612) (lf 1007667) (lf 16644276252)) (node (lf 35736342749213) (lf 647245) (lf 3547567) (lf 704579)) (node (lf 127005875298467) (lf 6376087579) (lf 3522881) (lf 127005875298467)))) (node (node (node (lf 4630814725) (lf 129205167038635) (lf 123160269275294) (lf 3539287)) (node (lf 11879456905) (lf 1396149973036711974) (lf 68726792478765) (lf 1695751)) (node (lf 50029725442067) (lf 96114251522628260181950494) (lf 208915598884956) (lf 12080144436)) (node (lf 2885984291) (lf 15906513101) (lf 3326235) (lf 17047347326))) (node (node (lf 1368199) (lf 8707709976289488486540) (lf 6778806307) (lf 3424615)) (node (lf 29138736029701) (lf 136901614280857) (lf 139104127393965) (lf 85772107743256)) (node (lf 10478164980977407000588) (lf 21475368992) (lf 1720444884026638398) (lf 15033876534)) (node (lf 3020201989) (lf 1712209) (lf 3195179) (lf 16644882534))) (node (node (lf 42334217805837) (lf 16040583343) (lf 127558718357668) (lf 3252619)) (node (lf 47830433718291) (lf 103366643761306) (lf 1144045712696983758) (lf 94568469331996)) (node (lf 4228112407) (lf 5436399685) (lf 3187075) (lf 139650460008506)) (node (lf 1026919682631049378) (lf 1540282755513507862) (lf 3473719) (lf 1026919682631049378))) (node (node (lf 1302663) (lf 169328347856916) (lf 15638249700) (lf 3539327)) (node (lf 10330573011789929414664) (lf 1564735) (lf 141303956054201) (lf 100067101294636)) (node (lf 35736342732817) (lf 1695949) (lf 3211535) (lf 2031683)) (node (lf 1035927981531652230) (lf 1567303803656044572) (lf 3408201) (lf 1035927981531652230))))) (node (node (node (node (lf 1106053) (lf 19864535048) (lf 123709890863261) (lf 3195211)) (node (lf 927837191354318982) (lf 103916265447573) (lf 7315742763) (lf 11543085063)) (node (lf 119307280507017) (lf 35738356211759) (lf 136904768684216) (lf 13892943916)) (node (lf 123705863954589) (lf 5436448837) (lf 3358995) (lf 1835087))) (node (node (lf 13221601413) (lf 1053944579064422562) (lf 141302345490593) (lf 3211615)) (node (lf 7674638256168252833928) (lf 105015777091735) (lf 8389500973) (lf 1835143)) (node (lf 10604478619) (lf 140200551866527) (lf 139104127525053) (lf 125356405981236)) (node (lf 11208532131) (lf 15906480269) (lf 3178789) (lf 16912449622))) (node (node (lf 73733) (lf 4228243495) (lf 59930162520133) (lf 3285391)) (node (lf 10537345173) (lf 1531963) (lf 1957999) (lf 10201071640)) (node (lf 8117288054694580748428) (lf 6778626117) (lf 140754603065534) (lf 139650191573046)) (node (lf 29140078338053) (lf 1810649) (lf 3440941) (lf 139654889193596))) (node (node (lf 112711552966797) (lf 3959857203) (lf 1612349146651181094) (lf 3391869)) (node (lf 47832447049751) (lf 103916399599773) (lf 202317522370640) (lf 10469531676)) (node (lf 12819095707) (lf 5436383241) (lf 3285391) (lf 1835072)) (node (lf 3691307043) (lf 16711950553) (lf 3522875) (lf 3691307043)))) (node (node (node (lf 872488965) (lf 58827831877675) (lf 16980353181) (lf 3342667)) (node (lf 5435957261) (lf 103366442524836) (lf 16040943787) (lf 12214255623)) (node (lf 6789122479188201341064) (lf 69823350956063) (lf 8389615675) (lf 126455380754476)) (node (lf 123705863938193) (lf 7315497029) (lf 3375385) (lf 15435874383))) (node (node (lf 1105927) (lf 1351139264859291660) (lf 8302034753247350751392) (lf 3375461)) (node (lf 10109040946669330530323) (lf 104465954168998) (lf 68726792233005) (lf 15436144742)) (node (lf 18143888236557) (lf 1144019321196232862) (lf 1153060608667254972) (lf 139650057355316)) (node (lf 1351717) (lf 647239) (lf 3309863) (lf 2031840))) (node (node (lf 204809) (lf 12819243183) (lf 1603336999258325028) (lf 3441009)) (node (lf 99516339626117) (lf 11585104751532957909018) (lf 8523735143) (lf 10201251864)) (node (lf 1302559) (lf 13758931077) (lf 141304359002337) (lf 13893058618)) (node (lf 99517413499043) (lf 1810581) (lf 3391797) (lf 99517413499043))) (node (node (lf 647199) (lf 3691405347) (lf 128108608413863) (lf 3539325)) (node (lf 1253401) (lf 139100905971885) (lf 24696963152) (lf 15033663516)) (node (lf 14966841503) (lf 1477229060987322376) (lf 3416479) (lf 16912449600)) (node (lf 56628540203047) (lf 136354476007576) (lf 3408193) (lf 56628540203047)))) (node (node (node (lf 1409392645) (lf 102816082665643) (lf 69825364418591) (lf 3424599)) (node (lf 10805715085) (lf 1499191) (lf 8389501035) (lf 524295)) (node (lf 7969822190145161576584) (lf 69823216705583) (lf 68727732019293) (lf 100067638165556)) (node (lf 1008894837821472912) (lf 100344827939109294114897932) (lf 3490073) (lf 16912449615))) (node (node (lf 581639) (lf 130303739076749) (lf 9445746396616225063072) (lf 3539301)) (node (lf 29139004465171) (lf 101717107974297) (lf 139104127590605) (lf 16912539772)) (node (lf 51129505521685) (lf 175926223028256) (lf 1720444884832075870) (lf 12214460470)) (node (lf 29140078338083) (lf 1695943) (lf 3457321) (lf 16644866148))) (node (node (lf 83572548509830) (lf 16040452267) (lf 128108474179749) (lf 3359091)) (node (lf 810733705035423876) (lf 104466222637226) (lf 140203773485287) (lf 16644243480)) (node (lf 6375612447) (lf 6912925767) (lf 141304291885280) (lf 126456320278586)) (node (lf 125906229502117) (lf 52232775720983) (lf 3359031) (lf 125906229502117))) (node (node (lf 1302673) (lf 1482805) (lf 127558852591782) (lf 3441023)) (node (lf 48930482233353) (lf 1135011022429913244) (lf 811059) (lf 138548935098396)) (node (lf 35736342749209) (lf 745551) (lf 3383707) (lf 1835075)) (node (lf 127005875364007) (lf 1810525) (lf 3547567) (lf 127005875364007)))) (node (node (node (lf 10000343173) (lf 129205167022243) (lf 139652943691934) (lf 3195229)) (node (lf 14026940553) (lf 1396149973036711958) (lf 8389501029) (lf 1105999)) (node (lf 50031738724379) (lf 105015911309487) (lf 1711436586065690716) (lf 12080242740)) (node (lf 3422855203) (lf 14832738501) (lf 3375389) (lf 1835094))) (node (node (lf 1630343) (lf 8707709974640019669132) (lf 7181492323) (lf 3457383)) (node (lf 29139004465157) (lf 101717040857240) (lf 1135037413930598572) (lf 94568200896536)) (node (lf 103914386186381) (lf 565315) (lf 141304358887615) (lf 125356540198966)) (node (lf 6778363941) (lf 663629) (lf 3244331) (lf 138553901154406))) (node (node (lf 9887797112474236461060) (lf 11879694508) (lf 129757741613220) (lf 3449251)) (node (lf 30238650343447) (lf 104466155389082) (lf 1076488969238724782) (lf 98966515908636)) (node (lf 10805829783) (lf 4765294601) (lf 3195139) (lf 548928)) (node (lf 1026915284114751620) (lf 1540279456911376406) (lf 3506487) (lf 1026915284114751620))) (node (node (lf 1433735) (lf 1387137825643986964) (lf 16644907238) (lf 10200743943)) (node (lf 10330573015638421454856) (lf 35738356244535) (lf 136904835801273) (lf 102266124582956)) (node (lf 35736342700049) (lf 1925325) (lf 3244303) (lf 16912449603)) (node (lf 162730271342600) (lf 15101305037) (lf 3424585) (lf 162730271342600))))) (node (node (node (node (lf 1335429) (lf 19864518664) (lf 139103322218653) (lf 3244363)) (node (lf 1187857) (lf 101716973625493) (lf 7449960491) (lf 11543830572)) (node (lf 101715631349909) (lf 35738356211743) (lf 8523849851) (lf 11543429164)) (node (lf 123705863954585) (lf 7315529805) (lf 3522835) (lf 1835215))) (node (node (lf 11074183301) (lf 1417261) (lf 141302345474209) (lf 3318163)) (node (lf 1543675923) (lf 101717107859607) (lf 7315497005) (lf 15301640199)) (node (lf 12483543195) (lf 140200551833775) (lf 140754468831452) (lf 126455917625396)) (node (lf 11476967587) (lf 8707854109071898083468) (lf 3309861) (lf 17046683734))) (node (node (lf 1677860873) (lf 7449468967) (lf 55531981545509) (lf 3342703)) (node (lf 99516071190661) (lf 67624193450027) (lf 7449960551) (lf 10201096216)) (node (lf 8117414157133615939732) (lf 6778560517) (lf 140754602934462) (lf 12482773050)) (node (lf 55528894341157) (lf 1777861) (lf 3457325) (lf 55528894341157))) (node (node (lf 918820095555379332) (lf 3557187619) (lf 1612345298024710182) (lf 3416479)) (node (lf 100615985504407) (lf 139100906021037) (lf 24696963180) (lf 10469629980)) (node (lf 14966579355) (lf 5973254153) (lf 3293443) (lf 15301640256)) (node (lf 3691372583) (lf 15101272217) (lf 3277119) (lf 3691372583)))) (node (node (node (lf 1409359877) (lf 10994736874783114616866) (lf 139103053652125) (lf 3457357)) (node (lf 2214731785) (lf 103366442524820) (lf 130857723322538) (lf 12214919222)) (node (lf 7969714099905612644488) (lf 34638576148527) (lf 8523833435) (lf 16644407340)) (node (lf 123705863905425) (lf 5167947789) (lf 3408153) (lf 15436734566))) (node (node (lf 73735) (lf 1351139264859242508) (lf 9445746397716005191840) (lf 3391845)) (node (lf 1220629) (lf 104465954168982) (lf 139104127639781) (lf 2031623)) (node (lf 51129505521691) (lf 1144019320927797406) (lf 139104060407996) (lf 102266795671606)) (node (lf 3020202019) (lf 778319) (lf 3375401) (lf 16913268860))) (node (node (lf 84122371432581) (lf 16040468655) (lf 1603340847750348836) (lf 3457393)) (node (lf 10537312389) (lf 11585104751532957843482) (lf 7449927727) (lf 15033630744)) (node (lf 2214846491) (lf 15369543813) (lf 141304358969569) (lf 12482953274)) (node (lf 125905692565667) (lf 1613973) (lf 3424565) (lf 125905692565667))) (node (node (lf 647215) (lf 3691405331) (lf 130857454854342) (lf 3359103)) (node (lf 18143619751945) (lf 139100905971869) (lf 24696946768) (lf 125354795368476)) (node (lf 1318945) (lf 1477229061658427400) (lf 3449251) (lf 17046683712)) (node (lf 88859811120685952352403462) (lf 6376104027) (lf 3440961) (lf 88859811120685952352403462)))) (node (node (node (lf 2483200005) (lf 102815948431523) (lf 12913288357382577569822) (lf 3473751)) (node (lf 14026940557) (lf 34638307680295) (lf 68726792478821) (lf 1105984)) (node (lf 7969822190145161560200) (lf 69823216672815) (lf 1711436586065690716) (lf 102266661453876)) (node (lf 1335331) (lf 14027432133) (lf 3522841) (lf 16913129596))) (node (node (lf 1122439) (lf 6936768500368374268044) (lf 6913040483) (lf 3359079)) (node (lf 15944596496389) (lf 136901614297269) (lf 139104127590573) (lf 17046683655)) (node (lf 51129237020685) (lf 175926223028256) (lf 1720444884832075838) (lf 13893025846)) (node (lf 55528894275619) (lf 1827023) (lf 3506473) (lf 138553766936676))) (node (node (lf 1155085) (lf 12819226791) (lf 129757943210180) (lf 3391859)) (node (lf 1237015) (lf 104466222637210) (lf 140203773485231) (lf 138548666662936)) (node (lf 2080595991) (lf 13826056326) (lf 141304157634784) (lf 16644522042)) (node (lf 125905692565637) (lf 52232641372183) (lf 3408183) (lf 125905692565637))) (node (node (lf 1433745) (lf 1387137825643986964) (lf 130857387475110) (lf 3473791)) (node (lf 10330320810210796666888) (lf 1135011022429847708) (lf 203417839222834) (lf 139648446742556)) (node (lf 18143888220177) (lf 876623) (lf 3178765) (lf 15301640259)) (node (lf 819750800901554310) (lf 68725718605853) (lf 3227973) (lf 819750800901554310)))) (node (node (node (lf 11074084997) (lf 837765199746654370) (lf 123710025212065) (lf 3244381)) (node (lf 11879587985) (lf 1396146124410372118) (lf 7315693645) (lf 1695879)) (node (lf 50031738740763) (lf 105015911309471) (lf 208915598770268) (lf 13893009460)) (node (lf 2886000675) (lf 15906480325) (lf 3522845) (lf 15301640278))) (node (node (lf 1122313) (lf 8707709976289488437388) (lf 6913024035) (lf 3506535)) (node (lf 10182728842672787832836) (lf 136351858475188) (lf 1067481769849749676) (lf 98966247473176)) (node (lf 103914654638229) (lf 581699) (lf 141304358756543) (lf 126456051843126)) (node (lf 3557072901) (lf 663569) (lf 3309867) (lf 139653412798566))) (node (node (lf 86321394720901) (lf 11879694480) (lf 1892455) (lf 3187075)) (node (lf 47830836387863) (lf 103916399665325) (lf 1144045712696787118) (lf 100066027552796)) (node (lf 12819112095) (lf 5973352519) (lf 3227907) (lf 647232)) (node (lf 1026919682161262724) (lf 1540282755446259734) (lf 3522871) (lf 1026919682161262724))) (node (node (lf 1433759) (lf 1387137825643986964) (lf 16644907236) (lf 10201653272)) (node (lf 10330573015638421438472) (lf 35738356244527) (lf 140754200363224) (lf 11543248940)) (node (lf 10625473221738958618640) (lf 1925327) (lf 3260687) (lf 17046683715)) (node (lf 19864535076) (lf 16980386013) (lf 3490121) (lf 19864535076))))) (node (node (node (node (lf 1335431) (lf 1400875) (lf 16980353229) (lf 3260747)) (node (lf 1140957193) (lf 103915996881045) (lf 16040960235) (lf 12080021511)) (node (lf 119309428007061) (lf 69823350956087) (lf 8389615723) (lf 15033794604)) (node (lf 88521223381137) (lf 5436448781) (lf 3178773) (lf 15301640271))) (node (node (lf 13221798021) (lf 1351104630041640972) (lf 141302345441441) (lf 3514795)) (node (lf 1812111379) (lf 105015642742935) (lf 68726792429613) (lf 15301927012)) (node (lf 1286173) (lf 140200551833759) (lf 140754468831420) (lf 16644472884)) (node (lf 11476983971) (lf 1695823) (lf 3211559) (lf 15302656100))) (node (node (lf 1677860873) (lf 7449600047) (lf 1603340847750594628) (lf 3375473)) (node (lf 10268876933) (lf 11584834533905444192282) (lf 8523735147) (lf 10201194520)) (node (lf 8117414155484147122316) (lf 11953940561512599404548) (lf 140203706269886) (lf 12482797626)) (node (lf 55528894275589) (lf 1777813) (lf 3522861) (lf 55528894275589))) (node (node (lf 918828891648401540) (lf 3557187603) (lf 1612349146650951718) (lf 3441021)) (node (lf 86871620378758) (lf 139100906021021) (lf 202317522370640) (lf 13892812828)) (node (lf 12819095703) (lf 5973352457) (lf 3326211) (lf 15435874368)) (node (lf 6912598055) (lf 16711884953) (lf 3350935) (lf 6912598055)))) (node (node (node (lf 2483101701) (lf 10994736881380318601250) (lf 1826911) (lf 3359063)) (node (lf 5435957257) (lf 101167217803412) (lf 1941613) (lf 12482723847)) (node (lf 7969822190145161576596) (lf 34638576148511) (lf 8523833403) (lf 138550008840236)) (node (lf 725166411895472272) (lf 7315628109) (lf 3424537) (lf 2031695))) (node (node (lf 188423) (lf 130304007577765) (lf 9445746397716005126304) (lf 3424613)) (node (lf 15944596496403) (lf 101167352037526) (lf 130307900350637) (lf 2031751)) (node (lf 51129237069845) (lf 175926223028256) (lf 2089087) (lf 12214337590)) (node (lf 3557072931) (lf 909391) (lf 3408169) (lf 17047486590))) (node (node (lf 79174032212100) (lf 11745452199) (lf 130307766132933) (lf 3482023)) (node (lf 12147990677) (lf 11585104749883086422042) (lf 8523735087) (lf 125354526933016)) (node (lf 2214846487) (lf 125358017388676) (lf 141304224751841) (lf 15033909306)) (node (lf 125906229436579) (lf 14832672917) (lf 3473717) (lf 125906229436579))) (node (node (lf 9961593105864873607174) (lf 3959840803) (lf 130857454854310) (lf 3383707)) (node (lf 48930482233365) (lf 139100905906333) (lf 1007715) (lf 126454307012636)) (node (lf 18144022470681) (lf 1477229061658411016) (lf 3482023) (lf 1695811)) (node (lf 100617059360931) (lf 6241869851) (lf 3473729) (lf 100617059360931)))) (node (node (node (lf 4630683653) (lf 129204227498147) (lf 140202833862815) (lf 3490135)) (node (lf 10805715081) (lf 34638307581975) (lf 59930565189677) (lf 1105987)) (node (lf 32437539397651) (lf 69823216672799) (lf 208915598884972) (lf 12080119860)) (node (lf 2617548835) (lf 14832771277) (lf 3244315) (lf 17046683727))) (node (node (lf 1237127) (lf 8707709976289488486564) (lf 7181475939) (lf 3408231)) (node (lf 29139004497941) (lf 136901614297241) (lf 130307497500845) (lf 17046757502)) (node (lf 10478164982626875817996) (lf 175926223028256) (lf 1720444884831944766) (lf 12214517814)) (node (lf 3557138469) (lf 1958095) (lf 3522857) (lf 139653278580836))) (node (node (lf 24740957921293) (lf 16040452263) (lf 129757943210148) (lf 3539315)) (node (lf 30238247673875) (lf 855787295844155546) (lf 140203773452463) (lf 139648178307096)) (node (lf 6375596059) (lf 126457663250566) (lf 3162371) (lf 138550948364346)) (node (lf 125906229436549) (lf 1540282755513507910) (lf 3424567) (lf 125906229436549))) (node (node (lf 1695889) (lf 169328347856932) (lf 136904835916005) (lf 3506559)) (node (lf 10330573015638421454868) (lf 1135011022027194524) (lf 141303956185273) (lf 98967589650476)) (node (lf 35736342732825) (lf 12175328519692063703106) (lf 3162383) (lf 15435874371)) (node (lf 1035923583015338118) (lf 68725718491165) (lf 3375433) (lf 1035923583015338118)))) (node (node (node (lf 13221568645) (lf 1053937981860438178) (lf 141302345490649) (lf 3277149)) (node (lf 14027071633) (lf 1396149973036613654) (lf 7315693613) (lf 1106006)) (node (lf 10404368998033204142098) (lf 140200551866551) (lf 141304224653501) (lf 12080300084)) (node (lf 3422904355) (lf 13758931085) (lf 3178785) (lf 15435874390))) (node (node (lf 1677795333) (lf 4228243499) (lf 106993846205060452603936802) (lf 3539303)) (node (lf 86321931657349) (lf 136351858475160) (lf 1135037413930401964) (lf 100065759117336)) (node (lf 103914654638221) (lf 811075) (lf 140203773386943) (lf 16644489270)) (node (lf 6778429477) (lf 123709085556881) (lf 3326251) (lf 16913465468))) (node (node (lf 95118293082253) (lf 11879678096) (lf 61029808365607) (lf 3219847)) (node (lf 47832447000599) (lf 103916399665309) (lf 1144045712428351662) (lf 102265050841116)) (node (lf 14966595743) (lf 5436399625) (lf 3252619) (lf 1695808)) (node (lf 1026919682631049348) (lf 1777753) (lf 3359035) (lf 1026919682631049348))) (node (node (lf 1695903) (lf 169328347742228) (lf 1925227) (lf 10469212167)) (node (lf 101715094462613) (lf 35738356244511) (lf 140754200363192) (lf 11543273516)) (node (lf 10625612834976808796176) (lf 15705161932) (lf 3293455) (lf 704591)) (node (lf 162730271342600) (lf 15101304989) (lf 3539273) (lf 162730271342600))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118a3e2c2fb0661 0xa623e3c1eb099a 0x7a423187c989e6 0x1f360d280088f97) (w 0x1f3e0c581830105 0xb4617182d10471 0x159a3e8c6650b95 0x145a2b3c0010ad2)) (q (w 0x15b42e647d38a16 0x1f5e1fe85248fab 0xddc2ae86590c09 0x15c42f847d98002) (w 0x1f7613082788fb7 0x18c23efc26304ed 0x1f8e2e787e18c9e 0x42aec55f0ab9))) (q (q (w 0x156c32f85788abf 0x17b23f2c00100de 0x19bc2e947e78cb6 0x18d23f5c5e90fd3) (w 0x72c00447ed8cde 0x1fc614787ef83a2 0xf9c28047f38192 0x198a3fbc2b70feb)) (q (w 0x1fee2f587f98cca 0x88a3fec6650bd5 0x88e11e8239034a 0x199a11ec26304f1) (w 0x6fc13b47ff8faa 0x200e15c87f49003 0x19562b5865509e9 0x9da402c1c504ed)))) (q (q (q (w 0x15a42c04807836e 0xfcc28e458180de 0x202e16f82909013 0x115a406c0cf0521) (w 0x194c27a480f8356 0x63404146538ae6 0x204e064828e9023 0x20562e586650b19)) (q (w 0x222e8c5710ba1 0x17a240bc1cf03ae 0x12cc1bf48198cde 0x19cc32d86129037) (w 0x175e32d85d68c27 0x102c296481d8ce6 0x15c433c481f896a 0x206a2f8c5f10a66))) (q (q (w 0x5dc19c481b895a 0x208e26584e49043 0x20962b9860f07b1 0x19ca413c3c908b5) (w 0x19b2414c6390cb6 0x20b6315882b8cde 0x1772417c817051d 0x196c31c45dd8ae2)) (q (w 0x19b640c866c8c73 0x74c14548198a6a 0x20ce41586469063 0x116a41ac7f90c91) (w 0x17ac19c4837879a 0x20ee1f385029073 0x1fec19c483d8572 0x210623b84fe907f))))) (q (q (q (q (w 0x1162421c40b0a51 0x1f6c19c4845878a 0x21262f48330908f 0x180a2b9c5d30ae6) (w 0x1bc1bb85790cbe 0x212e33786468ba7 0x16b2426c1650245 0x205c148484f8fd2)) (q (w 0x214e336833490a3 0x140242ac47709f9 0x20641984857856a 0x216606483d09033) (w 0x18ba42dc6910011 0x21762e1862f8cb6 0x16e242fc6950011 0x1a1400445b98cbe))) (q (q (w 0x21863e885ea8d0b 0x22431c4b50a4d 0x1ff431648658d12 0x219e35780088ffb) (w 0x11322e0c6650b81 0x2176253822d10ba 0x1924434c6650c59 0x171632785c490d7)) (q (w 0x15c42ce486d8cd2 0x21be2b785ce8b3b 0x92c438c15d0105 0x21d6130827a90e7) (w 0x145a43bc64f0cd1 0x22436c22d10da 0x142c28c48798346 0x1ff63fe844c90f7)))) (q (q (q (w 0x21f628284a70a2d 0xcba2b5c56b1071 0x15ac2e5483985f6 0xa2a2e5c27f0ad7) (w 0xe6c292487f85d6 0xc9c1564881873a 0x21fe0e5887e9107 0xbac442c1cb0521)) (q (w 0x222617382d4910f 0x18d2445c54909f9 0xbe419a46359096 0x78410381a89097) (w 0x14a2446c2990592 0x1014294488f85da 0x224e19082d29123 0x14a244ac31f0559))) (q (q (w 0x2266205889785ce 0x1db22b4c5690c15 0x7840d4489b8622 0xc841918082913b) (w 0x22862a48528913f 0x228e25884b906fd 0xb4a452c40b0a5a 0xbec16548a78636)) (q (w 0x180c1bb48a984d2 0x229e10988a68c07 0x22ae090831d05a9 0x1462456c8a70106) (w 0xc4414d48af89e2 0x1c9c0df87b29163 0x22d63f182769167 0x22de27784f10896)))))) (q (q (q (q (q (w 0xb2245cc4f10a6d 0x10d423148bb8a1e 0xc1c26587ca917b 0x96412982d2917f) (w 0x145a460c48709ba 0x230e131827d0ffe 0x1122462c5050a2d 0x18041bb48c7886a)) (q (w 0xc1c19846018ab2 0x155c32e85869193 0x17922c3c001017a 0x1bc18c857d0c86) (w 0x167c025817c8633 0x90c03785770ab2 0x156604881fd040a 0x66e130819b0391))) (q (q (w 0x7660ec800503bd 0xf420efc66f0c1d 0x48a2f2c3fd07c6 0x2062307c2db02c2) (w 0x7a40fe48cb89e2 0x11242778516919b 0x18b63168663119f 0x145c331c7fb0661)) (q (w 0x1132468c50b05f6 0x7a414c48d3837e 0x20460c2881091ab 0xda4261835108e9) (w 0x13bc224436989d6 0x15bc33386310a36 0x15b62e685cf0ada 0x164a2e6c7e70b1d)))) (q (q (q (w 0x58409245938c4e 0xddc2b1860691af 0x812303c61f0ac7 0xd2422d48d98372) (w 0x23761f4850091b7 0xaaa46fc04b01f9 0xadc15548e185f2 0x239601e820491c7)) (q (w 0x16ba473c1e103f9 0x193c2c848e990d2 0x81407e88eb8b66 0x5dc19948ed8096) (w 0x1816302837691df 0xcdc3f3c7e70b61 0x1eba479c20511e3 0xe7c22d48f58a9e))) (q (q (w 0x16c632d85b091ef 0x16ca47cc7e70409 0x23ee466856f8ade 0x23f62f685d711a9) (w 0xa3247fc1650249 0x3241464901819e 0xd4c21a84609207 0x241e40a80fc920b)) (q (w 0x9d613181bf04ea 0x16522bcc57900dd 0x196c2c745718ae2 0x165624d85168b1f) (w 0x1192318c8770c61 0x37c14d487786a6 0x242e41a84ec9213 0x21bc2d9490d8a2e))))) (q (q (q (q (w 0x21be174828a8b67 0x1f9243ac1bf10e9 0x9da487c0db01ae 0x1fac484491184c2) (w 0x244e17d8269065e 0x21c248ac6310891 0x21c615782ad04aa 0x9e248bc2610539)) (q (w 0x18b240ac0fd102a 0x23a4224462d8cca 0xb6a474c435119a 0x173419c4919843e) (w 0xad4156491b81f6 0x247e0f082b0923b 0x1402490c1bf0409 0xb7414849238aa6))) (q (q (w 0x249e3f58332924b 0xf42305c60b06ed 0x1fb42d6492987d6 0x24b63f686609257) (w 0x17da497c3e10f49 0x19642fa493183be 0x19742ab80008beb 0x17c0c381488aaf)) (q (w 0x24d628285369267 0x20a49bc48b043d 0xc9c04149398d22 0x984403493b864a) (w 0x24fe13088d4927b 0x15f24a0c1bf0e11 0x141428c457d8c86 0x7a426584669287)))) (q (q (q (w 0xed41d88430928b 0x252626184ea928f 0x167a4a5c4d30a85 0x167e03785770cba) (w 0x253620984110ba5 0xb4a4a7c1bf0d9d 0x254e17189518432 0xaa249cc74b1271)) (q (w 0xac24aac0370072 0x9fa4abc0370072 0x15a42df49598ffe 0x165a2b4c20d06ee) (w 0x157608f80010aba 0xb4a2cbc2170351 0x13cc13d45bf842a 0x13cc224495b8892))) (q (q (w 0x21ce04e887292bb 0x178a2efc66f0bbd 0x85c11b45e38be6 0x156e2ad8000846f) (w 0x157a4afc0df0e99 0x25861338265037a 0x22f22bec57d00dd 0x94c49b49638996)) (q (w 0x14601a8050926f 0x106a20cc3b50831 0xedc26f441b876a 0x13761db84dc89bf) (w 0x7d226cc3b709b1 0xedc26d41f58072 0x7de01c81f689b7 0x3a20fcc03903f1))))))) (q (q (q (q (q (q (w 0xdc07340e9806e 0xf061d883c081cf 0x13a029c03500a5 0xc7c2a3404f806a) (w 0xd1e19d834692cb 0x134220ac3ad0829 0xcfc21f44d1875e 0x7b601881ec887f)) (q (w 0x2302458c2691161 0xbc48748c1876e 0x15661d48558921f 0x22b0c5610001) (w 0x15ec03740018aca 0x15de2bb806e8acb 0x2aa037c57f00dd 0x1614055457b8b06))) (q (q (w 0xdde30483768157 0x10fa1c9c60d0725 0x195c27a443f8c52 0x15ee337857a89eb) (w 0x19322bfc64f0c75 0x193c1c945838c9e 0x161631385fc8727 0x17822fec6270c2d)) (q (w 0x196c2fd45e18cca 0x171e2f985c68bf7 0x2aa2dbc5f30b6d 0x19742bb40ab8be6) (w 0x17ce32f861a8aef 0x180a2adc65f0ab5 0x19642d446038cbe 0x10fe32c843e8b53)))) (q (q (q (w 0x22b0c6430ac1 0x189403740018c4a 0xdde312837680df 0x222ccc5e70b31) (w 0xecc1ab45e78d3a 0xd561d9835486af 0xdfa304c02b0011 0x1adc004460d8d3a)) (q (w 0x186e35380088c2f 0x22312c6810011 0x1a7c00446278d56 0x18ee34680088c53) (w 0x22321c67d0011 0x1a8c004464d8d66 0x195e28588c28c9f 0x156232cc2e31159))) (q (q (w 0x8c032455982a2 0x196e130829880cb 0x1bb232ec2610535 0x141c302465f837e) (w 0x147428b83f507ee 0x19be18f82d28ccb 0xb5e090831d05ad 0x1a0613282670abd)) (q (w 0x1752456c31f05b5 0x98432e82790fa2 0x10cc29e842a9187 0x25a6269848c92cf) (w 0x25ae171805f0469 0x11b24b6c16101d1 0x79414c496f89a6 0x8124b9c26912e3))))) (q (q (q (q (w 0x173407e49758376 0x25e62d8864a92ef 0x1d824bdc1e3121d 0x153c3b1497d81be) (w 0xc36186897292ff 0x15a24b9c1e512f5 0x7f22b4c1e30236 0x8324bdc8d5109e)) (q (w 0xa2a4c0c0010b7a 0x103c21649838396 0x261e3e88806930b 0x32c43349898bd6) (w 0x263602487e49317 0x1db24c7c5b70bfd 0x15c11649918a92 0x264e025820480af))) (q (q (w 0x14d24cac5fb0c95 0xcc433689978996 0x266628783010cdb 0x123c4cdc4c309c9) (w 0x150c2c1899a933b 0x14cc30983d6933f 0x26861a0844a8c27 0x11b4239825709b9)) (q (w 0x269615a828a9347 0x140a4d3c50f132d 0x11dc22b49a9856a 0x21ae43584e49357) (w 0xdfa4d6c1df0b15 0x5dc37549af8e6a 0xabc0b380e69363 0x35407c49b38556)))) (q (q (q (w 0x78414782af015a 0x26d610282030356 0xdfa4dbc1bb0891 0x12cc25689b98e3a) (w 0x16dc2b889b49377 0xc241858564937b 0x27060db85ca937f 0x270e230857f0b9d)) (q (w 0xd461a884c308d9 0x8f24e2c8610665 0x6dc4c949c78ad6 0x272e2d982049393) (w 0x27124a0c1b71281 0x1e324e2c23d0602 0x1d7c1bf49cd88ea 0x274606a82b0939f))) (q (q (w 0x18042ba49d383c2 0x8b4114805b0416 0x180626185428417 0x218413b49d585f2) (w 0x2766256852c93af 0x7b24edc83309c9 0x124427249dd848a 0x10dc22449df898e)) (q (w 0x132c29944918922 0x13942c185ce93c3 0x27962d481ec93c7 0x279e06a82f91239) (w 0x27a60e881cb0c99 0x11ba4f5c4b50a59 0x133c29a49ed8986 0x194a189c50f0626)))))) (q (q (q (q (q (w 0xeb429949ef867e 0x167c0bf49f1875e 0x5440a9853682ff 0x27ce17e833082a7) (w 0x27d60b982ff0665 0x27de17582ed0db1 0x27e61d483af09d5 0x18124fdc3010661)) (q (w 0x156c2af85790992 0x27f606586428993 0x27fe0fe800f0405 0x28060f081ab03f9) (w 0x112248fc2f9123d 0xbe42a14a038362 0x281e25889b8940b 0x3f2504c0d50559))) (q (q (w 0xdfa505c04502ea 0x19042684a0d8f2a 0xc3e187829a8c83 0x80a4e9c9d30405) (w 0x28042374a0f83da 0x8140cb82029403 0xfc0e082049423 0x28564e980fa9427)) (q (w 0x72250bc17b0ac9 0x25cc14d41c98b46 0x78c0fe45a38532 0xfc46c4a19835a) (w 0x286e0ef83da91b3 0x1a12501c4391405 0x1a160eb81d3039e 0xfe250ec1550595)))) (q (q (q (w 0xba438346078c0e 0x5ec19c4a1f8dd6 0x1ad43be85d29443 0x28960f884749447) (w 0xcc2513c5b90af1 0xc2c1994a298612 0x28ae51485d302e6 0x28b633f86e30ba5)) (q (w 0x28be30284390abd 0xc3a0e4c5570391 0x111a06dc26901b6 0x1114329430f886e) (w 0x5360a682ca888b 0x9be13784390ca9 0x53617f814d0665 0x26da2abc40f1269))) (q (q (w 0x28845154a31886e 0x235440e89a69457 0xdb240ec2690622 0xea41d589f9132a) (w 0x28d615a828e9467 0x28de37780cb0c4d 0x24322edc5fd0bb5 0x103c1eb4a398946)) (q (w 0x182a51ec1df1477 0xb2c241811f0b32 0xb2c054811f8592 0x120e12b81f48153) (w 0x26da2ccc47308da 0x6ac0fd4a3f894e 0x2b41578a3503c2 0xad407d80fd01aa))))) (q (q (q (q (w 0xf5c1a885329483 0x9da1a8c1df1056 0x6fc521c5170ffe 0x20d42714a458936) (w 0x19a428b4a478a2e 0x28fc2538a498fc2 0x292e0f48202947f 0x24c61eb893106d9)) (q (w 0x231441ac83509c9 0x208e2c18822949b 0x118c2618a050531 0x13542a14a4f83d2) (w 0x20fe41f851c94a3 0xf5a529c5090c15 0x7a4232863d0bfa 0x23542ed83d694ab))) (q (q (w 0x23a22edca5509e6 0x9b42ad4a558376 0x3643f24a5784d6 0x86c0d44a5981ba) (w 0x125e24b8a3094b7 0x3f2518c4f10a69 0x176252ec03f016a 0xa6a52fc4670afe)) (q (w 0x87a530c261060e 0x3f2531c24f034e 0x3c4bb4a658b1e 0x3e05c85cb0672) (w 0xcd4533c7fb0a2d 0x29ae2c185ee94d3 0x1d4a47cc8f90671 0x29b60f081e908e6)))) (q (q (q (w 0x206a537c7e70405 0x7540044a718e96 0x29ac19c4a73839a 0x29de2a4850094eb) (w 0xad414685210a01 0x81447580fa8a43 0x14a253cc04b11d7 0x237253dc3fd0a9e)) (q (w 0x15242a148dd8572 0x176e1a985da94fb 0x1d3253fc9ad07b5 0x26b407b4a8187c2) (w 0x12c53249ad87b2 0xf2c2924a658bda 0x29ae53584e49507 0x1402542c3530e99))) (q (q (w 0x34442d4a8787c6 0xc1c47e88c89513 0x2a362a787d69517 0x762547c15f0835) (w 0x4f42194a918462 0x153c1ce83990bca 0x16dc4c94a9387fa 0x113454bc633152b)) (q (w 0x15bc4734a998682 0x9fc42d85cf0352 0x2a642f280ad019a 0xbc454984bd0912) (w 0x6fc27d8a8d091e 0x2a4445187510e2a 0x2a62473ca8d0e96 0xa0c37d85e50376)))))))) (q (q (q (q (q (q (q (w 0x1d4424788e705d6 0x153c1fe8a8d0a52 0x30c45182f091cf 0x1f8422683410bca) (w 0x6fc13082770b9e 0xae415b87150e5a 0x123c3a588e70d82 0xff454685290ea2)) (q (w 0xd4c50d48e78a9e 0x2a3453888e69437 0x239c2a78a8691cf 0x29c62d9899291cf) (w 0x239c546c3e309f9 0x15bc4c948e78a9e 0x18d631a84609523 0x1d3a549c45d08f1))) (q (q (w 0x6ac14748e791ce 0x200613088009537 0x9e254ec49f09c9 0x1fac32e4a9f90c2) (w 0x5ac20c47eb866e 0xf5a550c5410a86 0x6fc4634aa383be 0x2a9e32384ea954b)) (q (w 0x19d42ee857f117d 0xc1c27789970cf2 0x23542788996917f 0x18fc31c85dd0ce6) (w 0x132c45f81e908c6 0x2aa63ed8330917f 0xbbc2964aab8cf2 0x2abe53a84ea955b)))) (q (q (q (w 0x16e2bb857500b5 0xcc22bac35308cd 0x17b419c45778bda 0x265c27784609563) (w 0x2ad60d582909567 0x216a55bc1f10561 0x19d255cc1cd03aa 0x132c52648239046)) (q (w 0x1c545448a349577 0x1d12544c1ab037e 0x2af62d885ed1042 0xfb455fc3bd0ba5) (w 0x13ac29983090616 0x26ac3a984cb132e 0xe3c249849b0ea2 0x14144628519091e))) (q (q (w 0x1d5c34787470e92 0x17a4415874511ce 0x17bc2c185eb0ff2 0x2b0e15b82ae9583) (w 0x1d4a562ca7f01f5 0x80c3a881e908ee 0x13c428a4ac79242 0x2b2e28285949593)) (q (w 0x26fa566c8e70eae 0x3bc34083331442 0x174413f82770172 0x6fc566866b0fb6) (w 0x2b3634787470e92 0x1a04567c9bf0665 0x9fc13b80b901de 0x3bc2af8ace95a3))))) (q (q (q (q (w 0x54c1994acf8162 0x9e43408565137e 0x2b440de81af159e 0x1f6c2e88a211452) (w 0x54e330866b1056 0x2b343a884f7101d 0x1b040a98517091e 0x1a3c15a8715056e)) (q (w 0x1d1428287490e8e 0x8120a9c8e70eae 0x172c2e7856f01e6 0x3bc47c40f384fe) (w 0x1c540a980f301e2 0x1d1415b86c1056a 0x3c62a6874e81df 0x3be07780f38eb2))) (q (q (w 0x2a220a9c4cb1209 0x130c1b0844d144a 0x54c3a98a4d121a 0x18bc33087ed0a0a) (w 0x239c3ab88c50cce 0x11dc55d8752901f 0x239c3ab880f0ea2 0x3240e9828e901f)) (q (w 0x2144a683dc920b 0x7bc31e80830bfa 0x3940f0885b08ce 0xbe415682ab01aa) (w 0x2b041a683311452 0x1a3c3a3874908b6 0x124c250848f0e96 0x11dc3a983530996)))) (q (q (q (w 0x126c3a88a810d82 0x1d643488355101e 0x239c3ab874f0a9a 0x1d1407783df0a06) (w 0x128c3a886fb1572 0x1a441aa880f0936 0x239c3ab854d0eb2 0x3bc3a783df0a06)) (q (w 0xd4c1b640ef8e9a 0x113455b8a88901f 0xf5c1ec835901aa 0x18bc4a6893505f2) (w 0xef41dd81df1056 0x198433384cf098e 0x126c4628a4d121a 0x1d1c3a484770ea2))) (q (q (w 0x1d5c28280ef0d1e 0xadc1f4850311ce 0x216e3a7854d0eb2 0x126c0a9892d1189) (w 0x265c4148466925b 0x2896265830903ce 0xef4407899509d5 0x25343094a818092)) (q (w 0x124c51284a11502 0x1d4c1a984cb149a 0x1a3c3a3874910b6 0x15343ac850501de) (w 0x1d3c3a288e70eae 0x6ac4c9485b8e9a 0x17b456085b11513 0x2ae642d86c10662)))))) (q (q (q (q (q (w 0x3ea560c49b1219 0x9da2e6c3330b9a 0x258413c4acd8ba2 0x131c2e9496184fe) (w 0x141c28b4acf899e 0x13342754ad18926 0xc2418585d295a7 0x132c1a9861295ab)) (q (w 0x248438a46138822 0x19ac2db804b137a 0x11dc3a8849b118a 0x3bc28186130ea6) (w 0x14143a6885b0d82 0x1d5c3a7854d0eb2 0xd443304ad791ce 0x6ac2d6899295b3))) (q (q (w 0x126c3a889ab06a2 0x1d4c56c88c5091e 0x239c3ab85050c26 0x3bc56b84f70822) (w 0x15343ac885b0d82 0xd463a783e30e9a 0x29642ad80b101f1 0x28441858579037a)) (q (w 0x2ae45108a291326 0x1a3c3a387490096 0x1d3442d86c101de 0x1d3c3a2854d0eb2) (w 0x2b5e2db85710fb6 0x17b405b858f1415 0x128451585d30c0e 0x19ac5688519118a)))) (q (q (q (w 0x1d1c3a48ad715b3 0x216c36080ef0d1e 0xc2c18483510a0a 0x1d6447387571572) (w 0x2b6e3a787450a9a 0x80c2508abd0c0d 0x7845688519118a 0x1c544de82ab0cd6)) (q (w 0x12c55c82f915b6 0x1b0407787470e92 0x1d64282874510b6 0x1d3c47387570a9a) (w 0xc2c56c49bd86a2 0x1c5455c8ad70612 0x1d241a889bd056a 0x1b04077868f0e8e))) (q (q (w 0x1d64282874510b6 0x239c3ab874f0a9a 0xd460df81fc81df 0x6fc22688b71491) (w 0x90c0b9831890b7 0x80c51083390662 0x2ae624a8604937b 0x1d3a485c90b0a39)) (q (w 0x2b5e2808abd87c6 0x126c5524ad981de 0x2b764ae827695b7 0x24842d787d110d2) (w 0x26f256fc49b037e 0x2a7a4dec7db0b6e 0x156c34083310162 0x5cc2bc85650632))))) (q (q (q (q (w 0x2c413c4a9f82f6 0x15e42b2855b0d02 0x2b8e07382b095c3 0x3d2572cad9056e) (w 0xffc21649d193a2 0x2dc57286df082e 0xce42f6858f13a2 0x6f40f081e7153e)) (q (w 0x1d244c98a110406 0x14bc149868f0e8e 0x2b7c3a888550ea6 0x1d1415b86c10096) (w 0x3bc473875715b2 0x2b4a4e8c74f07c6 0xffc18c84330772 0xce451086df02e6))) (q (q (w 0x16c42f688210662 0x1d4c4de865113a2 0x12c56f875110aa 0xadc360874f07c6) (w 0x1d5c347874915b2 0x1d14077829311ce 0x2e434049bd8a5e 0x9fa4e8c27f04ee)) (q (w 0x2dc0bb8907920e 0x3741f080fa95a7 0x79c5708a9f0e9a 0x80c42a81bd0ea6) (w 0x16c43a882051422 0x17b456f87d10b1e 0xf8c02580850bd6 0x1d3c17c893b0662)))) (q (q (q (w 0x1a3c3a38749137a 0x239c3ab874b0d22 0x3bc3fb86c10526 0x2b824dec52f0e8a) (w 0x1d4c40781e7077a 0x3ec101885501ba 0x16c42fd8751035e 0x23e400787d10b1e)) (q (w 0xf842f585ed15be 0x1d3c19c83e30096 0x1d5c34787470e92 0x3bc3fb86c111ce) (w 0x1d344de816d0e8a 0x28ac4a685f0937b 0xd4c3098a81144a 0x1d342f8c4cb07c2))) (q (q (w 0x132c52684a10926 0x2b7c3a888550ea6 0x1d243a783e30096 0x1fdc360868f0e8e) (w 0x26f43ac850501de 0x26f647387570e8a 0x1c5407782b515ad 0x35415740ef937a)) (q (w 0x14543fc8610937b 0x5a60b480e8953f 0x1cb456bc307117d 0x1fd256cc74501de) (w 0x2b6656c875901e2 0xf9c572c4770a05 0x145c3fd88c895cf 0x1d5c574c5050936))))))) (q (q (q (q (q (q (w 0x1d64077872d11ce 0x1d3c3fa854d0e8a 0x2b643a98ae70ea2 0x126c2264ad98d82) (w 0x2bae473875715cf 0x1d5c27784430a2d 0x144c329444391ce 0x239c3ab84430892)) (q (w 0x126c2b6444395d6 0x1f543f086670886 0x6fc40085c90b9e 0x1cb413088e70eae) (w 0xf9c27e444381de 0x9dc47d85ce8a27 0x3bc396856d84c2 0x215247dc2b90e2a))) (q (q (w 0x5e405e4aeb87ce 0x15842ad85890af2 0x1a3c3a38749014a 0x1d4c47d81af037a) (w 0xcc4182830315d6 0x1d4419c80ef0e5a 0x1d1415c87150886 0x1d3205ec6c115b2)) (q (w 0x1242b2855f01c2 0x9e42e7856f0406 0x1a3c3a38749017a 0x23ec0d781bd03d2) (w 0xc0c575875304c2 0x110c3a88331060a 0x2b643a282b90e2a 0x2f6077872d0d82)))) (q (q (q (w 0x16842af80b302f9 0x80c024857d0aca 0x17643e8856f04f2 0xc1405e829d0baa) (w 0x1d2419883390606 0x6f40f4868f0e8e 0x1d4c13088fb035e 0x1c54221875115d6)) (q (w 0x2b6436087450572 0x263205ec0ef0e5a 0x80c1818305014a 0x16c446a829d04f2) (w 0x17ac2f687e90fa2 0x6f40d780bd0bd2 0x2bac3a981e911f6 0x1d1c3a484430ea2))) (q (q (w 0x1c5413087450d1e 0x1cb43608ad90572 0x12410140bd81de 0xc0c18285790887) (w 0x1cb434787490cb6 0x16c42f487e901de 0x267423745618bda 0x7a43a9846f9356)) (q (w 0x6ac077872d03c2 0x1584052855a8b13 0x9843478747053a 0x17a43f480ef0e5a) (w 0x1d440de81af0b12 0x160c400827704f2 0x9842f585ef0fa2 0x3ca2b0c0ef0e5a))))) (q (q (q (q (w 0x1cb42b08331060e 0x1c5405e84f701de 0x1b0456c82b90e8a 0x3ce2848518817b) (w 0x23722b0c3f307a1 0x1fe428b45898a9a 0x26363fc85ae91f7 0xf424cec1bf11d1)) (q (w 0x9845454ad98186 0x132c24d89da9517 0x208c4cb4aeb932e 0x2bb627885169047) (w 0x16b43f68a8508c9 0x1cb40f4804b0406 0xa72542c0bd01de 0x1fa454284f312be))) (q (q (w 0x2f402582030b5a 0x257e077872d03d2 0x2032542c5b10aed 0x2bc2af4aef85d2) (w 0x5dc33280f515e3 0xef44b98aef0dbe 0x1fe42c7858309da 0xcc42f585ed0bde)) (q (w 0x6ac0dd87150df6 0x264c5088a13158e 0x1d1c3a48a850406 0x12c077872d0d1e) (w 0x11dc3a8849b017a 0x257c3a988e70eae 0x2b4455f84ec8ccb 0x17ac2f787f90b06)))) (q (q (q (w 0x20fc41083f507ee 0xe542194a8582ee 0x134c26b837f0f9e 0xffc06783d10a86) (w 0x15341f185010576 0x3ac077874b0d22 0x26541b74abf817a 0x2afc3a7499589da)) (q (w 0xc143ac8a850dbe 0x199417c8303060e 0x1d4c23b87510936 0x1a3c3a3874912be) (w 0x3bc39688e70eae 0x153427e4665817a 0x80c427829e8d1f 0x1d264ed85348e8f))) (q (q (w 0xd5406f8a6d0e8d 0x199402586910e9a 0x2f607780bd0e5a 0x1d6433280f109f9) (w 0x3bc39680bd060e 0x9540fa40bd957a 0xa74279846481df 0x186430a85dd0afe)) (q (w 0xd4c332c3db01e3 0x1392348c0df07c2 0x1d123a6c7ed0c8e 0x78c3f240bd817a) (w 0x188c20a475183ca 0xe3c2408606882b 0x146449a853507da 0x2dc3fc8673118a)))))) (q (q (q (q (q (w 0x242446185d50bae 0x175e130850501be 0x23122abc82b0aad 0x209432346238c62) (w 0x141c24c85168eaf 0x239e1a983d6904b 0x112a4afc0bd0ea9 0x9e24edc27709e6)) (q (w 0x1a042ad8a6d8166 0xce20dac1b5038e 0xfdc55c41c782f2 0x22bc2af851707ea) (w 0x2cc05d84f104ca 0x3ca542c27f04ee 0x2ae630280f387ea 0x145a517c437145d))) (q (q (w 0x1a4224ac507092a 0x2424368469183d2 0x73c1454abd91aa 0x23de1d188f6957f) (w 0x2b1e12882550351 0x14da40dc7911035 0xeec1de882b129a 0x133c28b8ac10cc2)) (q (w 0x141424d8749098e 0x2bd6013800895e7 0x7c424389ab08aa 0x11dc23989a308da) (w 0x1b9e373837e95ef 0x1f443fc8ac904ed 0x256e317895a9593 0x44a1abc46b06ad)))) (q (q (q (w 0x44a00dc10f0036 0x10407e446b809e 0x5840734af98172 0x1d54180876882c3) (w 0xed42a0475585c2 0x128c37c4afb876e 0x2bfe24d88c695fb 0xa32311c49b0c46)) (q (w 0x126c5264b0185be 0x2c1628580bc9607 0x22f2575c50515d5 0x191c15587ed03c2) (w 0x126c57584e505f2 0x128c4624b078996 0x2c2e24582da9613 0x2c3624d8a4915fd))) (q (q (w 0xaba587c0d10011 0x145a588c0370072 0x18d42714b05960a 0x2c1616f8b048c6b) (w 0x186a589c31f0a85 0xaaa58ac6ed0196 0x1f620b3c2af02ce 0x240258bc343068a)) (q (w 0x10d443b4b1985d2 0x2c6e3fc851c90ef 0x2c760e2849f118d 0x1ed21aac03b06a9) (w 0x3344334b1f8946 0x13a604884e89643 0xdfa42dc49b10b5 0x29fc07b4b238f32))))) (q (q (q (q (w 0x196a592c35307c2 0xbec4614927924e 0xf405681109187 0x177427a4b2781aa) (w 0x2cae0d381f69653 0xb8c0a480610c2d 0x8de0e68236965b 0xd5a032c39f00c9)) (q (w 0x1e441bf43578072 0x2cc63a5837e965f 0x8da4fec0c113f9 0x2c444384237895e) (w 0x1b963728a2c90e3 0x184a511c7971445 0xeb44a646138a1a 0x28b60178a58929b))) (q (q (w 0x2b3a3a8c0310ea1 0xcec58b4a59875e 0x13261d784c8959f 0x96e12d807504bd) (w 0x97e25d837b0981 0x27b225dc48905b5 0x2b3431f44c183c2 0x6fc13081e908ca)) (q (w 0x27b621a82b70e82 0x1512566c2e305a9 0x167c0be4b1785f2 0x6f40d7855e8b3f) (w 0x2c060608b009667 0xaac0d482510655 0xc1c39d4b3582ce 0x12241694b378f6e)))) (q (q (q (w 0x2cee0d2863a9673 0xa4259ec5b70409 0x11407d4b3f83ae 0x2d0e0e782909683) (w 0x2d1625381bb10d9 0x24d25a3c04b12e9 0x74c5774b4985f2 0x2d361ca83d09697)) (q (w 0x7b25a7c4cb10d5 0x73c31d4b518b4e 0x2d564068b5383ae 0x9e205dc0bb0d01) (w 0x2d5e3e887f9115e 0x1c825acc3110531 0x1ce25adc72b0d1e 0x1d8a5aec7430a9a))) (q (q (w 0x14a25afc76d0a9a 0x15245b0c5270742 0xcc4430880096c7 0x2dc0bb85ca96cb) (w 0x1ec4545876496cf 0x1c925b4c7230e76 0x12dc1bf4b6b932e 0x2dbe0e58aee96db)) (q (w 0x7a436189270d79 0x249e39c87a90d22 0x1cdc3ce88e90f3d 0x17c0a4816d124e) (w 0x123c23983c3078e 0x8e40d581a3039a 0x154c44f805f12d6 0x2dbc10a82e3000e))))))))) (q (q (q (q (q (q (q (q (w 0x13fc1aa850305f2 0x229617188a4924f 0x22945b782bb124d 0x1b440258ade924f) (w 0x1e9a5b8c7250f62 0x24b65b887af125a 0x1e743cf86230f49 0x24b43d64b718f46)) (q (w 0x7341aa847316e2 0x20c4b581ab0346 0x249c33782d70636 0x2dbc10a800705c6) (w 0x8cc24642d7914a 0x19641968ac704b2 0xdfc44f82d902c6 0x1c171806300be))) (q (q (w 0xd5423a4233842a 0xcb2493c487065b 0x25ae44f892d9182 0x1ce43b180df0fd5) (w 0x1e6c0b686cd0e42 0xe64051892d063e 0x11e4493837f12d6 0x8e411a84510346)) (q (w 0x1417182d700a2 0xbe45b78215000e 0x2d943b140518466 0xb5e3d387210e72) (w 0xb623f5c4af16d9 0xb5a4b5c21505c6 0xb5e3f582f916de 0x1eb43d38af30f35)))) (q (q (q (w 0x1a843b987830f5e 0x2dc60f8892c96db 0x11e427f82a10351 0xb5c337855316e2) (w 0x2294171822f0fd6 0x2db2028c051042a 0x264c35f422f85f2 0x17ac3e8827704c2)) (q (w 0x1af216bc5ed0b62 0x16c416b8b6d9326 0x8bc18f83310bda 0x6ac17c88a516de) (w 0x854028823b039a 0x1463b182e30466 0x8be0e684b711b5 0x14617180510b7d))) (q (q (w 0x43408a82a312d9 0x21cc12580830132 0x19bc2a942d782c6 0x154c27e48db8fee) (w 0x25b61f3892d08f2 0x1d043da88e90f75 0xcc456485ea96e3 0x1c4c47487249593)) (q (w 0x1d8c5b88ac90e46 0xfcc204837f124e 0x236c4b6889f1266 0x123c3f581ab0346) (w 0x8cc16b8239046a 0xf9c16982d905f2 0x1c17180510186 0x1464528b6f042a))))) (q (q (q (q (w 0x14144cb882d15b5 0x1dac3b687650ece 0x14144cb482d8e2e 0x20ac4348adb0f6e) (w 0x236e19885e90bd6 0x27b431f8a950da9 0x1ed41a981bf02a6 0x236e46d87c30f46)) (q (w 0x1cac3918aeb0e51 0x1ddc57948db91b6 0x1ec43cf86a90f16 0xbe446d87bb0f7a) (w 0x11e43478503105a 0x24b2416c2f907c6 0x85411c82350346 0x10ac050808291b7))) (q (q (w 0x106c46d88730496 0xb4c16c8163000e 0x30c15d48db842a 0xc7c28087cf0292) (w 0xffc1f1854d0642 0x7343f5823a924f 0x249c46d882c9267 0x24cc5b783ff114a)) (q (w 0x1441f182d30466 0x1461718007042a 0x208a416c3ff0855 0x1f043dc87bf0a0a) (w 0x1ee4474873e91b7 0xbe446d831f0f66 0x249e171884311b7 0x25b63d9849b0f7d)))) (q (q (q (w 0xb8c10a82331266 0x24cc028892700a2 0x8cc1718843042a 0x85449980511166) (w 0x249e5b7823305c6 0xffc4b383c70291 0x20c05085550aa2 0x21cc125896b02c6)) (q (w 0x1c11988a500a2 0x236a050c92705c6 0x8e411a848f0356 0x85449980510142) (w 0x28611988a505c6 0x16fa11cc4cb1605 0x16fa050c2e30142 0x16fa119c2e30466))) (q (q (w 0x2d943b4455585c6 0x21ce39387b30e7e 0x21ca427c84f0cb5 0xb8c10a893303e2) (w 0x284119805116de 0x1efa050c55505f2 0x17aa439c8a500a2 0x1da44b683310c5a)) (q (w 0xb8c49988730f66 0xbe411988a500a2 0x2840d481ab0aaa 0x27944df4051842a) (w 0x8ce1f4842a8143 0x199c279862f0891 0x2adc07f82aa8aab 0x141440c40ff83e2)))))) (q (q (q (q (q (w 0x1f8433388ce8c5b 0x80a439c5cf0faa 0x6fc39248a58b6e 0x126c47448db8f62) (w 0x249e5a788c691d3 0x24ce3dc84cb0f81 0x259e19887fb10f9 0x21ae24f886b1639)) (q (w 0x137a4b5c54d0831 0x153c44849e584b2 0x6fc45a8aa49123 0x2a943f187de93db) (w 0x2bec3cc47e3837e 0xedc1d9846c9593 0x2bee1a9878095b7 0x23245a7c7fb1189))) (q (q (w 0x2dce0db822896e3 0x244a5bac8b50891 0xbe42a34b7782ee 0x2dee052829c96f3) (w 0x141459889650f31 0xed41bc83b70a16 0x1fbc4d24b3186fa 0x7dc1584b7d8d3a)) (q (w 0xb6c173812296ff 0x23125c0c07f05a6 0x7442f34b83891e 0x9a45ac4b858396) (w 0x2e1e0f4829e96b3 0x2de2405c0cf1015 0x202a5bcc3b5076e 0x74c4924b898356)))) (q (q (q (w 0x2e36170828c9717 0x9fa5c7c2b30519 0xacc1474b91836e 0x29be0f08a6e9727) (w 0x1e225cac7f70d91 0x1e3456d847716ca 0x2e5e564830715ae 0x2d425ccc47715b5)) (q (w 0x232c006855b099e 0x24841a8826504ce 0x1f442d8827704fe 0x1a6419885eb0bda) (w 0x2e5c5a8c1bf0ede 0x2e6e3c68b990f12 0x22643738b671729 0x1e545cd830112be))) (q (q (w 0x2e5c39a837d06f2 0x1e345cc8789037e 0x1a0404789be972b 0x29144868b510022) (w 0x141442d849b15be 0x1e345cc8789172a 0x2e5c3b78699074e 0x2340478aae90b7)) (q (w 0x14cc1f68518811f 0x191c324882b0ff2 0x25343c04aaf8a0a 0x2e563b7869916a3) (w 0x5b41f9842f0f09 0x1f6c3fc83390a32 0x2e544f086790ce2 0xc241d883b5011e))))) (q (q (q (q (w 0x293424984a10a0a 0x2b840be408f8996 0x81450880f3037a 0x17442db87f90672) (w 0x1dbc33c86710fb6 0x1a641d3857d0b42 0x5f45a8853282fb 0x1dbc34c83a70ba6)) (q (w 0x1284282830b0612 0x23c2658a4d0926 0x238a0bec3bd10b6 0x28ac10186c903c2) (w 0x194455787db0b6e 0x124c047817d09d6 0x1a641d38a4d0942 0xbe442d84cb0ede))) (q (q (w 0x218a047cb970e6a 0x6dc381817d85ca 0x10be49082050f12 0x1e22299c4a516e5) (w 0x149c24784b5154a 0x2d9c02d457d85ca 0x1c0c0db82270a66 0x10bc024803f0afa)) (q (w 0x19242e385b710d2 0xc2434c83a70ca2 0xadc36482070616 0x1e545c08b2b0556) (w 0x20442d845d011e 0x1cd417c830112be 0x6dc5b3403f972e 0xb9c38186e7085f)))) (q (q (q (w 0x1394247852705ca 0xaac15b86c9007e 0x23c3ca8b811656 0xde417c830112be) (w 0x2e5c39a808106fa 0xfe42d84cb08ba 0x232c040c9890661 0x17ac434857c811f)) (q (w 0x1e544cc833112be 0x132c04787030c5a 0x1f6201fc85b007e 0x6f405384a107de) (w 0x145c28c8ad10332 0xb2c16487df04f2 0x17ac2ef87d10ff2 0x2b22299c3310bd2))) (q (q (w 0xf8c4a3403f807e 0x7d60d381f48afb 0x16863c68b990f11 0x23b201fc03f0ebd) (w 0xa2c14681ab015a 0x4f454d88f890b7 0xf84025816d10b6 0x1e042be81890d92)) (q (w 0x216e3af803f0e3a 0xec41da83ff0851 0x2b6c348878c90c7 0xad439a886309f6) (w 0x1c7442d82b90d92 0x23e227dc781007e 0x13ec3c2485b8356 0x218e15c850089f7))))))) (q (q (q (q (q (q (w 0x1dc46e818f0af9 0x13ec01f871d00fe 0x128c526403f8f0a 0x273203fc4cb00ef) (w 0x1e240ed8b0d0346 0x13ee0d583b3076e 0x9427d8abf0bcd 0x1e642a6878489f7)) (q (w 0x126c2f3cb710afb 0x2df439a88e38f12 0x16924a3c75f007e 0x9ac136819b0002) (w 0x16c446a81fd13fe 0xcc42f485ed0fd2 0x7a456b879916f2 0x251c2208b990f1a))) (q (q (w 0x1dbc34c8b7d0e6a 0x1e120cdc2250ebe 0x16963ca826b8a9e 0xfa0cdc03f0336) (w 0x13ec146426b84d6 0x13ee15a89a51662 0x1e54381807f0af9 0x251e01f819b04d6)) (q (w 0x251c3c68b9911c5 0x9ac3ca84fb0e6a 0x66e3af803f0336 0x13ee3af85e7007d) (w 0x11340f0836303fd 0x199c2db862f08ea 0x2cc428b8a390cd6 0xecc1db84fb0e6a)))) (q (q (q (w 0x2e643c481bb093e 0x28d21d9c03f0b4a 0x208436480c9170a 0x145c39a866b0fb6) (w 0x1d2c24d84fb0a16 0xbac16e86e70f2a 0x1e241d9870305d2 0x1d7c1be83791732)) (q (w 0x8e42be43b38336 0x13ee1d9878d007e 0x1e142a689990f31 0xecc3c6875f007e) (w 0xae441745e78e96 0x1394265857c8e97 0x1d2a471c5ef0b06 0x2084364874b8192))) (q (q (w 0x1b9c38184a311c6 0x1e242f382df05ba 0x1a741be837909f6 0x1e340cd875f007e) (w 0x214c4d3419b8766 0x66c2d243b38602 0x155413b419b807e 0x6fc24d8873150a)) (q (w 0x1e543b78699074e 0xde41be86e704d6 0x18b227dc19b0e3a 0x1e6415584cb05f2) (w 0x257c39a8965056e 0x7f43ef891103c2 0xed41db85b10faa 0x13ec3c48b990f1a))))) (q (q (q (q (w 0x9ac3ca8b670d92 0x1c741bc837d0dce 0xfcc4a143b78336 0x1e142a682330f32) (w 0x199c19c855582da 0x2d9c36483b70bda 0x1e5401f83b1076a 0xde41be86e704d6)) (q (w 0x1b221dbc19b0e3a 0x199c41083390aaa 0xfc1d883b50bda 0xdf4373826b0f2a) (w 0x2bec233455586f2 0x1e3415b82ab03c2 0x1a0455c45e79732 0x2dc2f582790ff2))) (q (q (w 0x12842f386c91042 0x18b452682f90926 0xe9c54584cb0e6a 0x9ac3ca876f0d32) (w 0x1e341bc837d0dce 0x6f427d87891732 0x1f540cd871d076e 0xfc2be85550c72)) (q (w 0x132c2f3426b8ebe 0xd443c48b990f1a 0xcc417c82ab03c2 0x19ac3f687db0b6e) (w 0x8cc1f989430cc2 0xed43af85530312 0xadc135803f0762 0x66c38e85110a5e)))) (q (q (q (w 0xd4450181ec86f3 0xfc1bc85a483db 0x1e521bcc03f0afa 0xdf6247849b155a) (w 0x2cc424984a10be1 0x15343ca87990ebe 0x1dbc34c83a70a9e 0x1e341bc86c9007e)) (q (w 0xdf21bcc7851732 0x127c3ca87030816 0x9ac1bc87890936 0x5b41f1882c86f3) (w 0x153c3ca875f107e 0xec41da83790f0a 0x181a1bcc26b007e 0x2e643c689e10822))) (q (q (w 0x23141c7849b0f12 0x17ac41587f915a2 0x10ac0b683390bd2 0x1dbc1d383b1076a) (w 0x1e641f9826b024e 0x153c3ca875f0a9a 0x2cc41f1803f0f0a 0xfc3c2854f0f2a)) (q (w 0x1682135c78106f2 0x1d7c2828ad7148a 0x153c2a687950f32 0x9ac39a8261007e) (w 0x24fa01fc19b0e3a 0xfc3c2419b8ae6 0x18405f8148807f 0xde6176884284d7)))))) (q (q (q (q (q (w 0x9fa1bec0c1171d 0x49c09140bb8176 0xec62518516874f 0x80a1dac7510539) (w 0xfdc28e43b7807a 0x142c1d844fb8942 0xfe01f87908763 0x14021bec2ed06f9)) (q (w 0x15f61f485558a9e 0x1b9a2d0c3010665 0x1cfa2d2c40b080e 0x275c19c45e7855a) (w 0x1a662a988548be3 0x11ca34ec1b70e15 0x86436c46c98072 0xdfa2d2c40b0b4a))) (q (q (w 0xd2c1e8437f807e 0xfc3e74703819a 0x20e01f80828e3b 0x204232cc03f0cb1) (w 0xfc4384735807e 0x1dbe01f889e8ebf 0x1423c0c03f1275 0xfc16b4051807e)) (q (w 0x1e1601f87ea85af 0xdfa01fc03f1145 0x1e1422b47898692 0xf4422785248f1b) (w 0x1e5617788428f23 0xdfa3ccc1bf1325 0x227410147cf880e 0x20461f0879e8fd7)))) (q (q (q (w 0x273a416c407139d 0x58416a48538966 0x15242a687ac90e3 0x227447a87c2913b) (w 0x5660ac80fa913b 0x2cba44fc1ab08b5 0x26ca451c4b7095e 0xf843d048e383e2)) (q (w 0x24ee439827691eb 0x1492381c4090e05 0x259620389478966 0x1f5c4c4c4ad06fd) (w 0x10044a349cd92ca 0x275e269837e928f 0x1162515cb4d0865 0x12cc1bf4a858f12))) (q (q (w 0x12c41bf4aa5895a 0x2ae601f852c955f 0x116a564c31f0561 0x134c23a4adb895a) (w 0x12e4206852c95f7 0x257a586c95106fe 0x4b41654b318602 0x20d641a8516825b)) (q (w 0xab40f980e50105 0x2d3658887810556 0x6425a8c04d0229 0x7c42394b7980ea) (w 0x2e06150854696fb 0x45256cc40b15b1 0x11dc2394b8587ca 0x2e565578706971f))))) (q (q (q (q (w 0x25a25cbc2e50a4d 0x29c2c34b998432 0x2e6e0c38082814f 0x29225cec3030661) (w 0xee41b74a498936 0x75422d4b9f8866 0x7c41554ba1869a 0x245428b4ba390ce)) (q (w 0x129402c822c974b 0x1296257845a80b3 0x2a2556c40b1559 0x61c3af40a9943a) (w 0xc6c15841098212 0x21844fd4a1d83e6 0x2ea60db8ba78fbe 0x13a4edc86913b5))) (q (q (w 0x18c42264bab80e6 0xcac00e8baa975b 0x3060608b01051e 0x2c060e781d710cd) (w 0x9da5d5c0c510cd 0xb944f540bb8176 0x2ec659980ba975f 0x2ece0b881790ac9)) (q (w 0x29a080c1010211 0x2942c340a7802a 0x2ed60e8864e8213 0xac4169824f03ed) (w 0xac40d382d2976f 0xaa412782d29773 0x2ee45db42a98636 0x236046859e976f)))) (q (q (q (w 0x2caa5dcc2190919 0xb4c1558b2b849e 0x1f4445c88069777 0xcc42f485eb1056) (w 0x2efe1f387aa977b 0xa3a0c0c1811735 0x2de41954b9b818a 0x25344f04b7982ba)) (q (w 0x2f0e0cb84649783 0x43c15480970105 0xb8414542a98222 0x2f16251851c8517) (w 0x2f1e5148bb30671 0x29b65d8826714d9 0x73c0044bb1978e 0x9fa5e5c34d1793))) (q (q (w 0x6dc1988bcd90c2 0xb8c4a88b2e979f 0x1f6c2e88bb097a3 0x193a5eac66b17a7) (w 0xb9437b4bd783ae 0xa9c59c837e97b3 0x14b4154839d125a 0x30c2058ad91156)) (q (w 0x48a153c2b71622 0xaa615682d501ca 0x2e9a153c2e7054d 0x12c44e748ab837e) (w 0x154c3fb492d8972 0x2f7634289a497b7 0x2de403a804f0229 0x68c0b382ab0656)))))))) (q (q (q (q (q (q (q (w 0xa3c1e880270012 0x2c440648521171a 0xdfa1bec37d056e 0x229c20384df1772) (w 0x148617284b513d6 0x7f4453c92b08cd 0xbe415581e11257 0x1c1c5bcc1b7011e)) (q (w 0xd4c4cc874f0a42 0x140c3d484790996 0x13bc5ba4521856e 0xadc1544b7589e2) (w 0x1f4405d85648553 0x17ac2678413010a 0xcc40478bbd0106 0x23e17c831b063a))) (q (q (w 0x16bc10385c116e5 0xaac0f083510c1e 0x6fc24f808f055a 0x112c2088ace811f) (w 0x13cc13282671172 0x1f4443482770922 0xcc42f485eb1056 0x1c1c17282a905f2)) (q (w 0x1d3c15386eb011e 0x2b943d381bf174e 0x1dcc3c1879b0a42 0x2efc15b86a30d42) (w 0xdf43b187210f56 0x1eaa047c7ab177e 0x167a047c08f17b6 0x442153c3390112)))) (q (q (q (w 0x132c43542a9806a 0x84410b84dc8897 0x7c40e681a908ea 0x1445c887108a43) (w 0x1eba435c23d0eb2 0xc04396408f811e 0x784238472d860e 0x2442cf44718986)) (q (w 0x11b40d1848297b7 0x8c1a7448388e6 0x2f7e15c8b8c8047 0x189a43bc1e910ed) (w 0x219a5f0c1cf03ae 0x1cc0334be383a2 0x28c6518829880cf 0x22f25f2c1e916b1))) (q (q (w 0x2c740f648bd83d2 0xae439241ed893e 0x24d258ec8550a02 0x2f9e1838aa90cf2) (w 0x48a5f4c2b91245 0x143452c416382c6 0x26aa286c5390a6e 0x11dc24189a3095a)) (q (w 0x2bbc5b78be28a73 0x2fae01f8aac97c7 0xb625f6c3550a71 0x1b9a0b1c2d302c6) (w 0x169410c852d0972 0x2f7a2d2c2e502c6 0x8641bf4bdf8192 0xb8c00482d30e06))))) (q (q (q (q (w 0x158428a4bef80a2 0xb4411a848f004e 0xdfc10c82d905ae 0x2fbc004870300c2) (w 0xb4602882e30186 0x58a16bcb530e75 0x130c19642d9842a 0x158625688528a2b)) (q (w 0xa22318c63111a5 0x22fc3d44289976a 0x1e9a429c30715ca 0x1d8c1838bed16ca) (w 0x1ce454587a90e72 0x22fe3d58763011e 0x15de53687d50aed 0xe3c1f686050c0e))) (q (q (w 0x23144a185350902 0x2f9c554866b0cf2 0x1e0c45f87ad0a0a 0x1ce418386a10ee6) (w 0xa2245fc763011e 0x442144c2eb110e 0x16c445880d511ca 0x6ec2f485ed0fd2)) (q (w 0xae442987a713f6 0x2f7c3a782890e0e 0x1ce45df87ab0572 0x1c840648763011e) (w 0x2fa43d5408f917e 0x2efc45f8721011e 0x1a040d98276811f 0x6ce5d5828c8223)))) (q (q (q (w 0x2ea144c49f1045 0x2ee2bc8565036a 0x132c3f6882b1565 0x214e0248750836b) (w 0x185a443cbeb0e21 0x23c3d748bf818a 0x2a2e5e6832e91cb 0x159a559c037176d)) (q (w 0x12cc29640d781ae 0x2ede2508a5896a7 0x16a5dfc2b50519 0x295c2d1400b8016) (w 0x2c4401287cc80b7 0x168e5df82b5134a 0xb4a206c40d16a5 0x168e05e82e10b46))) (q (q (w 0xbe418383010e72 0x295e10382288f9b 0x20c24c5c0511315 0xc1c3a0483185ba) (w 0x1c344c586f096a7 0x2f360e784569317 0x14d206bc0d70c15 0x1fa44158b590982)) (q (w 0x2f7e0bd85788983 0x125e24b8a03041d 0x2fa60dd849f124d 0x45439a81f308f1) (w 0x193406281d7003a 0xaac2aa89a90346 0x174a4aac95507d2 0x11841c283bd0876)))))) (q (q (q (q (q (w 0x132c30984eb09ca 0xcfc230438586a6 0x21fc0d94613867a 0x32451a41b385d6) (w 0x7c406082aa90ff 0x74027800900ea 0x2c441f48189022a 0x6ec5d640c190fe)) (q (w 0x1eea5d6c87d094e 0x2fae1f4855515ca 0x2fb60e881cb10cd 0x140a5f8c3e915c9) (w 0xeec52c4bf388f2 0x13b408d8157077a 0x20ac2c182cb0a6e 0x1d242f485ef0bbe))) (q (q (w 0x7408a411b8a1e 0x7cc0f8873503b6 0x1b4458386ce94b3 0x2cf43354b078daa) (w 0x52259ecb09036e 0xc2c2cf4bf58806 0x2fde51483310672 0xb7c0288b15177d)) (q (w 0x2f7258ac6ed0e12 0x2c5441886d905be 0xaac17c8966962b 0x72c0d187b10e16) (w 0x26945df8a37039e 0x5ec023891a946f 0xc4453820297bb 0x27e2453c033005a)))) (q (q (q (w 0x3d2419c9f11066 0x17b42c785b113a6 0x274e0bd8a21008a 0x26aa5fcc04b0405) (w 0x1b3c500c4771402 0x2314261848f0936 0x20ac3fc85b10a6a 0xcc42f485eb0bda)) (q (w 0x2f9c3994bfb8a0a 0x1d044aa887e97fb 0x1ca415c82f9060e 0x2ec405f86f290ff) (w 0x1343e885ed022a 0x193404185af0b62 0x1ed407283510e6a 0xab40f081f303e2))) (q (q (w 0x1d0415b82ab17e2 0x1dec35882f9060e 0x1361f486b30f26 0x25562c785b11369) (w 0x285a4daca11141d 0x1cc0744a0f82e6 0x2ffe3e48464942f 0x2492600c9550bd9)) (q (w 0x25341ec4c0383a2 0x12ac24c81e503be 0x2dc43a38bdd0bd2 0x301606f804b0662) (w 0x19e41b583d51269 0xadc2804c078bfe 0x2ff61d68bfc9813 0x281a605c405112d))))) (q (q (q (q (w 0x281e37b8b9716c2 0x303635f8ad70da1 0x303e2a788dd0e25 0x303c1f48ad71639) (w 0x1244904b1d8a9e 0x1f6c2db8bd317ee 0x303e1838b6497ef 0x26ba608cc010661)) (q (w 0xb4c2938b610912 0x58a609c2f90e5a 0x7b260ac4bd0912 0x27e45148bc70b52) (w 0x6dc0fe80311192 0x16a656b872483db 0x155260bc9990f61 0x20a40a94c19856a))) (q (q (w 0x2dc439e4829932e 0x165436a4c1b8f76 0x2f7e0b98bde983b 0x2242503cbd9140d) (w 0x262c5c54c1f85da 0x262e393870d12be 0x30860a4806110cd 0x2c22046c02d0119)) (q (w 0x1845fa4c238cc6 0x864433871d165e 0x14435782d30426 0x48e0918b0a97eb) (w 0x18ea585c26704f1 0x6ca135c5bf04d6 0x309638687270566 0x7d25ecc2e117b1)))) (q (q (q (w 0xe7c01141f5849e 0x93e2a589468047 0x2c321cfc3fb1455 0x144596494785ce) (w 0x28be19f8a2e9457 0x2f6a005c0870015 0x1f343d74b0d8752 0x2cb61718bf48f9b)) (q (w 0x2a135c2e304d5 0xb9436c400b805a 0x7945184bdb85ce 0x28c641587e9099e) (w 0x154a5fac4f10535 0x2cea613c84117e2 0xa2c5c682d3004a 0xbe4183872d05c2))) (q (q (w 0xbe418085a28517 0x1c9c4e0870c8b47 0xcc01884649677 0x30ae04682049853) (w 0x31606281d7051d 0x118c279812d0a31 0x178c3fc857f03c2 0x19e43388675166a)) (q (w 0xc044d383b30c86 0x20c451a86c101a2 0x132c03f86bb03a6 0x1414288852f160e) (w 0x1fc35d412d88ba 0x4b435c890105d2 0xb745df412d8da6 0x132c58187b30e12))))))) (q (q (q (q (q (q (w 0x19d44cc895e8ceb 0x20bc09680c900fe 0x4b60968b110192 0x190a33acb110fe5) (w 0xf5a3f9c0d111c6 0xd841ac882f929a 0xa3c0d58ae70d96 0x199c0ef862f0fe6)) (q (w 0x133c1dd83bd0cc2 0x2c0c5608c1d098e 0x14441f18ae50d9e 0x1b34362867b0a0a) (w 0x47e1c7811e86c3 0x4b436983610da1 0x1fce12f848c86c3 0x14d2418c3e917e5))) (q (q (w 0xfcc28c86611056 0x1cd408a809b0466 0xc6c041841b0986 0xaac0b3847505f2) (w 0x1fbc1aa8a5905ea 0x144429788310182 0xa3c1468b110a0a 0x2d22060c3e90192)) (q (w 0x133c155882b129a 0x10dc33083870116 0x1dc51c8a590f42 0xa3c51f887d168a) (w 0x1ecc06483e50e1a 0x1de435687b90cea 0xd8409685050182 0x2c443a540c19622)))) (q (q (q (w 0x8ce580828e825b 0xd84060812d0192 0x3061b0852f011e 0x1b34096c3e31831) (w 0xd8606086d30daa 0x1ed44f48be90e1d 0x15f4064874b051e 0xe1e588852f11ca)) (q (w 0x19242778869136d 0x11d42618a9d0e92 0x21fc3878a59093e 0x154c3da83550fde) (w 0x1fdc1f3874b051e 0x2c4429787bb0192 0x9cc0608361070e 0x15f41f3837c870f))) (q (q (w 0xdf61b0852f070e 0xa2658082890f65 0xe1e29783e5011d 0x59c19582590659) (w 0x2c040138a591746 0xe1c47283fd07a2 0x257c28782890f72 0xa341478b8d0eaa)) (q (w 0x1efc06481b3184a 0x3041b0837d0d5e 0x3032060c2730a5e 0x2ba4367416788ba) (w 0xf8c0b386d115ca 0xa2636681678d7e 0x1b321b0c3e30d99 0xa2436a83610aaa))))) (q (q (q (q (w 0xb5a144c0c10da6 0x324183828f0472 0x2b5c575873a85af 0x241457e437d8182) (w 0xdf42828ad71046 0xb5e14480c105ae 0x16dc5d6836312e9 0x243416e866b0df2)) (q (w 0x2cdc24d828d0a2e 0x1414297872d060e 0x10de00f811486fb 0x1a2c39d8af30e6d) (w 0x1c222a9c7330e62 0x2ba43538c230fe2 0xdf6064837d0aa6 0xdf46138be1051d))) (q (q (w 0x1444060852f05ae 0x2d4a16bc2890192 0xd8c276428b8516 0x16c42c1844d040a) (w 0x17ac2f685ef10d2 0xcc41bec49f0376 0x154c3f8870e8aa7 0x2b5c3dd8bf10f6a)) (q (w 0x3242be86b30e82 0x14bc16b808f0516 0xa3a145c2890182 0xc1c4b3870d17da) (w 0x30414480c90e7e 0x8cc3d942d78516 0xa2414580c905ae 0x15561be88c885af)))) (q (q (q (w 0x6cc580870d0f66 0x32416b87bf051e 0x304144828b0e7e 0xc1c5fd8c0c8183) (w 0x6ce15a82b90d7e 0x13f42aa87910d9d 0x14a414182eb0d76 0x1afc1f1854f07fa)) (q (w 0xae40d986d5056a 0x11620d9c2b90d9a 0x1ff41984289879a 0xa42145c1bb093e) (w 0x1c3216bc2eb17da 0xf441a082d70516 0x32457487bf07fa 0x14bc39f88e5060e))) (q (q (w 0xfcc1dc84288517 0xb2a16bc51d09da 0x9a45ac82c90ad2 0x128c3868b8b12be) (w 0x103c26382d70942 0x1fe42c189350a6a 0x1fa42ef882b1462 0x23242f485eb0bde)) (q (w 0x1414183878f0ef2 0xb5e29785110aa2 0xffc2f485570859 0xb5c37883310312) (w 0x239418385110aa2 0xda216bc0c90a5e 0x14dc27081e107a6 0x46c14c829b0a6a)))))) (q (q (q (q (q (w 0x1fa441585fb0b06 0x17b42f782690a1e 0x23244af86f10bd2 0x14b41a082e105da) (w 0xff440d83d10f42 0xa2c3d982d70f7e 0x1ab43bc8ad70f72 0x1cfc47283070192)) (q (w 0x2ca446a411b8a5e 0x95c0fc428b886a 0x86e10d8a5b091a 0x1b4c15983870235) (w 0x39a060c0c10366 0x1b2457b411b82b6 0xa664c688c48367 0x1ae216bc49b06a2))) (q (q (w 0x119c171863f17a6 0x1aec36583531776 0x2b9436884cb00fe 0xaac0f082d70d9e) (w 0x19ec17c83010d82 0x1af41b086c70d8a 0x2fec33686d085af 0x248a16bc50505ae)) (q (w 0xd8429782d702ce 0x245446241678a22 0x1414522849b09e6 0xb8c5598bee85af) (w 0x1b3c4a782d686d3 0x3cc1de8ad4870f 0x2f4c328866b09d6 0xf4e52684930942)))) (q (q (q (w 0x1aec1e983690d71 0x266417c80770d82 0x1b1433d866d0996 0xda636885050d8e) (w 0x5e4024885b1355 0x3cc4628bb7091e 0xc2c5e983d30cd6 0x21b41dd800a89c3)) (q (w 0x128c0db8a39167a 0xd544d145558a0a 0x1ae42aa86bb12a6 0x1b1433d852f09c2) (w 0xc2c17c84770d8e 0x2fec18086c10612 0x59c15d838706d2 0x2ec20b3c3610d7a))) (q (q (w 0x7b61be81ed0b66 0x226417286b90d76 0x2e9c31986510d82 0x19ec367894f17ee) (w 0xff429486c70d8a 0x2a9429243618a9e 0xd862a783fd06c2 0xda64ec840d06fd)) (q (w 0xd84366438785ce 0x30435e81670daa 0xd861f488e482cf 0x29b2206c1bf05ad) (w 0xd741ec44e190c2 0x77c15680d507ba 0x2bcc298866105f2 0x1a1c5818517121a))))) (q (q (q (w 0x126c282871b0e32 0x1c4a1aec2b70e3e 0xf021aec35d15d2 0x16f40c683770702) (w 0xfc4106842d0852 0xb2429b81e3081e 0x9a42878b590596 0x160c50389df0e2a)) (q (w 0x1fa42ef882b1462 0x23242f485ef06fa 0x14bc472871b0e32 0x1fdc3898361060e) (w 0xd74394854f07fa 0xd76391852f11ca 0x2cac1bbcbef0c1d 0x1b722abc2ad0556))) (q (q (w 0xfcc1ff851917aa 0x1a2c3988bfd0a0a 0x20c0638b508ad3 0x10341ae460f8e6a) (w 0x1c2233ac0c102ce 0x257c03b82f90aae 0xadc60b84cb0cda 0x14bc1b0845d16d2)) (w 0x2abc6a70a0a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(5,23576857594766550171230217),(7,3246919720087865991173),(13,7969822190145161576581),(17,15302434957),(31,16980484269),(38,41875732759212465134880207040756047925),(39,9664798852),(40,102815948365981),(41,10201727113),(43,11068532857726914764817),(44,1351122222429011997),(45,65304613033049719966417886614275538948),(50,108312365498509),(51,918828892655034500),(55,14942214005766452543494),(59,69827377872941),(63,69827377815597),(64,292768064196722733),(65,95668115996806),(70,23575750731575332442406921),(71,139653010366591),(80,172880391634971897449285331096375063085062),(83,163419269004006344253384073222),(84,3501383072076922303766703468608220092350824471),(85,15975105562108967944211),(93,51177326554227825285614408649511403526),(94,16711630906),(96,99514325671960),(98,1031425481885556869),(107,144294678971646624732147990875790345551876),(109,1396148323769114649),(115,10604445847),(116,12215107735),(119,105015575634082),(120,12654930343812969840662),(121,208915598630941),(127,8523251546599267180693),(128,977381735259152537),(132,163418362088262687799254237188),(136,983017480915911197967628943364),(141,10805772439),(143,28683330126454646216349121162268064532652305383442),(145,8818602117611753029788),(150,1139547610023387317),(166,96725650673923516201844767),(169,1612358492500041815),(172,84628054283725385901481992),(176,10403119255),(177,103366643761308),(179,1121479878622322712),(180,14966767767),(190,1153060608197222573),(191,193137990638882247014594248710),(192,783714856385847430),(205,463906499908263989),(217,76775977069039782463062199),(218,1860056472005165118),(227,175926222757905),(228,2028404384168011847711556643110916),(236,125356406571173),(239,3383639),(246,500954797329549954102618177676690243952646),(250,12215214247),(251,126455515504802),(252,126456052433063),(261,3345258796717500485362797743508487703615373316),(269,71335294362908495644491939),(273,584378427639960483573290868876),(279,125907840114851),(281,1117018614018777236),(283,8671001142324062691491),(284,69827377815653),(286,169328750534676),(295,1148557008570163405),(301,1450156),(303,138554371768492),(309,4462600586542293398810308147093558),(311,1878068121601269795),(314,250090486480632846443308285960),(324,127558718095509),(325,4501469480276248158258),(332,163286000574572),(339,6490564211461404859301893637251078),(340,7969822186296669536391),(360,7707850496008271392961392463028346),(363,572025878931218468),(364,846779545894019228),(390,170428262178863),(391,1603340848153272388),(393,210015244214319),(396,2555776747748960717202868393869318),(406,15973802150),(419,1459221259950268420),(424,162734499340326),(426,199),(427,15637995687),(430,75264044797040331770568756),(432,139654688612505),(436,1139536614571606173),(443,65289004864206234547576966),(444,140754468380829),(446,21542772781),(447,1917132),(450,500955129636553855114832915991165696983046),(451,1139536614571597981),(457,128452353245149422426816524),(463,9445746394416463216788),(467,10604470301),(472,208915598368813),(473,572013781887442976),(474,51509167028039284665815016364912541700),(475,19865346086),(480,14027423888),(489,21104030006656381072680062578688499718),(518,69827377799221),(522,1765480329537863710),(524,15034212510),(525,17047478430),(535,292763115857354777),(539,65289263105105319632732293),(543,14647192232167689969698),(545,19864535057),(546,15237560099568596959269),(549,572013784303312941),(565,65288783381669163635441796),(567,111230362928056713941926052),(568,1044962120431427623),(577,1044962120432009381),(584,195720251220004),(586,208915598762085),(587,881503376929703660974244208683),(594,1058471819668201636),(605,1067482317055287450),(608,1022608598670229541839668994103),(612,18444864046566870888793636277804122116),(616,13503584176538450182190),(620,139654017663206),(621,131407344877742),(622,139654017663150),(623,139654017630382),(624,14648160486293210636294),(628,1657385143259897873),(634,237502699683890),(637,208915598516253),(646,7748194933777477551852326106562566),(649,140754200363161),(650,15503507567),(656,76775312972724185008021667),(665,20771662081249551820812656345472188422),(668,76776124719553565804773558),(681,55529699786797),(682,314474551788280338556815392796),(683,5050884546374487227338966621257793),(684,89463499307769069824081926),(685,14499438098204019703812),(686,1825580282690812405835944039596036),(687,14647012050793696116740),(688,139104127590464),(689,14794766178158820032578),(690,14610172612439680614406),(691,15089733908562725355524),(692,557139817545141700673300512821),(693,20737171488),(694,56628540252196),(695,3481897),(696,3547417),(697,20871389246),(698,1612349146651090982),(699,119988322859737739446951942),(700,14462598659850004201478),(701,15237235799160585879571),(702,1139547610023395481),(703,3481959),(704,15089787958356128956422),(705,3481969),(706,3514697),(707,163418362088262686699541282820),(708,1148554809278111897),(711,3449113),(713,3514649),(714,208915598884965),(715,1058441031329284259),(716,1044962120432009378),(718,3547421),(719,193132549993065123368197554182),(720,1441221704109482016),(721,76473745393432248791343167),(722,9334894769545576546332),(724,8486312991662671323188),(728,3449129),(729,2531625),(731,3547433),(732,3219755),(735,855787295844180131),(736,3416365),(738,3481901),(739,3547437),(741,292763115253399572),(742,26598766387492194846162952),(744,3547445),(745,2150158270771006118235229424582662),(747,2576175530970598054875372892626969),(749,3800452665933491060791),(750,3547447),(751,3383611),(752,3416379),(753,3547451),(754,1139547610023493780),(755,1116997173541781558),(760,292763116192956448),(761,3219805),(762,3252549),(765,3449161),(766,3514711),(768,140754602672239),(769,14499618272979467206722),(770,14610298737421724516418),(771,32039965719552235623956508),(772,10872717319),(773,15053020595190753755202),(774,15705145479),(775,557138306461865846012004843653),(777,196819964190787),(779,139648849444990),(781,125355198283876),(785,572025879065829412),(786,89070911914012),(787,126454709911654),(788,10872717398),(790,572025879535296574),(791,3449189),(792,1715930838434611253),(794,4058770141607283523654),(796,3449191),(797,100066430844982),(800,14462814868371346866222),(801,89070643478552),(806,138549337817212),(807,15033712772),(809,227057339220018),(810,229256362475570),(811,4612172439626294001684),(812,6899906537417474179206),(813,1396149973036736550),(814,1396149973036736534),(815,1026906480504512540),(817,25569009726),(818,31133086873885328309272598),(822,572024229798092862),(823,1148521271623344298),(826,75264044558334156612313112),(832,14647012061241271173124),(834,125906229436460),(839,1148554809748234456),(840,56630687752217),(844,76776087826065418385883352),(846,1035922479140741157),(882,386269332112014665571836854288),(883,128656551936028),(897,118761014403205),(910,1013405584475791494),(918,837769594772398143),(922,1013405584475758726),(931,279253416017051656),(932,572024230268207166),(933,1121522213444591750),(934,24092983404),(936,193138595433860469253046665220),(939,1661879945452511254),(943,828762947555868816),(951,1148522920890466438),(960,1148522920622030982),(962,15906676909),(964,15705350341),(966,127558718169252),(968,77380587557302186238738580),(970,140754468315293),(972,162734499340313),(994,175926223003703),(995,1612345298024587311),(996,1396170314471628838),(997,13209264933140576059447),(998,76776124719549714291761215),(999,16980459741),(1000,3416373),(1001,208915598770235),(1002,3449141),(1003,140754468831457),(1004,2150158270771006118228631549427716),(1005,3547457),(1006,169328482099220),(1007,169328750534692),(1008,3481957),(1009,486445391383322677),(1010,1582191371073917402547305542893572),(1011,2629929),(1012,3383607),(1013,1333158959197216776),(1014,3383655),(1016,828761848849531014),(1017,9298230999068846686378),(1018,140754199969945),(1019,140754199961753),(1020,3416445),(1021,3121473),(1023,3121461),(1024,169331569123381),(1025,140754199945369),(1026,1387164214124494893),(1027,169328347856941),(1028,208922041360492),(1029,102816485245085),(1030,103366241058973),(1031,12101528031499435769864),(1032,126450683027481),(1033,101167217803417),(1034,26598323611591230288461832),(1035,125906229436550),(1036,572024230267854910),(1037,139104865853669),(1038,69825901060151),(1039,1139536612423999645),(1040,175926222757913),(1042,208915598762029),(1043,129757741818020),(1044,4686022490508392849470),(1045,3383679),(1046,139103926198336),(1047,465527381592430225288310899776181034418182),(1049,8523825231),(1050,68727664918636),(1051,129757741351061),(1052,1441187618846335008),(1053,136904768422041),(1054,136904768397465),(1055,563009333223759904),(1056,1153058409308528824),(1057,140754468438173),(1058,127558718529700),(1059,29058670624),(1060,27649384510),(1061,175934678769696),(1062,14966554779),(1063,1337603177880920102),(1064,1031427680908771462),(1065,193138595433860469253046607876),(1066,1153058409308528856),(1067,1153058408301519029),(1068,990910678432129177),(1069,90714071629832),(1070,4612140919376167862284),(1071,10872717376),(1073,1153058408301502617),(1074,98966919217204),(1075,16644325508),(1076,3416421),(1077,93096659790488950284918804),(1078,4612235516958575198220),(1079,828761848849662109),(1080,855787295844008087),(1081,1391681011582804004),(1082,1387164214258737172),(1083,1612345298226176055),(1084,91820294979716),(1085,208915598639163),(1088,140754468577477),(1089,1148519072331456662),(1090,846776247359135892),(1091,1144053404110143532),(1092,1139515171880018074),(1093,1148557009912398040),(1094,6369444187942954241130943197143090),(1095,1153060607593193629),(1096,1139547610023428253),(1097,1148521271623278762),(1098,1148520721666203798),(1099,1153060607593242781),(1100,140754468429981),(1101,1143949493952536631),(1102,141303955308668),(1103,129757741613093),(1104,1148557009912299708),(1105,136355348521133),(1106,29058449416),(1107,7382818823),(1108,11585104753182225391642),(1109,572012682375815221),(1110,1148520721598988442),(1111,208915598639155),(1112,1396185707433091094),(1113,136354744139813),(1114,196266382737444),(1115,553998284067610660),(1116,1720444882952634419),(1117,11585127269531094761514),(1118,1612349146651205687),(1119,9371761230047717007486),(1120,1144045712897966267),(1121,2398342472200383283220),(1122,208915733127276),(1123,1603340847884836900),(1124,175930383802423),(1125,572017630178164787),(1126,162734633574436),(1127,14021128846213328445476),(1128,563009331411771447),(1129,1603340847750348853),(1130,1396172513494884402),(1131,12483518615),(1132,162730741014533),(1133,1035953270701211685),(1134,1153058408905482393),(1135,1261056276323049492),(1136,101167352037439),(1137,1040432681274597528),(1138,17047486617),(1139,1540287703718494295),(1140,563006585048588324),(1141,3246789104153330368520),(1142,396336560565592084),(1143,1441187619047448601),(1144,163281839308832),(1145,292768063055724552),(1146,16643727385),(1147,125907840041101),(1148,35736544083976),(1149,229256563998828),(1150,1445712109395959858),(1151,14966800539),(1152,103366442524829),(1153,103366442524825),(1154,1031425481885720729),(1155,26598323548540835505274888),(1156,11437373172956055093273),(1157,68726725247056),(1158,68727664902224),(1159,1582191373794443236556237485244420),(1160,169328482099236),(1161,3210026235240525332505),(1163,1396146124611698710),(1164,70729171052472615723876506),(1165,3246919708542524112904),(1166,1121500773102297238),(1167,100615380787239),(1168,162734499340296),(1170,842272647731773588),(1171,572016533216993316),(1172,9150593987835902230676),(1173,495452588557516836),(1174,139104127131712),(1175,139646433173529),(1176,3468384250458729398280),(1177,139654621610095),(1178,1720444885033271358),(1179,131403183644834),(1180,837765198806908986),(1181,4612172462716038299684),(1182,169328482099245),(1183,1396172513494884405),(1184,125355868725285),(1185,208915733127260),(1186,1612358492499787831),(1187,1139515171880149149),(1188,24698019920),(1189,1153061708111863998),(1190,2576128491667288936085706539925510),(1192,1058450378654703789),(1194,127246231740517089269719048),(1195,12752183431),(1196,209460522156052),(1197,127250806195233414371901460),(1198,1603340847750209572),(1199,1523770),(1200,14648101939498054746118),(1201,1612358492500041766),(1202,140754468774093),(1203,4686036000205347209261),(1204,1148547663124029610),(1205,1157565308678693022),(1206,138555109965933),(1207,1148547113166889158),(1208,1396149973036711983),(1209,193138595433860466504603140100),(1210,162734499274760),(1211,11843206029682604670984),(1212,3023145),(1213,3800308532600990122020),(1214,35188063281175),(1215,141304224751680),(1216,2150098839976533167854894152990724),(1217,846777897163530403),(1218,9445746396616224669791),(1219,229251731570733),(1220,139104127590604),(1221,9150616416763932672028),(1222,3121449),(1223,2695465),(1224,1157564209166270528),(1225,19864518681),(1226,486437143636901896),(1227,1720444884832018494),(1228,69825901109307),(1229,24698019948),(1230,486445391383289909),(1231,1914170596235133036),(1232,1603389776018030628),(1233,1144042963783704774),(1234,1121499673590669476),(1236,1121523865061089461),(1237,1121526065091354788),(1238,28413003779731519931858964),(1239,128656552149046),(1240,1008892082800304153),(1241,101167352037528),(1242,10921796606005218754568),(1244,128656552132660),(1245,1139541013222031412),(1246,101167352037399),(1247,119688341966159519812812806),(1248,292763115857379348),(1249,1391672764910026822),(1250,4685765761137155244052),(1251,292766414929133588),(1252,162731278049305),(1253,20736933896),(1254,140754468774113),(1255,15705145408),(1256,119997251088368065554096134),(1257,7010586942477244203025),(1258,140754602025023),(1259,140203773452492),(1261,15385971721688897200164),(1262,10847185470978571690018),(1264,1720444884832018526),(1265,20737540204),(1266,139654017630399),(1267,1121496924676415511),(1269,1139536614571606189),(1270,486445391383273522),(1271,227057338966066),(1272,210015244730447),(1273,175926223003695),(1274,1441187618846138393),(1275,1139514621720625180),(1276,3014735),(1277,175930383802427),(1278,815240603533221912),(1279,19864535045),(1280,10921594018800993100005),(1281,195720318328867),(1282,140754603065407),(1284,104465954168855),(1285,10330573013989153996817),(1286,138554170245244),(1287,119686534126683053747281926),(1288,19864510472),(1289,162734499110917),(1290,732945135074905101904608698376),(1291,12215050385),(1292,162731412267043),(1293,1860043276859138070),(1294,1040434330542137494),(1295,1008910232526880796),(1296,175926222725137),(1297,628911625031406149845175746576),(1298,4686022490506312294447),(1299,11031504262140027600902),(1300,175930383802415),(1301,628940037776913478527738871934),(1302,1764762774112797123438590556241924),(1303,250093812170447533423001124868),(1304,1860056469253578799),(1305,5906227208),(1306,1121496924677243028),(1307,338959456571682148676872693848116916920348),(1309,1540353674013499462),(1310,1860109247556804678),(1312,6004286564365278852983886924947464),(1313,4612235516959112183844),(1314,563017030409035826),(1315,563017031013466192),(1316,196271215165541),(1317,162734633574408),(1318,69827377873004),(1319,886458769325233850864508526642),(1320,1153061708111528111),(1321,123315045840711636725891138),(1322,486445391383289901),(1323,1351173903703449636),(1324,2576046445337837706268450904063473364667367558),(1325,1058448727910678691),(1326,10330573015638689914885),(1327,1400679964164538406),(1328,11437553318590417379350),(1329,128654404575399),(1330,1445703861045239828),(1331,176480005865580),(1332,4612235516959917588512),(1333,21542846572),(1334,14648101939498054819846),(1335,21543313416),(1336,20736933913),(1337,125905692565638),(1338,24763703328),(1339,1148557009912266936),(1340,396336560565592086),(1341,139104932864188),(1342,1148557009912447166),(1343,1265559879641776150),(1344,495452589765877777),(1345,140754468831381),(1346,128658431582372),(1347,140754200305848),(1348,19865575449),(1349,2398355981898612998164),(1350,140754200363233),(1351,17047478433),(1352,28521562137),(1353,15638233191),(1354,29058433049),(1355,23958159385),(1356,887268506998177817),(1357,101167217672229),(1358,202317522313261),(1359,1544803399852982364),(1360,140754603065568),(1361,1860038329056813126),(1363,27649753168),(1364,29058670654),(1365,25703227454),(1366,139104060022941),(1367,139104127385773),(1368,28186255392),(1369,8486358061202238005383),(1370,103366240927781),(1371,1040435979809480854),(1372,139102986404013),(1373,69827377856615),(1374,93700237207002643710795826),(1375,1031427681110368419),(1377,1121496923670519958),(1378,26599578080260235085398024),(1379,105015105847459),(1380,1148520721598955670),(1381,208915733127269),(1382,855786745148711066),(1383,262473817026211139639362863110),(1384,25502392427),(1385,26598766346961997491544072),(1386,21103644591356310488466182758950109190),(1387,69825901109303),(1388,1139529466135158937),(1389,1139539913710534820),(1390,13135468948546837192740),(1391,68726255165448),(1392,419240837358325359305714266051415610802180),(1393,855784545655701656),(1394,1121523316177961144),(1395,1603350193599184932),(1396,572025878931316791),(1398,208915598770227),(1399,99517413490845),(1400,982944339723124794798035222532),(1401,314474552636983705928380956678),(1402,108312969625734),(1403,76775977064535081243566214),(1404,10330573027183763333125),(1405,1148547113099509926),(1407,1603350193733672996),(1408,136354811256997),(1410,114857140193218324866244716),(1412,208915733127213),(1413,169328347611155),(1414,24482445096286304323436550),(1415,99516675170438),(1416,12349530247),(1417,1153061708312830135),(1418,616550663635412438183118733340),(1419,140754602934335),(1420,101167217877149),(1421,229256563884124),(1422,5132066193082741764145497233694772),(1423,1135032457738616877),(1424,136350314766485),(1425,139653681873022),(1426,3800421109945612812308),(1427,7969822186288145670153),(1429,15436439719),(1430,74961702706726923278721172),(1431,16644915404),(1432,102263104741439),(1433,14647012061240331747334),(1434,76773652563087320438571171),(1435,9371972910221762240575),(1436,1067482317055295675),(1437,9150395803055226617876),(1439,1031427680908771461),(1440,10330573015638421454865),(1441,1031427680908894356),(1442,563017030408970252),(1443,162734499274777),(1445,125906229502109),(1446,9408879910273145839760),(1447,176480140107884),(1450,8449455562556626411574),(1451,1878069770264682516),(1453,9187523502580243087412),(1454,1157562005646721078),(1455,141303955308608),(1456,140754468577468),(1457,1148557009912176828),(1458,454899300653522997),(1459,292763115253375001),(1461,115460902086188752681025588),(1462,1333164455949140004),(1463,99517413482653),(1464,572025879401078839),(1465,1351139265396187178),(1466,554002134572900388),(1467,3210026235240525307929),(1468,3732416491513739327556848603013165),(1469,11437229051169768382483),(1470,1044962120432017571),(1471,8486358058452586348694),(1472,9408911456361392824487),(1473,208923115118717),(1474,8301863583471933489288),(1475,1396172513494884374),(1476,102816485187621),(1477,1031427131153162388),(1479,1121523316177813670),(1480,169328347815956),(1481,824258248618221716),(1482,1139541012886683692),(1483,1153060608666984621),(1484,9408902456312050704557),(1485,828761848245592197),(1486,175926222970927),(1487,6653264243308056907336256401735688),(1488,129757741424773),(1489,9150625496539814355076),(1490,4612235516962333802532),(1491,571992890763812900),(1492,571992890763812909),(1493,1116992224263086229),(1494,572025878931341357),(1495,1139536614571597997),(1497,119686534126683053747314694),(1498,1008905833944490146),(1500,1071986469458370733),(1501,8486358061202238013623),(1502,4685896368825488023597),(1503,1121499673590669460),(1504,519972560624343503778400971288052410482694),(1505,13208332681418425802787),(1506,208915598639149),(1507,119695462630055500400795654),(1508,1031423831544217732),(1509,1031432628711235718),(1510,1062977070777671843),(1511,292768064196681748),(1512,9150503899350076596381),(1513,1072094460293901431350719913990),(1514,943348696208221882761210994694),(1515,1031447472118210722),(1516,1139514622123343916),(1517,1139514622123278364),(1518,396352503014408209),(1519,118477608307068424572575750),(1521,136351589965981),(1522,1396185710385913911),(1523,572025878461554743),(1525,75264081893207506596888678),(1526,136351589965989),(1527,7969849226587675009158),(1528,9187519006130461671577),(1529,1121522766355038392),(1530,1396183508611162134),(1531,8782597825679406714777182627102726),(1532,19864535065),(1534,819724959559049281),(1535,108210298300744259745538086),(1536,97023086250151359902064648),(1537,842272647731642501),(1538,172884213368338345387765455660225803788294),(1539,8762315423329678991499726661279752),(1540,1153058408301519001),(1541,1153060607928787101),(1543,572012682375782453),(1544,455617249491385017635975667720),(1545,633901771609000822713975562294),(1546,71637267446302080784236700),(1549,76170812957720502818619457),(1551,1139547610023370909),(1552,614084757342382404476081512596),(1553,572025876515373101),(1556,196819494387719),(1557,732884079007690210521007751192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472780,get4 s2472780 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472780 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c40f9860f0c35 0xbe415682ab01ca 0x29b4303460f8d4e 0x1044250861b8c0a) (w 0x1fe449a88c51286 0x17a42f5882b0fa2 0x183c3168331098e 0x14bc47282b70f3a)) (q (w 0x183e3c387750d4a 0x250c20887d10c35 0x1e742f584810942 0x23245b8862d0cd6) (w 0x1cec59b8be71552 0x1dd4352852f0c1e 0x19d42ab87b10f0e 0x59c1ae852f06c2))) (q (q (w 0xadc5f945578182 0x183e22e852f06c2 0x257c247854f172d 0x2e9c49387410df2) (w 0x239422581bf15ae 0xd742ab860f0a5e 0x2ea225c0c102ce 0x12412285870826)) (q (w 0x99c45c88cb0086 0x9fc49081fd04ca 0x19e43e885b104ee 0xcc45fb85eb0bda) (w 0x1343d180bb837e 0x1e4c3bd86b10f76 0x14bc47287f70a9e 0x18cc32881ec809b)))) (q (q (q (w 0x1b741728bd30df2 0x153c1fe88990a52 0x1ccc398868b0e82 0x23945d3895f181e) (w 0x214a0f6c1bf0a5e 0x1340f6460f8086 0x59c1ae85570896 0x2b5c39d404d8182)) (q (w 0x155c3da854f0fee 0x59c026852f11ca 0x123c28a84e483db 0x196c225c1e10fae) (w 0x17a42f787e90b06 0x1cec0f687b10662 0x1ed42a787f7166e 0xd7429788e50aae))) (q (q (w 0x13602680c102ce 0x124c25083bd1299 0x19cc27284eb13c2 0x14143f686390c8e) (w 0x26f41ee41ed8996 0x17f427583bd129a 0x2dac0da86770c8e 0x10ec52684a111c2)) (q (w 0x7b4233846103c2 0xadc38f8353144a 0x1a1c2658ad70e26 0xd76282845d0e32) (w 0x1ca42a787f71639 0xd7629788e506ba 0x130c5b8848f1401 0x17b441585b10a6a))))) (q (q (q (q (w 0x141418388c90bd2 0x153c38987290a2b 0x1c945f88855056e 0x14bc1b088e506ba) (w 0x1bfc0f6857486bb 0x2cac1bb84cb0e0a 0x257c15682ab03c2 0x229c03b82f90612)) (q (w 0x1414265866d1332 0x9da2abc45d1622 0x1fb43e8846509e6 0x6dc0fe85ad0b5e) (w 0x24117837e8c37 0x18e63c483d1018e 0x19ce31c84af1771 0x279424583770559))) (q (q (w 0x155a156c67309b2 0xdde2978361056e 0xf4c36e818904d5 0x15a417c872d0df2) (w 0x19b445380770e62 0x14bc47284cb15ae 0xd741bb8bfd0a0a 0x9ae0608167009a)) (q (w 0x28342578a73104d 0x2de438782ad07f6 0x1e8c4cc835312be 0x14bc47282b70996) (w 0x1d021bbc6b308ba 0xd84135837715ae 0x59c026835d0a5e 0x12b44d7426b8182)))) (q (q (q (w 0xdde56b87d70966 0xdda26cc4b50fad 0x2394135854f0fee 0x9ae0b3804d0a5e) (w 0x1c2c17b81270aa9 0xc244af82ad1776 0x2c4417c83010616 0x181a2abc78b0a5e)) (q (w 0x98c11e82cb025e 0x14644af84110942 0x1fe41568935118a 0x1c2c2ef882b0fa2) (w 0x308c26385e90bd6 0x2c442ab862d0662 0x1ddc3c585050a5e 0x250c5ea86ee855b))) (q (q (w 0x1e7c15683f307fe 0x2fc4354878b0eee 0x1fdc15b854f17d6 0xd7429788e506c2) (w 0x1e7c28a8736855b 0x146453683f88aaf 0x158c33587d10c3e 0x2aa420885eb0c0a)) (q (w 0x2f9c46484930942 0x1ddc39e8c1b060e 0x158e5fe85050d52 0x11b424184871355) (w 0x187e23b85699346 0x14bc2ab83550ac6 0x11dc1aa85688ce7 0xd7429786730f76)))))) (q (q (q (q (q (w 0x6dc26c870a8ad3 0x384071860f040a 0x1fa42d8865b0cba 0x23242f485ed0f3e) (w 0x1e2c3bb873d060e 0xd842b4854f10aa 0xab41ae852f11ca 0x134060816704d6)) (q (w 0x28618480a0809b 0x16dc5e98c2b0671 0x59e184830b0fb6 0x174c024817911f1) (w 0x30c596417981e6 0x128438681790de2 0x19ac4628ad11612 0x1e3c356877902ce))) (q (q (w 0x1c9c369852f11ca 0xc2c17c80c10f7e 0xc044af804d0612 0x304206872682f3) (w 0x9ae02687bf009a 0xe3c24085770c09 0x231428c80f30a6a 0x14145e9866b0cf2)) (q (w 0x181c2088bbc855b 0x2cbc168847f0e1a 0xf441c783490f42 0xffc4af88c50a32) (w 0x1bc45d386630186 0x5e413587b3055a 0x1abc3c786ad0ef2 0x1b4c29788e507ca)))) (q (q (q (w 0x1efc28280c10e4e 0x132c2304179809a 0xb4606383d084d7 0x1e3c356877902cd) (w 0x59e060804d0e4e 0x10da1aec63f02a5 0x31c0f983d10e6a 0xd743dc8ba30556)) (q (w 0xff41f286af0f42 0x1ee41ae87a0886f 0xa9439a810c86bb 0xf44239801f03e6) (w 0x1abc5be8867018e 0xd741aa83fd07ca 0xbe423e8bf7086e 0x23943c786ad0ef2))) (q (q (w 0x1c9c3d9852f0da6 0x1e82063c0c1009a 0x1e3c35687790176 0x1ecc02680c10e4e) (w 0x2ee0bc80c7009a 0xef4277843b1781 0xd4c275826b0776 0x1de429787b91266)) (q (w 0xd3416840c78d5a 0x114c52d878884d7 0x3fc0f88b7d07a2 0x194433c80c681ff) (w 0x1e8418481670c7e 0x219c17c835501fe 0xc044af83e504d6 0x23940bc83fd0176))))) (q (q (q (q (w 0x31e026852f0da6 0x10c02484130fc9 0x99c45c88cb048a 0x16c413b81fd040a) (w 0x17ac2f6882b0fa2 0x1de43d083310bd2 0x219c0ca878f0d5a 0xff41f280bb04d6)) (q (w 0x1c9c29788e502f2 0x31c02686d30182 0x9fc59382048177 0x1fa43e885b114c2) (w 0xcc42f485eb0bda 0x1b4c47283e5060e 0xaf439f87270a5e 0x2ee05d804d0182))) (q (q (w 0x2ec02680c11165 0x1ee426583d2818f 0xd5402885210de2 0x1ab43bc826b10ce) (w 0x14bc47283e50f1e 0x6dc38680c70da6 0x13406087270176 0x250c5ea86f081ff)) (q (w 0x1ab43bc83f307fe 0x14bc36988e50f1e 0x30402687270f7e 0xc1c07f873e82cf) (w 0x1de402886f1055a 0x1c343df878f0d5a 0x9ac43380bb036e 0x14bc47283e502ce)))) (q (q (q (w 0x1b4c06380c10e4e 0x261449a40ff809a 0x17a4378882b0312 0x257c18089fb055a) (w 0x1ab43bc816701fe 0x1b4c47283e50f1e 0x154406087270f7e 0x219a07fc04d0a5e)) (q (w 0x2ccc2dd416784d6 0x14d4242820d022e 0x20ac45d82cb0626 0x98c4fd85e90bbe) (w 0x257c37883010a1e 0x1c3425a8baf155a 0x2ec3568779036e 0x3fc1fe8167032a))) (q (q (w 0x14bc47283e5018e 0x13436980c10e4e 0x30653388208177 0x1e6a063c3ed07ad) (w 0x2d3c41040ff87c2 0xa9605d81798936 0x257c382830112cd 0xad448082df05d2)) (q (w 0x264a15ec71f0dd2 0x2ec14cc49b0532 0x18940f886ee85a3 0x28d406880cf1366) (w 0x3ac15a82d10356 0x28445242d18176 0x243446283bd0cd6 0x1a1c282849b15e6))))))) (q (q (q (q (q (q (w 0xb4414c81b10e36 0x2ec15e82930096 0xad458c86fe8363 0xcec38c86e3175a) (w 0x6c611c82a50362 0x6ac0dd8aef0df1 0x2ba414c87130dba 0x6c605d81b102f2)) (q (w 0x208211cc2df1201 0x1732152c2b51802 0xa9439d8b3701be 0xb7c59842a582ee) (w 0x2ec15a8bbf1822 0x308c38442bd819e 0x17340b6814905d2 0xaf439d8b3701be))) (q (q (w 0x33c1ff83d10046 0x14bc1f182a50dda 0x2ec025879d07c2 0x77c47342a58f4e) (w 0x6c4152872285a3 0x208415e86f28363 0xad402589550bda 0x2ec3d183e10e52)) (q (w 0x284c02d42a58362 0x17b45ef87e90b62 0xcc42e68bdd0bd2 0x16e025874703ca) (w 0x1ed215ec02307a1 0x1ac43bd879300b6 0x1e8c06f830707c2 0x6c405d82a50e82)))) (q (q (q (w 0x5dc05b8a8a8363 0xcee20681b0854b 0x1bb45f785550e11 0x12c353878715a6) (w 0x17b45e3435d87c6 0x20541e9c58f0d02 0x1bb40bb80b701fa 0xd740de894117de)) (q (w 0xc04185830912be 0x1e1c3ba86a505f2 0xf8c05d804b0d4e 0x1044250860686bb) (w 0x1fe429b88c50a32 0x131c2f485eb1056 0xd74156862d0662 0x1e1c3ba86a50a0a))) (q (q (w 0x1e743d380bb07c2 0x2c9219dc1b10676 0x175a1aec309145a 0x26841e8440d860e) (w 0x9fc13b80ad09e6 0x25d42d787d110d2 0x257a209c1bf0e1e 0x10de17c830117de)) (q (w 0x1934263c0cd0291 0xc6c38e808300be 0x2fbc02882e3063a 0x257a18ec3ff0d66) (w 0x176226cc1bf174e 0x1d0413089091522 0x104c21b84d9063a 0xf8456986f307fe))))) (q (q (q (q (w 0x2ec02581bf0d66 0x1ed43d687a307c6 0xf4a0d8c1b10676 0x2b4c40a80fd037a) (w 0x258218ec177016e 0xcee4e88b330162 0x1f6c2e88a21137e 0x104e15a8b1487a7)) (q (w 0xb7c4d28abf17ad 0x136639086eb056a 0x1fc51b82df0ddd 0x16c42f688210826) (w 0x12c22082b50406 0x20444aa44138176 0x19b419885ed0096 0xbe4290c2b50a0a))) (q (q (w 0x2b9420981e10556 0x104e05d83e3056a 0x16c450a83e10e3d 0x5dc41085ed0b1e) (w 0x1fc37b8bef0db6 0x12c34483e30e4a 0x154417c866c8aa3 0x2bda2a8c5050e4a)) (q (w 0x104c344855106aa 0x104e0d880bb0a5e 0x1fe251807f1835 0x2e2c06885bf0c75) (w 0x19b437c82f905ba 0x8543f5455195ae 0x3442f686270b62 0x12c0e98b8b1192)))) (q (q (q (w 0x1fc2a8870b0e7a 0xb7c5aa45518a0a 0x13b41de80a08ad3 0x6b42d885830406) (w 0x208447c85ed0bde 0x12c2b486dd02ee 0x308c18387330d16 0x2e2a050c45d0946)) (q (w 0x1be2144c1d30512 0x11dc14480a10a2a 0x2b942d440a18aa2 0x3ac05087130576) (w 0x6c405d841307c6 0x2ec18085208143 0x6c415a8ae512be 0x6ac0f0846e8513))) (q (q (w 0x160c5b684138406 0x17b42f784770b62 0x12c4cc83310e4a 0x6c405d80eb0512) (w 0x2844af830107c6 0x1fa448485568513 0x1cf413488c90bd2 0x264a237c3011332)) (q (w 0x104e23b804b0826 0x17b42f785b10b06 0xc0423783310a2b 0x2ec050895f0512) (w 0xfb44f040a18362 0x2b5433586791286 0x1b8c250849307a6 0x28844538833149a)))))) (q (q (q (q (q (w 0xa2626585051042 0x9e42798c2914d9 0xfb43028607016e 0x23144a18ad10942) (w 0x1fe430989f113c2 0x17ac3f6882b0fa2 0x141426582890bd2 0x26fc3e88a6c8513)) (q (w 0x2dc41089d30bd6 0x1e2c3bb86a90dde 0xe12237c2f90512 0xf4c0f683e10ca2) (w 0x1bfc34187010e0a 0xc2418584cb00ee 0x10dc1718ab280ef 0x155438541ed85f2))) (q (q (w 0x49c0f680770f16 0x2ec185830908de 0x1414336407787c6 0x1aa415686ee83db) (w 0x11be0f6878b0eee 0x62c0a480cd0011 0x144171865900be 0xffc0f686ab0e16)) (q (w 0x1de03b8c2308de 0xd540d9c4770365 0x1be203bc52f00ee 0x1cf403f8289086e) (w 0xaec57283070d1a 0x3ac050827300ee 0x1fe1f181b10176 0x1fc0f685630aad)))) (q (q (q (w 0x9cc03b82bb15ca 0x6c405d80eb0142 0xc040f6407787c6 0xfc4058855c80ff) (w 0xb2c49a823d02ae 0x6f42ef882b0fa2 0x2e9c2f485eb035e 0x1fc3bb86a90662)) (q (w 0xc04282846f024e 0x2c408f407f84c6 0x231443d815707e2 0x1fe41658935047a) (w 0x17ac2ef882b0fa2 0x98c18085050bd2 0x1fe45c189aa823f 0xcc45d385eb0356))) (q (q (w 0x2dc4e241578602 0x55c03f41ed82ee 0x6c405d807712be 0x12c48d40778142) (w 0x247406a89b100ff 0x2a8c2c540a18e42 0xbe4050415786a6 0x8e2144c3df0143)) (q (w 0x49c26c4239856a 0x2902144c28907e3 0x163c2d887210096 0x26c421bc3330bda) (w 0xa261f8828907be 0x1dcc350804b0639 0x10ec23043f18f06 0x31c30384810877))))) (q (q (q (q (w 0xdac46289430716 0x17fc30c863f0cd6 0x1ea41e9804b06a6 0x1e0c35087730f36) (w 0x14bc0d9838b87e2 0x1ea21f8c3df06aa 0x283a230c5050cda 0xccc35087730676)) (q (w 0x19e43ed85d11452 0x11dc23684c30a6a 0xa243c183f108c2 0x2112144c3550a0a) (w 0x1ea21f8c4770906 0x11be3cd87390d22 0xd5414483f10512 0xfc64cc87a88513))) (q (q (w 0x11b426183011031 0xd5428283f108ee 0x2ec14483f192be 0x10da144c0770362) (w 0x3fc11c81770142 0x1182050c72109b2 0x1a6407f80a10716 0x1a6423740a18a5e)) (q (w 0x47a050c0a10a5e 0x98c28285e913de 0x2841f8411f83da 0x1dc0d880bb0512) (w 0x286068864e80ef 0x1bcc0f6c5ed1041 0xa2615a823912aa 0x16c43f6864b0709)))) (q (q (q (w 0x162c07c43858b5a 0x2ccc51680b11436 0xe144c98a11037a 0x1eec2658a81137e) (w 0x14bc18583090366 0x12c358877b0f26 0x6d4424438587c2 0x6cc3dd41b586a6)) (q (w 0xa243948385036a 0x6d61f0804b0a5e 0x266419885150f75 0x6d43d142898602) (w 0x2ec144895f06aa 0x1eea0dac0770362 0xd543d186910c3e 0x2ec29781b50e82))) (q (q (w 0x1bc203bc0770362 0x301a0d8c17717c6 0x17343ed80d9159e 0x6d61f0804b0666) (w 0x5e414c8b890de1 0x26344ba41798176 0x1c9c45982d68513 0x1dc3df87b302f2)) (q (w 0xa660dd88f882f3 0x250c1f6826f0369 0x20ac3fc8935092a 0x141419985e90bd6) (w 0x1ab405d87a10602 0xcc20d8c1b10f1e 0xc043c78727023e 0x6c438641b58176)))))))) (q (q (q (q (q (q (q (w 0x2ec3d9830112ce 0x1efc0bc895f036a 0x674113417980ee 0x182c2b381ad03f6) (w 0x209407984ab026a 0x3f452e88c51286 0x17043fc858f0b62 0xce406c85eb0bda)) (q (w 0x1ab43bc81771236 0xf8402587bf0f1e 0x67603b80bb0f42 0x6c616f8b011019) (w 0xb7406885bf10cd 0x67437841b59716 0xbe40da870d0362 0x15520cec07702f2))) (q (q (w 0x1de43d083e1063a 0x1c9c02586ad0f1e 0x6d605d80770f7e 0x5840fdc18b0ebd) (w 0x18c0a381491252 0xb8c5e88b210692 0x1bc40da870d00a2 0x12c3d083e1063a)) (q (w 0x5e4184830b05f2 0x250c1f980eb0582 0x1e3c3bc83d30cd6 0x67439380bb0d5a) (w 0x182a031c0770f7e 0x8aa0cec4ab0932 0xfdc09a860b090a 0x3642b3819d0a3a)))) (q (q (q (w 0x5dc52e891b01fa 0x4d40d886f0826b 0x24d429a84111422 0x17043fc858f0b62) (w 0x17a42f585ed1056 0x1e3c35687790662 0x12c0bc87bf0a0a 0x1dc05d87a107c2)) (q (w 0x2b44bb83328363 0x1c344c58b8b02ee 0xb0c02581790362 0x2ec3d083e104e6) (w 0x67446241b180ee 0x104405c87f90ace 0x2f3c2f5826504ce 0x6761988081177a))) (q (q (w 0x6d602882e31841 0x1c742e6831b1411 0x14459081b502da 0x1eac1ff819d0e1a) (w 0x1e3c356877907c2 0x1e8405d804b0d5e 0xb0439382ad0de2 0x1de407580630362)) (q (w 0x1dc3df878f0d5a 0xe3c30340638176 0x4d44628943104a 0x24d429a84111422) (w 0x17043fc858f0b62 0x17a42f585ed1056 0x4d6180850513f6 0xb34165819f0acd))))) (q (q (q (q (w 0xe3c240812f0c16 0x104428288c51286 0x24d429a8a5d01fa 0x177c41587f90b1e) (w 0x17a42f585ed01b2 0x1de40bb88ef0b9a 0x12c282878f0d5a 0x4be05d83e10602)) (q (w 0x2314242838f1299 0x22ec49a853510f6 0x1f542ef882b0cce 0x28a4507833b0b92) (w 0x47c13185a11442 0x4bc3788b4b0e4e 0x1e841f081350e1a 0x14143c786ad0ef2))) (q (q (w 0xc0405d804b02f2 0x1dc3df806312be 0x47e068886680c7 0x4be1f083071809) (w 0x4bc38681d310dd 0x12c2e681770de2 0xf8435680eb057e 0xc1c06f840d0e4e)) (q (w 0x1efc3c787790e7e 0x18c0bc87a10176 0x153c3e6406380ee 0x14bc2d182e11826) (w 0x5dc36d4077860e 0x12c2a782991816 0xf02097c7230e42 0x10cc20d839900e6)))) (q (q (q (w 0x12c14c816d085a 0x302c3eb842f0dda 0x14bc2a783e307fa 0x2ce453182b0826b) (w 0x222429682d302c2 0xa620bcc40b05ce 0x4d43d3804b1362 0x89403b8179025e)) (q (w 0xa62097c0eb05f2 0x67639181358096 0x1b7439c82e71121 0x71402583e115a6) (w 0x4bc39d87370e26 0xac2097c077060e 0x1b6c0b0882114de 0x2f64025894705aa))) (q (q (w 0x67e07587130dee 0x1c143cd82e514f5 0x1dd43c3831c8363 0x6d656981bf0d4a) (w 0x6d2113c5a50db1 0x251c0bc41b58096 0xf840da822682f3 0x5e439c41b18362)) (q (w 0x67c0d882e71122 0xbe403b812f01d6 0x6fc3d3412f860e 0x12c4d888f9033f) (w 0x153c4dd87d68363 0x153c4e641b58e42 0x3c0d7835c844f 0x2dc5b384cb1502)))))) (q (q (q (q (q (w 0x1e6c3b986eb0f52 0x3fc0258a331362 0x89c1aa852f0366 0x1dc0da80eb02f2) (w 0x1cf2007c2f9025e 0x153c1f1885506ee 0x257c0078307025e 0x1ce405d80630602)) (q (w 0xc044af8307001e 0x2c3a007c0bb00c6 0x2efc58889b30346 0xaf203bc2b5134a) (w 0x33c480814909f2 0x17340b689b10816 0x3fc3cd804b01be 0x29ec07580770e72))) (q (q (w 0x12c43e7412f85c2 0x2d842938529182a 0x4be170812f1132 0x16c42c1844b0405) (w 0x12c19885ed0bde 0xf8c27e847902f3 0x6745ec41b38a9e 0x67617389b10362)) (q (w 0x23ca0d8c1b10e41 0x14320cfc04b033e 0x13941a184cf129a 0x21a432588d30922) (w 0x16b42d785b11056 0x1a843b981bf1242 0x5cc0bd879b0f4e 0x14b42478721033e)))) (q (q (q (w 0x67402581b10816 0x25d2097c12f0366 0x27c1e0419d91e2 0x10b421485e5072a) (w 0x14dc07e840f015a 0x17a42f6882b0b1e 0xff41f1854f066e 0x1b7406f805a833f)) (q (w 0x1ba4376867f0dc6 0x12c519819f02ee 0x5e4408405b8a1e 0x16c1f0873715ae) (w 0x22c202dc12d0a9e 0x1a4437741798fd2 0x16a0d8c6e90dba 0x300419b405b983e))) (q (q (w 0x1ce406f879a8367 0x17b42c785b11482 0x12c4d883370b9a 0x33c1768290836b) (w 0x1fa413489088457 0x8142d6879b0e72 0x33c5df822b0356 0x3fc02581b505da)) (q (w 0x22ac38f405b80b6 0x2aac29b422b8f3a 0x67c0b6842d081e 0xff41f1854f0a1e) (w 0x16c025822b07c2 0x16c449087a68457 0x12c39089fb0bda 0x1f7a02dc05b0456))))) (q (q (q (q (w 0x6fc4e5822b837e 0x4bc02d895e84df 0x16e00780630176 0x1dc097c53908dd) (w 0x29ec1aa80eb0a5e 0x1a74392407785c2 0x160c4c984e50996 0xcc42f685ef0b62)) (q (w 0x5f442a848f0533 0x5f62a783e30fae 0x1c1c25a8827175d 0x12c47981ab036e) (w 0x26c42058386855b 0x1dc0be8721055a 0xecc408819e80ef 0x143c02581b102ee))) (q (q (w 0x14bc0968c1f0a72 0x2efc097412d86aa 0x14bc0da82ed019e 0x4b609680ff06aa) (w 0x1f5c24784b50531 0x4b42a783e310aa 0x160c20987a8825b 0x26642f685ef0b62)) (q (w 0x1dc4af812d13f6 0x3c03180bb00b6 0x54c265874c801f 0x16c23687b880b7) (w 0x14b4460847d091e 0x1ecc1aa87a105c2 0x18c297800f07fa 0xef451683da80b7)))) (q (q (q (w 0x13b41a28359099e 0x192c2268a0309ca 0x16bc2d881df10d2 0x14b424789930b5a) (w 0x22cc56986f105ce 0x1e3c3bc805b0e4e 0x2ec02587a107c2 0x18c00783fd0f66)) (q (w 0x14d4238820280b7 0x17a42f6882b0b62 0x11f441487b90662 0x2ec02583550f42) (w 0x143c180800f0f66 0x3c3d5805b12be 0xff440d852c80b7 0x18c02d82e100ef))) (q (q (w 0xb9459d412d801e 0xb9c37880b702ee 0x4b439380bb00c6 0x18c02d8077001e) (w 0x1de00787ab001e 0x143c4cb83131369 0x244c06c80010b56 0x12c52e8a110b9a)) (q (w 0x1e841f086ad0ef2 0x20ac2f685b10b1e 0x2ec0bb83330bd2 0x1dc4af8301001e) (w 0x18c17686f10003 0x2a24148412d801e 0x16c400086f1019e 0xc0405d83310bda))))))) (q (q (q (q (q (q (w 0x3c096807712be 0x45d487268003 0x4b603b895f001e 0x9040cc80471459) (w 0x14d457c80fd01ee 0x177c415858f0592 0xa9447785e90bda 0x98c287830107c2)) (q (w 0xbbc37880b702ee 0x1de405d812d0e1a 0x257c03187a10f1e 0x3c000872700ee) (w 0x1c341fe89ea8003 0x16c3d58001025a 0x672000c00f00c6 0x2ddc3d1400f8096))) (q (q (w 0x1bbc5bb879e808f 0x18e3fc859480b7 0x1c2c03bc0510c4d 0x4b606f87a08177) (w 0x157a097c0030c85 0x24dc2a141118222 0x32e0658b3e82a7 0x1c320bec1bb10b9)) (q (w 0x59420c419d9146 0x1bcc20187ac82cb 0x6d60dd81fc833f 0x906245825309b5) (w 0x2d84293848706fd 0x1524152c5430533 0x1d3c17d8738855b 0xb2625c8524857b)))) (q (q (q (w 0x1132166c31f0555 0x196438542d78c66 0xca2180c7530d56 0x93c4c4415d82ba) (w 0xa9618f82a4860f 0xc263f487ed0f95 0x20c3c084d70a85 0xa6c27885948617)) (q (w 0x17a42f587e90ff2 0x80c0f38a2c8627 0x24c0a2431b9422 0x14ec3f94093828e) (w 0xc763c2845a828f 0xcde54e8b1f09c9 0x4421a1c54d150d 0x2442088c2790162))) (q (q (w 0x1a040884359838a 0xd76204837e8223 0x1fa43fc8bf50a2d 0xdde19985e90bd6) (w 0x2bc21c2c3a1097d 0xa642a04387816a 0x29ec15683230832 0x8f214cc54905c2)) (q (w 0x116a156c87b0ffe 0x16fc587438b8f12 0xbec4af82dd124a 0xb8c43843b385f2) (w 0x115a1e9c31f112a 0x14432743f1895e 0x50c47f842c881b 0xb6616c8b0e8823))))) (q (q (q (q (w 0xb740e98b8b1016 0x10be3c288368827 0x22b2152c2e50549 0x70c4e8415382a6) (w 0x213416d41118222 0x5660a881588387 0xaaa21bc96b0a8d 0x3245c2444b8346)) (q (w 0xabc0d181da88c3 0x52446b82e90502 0x21e415744718286 0x56c5bf447d9622) (w 0x1c32240c07d064e 0x1da436987b3001e 0x7dc15882f9090b 0x2bec2698b808933))) (q (q (w 0x744381837f0932 0x1cc004841901ce 0xd540b6807100ea 0x275a20cc90107d6) (w 0x120400485470e06 0x120603c832702be 0x240a080271251 0x12040c980710832)) (q (w 0xdfa20cc0cf07d6 0x87412f83a512d2 0x7de03a809f03ee 0x7dc0c9815b0ebd) (w 0x50409f8009004e 0x2c444d982ed05d2 0x8e415a8bbf146a 0x5b4242413f819e)))) (q (q (q (w 0x64e17c82b3056a 0x2dbc15982b50831 0x1abc38e41938326 0x64e19282b50326) (w 0x2efc0fbc3ff0f55 0xad45884239819e 0x8721d2c8670012 0x26cc23c896903e6)) (q (w 0x740eb811504be 0x1eac15a8a351352 0x73c0a3421d874a 0x28d442b844b034a) (w 0x33c10e81f7056a 0xba416f83ff0816 0xdfc1e182390282 0x235c0a141418812))) (q (q (w 0x32c4ab8bc8828f 0x7de16f831f1016 0x4ec03980530051 0x107c2a3413b824a) (w 0x14a10ec4d31296 0x8e60a180290316 0x23dc1bf821d08f5 0xacc15a813b0472)) (q (w 0x33c1e880cb03ee 0xd340eb84590282 0x1e0402e8238843b 0xf441f5821d0276) (w 0x24065834d03ae 0xacc15a8141019e 0x94c11040cb83ee 0xd540d48afb08ea)))))) (q (q (q (q (q (w 0x11ec22c413b83e2 0x8e61768368843b 0xad4067839d1251 0x152c176852d0566) (w 0x19a12fc141111e 0x5140a481250042 0x152c15a892880cf 0x33c0a082b3111e)) (q (w 0x1e04092809286d3 0x1c0d182b1064e 0x46c1b4802703b6 0x12c4244866f00ce) (w 0x14b411c825f06fe 0x50406782ed101a 0x108c2a140678566 0x1e0415882570a8e))) (q (q (w 0x46c3d5818b0e3a 0x24e15a82b30d5e 0x8a42ca82c512bd 0x171c33382df0662) (w 0x18cc31781490fb6 0x6ec0be8ae700aa 0x2dbc57a8aee8237 0x24c4b6811b0e1a)) (q (w 0x1abc0a080cf0682 0xad43d987690f7e 0xc9c092409380ce 0x240d18ac90562) (w 0x5140a481610042 0x109c0c985448237 0xa0408d83d10842 0xacc15a86af0126)))) (q (q (q (w 0xacc49480cf0282 0xad40a080cf0126 0x46e47d85ae8127 0x516285804b12ea) (w 0x129c049880b12be 0x1b4c3d98be30e1a 0xacc15a80670f7e 0x73c09d821c80cf)) (q (w 0x7dc15a86af0196 0xac2049c0671696 0xc6c0f080850f02 0xf6c46c820301aa) (w 0x17dc2ff81df0b6e 0x12c1f0835306d6 0x4ec3dc80930682 0x32c38681cf0f42))) (q (q (w 0x1abc0338b4b03ee 0xacc36987790f1e 0xc940c04067856a 0x11f4225815b01ce) (w 0x504011847103b6 0xa3417482df1622 0x33c033828f004e 0x2c44067828f1796)) (q (w 0x220c092409380ce 0xf9c09f814302c2 0x841e882df0686 0x205c14682e903b6) (w 0xa3c58881410126 0x50a065c0cf00ce 0x4ee0c1888302c2 0x49407381fb0285))))) (q (q (q (q (w 0x42a09dc3eb0276 0x4ea080c101028e 0x7401081010196 0x2c4440b82e903b6) (w 0xb7c04983d1051e 0x33c0a08067051a 0x1ecc2858b448197 0x1543df895f0e1a)) (q (w 0x26cc08183e70202 0x205c06581a3055e 0xbb4174809307a2 0xa341478b1105be) (w 0x19e067814100ce 0x24e3b281bb0df9 0x233a065c0370551 0x437e4101894e))) (q (q (w 0x139454a86508207 0x231c3b3832d0986 0x1d9424f86c3152e 0x73c0e581a30dfa) (w 0x6ac064802510be 0x4fe24d893a8277 0x126c32b41418ed6 0x58c55c87450ed6)) (q (w 0x51e38b80ad0796 0x2ae43b5850b1489 0x1443a282630796 0x7640ee81a5028e) (w 0x1c5c01281ab0eca 0x73442f41478276 0x2b940618abc82b7 0xf1c0b182f90ec2)))) (q (q (q (w 0x19bc16987e90e5e 0x9f43b687450b92 0x2b427885050a16 0x2b44ac851682fb) (w 0x1bf4251876902fa 0x1dac42f81cd034a 0x4ec38b80250356 0x29ec3b14147828e)) (q (w 0x51e0a3876902fb 0x6063b583cb0a51 0x504445854f11c9 0xadc397826109fa) (w 0x41e38b80d3020e 0x9ea0a0c49b10e5 0x1b0c3a2826314e2 0x41c0c9c0c300a2))) (q (q (w 0x64a083c717015a 0x6020c9c717015a 0xadc39788750282 0x41c27b819301a6) (w 0x6ac3b281d903ba 0x4ec38b8025015a 0x56c37e4107828e 0x1a3c3b688c50946)) (q (w 0x1f54333802507c6 0x1c5c05681ab04fe 0x1b0a0a0c7630276 0x6ac061815b9326) (w 0x7f40f4872e8303 0x940d580d3056e 0x6040a084770ece 0x1dac13f85cf0ade))))))))) (q (q (q (q (q (q (q (q (w 0x2b40d5810702fa 0x1da40a3813b0e2e 0x5061f38a76820f 0x1f543b586671595) (w 0x2b4069827f05de 0x256c33341478e2e 0x141424d859510e6 0xff44bf852482fb)) (q (w 0x7762a48a828327 0x126c3338b750a2d 0x6ac3b5827f0faa 0x1db40ee8717015a) (w 0x4ec22081d90462 0x5f43b541f7820e 0x14bc0a388e50326 0x11040ec823103ee))) (q (q (w 0x1c5c01280ad0356 0x34a0a3c1070276 0x9fc2e7856f0302 0x9405681ab02fb) (w 0x26420c0c13b0e2e 0xbdc2a78549011e 0x604061885f039a 0x1d94083813b004a)) (q (w 0x114427e41d9828e 0x1d941f3808f0326 0x5f429781d9028e 0x1c5c01280ad0356) (w 0x73417b408f8276 0x23c0c080c310be 0x1d94083813b004a 0x77417b408f828e)))) (q (q (q (w 0x217c27e81cd08a2 0x4ec01280c307ce 0x7640a38765020e 0x6ac0be808f0eda) (w 0x4ec38b8025015a 0x23e4848760804b 0x1d82012c0250ed1 0x272437e41078d22)) (q (w 0x51e2b085248277 0x2b220bec04b120d 0x116a0c0c8ad1656 0x64e56d837f0966) (w 0x10ea0ecc2631009 0x177444641dd898a 0x15b20fbc2690bc6 0x54404641fb836e))) (q (q (w 0xb4c1208542843b 0x5042be88e48463 0x2bca12fc2b90473 0x1fc452c82ab05f2) (w 0x6ac3b286230ece 0x1d6c51a874b0ec2 0xae434a86930eba 0x97c3b583e70192)) (q (w 0x9ee3b185890eda 0x43c00e8a17009d 0xa3c1e8842508c2 0x2a6c573410f8192) (w 0x32415c810f0682 0x199c31788dd07ce 0x97c3b5827b1596 0x43e3b185890eda))))) (q (q (q (q (w 0x1d9c25184cb1069 0xae44828ae50dfa 0x97c3b5850507ce 0x97e3b185890eda) (w 0x43e12f810f0ec9 0x3be57d80ef1295 0x97e0d589250125 0x153c1fe879109f9)) (q (w 0x5f60db817c84f7 0xed20bcc1790e89 0x215213ec26901b6 0xd341e842a9878a) (w 0x7a449542af819a 0x150c128848c858b 0xcb63c4844f09aa 0x1bf41b4c1b703f9))) (q (q (w 0x12dc25789ce876b 0xff42a781468787 0x16dc22141478ec6 0x119c599863f0aca) (w 0x7a41a980e301c2 0x13340f384668797 0x118c261843687d7 0x225416680e503c2)) (q (w 0x13cc5d24409863e 0x1b8220cc93b16ea 0x98c05b874505ce 0x9ba20fc27704fe) (w 0xe3422644218096 0x230a1c6c4a9045a 0x24b437e442381be 0x13ec0e385d2884f)))) (q (q (q (w 0xcc221dcad101e6 0x6fc20c444b860a 0x289c10744618936 0x139c21c808b08c7) (w 0x11aa045c4490922 0x2c4585401b8036 0xed426589dc8873 0x4c2ad85a7106a)) (q (w 0x9fc488826504ce 0x894349875b04ee 0x16dc2e881b710da 0x1db428285170cd6) (w 0x402009c76b0946 0x4063fc88690376 0x8140a882430119 0x16dc3ed833103fa))) (q (q (w 0x153c45088e484cb 0xed603084c684cf 0x11ae0e881cb0c4d 0x11c63de80010ecd) (w 0x1ee415a87a90686 0x12064c4852488fb 0x2d02242c47909fd 0xc54518448982ea)) (q (w 0x12a625184ec8933 0x16a255cb63155d 0x200c36887a9183e 0x1d4c23e873d0a92) (w 0x1d9c00087bd0f72 0x1e7c2b9890880b7 0x1cf417d82690da2 0x131e3a9876708fa)))))) (q (q (q (q (q (w 0x1f6c23e87c50e79 0x1d2c3d885950cd6 0x1ee426386ab0ece 0x1d4c02d87bb0a16) (w 0x5dc408807e80b7 0x1cf42c486d101be 0x1d9c00087bd08fa 0x202c37787a90f3e)) (q (w 0x1fe02d86ab102e 0x11ac40582d91249 0xb6602d86ab05ba 0x1ec408085af168d) (w 0x1fc16c870b0f76 0x1b442c487a880ff 0x1d9c00087bd00fe 0x43de805b0532))) (q (q (w 0x159202dc7b90ece 0x98c167407f8676 0x11ae2f5882085b3 0x16c392876716ae) (w 0xb94133852888fb 0x133e251890a898f 0x106203bc0bf00ed 0x110402d872511b6)) (q (w 0x13ce2a48aa089b3 0x257226cc49b09b1 0x13fe40281c5093e 0x6dc46d84b50e15) (w 0x9fa286c05b0e4a 0x16c392851594e2 0x9ec23c45218da2 0x14942868521015a)))) (q (q (q (w 0x153c54683e307fa 0x1c745cf427b8f52 0x12c2da832d0b0a 0x1ef44c9881108f2) (w 0xd0435587670002 0xffc1f184fd07a2 0x2b43d480b70dde 0xcb6368805b0e4a)) (q (w 0x10cc208805f0781 0x165c24682570e3a 0x1e2431380bb042e 0x1c2c2278349055e) (w 0xcb40d581b711b6 0xf8c1e886ab09fa 0x1ea405b86ef07fe 0x1b4402d8725015a))) (q (q (w 0x1ea42a68470865b 0x17c1e681428823 0xe541e080bb024a 0x6dc385831d0e16) (w 0x1ec415785210356 0x9ec3dd872509b2 0x105c219805b065a 0x1ea41f18411085a)) (q (w 0x2ee3b380010f7a 0x1d4c2c189491625 0x5dc41089c70bde 0x10cc1dc80bb0dde) (w 0xf8c3de832d0e4a 0x402d8a870576 0x1b443b384110f52 0x163c40888de8177))))) (q (q (q (q (w 0xcb436888210bda 0x5b43b386ef0822 0x271c18044718176 0x5b4238818b1382) (w 0xaec19687250176 0x1ea42088767150e 0x11f437740bb80b6 0x1ea405d83f307fe)) (q (w 0xcb413d87bb0da2 0x181205dc7b90822 0xc1c3d4427b94da 0x2a343de87d708f2) (w 0x1ea43dc80010822 0xc1e43484fe8603 0x1592196c4a70831 0x19ac2e88a6d038e))) (q (q (w 0x1ddc35484198876 0x1eec02d87250f16 0x11c618183050602 0x3cc56884fb04f5) (w 0x17ac23cc7d10ff2 0x1e2c3bb86a908e2 0xc043dd805b0e4a 0x13ec3e8827a88e3)) (q (w 0x19ac2f580f315a2 0x11c413dcaa90662 0x1c943c587770d52 0xc043dd805b0dde) (w 0x11f620887f688e3 0x11c439e80bb0f72 0x11f623e80ba88e3 0x189c03083ff0291)))) (q (q (q (w 0x624171807700a2 0x1de23887a90176 0xc7c39e82610101 0x1c2c02d872505f2) (w 0x2ee00087bd00ee 0x11f439e89e31221 0x2ec2a184c3036e 0x1ee400084110f7a)) (q (w 0x1eec03b870b0946 0x1de02d87250602 0x197416583ef0151 0x1fa42ef84a10a32) (w 0x2aa42f488d10cd6 0x1cf417d87c504f6 0x1ddc35487b908fa 0x1d4c28582630f16))) (q (q (w 0x1c9418087bb00ee 0x64a02dc76700b6 0x217a03bc44f08a2 0x1adc00380030002) (w 0x24e401b80391592 0x1a3403d807900e2 0x2ee19582b08153 0xe401b8ac30d5d)) (q (w 0xe44d941938d1a 0x1fa180c1930d1a 0x17444fa8a2113e6 0x1a5c34d802b0fb6) (w 0xb6421e820c80ff 0xfbc23b847d0ca6 0x291456883f90d4e 0x17cc2e485df1042))))))) (q (q (q (q (q (q (w 0x15942bc833b0b72 0xac4fa8a2113e6 0x98c34686970d36 0xc30b854d151a) (w 0x14641c786a30002 0x4bc03f866b0a2e 0xcae054850b000e 0xac41f782f90595)) (q (w 0xcec05b861d07f2 0x17ac2ef87d1047a 0xe3c1d8832b0bd2 0x1fc33585170a32) (w 0xc0415a868904c6 0xe434b802b006e 0x1acc054850b0d1a 0x1abc0038193025e))) (q (q (w 0x12b4306407f8d2a 0x152454386a28327 0x64a158c07f0d5e 0x12c13786a7049e) (w 0xc30b85490fae 0xadc097864f000e 0x1abc1d286890562 0xc30b80a90d1a)) (q (w 0x2ea03fc07f000e 0xe401b807f0a5e 0xb0c346807b00f2 0x33c312407f8152) (w 0x2ee0e984a48153 0x23742e888010d11 0x1a4443b867d0c7e 0x11520c9c6af00fe)))) (q (q (q (w 0x1aba0e9c4770692 0x10dc2a1424f87ce 0x1fc03c819b05f2 0x136c35780010c2e) (w 0x1a2402d807b06f6 0x1ee003800310be 0x1abc2a484070a49 0xc42f80010c2e)) (q (w 0x6fc09f42b1800e 0x4fc0e986a6827f 0x98403d82b10d66 0x1ee03f86af0d12) (w 0x44c06589fd0321 0x93c03d85890572 0x1c401a80370cfa 0x430b86af00f2))) (q (q (w 0xd6003800310be 0x103c261875709c9 0x185c17c8b170a86 0xde00080070006) (w 0x5b40bb80a9073d 0x1acc24d80370b9a 0xfec42a85250d4e 0xf8435586a30a9a)) (q (w 0x1fc34f869101be 0xd402580010c2e 0x1abc003800310be 0xc1f1864e806f) (w 0x1a8a038c6af000e 0x1c401b82bb0686 0x1fc149803501d6 0xc42f80010c2e))))) (q (q (q (q (w 0x193a01ac6af000e 0x2e3a01bc0070006 0x1c6357803b0072 0x217c00083430c2d) (w 0xdc35780070006 0x37c1f089ac80f3 0xf440568105025e 0xd41ce83a1000e)) (q (w 0x103c03c807f02da 0x153421984290d3e 0xc42f80010c2e 0xe641d086af000e) (w 0x1abc1f18037006a 0x210402d4035806e 0x1e622e847a806f 0x16a03dc45d09bd))) (q (q (w 0x11cc02d40a988da 0x44e23a805a8197 0x7e2097c45d09b5 0x11dc02d413f88ba) (w 0x74e269805a8323 0x16a0fcc4d700b5 0x7c402d424f88d2 0x7ce0f9805a83e3)) (q (w 0x16a158c85500b5 0x25a402d430192de 0xd0e4d5805a8657 0x16a1bdc59900b5) (w 0x2adc02d439f95ca 0xe964d1805a8743 0x16a1d8cb7d00b5 0x252c02d441195f6)))) (q (q (q (w 0x11a65cc805a88a3 0x16a236cb4d00b5 0x287402d447191c6 0x11d6241805a88e7) (w 0x16a10dc45d0435 0x11740d844778982 0x11be22e846e8363 0x8c2185c30b00b5)) (q (w 0xaa402d423188ba 0x60622e81808553 0x902077c0ef00b5 0x1174242424188ba) (w 0x1a9c038805a88bb 0x64c208860c80b7 0x1abc2a6803b0072 0xd400086170c52))) (q (q (w 0xd6003800310be 0x150c26183cb0589 0x1a6c01582f90606 0x1c00186170d2e) (w 0xae03f83530002 0x150c14e84c314bd 0x9840cd82f90056 0x140432182b910ca)) (q (w 0x16c1a981e90d22 0x18a4357854d006a 0xc42f80010c2e 0x1abc1f1807f000e) (w 0xd626181128057 0x1c001802b0c9d 0x1162003c0090007 0xc04140098322)))))) (q (q (q (q (q (w 0xe6001876e8057 0x29ca01dc0030f01 0xc3a5405b8006 0x1fe0018b0e80e3) (w 0x2fba041c00310a1 0xc31c41938006 0xece00183b2858b 0x104a185c0030615)) (q (w 0xc57a43cb8006 0xe00188168827 0x11ee10a805102c5 0x11f648e80d51589) (w 0x17444238a6d1765 0x10ec27086048907 0x19ac56880f309f6 0x9ec18283030906))) (q (q (w 0x101c5ca8b9684f7 0x209a203c225098e 0x14942b781fd0356 0x7a446a84b50bb2) (w 0xb1a241c2611526 0x15e408b85b9041a 0x78c5d981710abe 0x196c18684911072)) (q (w 0x1fa42ef87e10bda 0x173c3ea80430092 0x8ac0df826f0b92 0x1e0c24182b10f4e) (w 0xf9c44586a10ee6 0x2f4112873904c2 0x1fdc3b18407057a 0x10e3d787950dd6)))) (q (q (q (w 0x167a163c1e912f5 0x8b441c81550256 0x17b4165830d0cba 0x2dd43f485df0b8a) (w 0x17242e787d50092 0x1e9c115826f093e 0x2f415e82c70562 0x1ce413086a10f06)) (q (w 0x53c231412b836e 0x15c248832f03ca 0x196c32e8a1916e6 0x15bc2e287e10bda) (w 0x17242e787d50fd2 0xac43d38805093e 0x9843508783058e 0x22c1164155836e))) (q (q (w 0x17143f0858316e6 0x6dc402849f0b9e 0x7f44c385ae8117 0x22c3d3819103d2) (w 0xc141818a7d0986 0x1a843c1815505f2 0x1bac0db82611116 0x1c1c09582c31132)) (q (w 0x1fdc3b187390086 0x10e3d780eb07ce 0x6dc045ca711721 0x12ac5cb412b816e) (w 0x4ac366415585ca 0x1c1c44c86eb0086 0x12020aac7af02aa 0x259409586eb0816))))) (q (q (q (q (w 0x1b3438384210f4e 0x22740218155017a 0x3fc13a426f8f5a 0x55c07e42758096) (w 0x55e025879b01fe 0x55c0c883550601 0x1e9c25a85250f9e 0x1bac05b89b104ea)) (q (w 0x3f20abc40f0f2a 0xcbc2f6858f01fe 0x55c025854505f2 0x1bac05b87631362) (w 0x55405e826f0f2a 0x1ebc44e80430d9a 0x43b140438f5a 0x24fa021c04302ab))) (q (q (w 0x9920abc739057a 0x9963ed8339036e 0xca2137c4ad0a49 0x2b842cf427584a2) (w 0xc3635087730f06 0x101e17f81710665 0x243a021c0430f55 0x5d607e80f902ea)) (q (w 0x149a062c2b30189 0x8941758b63172a 0x1eb43d780430e42 0x1eac3b18001113a) (w 0x1f3c24384f288c7 0x1eb43d788a10a4e 0x1eac3b18001113a 0x26c415e800e8907)))) (q (q (q (w 0x200c36687ad06f2 0x444e80430e42 0x29e215ec7ab0ec6 0x215c1ef800f13ce) (w 0x26c424182e1057a 0x200c36681bb06f2 0x10c39084630e0e 0x1d8c000889d0f5a)) (q (w 0x502007c7a70f56 0x10c39081418572 0x1d8c00087af0f5a 0x17b442542bd8f56) (w 0xdc4aa835308fa 0x2f44898739056a 0x26c41ef879b0532 0xde43d7800f0096))) (q (q (w 0x1eac44e82bd0d9a 0x1eb402187210002 0x11bc15840378ec6 0xaf4366803710ae) (w 0x1d8c000889d001e 0x3e02187210f56 0x19c4aa89b11561 0x3fc237804b056a)) (q (w 0xc0454240378ec6 0x26a41aa819108ea 0x1eba01bc0370322 0x6ca01bc03702aa) (w 0x19c4d8847d05f2 0x12c3b180010f5e 0x1e6c1a983df08de 0xad42374043806e)))))))) (q (q (q (q (q (w 0xc42240438086 0xdc021819101ff 0x10e08085ae806f 0x74438381b39326) (w 0xa6614781ab001e 0xba43b189b111f1 0xa340d5829903b6 0xdc3d380a1051e)) (q (w 0x10c4ba41db8096 0x1e9c025800f0087 0x142c0604299806e 0xb7450f80bd0ec6) (w 0xa6438381db1306 0x3c01b87a70936 0xc4c50980d68183 0x16c4079849509f6))) (q (q (w 0xccc2f585ed0ff2 0x72c37589b10766 0x1dcc3c1819516de 0x249206bc00f0d42) (w 0x257c06b80a1176a 0x3c24d876311a2 0x20842ac84ec8143 0x16bc32483390662)) (q (w 0x1c1c0dd81010bd6 0x1d8c39c849b0142 0x3c35080c1056a 0x1e9a01bc0370f4e) (w 0x2860d5800f11d2 0x2c140e8840905e9 0x28439c845d0c9e 0x18ac31787ed0cce)))) (q (q (q (w 0x10d43118aff0f5e 0xdc36682b90a22 0x1e9c007849b0356 0x10dc58940c197ae) (w 0x61c19a82f505f2 0x130c1dc80a302da 0x17ac32483370952 0x14443b1825b0202)) (q (w 0x1c1c03987a7001e 0x2f5c0e88021003a 0x1b3415c87af08da 0x193c0aa80c1006e) (w 0x1b3429788e48147 0x5a408540c1806e 0xbe40b684c30a8e 0x19241988339066e))) (q (q (w 0x1ebc3b1810106fa 0x74400e87070182 0xa1c15c85110c9e 0x1e9c01b86cd001e) (w 0x193a00ec0a317ae 0x1b3415c801d1736 0x19c17a401d806e 0x188c15587af063e)) (q (w 0x68c05087a70e72 0xa3c0d581cf0396 0xae400785110192 0x28600e80370d9a) (w 0x40408986491335 0x68c24d870706aa 0x1c414787a70396 0x3c00e80a10192))))) (q (q (q (w 0x7601b86cd0572 0x74050c2b91205 0x6a00ec0370d9a 0xcc43b1401b81ca) (w 0x1c1c40387d50bda 0x9ec153403784c2 0x8b411f8763060a 0x1f542e285ed0452)) (q (w 0x1a840db893d0b9e 0x128c01b87830ee6 0xde075800f0e0e 0x9840db8a7104ed) (w 0xde38380370d9a 0x28e0e2832d001d 0x1f443fc8aed100d 0x1b340db89930b5e))) (w 0x306383800f0946 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1040449),(1,15369412773),(3,1327236),(4,1121522214451314790),(5,23576857594766550171230217),(7,1835132),(9,1144052848112607277),(13,65288783485255803959713936),(14,16711942325),(17,15302434957),(18,11074183232),(21,11678236816),(26,108862792130662),(27,123156845486133),(28,140200551866512),(29,140200551833744),(31,16980484269),(33,68726255099912),(35,76166901721018333038616601),(38,136897721016344),(39,9664798852),(40,102815948365981),(41,10201727113),(43,11068532857726914764817),(44,1351122222429011997),(45,15369347237),(49,229256563998821),(50,108312365498509),(51,140200014946461),(55,14942214005766452543494),(56,136904567070873),(59,139104127623397),(60,16644907111),(61,139654017171559),(63,12148031637),(64,292768064196722733),(65,125906699329684),(69,238715521678385172),(70,23575750731575332442406921),(71,11437269590164625571865),(73,125355868815397),(80,136901815607449),(81,123152080740397),(83,163419269004006344253384073222),(84,130857454583910),(85,15975105562108967944211),(93,1058471819668267181),(94,16711630906),(96,123156846280757),(98,1031424932129742981),(99,12617991831216364118086),(101,127556637737062),(109,1396148323769114649),(115,10604445847),(116,12215107735),(119,77380661353268635350876262),(120,12654930343812969840662),(121,208915598630941),(127,127558718529717),(128,229256563826733),(129,11543765036),(131,56629144248345),(132,163418362088262687799254237188),(135,136901345615936),(136,119997251088368066158075910),(137,130855172620390),(141,163285866332268),(143,136351589875861),(145,8818602117611753029788),(149,29140078272537),(150,136343133036567),(151,131407344418919),(154,454899299512483865),(157,1333160051997057049),(159,100067236438119),(160,1148557009911980185),(162,4612172462716440911897),(163,139104932896832),(166,96725650673923516201844767),(169,633902376145720155115045011610),(171,93700015999248376080638005),(172,10330573032681254363144),(173,162737921982500),(174,860289795624386721),(176,10403119255),(177,103366643761308),(178,15034212507),(179,9150616505835381342361),(186,3122224120148755144278218659919299570659557380),(188,15237848344238064328726),(190,3246865672494291034132),(191,193137990638882247014594248710),(192,9408681751337839542375),(200,136904835899494),(201,972881985667440797),(205,463906499908263989),(206,136355348521004),(207,1135028615890567196),(216,819740901000839193),(217,563005481778708505),(218,162734499274790),(225,1004407183059009692),(227,175926222757905),(228,2028404384168011847711556643110916),(233,140203773485158),(236,1387164214527172653),(238,196819762864198),(239,3383639),(246,230901804146713),(248,100616522457190),(249,100617059360870),(250,12215214247),(251,130872271239493598526791735),(252,140203772993638),(253,56628540252205),(261,3345258796717500485362797743508487703615373316),(269,71335294169250961680523367),(270,23576377979422282990419977),(273,584378427639960483573290868876),(275,139104932896993),(277,169331569156149),(279,125907840114851),(280,9445881488110492541031),(281,1117018614018777236),(283,8671001142324062691491),(284,139104932528281),(286,169328750534676),(288,16040419431),(295,131407277252710),(303,8412557570257608769573),(306,130869097958122222709342232),(307,9482766001496397414553),(309,1031445275443667077),(311,1153060608600219868),(314,860289795624362142),(317,309508586310090535939254493190),(318,51509167028040493776079553733045911556),(324,209463743455240),(325,4501469480276248158258),(338,9445881522745041674413),(340,1153058409174048870),(342,563000534916046868),(343,1031445275443699845),(344,1153058409174204518),(354,8634107671771513987225),(355,463904850171019300),(356,1153060607593390253),(358,1148520721666203814),(360,1860043277261799511),(363,1945614419430506532),(364,11585104749883287748634),(384,1148547113166618726),(387,1878170376182603821),(388,1860047126156263479),(389,9445881484260188225638),(390,51179821228706027146674645674403954692),(391,1603340848153272388),(396,2555776747748960717202868393869318),(397,49183525147656206743716001264412196868),(398,125907236135076),(405,1148547663123529830),(411,1657463216639164461),(413,14648101939498054787078),(417,1121526064956604518),(419,1459221259950268420),(424,162734499340326),(426,199),(427,15637995687),(428,1387164214258737197),(430,15705284765),(432,139654688612505),(436,162731278049318),(443,37782916652445147303510038),(445,1044943977416245350),(447,1917132),(450,1135037413930541228),(451,119988322720108007177494534),(453,129758077427876),(454,13135432915899916853284),(457,128452353245149422426816524),(463,1121522215793655910),(464,855784545454309478),(466,1144042963783434342),(467,10604470301),(472,1044943977483362406),(474,8117414164280642871429),(475,19865346086),(480,14027423888),(481,130307497238592),(485,125906632220845),(489,77075920911479125621055640),(501,196819494158383),(504,1058473471150235812),(515,1441187618846138397),(518,1008909132479307908),(520,1148547110884655206),(521,13221798050),(522,1765480329537863710),(524,53171655325735687177813685736543854598),(525,17047478430),(527,93096623014043260987670553),(528,55529297059865),(529,26296534919090384933167124),(531,139104126238764),(535,125905692557461),(540,169328347652115),(541,63144820480365258807557029473636556806),(543,14647192232167689969698),(545,19864535057),(546,15237560099568596959269),(549,175926222970911),(552,1153061708111528038),(560,8389435445),(564,9408902456309097799782),(565,228702780891161),(568,828762947690102886),(569,842273747377504358),(570,1044943977416269926),(571,1022608594833284245514829127735),(572,126035128732160577226645510),(573,103366643785891),(576,1153060608197492940),(580,10330573013989154013201),(584,195720251220004),(587,881503376929703660974244208683),(588,227057674412079),(596,202318528774189),(605,1067482317055287450),(612,18444864046566870888793636277804122116),(615,68725651406893),(616,13503584176538450182190),(622,139654017663150),(628,1657385143259897873),(634,237502699683890),(637,208915598516253),(649,140754200363161),(650,29139474259988),(665,20771662081249551820812656345472188422),(681,55529699786797),(684,89463499307769069824081926),(687,14647012050793696116740),(690,14610172612439680614406),(693,20737171488),(694,56628540252196),(695,3481897),(696,3547417),(698,1612349146651090982),(701,15237235799160585879571),(703,3481959),(704,15089787958356128956422),(705,3481969),(706,3514697),(707,163418362088262686699541282820),(711,3449113),(713,3514649),(714,208915598884965),(715,1058441031329284259),(718,3547421),(719,193132549993065123368197554182),(728,3449129),(729,2531625),(731,3547433),(732,3219755),(735,855787295844180131),(736,3416365),(738,3481901),(739,3547437),(741,292763115253399572),(744,3547445),(745,2150158270771006118235229424582662),(749,3800452665933491060791),(750,3547447),(751,3383611),(752,3416379),(755,1116997173541781558),(760,292763116192956448),(762,3252549),(765,3449161),(766,3514711),(768,140754602672239),(769,14499618272979467206722),(770,14610298737421724516418),(771,32039965719552235623956508),(772,10872717319),(775,23576488700422420563116041),(779,139648849444990),(781,463909248083271718),(791,3449189),(792,1715930838434611253),(794,4058770141607283523654),(800,14462814868371346866222),(806,138549337817212),(807,15033712772),(809,227057339220018),(810,229256362475570),(813,1396149973036736550),(814,1396149973036736534),(815,1026906480504512540),(818,31133086873885328309272598),(834,125906229436460),(839,1148554809748234456),(840,56630687752217),(882,386269332112014665571836854288),(883,128656551936028),(932,572024230268207166),(934,24092983404),(936,193138595433860469253046665220),(962,15906676909),(964,15705350341),(966,127558718169252),(968,77380587557302186238738580),(970,140754468315293),(972,162734499340313),(994,175926223003703),(995,1612345298024587311),(996,1396170314471628838),(1000,3416373),(1001,208915598770235),(1002,3449141),(1003,140754468831457),(1004,2150158270771006118228631549427716),(1005,3547457),(1006,169328482099220),(1007,169328750534692),(1008,3481957),(1009,486445391383322677),(1011,2629929),(1012,3383607),(1014,3383655),(1018,140754199969945),(1019,140754199961753),(1020,3416445),(1021,3121473),(1024,169331569123381),(1025,140754199945369),(1027,169328347856941),(1028,208922041360492),(1029,102816485245085),(1031,12101528031499435769864),(1033,101167217803417),(1034,26598323611591230288461832),(1037,139104865853669),(1038,69825901060151),(1039,1139536612423999645),(1040,175926222757913),(1043,129757741818020),(1046,139103926198336),(1047,465527381592430225288310899776181034418182),(1049,8523825231),(1050,68727664918636),(1051,129757741351061),(1052,1441187618846335008),(1053,136904768422041),(1054,136904768397465),(1055,563009333223759904),(1057,140754468438173),(1062,14966554779),(1063,1337603177880920102),(1067,1153058408301519029),(1068,990910678432129177),(1069,90714071629832),(1071,10872717376),(1073,1153058408301502617),(1075,16644325508),(1076,3416421),(1077,93096659790488950284918804),(1078,4612235516958575198220),(1085,208915598639163),(1088,140754468577477),(1090,846776247359135892),(1091,1144053404110143532),(1093,1148557009912398040),(1097,1148521271623278762),(1099,1153060607593242781),(1100,140754468429981),(1101,1143949493952536631),(1102,141303955308668),(1103,129757741613093),(1104,1148557009912299708),(1106,29058449416),(1108,11585104753182225391642),(1111,208915598639155),(1113,136354744139813),(1114,196266382737444),(1115,553998284067610660),(1118,1612349146651205687),(1119,9371761230047717007486),(1126,162734633574436),(1127,14021128846213328445476),(1128,563009331411771447),(1129,1603340847750348853),(1139,1540287703718494295),(1141,3246789104153330368520),(1142,396336560565592084),(1146,16643727385),(1147,125907840041101),(1148,35736544083976),(1150,1445712109395959858),(1151,14966800539),(1156,11437373172956055093273),(1157,68726725247056),(1160,169328482099236),(1161,3210026235240525332505),(1163,1396146124611698710),(1164,70729171052472615723876506),(1165,3246919708542524112904),(1167,100615380787239),(1168,162734499340296),(1170,842272647731773588),(1175,139646433173529),(1176,3468384250458729398280),(1182,169328482099245),(1183,1396172513494884405),(1184,125355868725285),(1186,1612358492499787831),(1192,1058450378654703789),(1194,127246231740517089269719048),(1199,1523770),(1201,1612358492500041766),(1202,140754468774093),(1206,138555109965933),(1208,1396149973036711983),(1209,193138595433860466504603140100),(1210,162734499274760),(1212,3023145),(1214,35188063281175),(1216,2150098839976533167854894152990724),(1217,846777897163530403),(1220,139104127590604),(1223,2695465),(1224,1157564209166270528),(1225,19864518681),(1226,486437143636901896),(1227,1720444884832018494),(1230,486445391383289909),(1231,1914170596235133036),(1236,1121523865061089461),(1241,101167352037528),(1244,128656552132660),(1248,292763115857379348),(1249,1391672764910026822),(1251,292766414929133588),(1252,162731278049305),(1255,15705145408),(1258,140754602025023),(1261,15385971721688897200164),(1264,1720444884832018526),(1270,486445391383273522),(1271,227057338966066),(1273,175926223003695),(1274,1441187618846138393),(1275,1139514621720625180),(1276,3014735),(1279,19864535045),(1281,195720318328867),(1282,140754603065407),(1285,10330573013989153996817),(1286,138554170245244),(1287,119686534126683053747281926),(1288,19864510472),(1289,162734499110917),(1290,732945135074905101904608698376),(1292,162731412267043),(1296,175926222725137),(1297,628911625031406149845175746576),(1301,628940037776913478527738871934),(1302,1764762774112797123438590556241924),(1303,250093812170447533423001124868),(1306,1121496924677243028),(1309,1540353674013499462),(1310,1860109247556804678),(1313,4612235516959112183844),(1314,563017030409035826),(1315,563017031013466192),(1316,196271215165541),(1317,162734633574408),(1319,886458769325233850864508526642),(1320,1153061708111528111),(1321,123315045840711636725891138),(1322,486445391383289901),(1323,1351173903703449636),(1325,1058448727910678691),(1326,10330573015638689914885),(1330,1445703861045239828),(1332,4612235516959917588512),(1333,21542846572),(1334,14648101939498054819846),(1336,20736933913),(1338,24763703328),(1342,1148557009912447166),(1343,1265559879641776150),(1350,140754200363233),(1351,17047478433),(1353,15638233191),(1355,23958159385),(1356,887268506998177817),(1358,202317522313261),(1359,1544803399852982364),(1363,27649753168),(1370,103366240927781),(1373,69827377856615),(1378,26599578080260235085398024),(1379,105015105847459),(1380,1148520721598955670),(1381,208915733127269),(1382,855786745148711066),(1384,25502392427),(1388,1139529466135158937),(1390,13135468948546837192740),(1391,68726255165448),(1392,419240837358325359305714266051415610802180),(1393,855784545655701656),(1395,1603350193599184932),(1398,208915598770227),(1407,1603350193733672996),(1408,136354811256997),(1414,24482445096286304323436550),(1417,1153061708312830135),(1419,140754602934335),(1421,229256563884124),(1424,136350314766485),(1425,139653681873022),(1433,14647012061240331747334),(1434,76773652563087320438571171),(1441,1031427680908894356),(1451,1878069770264682516),(1453,9187523502580243087412),(1454,1157562005646721078),(1455,141303955308608),(1457,1148557009912176828),(1458,454899300653522997),(1459,292763115253375001),(1463,99517413482653),(1465,1351139265396187178),(1466,554002134572900388),(1467,3210026235240525307929),(1469,11437229051169768382483),(1475,1396172513494884374),(1480,169328347815956),(1481,824258248618221716),(1483,1153060608666984621),(1486,175926222970927),(1488,129757741424773),(1493,1116992224263086229),(1497,119686534126683053747314694),(1503,1121499673590669460),(1505,13208332681418425802787),(1506,208915598639149),(1510,1062977070777671843),(1516,1139514622123343916),(1517,1139514622123278364),(1519,118477608307068424572575750),(1522,1396185710385913911),(1526,136351589965989),(1532,19864535065),(1535,108210298300744259745538086),(1537,842272647731642501),(1540,1153058408301519001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472780 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3a051c0a30e0d 0x35e0db87df059a 0x12418c81710439 0x81419883390fa6) (w 0x1f542b785ed0cce 0x7840f380d70b9e 0x6441a981b70c36 0x1e0c350883b0ec6)) (q (w 0x1c1c25182b701d6 0x1e9c3d7879b001e 0xdc39c80c10146 0x128c55d839e81af) (w 0x1e9c06b83e7001e 0x1ce415b87070146 0xde3d580c1006e 0x28e390801d0f55))) (q (q (w 0x12bc11d4037806e 0x103401b40c18432 0x39618f823081af 0x147428c84a114a5) (w 0x160419d87d50cce 0x302085ca21141e 0x23456f87a703aa 0xfcc1ae847f0216)) (q (w 0xb8c32783b500c2 0x1d3c182816d00a2 0x1f141988339173a 0x3c13d86eb006e) (w 0x5563c187730d42 0x55c468848f0685 0x55e00782930e9e 0x2401481e9076d)))) (q (q (q (w 0x55c06b8061069a 0x2b40d587a70f56 0x16c43ee89111002 0x17ac2f687e90fa2) (w 0x9ec37581550bd2 0x3c3c187730d42 0x151206bc0a3006e 0xf9c1e9816509f2)) (q (w 0xc7c01b8193159a 0x1e9c2ba839e82ab 0x90c123879b06a2 0x1b3418c83e7056e) (w 0xce441081c702a2 0x17ac31b85af0662 0x1ebc0aa86eb08f2 0x1eac00e80010e42))) (q (q (w 0x1e0c3b986a10586 0x7606b8739001e 0x17ac4f984070831 0x1bac051815588f2) (w 0x1d3c3c187730d42 0x1eba051c00f003a 0x14ca033c0670002 0x26020abc2630a16)) (q (w 0xd4c16c83dd014a 0x181c3cd83ef07da 0x123c25087ab0686 0x145c00a81ab035e) (w 0x8f43ef8ad10a32 0x177c0ef87d10ff2 0xdc11285e90bd6 0x98c52287a7024e))))) (q (q (q (q (w 0x1c840ab82fd0a16 0x35c39c80a300ce 0x1a843b98783001e 0x452052c01d0e9e) (w 0x13c1f38165856e 0x115c21f834d00f2 0x195410685bb08b6 0x28841f786cd05b2)) (q (w 0x12841868607010a 0x540d581af091e 0x2b4428c8517015a 0x17843fc823d0fbe) (w 0x49c01b82250fa2 0x142c1318a450f4e 0x1c840ab82ff05fa 0x35c39c80a300ce))) (q (q (w 0x5b435087730f06 0x743a780a50672 0x4241ee4085801e 0xc343cd83531442) (w 0x540d581af0686 0x1dcc350823d0fbe 0x110c22f84ea8213 0x16f421f806f0122)) (q (w 0xb640d0820d0b76 0x4242e485df0ca6 0x128430383ef07da 0x2b4428c8517091e) (w 0x1e9c0938037044a 0xbf42858263148a 0x1dcc3c1815705fe 0x184405283390d42)))) (q (q (q (w 0x2143d586490b5e 0x1d3c05180670e42 0x3c06b8739003a 0xe7c22f8652806f) (w 0x110c1f382b709d6 0xc3451080910d9a 0x8f43ef8015035e 0xdc330866b0ba2)) (q (w 0x2142d786490f56 0xbf417f80a50672 0x98c52287a702ae 0x28c09380670e42) (w 0x1ce400e874f0a16 0x1e0c3b986a101ae 0x300a007c763001e 0xaa4004401d81a2))) (q (q (w 0x19e00280d2806f 0x11da042c31103ed 0x11843e140918622 0x2960db88f88147) (w 0x6443db85110145 0x35e258846881a7 0x89c3c384350c69 0x153c1fe8525091e)) (q (w 0xebc1d583a9001e 0x24c2084c78f0f26 0xeb41d583a90096 0x5a6000875c82af) (w 0x1e1a0c3c3e10efd 0xf840ab41a188c2 0x1e5a0abc6c70efe 0x76e3c7854d02d2)))))) (q (q (q (q (q (w 0x3a0fbca7513f1 0xf9c28082198a9a 0x96e3c78157044f 0x7a423387ed154d) (w 0xea412d82b70e66 0x55c3c783af0756 0x424282883282af 0x3a084c1570f2e)) (q (w 0x160c27341578a9e 0x1f5c13b848f0b9e 0x1e5c2a483af0752 0x22644af425b8002) (w 0x6fc12d800e84f7 0x15241f382b10f0e 0xadc39982610212 0x96e3ae80010f2e))) (q (q (w 0x1e1c0c8868f001d 0x96c3c983e708c2 0x4243ae80010f2e 0xf9c1cf81a084b7) (w 0x1e4a0d0c25b0212 0x68612d81a10472 0x1e1a0edc1db001d 0xdb212dc1910f32)) (q (w 0x61e1d583a9030e 0x96c0ed8a8d001d 0x12c0c385ff0b6e 0x42608481a10d8e) (w 0xf8c00741a18f1e 0xa1e2a5800e84b7 0x3a14cc3e9001d 0xf9400742a787fa)))) (q (q (q (w 0xaf6202800e8553 0x3a0c5c18b001d 0xffc00741898312 0xbf6200800e859b) (w 0x3a186c403001d 0x105c007431387f6 0xcce20e800e865b 0x3a19ac3bf001d)) (q (w 0x614007435d884a 0x60e0c1800e830b 0x3a0c6c18d001d 0x10a4007436d8866) (w 0xdf6216800e86f3 0x3a1d6c42b001d 0xc7c0a9400f8862 0xece153852882a7))) (q (q (w 0x5a43cb82a71141 0x5dc0fb43b78f1e 0xdc41b982ed0dca 0xdd4034806d00d6) (w 0x68438d83b70eba 0x1e5c0a0878e80d3 0x1b1c0d0871b02d2 0x191c4fc406980d2)) (q (w 0x27c1bc406b8fda 0x1ac233406d86fa 0x215c158873303d2 0x1c6c1d783ab04b6) (w 0x61a035c78f0342 0x17ec43186c70096 0x1c6c24d84e30c96 0x1e1c3c7810904b6))))) (q (q (q (q (w 0x1e4c1d783a900d6 0x972034c1db00d2 0x85c124823b00be 0x2d7c527406b8b2e) (w 0xc442ee86370eda 0x10d414584f50caa 0xc6204fc72f04d2 0x1a42b2410980d2)) (q (w 0x5a603486048283 0x1ba0c3c06912e5 0x1a42c0406f80d2 0x76e03486028343) (w 0x181a0fbc0690415 0x1a42e9420b80d2 0x5fe034817e8493 0x2b82145c0691459))) (q (q (w 0x1a43a8431180d2 0xdc6034859e8633 0x28ba1b9c0691765 0x1a4005437580d2) (w 0x236034808c8017 0x2f7a1d4c069141d 0x1a430743ab80d2 0xede03487d8875f)) (q (w 0x10ea18dc0690635 0x1a410e43bf80d2 0x9f6034827c843b 0x5d2132c06904c9) (w 0x1a4085417580d2 0x1a603481548217 0x13f20aac55f0281 0x12021f1c25b02ae)))) (q (q (q (w 0x15241f2c965054e 0x12cc2568b2287d3 0xfa40ab82a70a4a 0xfee0a3800107d3) (w 0x55c1fec2a70a49 0xf441ae811487ff 0x68c0ff8413007a 0x2a74261811303c2)) (q (w 0x4041aa85af0c92 0x32414781ab1526 0x1edc44e82990a06 0x6e039801a83ff) (w 0xb2a1aec1a50825 0x21c17f81f7023a 0xe3400882090016 0x2484114822d11a6))) (q (q (w 0x177c2b785c50fc2 0x8ac13185c90b9e 0xeca005c1bf16ea 0x126c5354011850e) (w 0x23f419840878662 0x7de13482fb023b 0x826193832d0a89 0x2fe217fc3550151)) (q (w 0x62c01543278fce 0x100610e8202871b 0x9fa201c0bf0c2d 0x215a00bc019002e) (w 0x114101401984b6 0x2dbc1da8616808b 0x744147440585d2 0x101e45f86170572))))))) (q (q (q (q (q (q (w 0xae420381cb1025 0x1bd41668404880f 0x5b420386d702ee 0x5bc18c8200880b) (w 0x4e409b80b501da 0x4de056892481db 0x2bc07d816f0631 0x4e60f18175030e)) (q (w 0xa9c1b68a8f06f1 0x106c036416f84b6 0x14941cc83c100e6 0x227412d82a702de) (w 0x1f444ed416f8f86 0x78e2af837282eb 0xec01c825902b9 0xbc201dc5410a8a))) (q (q (w 0x614015415d844a 0x2dc4e34185831a 0x864604431982ee 0x292422344078532) (w 0x102621a849b0a16 0x1052206c0010e55 0x72c003441783b6 0xd54089441983a2)) (q (w 0x10964fb86f2883b 0x62415482cd06f9 0x2dc3fb86ba8853 0x1be44a0870d04fe) (w 0x1aea215c7091002 0xf9c56c442d9326 0x1f8421688d30682 0x1bec11585cf0ade)))) (q (q (q (w 0x1c342478bdb0db2 0xdf2218c9410e12 0x24841ad83651476 0xf9c1e88705020a) (w 0x10b446983410fea 0x1c344a08709091e 0x173c0ef856f0fc2 0x147c218842b0b92)) (q (w 0x864388442b8a46 0x1c32081c70d0206 0xefc200442d8a26 0x1f6c2db87f90672) (w 0xd4c233863f0c6e 0xc142a184c30e0a 0x7a40cd82f90606 0x1bdc23087090562))) (q (q (w 0x1a0c000871110c6 0x1fdc37c83e70dfe 0x1bf435d81030e1a 0xecc03b842a8803) (w 0x218c37b842d07fa 0x1c341f384010e1e 0x1bda03bc6bb0206 0x270c19d410388c2)) (q (w 0x142458981690986 0x21ec28c895f09de 0xce40ac810a8803 0x1f6c2b883eb0662) (w 0x1004330866b0fda 0xf8437c82b50dee 0x1a0c382869106a6 0x4388870d0dfe))))) (q (q (q (q (w 0x124c25080770096 0x76c06e841482b3 0xd4c06383db11ce 0xfac1d440c787c2) (w 0x17442bf83390676 0x76e30c86150fb6 0x128424980c702b1 0x1be415a86f703b6)) (q (w 0x1c141a985010d22 0x96c10c87090562 0x1bf400087110e1a 0x56634186ff00ee) (w 0xea628384c51069 0x31c1dd83891329 0xd4c0ed83e10096 0xfac08541db8752))) (q (q (w 0x19ac0b987ed0fb6 0x76c28e883f0cc2 0x1bfc34181590752 0x1be415a86f706a6) (w 0x1c2415887050d22 0x1c4410c825b0a02 0x1c3437e800100ee 0x42c1fd870e8217)) (q (w 0x1c12085c70d0e12 0x27dc37d86f916ee 0x10ac37b8bd9056a 0x96c28083b307fa) (w 0x403b87110432 0x42c220870d0dfa 0x17bc17c899e82b3 0x76e0bb882106ee)))) (q (q (q (w 0xf441a08a9715cd 0x202c16680cf0356 0x37c4af81db0db2 0x140415a86f911a2) (w 0x4388821904b6 0x126c37e80770e1a 0x1de0ac870f0216 0x1c12081c1030e1d)) (q (w 0x42c0ac810300ee 0x40e12d82b080ef 0x64422a410b8d22 0x76e0f4891682b3) (w 0xe9423a84870685 0xd7416943a58152 0x1f448c435d87a2 0xc420b0c0e702c2))) (q (q (w 0x2b440b444019442 0x3ce27d80f314da 0x802136c26d16f5 0x5a2006c00d002a) (w 0x116a0b4c5070a12 0xa1c4b24201897e 0x10ae2458112882b 0x1f2214dc3050535)) (q (w 0x1fa43e381eb0606 0x14f41d641eb8fda 0xb341b6442d86da 0x10ce1de84ec8863) (w 0x10de42181570ed1 0x4ea0e2c1c50899 0x1d940ec85cf0ade 0xb9c3a28769028e)))))) (q (q (q (q (q (w 0x1dc21b82ed0e2e 0x71624f81c48277 0x10ee3b281470ed1 0x10fe2e787e1038a) (w 0xd0421f81d90875 0xaa420580c307a2 0x1d1438b813b0d86 0x1dc21b82e705da)) (q (w 0x7661aa80348277 0x6a2042c50f0109 0xd5403c81f10856 0x116c3c4834d000e) (w 0xe32215c00308ae 0xb841d9438d8306 0x157c071814085c3 0x10ee12d8500886f))) (q (q (w 0x22f221fcb631371 0x150c26181f90e9a 0x18c2f544478642 0x47419884f100c7) (w 0x2e740f585e8823b 0x127c5cb807683d7 0xbe40434455891e 0x21e2a085450986)) (q (w 0x1c5428580630661 0x439582f9063e 0xee421640638e2e 0x147427683f3030a) (w 0x257c3fc85830642 0xcc446885eb0bde 0x126c000872b05f2 0x10b638b87230e26)))) (q (q (q (w 0x117638b80011139 0x10fa22fc0010e2d 0x35e03b8bd901ae 0x1504128832d0651) (w 0x10fe25881d30656 0x10fc4dc82fd0591 0x2a4c2a9807701ae 0x117c39584fd0e2e)) (q (w 0xbe4216872908ba 0xbf41b640d78e46 0xcb401589b9066a 0x29f40fc8545030a) (w 0xdb2164c72b08a2 0xac4dc83351012 0x19243fc8185065a 0x150c2a284c309ca))) (q (q (w 0x126c468895f088e 0x2a4c22882c90e52 0x1c4c39584fd0e2e 0x35e22f872301ae) (w 0x864164c40d0e2d 0xb2206bc0d7081b 0x50206bc0d7080e 0x191a0bfc17f070e)) (q (w 0xdbc14a8993088a 0x5fc1de804509d2 0xf840258315062e 0x37c07c80fb0e92) (w 0x116501804b07c2 0xf441f98a9f07b1 0xf8406f80f9015a 0x18cc2db8a1282ff))))) (q (q (q (q (w 0xa560e0834515ce 0x104218ac29901ad 0x23b218bc4510542 0x1dc056816d0376) (w 0xe6425c83d106da 0xf8418b89b91102 0xaec549871f06aa 0xa9c21d83fd16b6)) (q (w 0x1cac18a86bd04b6 0x110439487170002 0xf9c35e431588ba 0x79c19389f2868b) (w 0xe1e18f819286df 0xe343ed88210db5 0xcd4272836d0ca2 0x130c0fc830b0626))) (q (q (w 0x21c2a1832d1372 0xc5403184510936 0x3ac28082bb0e46 0x18e38b84fd1526) (w 0x203c00a83bd0635 0x163c2d885fb01fa 0x2b1447c83390bda 0x561a983e10096)) (q (w 0xee440782d10bed 0xb341be836d081e 0x540b681770db6 0x1c7c1f0804b0e32) (w 0x1c5c27e80630322 0x1f22031c25b081a 0x119c23284c3140a 0xd12043c7e90fda)))) (q (q (q (w 0xc2432342d180c6 0x61400783b909d6 0x150458b82590986 0x17f447343098a8a) (w 0x150c26184670c7a 0xd4c0f485db05f2 0xc5617c83308617 0xd9c27584c30a86)) (q (w 0x17a432382030616 0x1c7c1a980870b5a 0x1c4c0f48309081e 0x1af438b82d11812) (w 0xac406b42d180c6 0x18c35e82d107ce 0x16b410140638432 0xb460c883a481af))) (q (q (w 0xb22185c4870151 0xb26393806380c6 0xaf650682bd0dcd 0x67e15e82fd033d) (w 0x1da15ec10f0d85 0x73403b41938326 0xbf62518a42839b 0xc6e02883b510cd)) (q (w 0x1edc19ac0010ec9 0x6660cc820c868b 0x1da106c3ed0415 0x9040e140bb8176) (w 0x90618f8b130a8a 0xaec3f1895f1132 0x1b0c00086d70d7a 0x215c52a86be874b)))))))) (q (q (q (q (q (q (q (w 0xff4247843b074a 0x3ba1d2c15704b6 0xe741a784bd000a 0x1615d828307a2) (w 0x2134178806702a5 0xf441b68379027a 0xc5c1bf88810732 0xe941aa8005056a)) (q (w 0xecc11286d70d9e 0xff412d843b054e 0x160ab86c30002 0xa9c00284150901) (w 0x55c36180010dae 0xa9c01f8524800b 0x55c002803f80ee 0x90c08440058da6))) (q (q (w 0x3be175807680cf 0x36006826d0b0d 0x1da079c7f901e5 0xc7403b413d8f1a) (w 0x9b619680e882a7 0x13a175c2fb1135 0xf44086809b003e 0xaa416680c306da)) (q (w 0x8d611a807685e3 0x257a109c21300ed 0xbe417d8b170386 0x70e0f081f50cb6) (w 0x3c1be83970781 0x18641ed400f8532 0x9c408b80af0156 0x4be12c812e8157)))) (q (q (q (w 0x1da12cc22505ed 0xb8c03b427185d2 0x7560ea807685c7 0x1da0e8c1d100ed) (w 0xb7403b41cb8396 0xb96172807685bb 0x1da174c22505e9 0x12dc03b42f58972)) (q (w 0x8ee11d807685ef 0x882111c22300ed 0x89410f4221844a 0xbbe1778076843f) (w 0x1da10ac21500ed 0x89425e406180c2 0xe5e2578076863b 0x12fa1d2c4b100ed))) (q (q (w 0x85c03b43c1844a 0x8461088076842f 0x1da02fc05f00ed 0x254403b43db924a) (w 0x16e02d8076881b 0x1da117c22f00ed 0x28ac03b442d8b7e 0x8de11b8076887f)) (q (w 0x1da222cb6f00ed 0x14403b44478f0a 0x11463ca807680a3 0x1da22ecbed00ed) (w 0xf4c03b42c5858a 0xf2e1e5807687a7 0x1da1f8c3f100ed 0x89404942a5854a))))) (q (q (q (q (w 0x117e44280768127 0x1da231c59700ed 0x8941c243c38786 0xed61da8076870b) (w 0x1da234c81f00ed 0x10bc03b446d9306 0x11be23d8076885f 0x1da00ec01d00ed)) (q (w 0x30403b406b80d6 0x11de5d080768183 0x1da09bc13700ed 0x8941004405880a) (w 0x4ee112813a8403 0x1da0b0c22502c1 0x106403b4225870e 0x1de18d8076870f))) (q (q (w 0x11141e884130521 0x96c13882cd019e 0x10660e584128637 0xd541a2840906f5) (w 0x10261a08007069a 0x2163b680850e5d 0x1b5c3d2891316b9 0x214222c001080a)) (q (w 0xd142ca80858cd6 0x13dc2858409027a 0xf6c1478a3512be 0x4f612d83d10832) (w 0x72c28580850a2d 0xb7410a8162810b 0x1b5c41086f482c7 0x1fb43ed896316be)))) (q (q (q (w 0x1984335847103c2 0x21428b82b51366 0x58c4af850b0936 0xf340e58153068a) (w 0x257a204c31b00fe 0x72c0b18a35010a 0x1cbc5f28090810b 0x19843f484450eda)) (q (w 0x257c27b850b0a3a 0x74400e828f146a 0xd1424d8085000e 0xc4c1e4837f0176) (w 0xc6c204813d07e6 0x2ee1c38a34810b 0xd0c1f882f71645 0x16541a286850322))) (q (q (w 0x7dc41c85eb0ff2 0x10143e18b5d0a16 0x4f605d81570002 0x19820b1c3c30685) (w 0x58c1a285950122 0x1db428280bb0e5e 0x13dc0ab813d0ed6 0x1db405d872f103a)) (q (w 0x217a048c28f027a 0x4f404881d10396 0x43c042876a8123 0x21209ec1570177) (w 0x4f400087c30192 0x212048c1570122 0x55c3e182dd0142 0x2ec048895f0002)))))) (q (q (q (q (q (w 0x11bc003408582ae 0x2864af8091803a 0x1cbc15e81070561 0x4e414f40bb856a) (w 0x37c2988489052a 0x1d8402283e102fe 0x141412d86930eb6 0x1fa022c04b0936)) (q (w 0x6ac12f823b042a 0xd3c0118ae7073a 0xb7400e80450682 0x198424c87e9057a) (w 0x17ec33585b70ae2 0xd1456586670c5e 0x1b84042825b0176 0x1db415a872f0636))) (q (q (w 0x9a4175808e808b 0x19843f4804512be 0x21405d83451596 0xad439782bd0eda) (w 0x109c295404584b6 0x1143b580ef054e 0x3bc1d94045810a 0x3d41de8186811f)) (q (w 0x160c09b820309da 0x6ac0e0858f0b62 0x23e42f685ef12be 0x1df424d882111a2) (w 0x1e9205dc04b0002 0x436b87430d22 0xd1405d816e826f 0xc6c37a81370562)))) (q (q (q (w 0x10143a186d704b6 0xad415c80450002 0x116042843b010a 0x216128824b0469) (w 0x150c12682530469 0x86421d40bb810a 0x22f209cc045026f 0x1fa43f6829f13aa)) (q (w 0x27a09ec0df03d2 0x217c237895f0a16 0x2bfc0d5829101a2 0x1d8204fc139056a) (w 0x86404f862b027a 0xad439782bd008a 0x42c3b0409f8272 0x11410c809f0eca))) (q (q (w 0x4e415a872f057a 0x97c13e895e813f 0x2b405a80af01da 0x3e409981290262) (w 0x16742db80fb0912 0x1cbc3ad82bd0ae2 0x744003410b856a 0x9f209ec45f0522)) (q (w 0xb3c2738117077a 0x6a408982070986 0x9a4285829d03c2 0x8140e0846f12be) (w 0x3e442f85910ade 0x4f4056828501a2 0x1fa42ef810b0ca2 0x12c18d86e10eb6))))) (q (q (q (q (w 0x96c15887650936 0x4e415a872f01be 0x27c1aa82bd07c2 0x3b204fc0450432) (w 0x4c405680af156a 0x122407c81330252 0x162c2cd85ad01f6 0x1d6c06f83e1013e)) (q (w 0xc6c37082b50e5e 0x1d8415e81390096 0x126c534409f8ed6 0x1ba43ce817705f6) (w 0x34628586cb0e6e 0x4e415c82b512be 0x96c158809f0636 0x3b604880450432))) (q (q (w 0xbe439b811d0f39 0x4e415a83cb0462 0x3b404f80450432 0x257c0fb8736822f) (w 0x4e415a80ed022e 0xef414540ed813e 0x203c48d8a1114ba 0x17ec02583e106de)) (q (w 0x20842f6858f0b62 0x1afc36e873102ee 0xae418d82b503ee 0x45e04f80ed0272) (w 0x1cec2ca87fb1041 0x1b3a08ec6bf0dba 0x1fa43fc89090b2a 0x4a619885e90bd6)))) (q (q (q (w 0x474098c26905f6 0xad428581170562 0x27c10c831b04b6 0x3b402281390572) (w 0x2bfc06f86ce81db 0x16bc3f48869170e 0x28208bc8cd0b5a 0x1a443d140a181da)) (q (w 0x244023895e81db 0xc6c37982b50e82 0x4e415c80a10daa 0x11410c83b3013e) (w 0xf6406d84168123 0xf441a08761061e 0x146c1f983f507ee 0x1fa40ef88690ff2))) (q (q (w 0x96c07c858b0b1a 0x126c285872f0eb6 0x19ac3f4810a813f 0x15c427a40a18cc2) (w 0xfdc099837501f6 0x2bc050851b07ea 0x1d841f0809f016a 0xac43b2804b0936)) (q (w 0x142c349852f04b6 0xad4397897d04d2 0x41c15e82190876 0xaf43b586e10e5e) (w 0x27e10c843b056a 0x1cdc39881770029 0x27c15a81f70d7e 0x9c416e895f0506))))))) (q (q (q (q (q (q (w 0x10ec401809101de 0x1b72050c0450432 0x27c15a80a103ee 0x9c416e895f0506) (w 0x86421d809101de 0x126c46840a1808a 0x1b7421286ed016b 0x4a406840db84e2)) (q (w 0x142c08e82fb04d2 0x1d0402386d481a3 0x28415880db01a2 0x96c15a8283013e) (w 0x9c44af88030876 0x86404882dd01de 0x6c435c4045808a 0x1d0407686d4808f))) (q (q (w 0x27e342838a8123 0x1232050c42f0ec9 0x4141b640d1842e 0x3b60f4873081b7) (w 0x1d0a071c0e30535 0x2bc07b40fb8d22 0x11b403f40af81b2 0x185a085c2bf051a)) (q (w 0x334067872b10d6 0x7340a9411d815a 0x4ce1aa82d08253 0x4e61d282f50dcd) (w 0x54e37a80010dc1 0x11d401b41638432 0x11c0b1819106aa 0x173c2b78920806f)))) (q (q (q (w 0x18c02586ed1002 0x11e35c80370dba 0xecc153828307a1 0x58c08086f282c7) (w 0x21a4226834104b6 0x127c0dd89930b5e 0x1bb435c8047008a 0xde0a98219006e)) (q (w 0x52023c4610de5 0x229431f40158dc6 0xd1a0b1c3eb03ce 0x203c1b58383002e) (w 0x16bc2da87d10b0a 0x2c453f80f8802f 0x28440de8b330516 0x5042fa80171326))) (q (q (w 0x58c1f0817b02e6 0xd4c00a80178096 0x19fc22082b10dd2 0x86412d80630dc6) (w 0xdc3708153056a 0x1f4418340158d72 0x264c36f85af054a 0x1bb432f80470842)) (q (w 0xad410c8063002a 0x5635c803702a6 0x1b8400080110de9 0xd540e184108023) (w 0x20044ce85c90fd2 0xadc36e826f0dda 0x437a82b900c6 0x148c24780150dc2))))) (q (q (q (q (w 0xe40fc8542806f 0xdb44ce818d030a 0x1b9c25983990dda 0x18c15b86dd006e) (w 0x148c24782990572 0x1b8400086f50022 0x57409c4037802a 0x4400a82b9006e)) (q (w 0x343ee401187fa 0x18fc2d685c90bba 0xd4c2618467010e 0x6bc17c86e90a86) (w 0xac40f4856d0336 0xa6400880470dda 0x1b7407586e30cfe 0x1bd415c8063056e))) (q (q (w 0x86400a86e10002 0x3637080010dea 0x1b8400081370de9 0x32409e400d801a) (w 0x5614383fc8023 0xde1b881110281 0x1a01cc197076d 0x27d42004047885a)) (q (w 0x1f7c0de81af13e6 0x3600686f08163 0x5ba088c22b12bd 0x6cc3e141378a22) (w 0x1f0402281bb026e 0x3ee07d82d0826f 0x1e941aa8003146a 0xd5407d4139819e)))) (q (q (q (w 0x24bc4aa40fb8f4a 0x3ec15a88210bda 0x1db409c800d0096 0x3ee3e081370f6e) (w 0x1f0407d80710dad 0xae40ff880280e3 0x11403880fb0dae 0x33c00640718f82)) (q (w 0x1660db8058819f 0x3ee36b889d0fed 0x1caa079c7d101e5 0x42209bc07108c2) (w 0xd7c233413982a2 0x91c1cf820309d6 0x42415b83610486 0xce441081510dae))) (q (q (w 0x16bc32481c70662 0x1a407985eb0c6e 0x1cac3be86b50eda 0x1f0409b87b700e2) (w 0xfec3e041378e86 0x6fc5b380fa82a7 0x1cac3e181530f6e 0x4dc3b687c100e2)) (q (w 0x26c1d640fb8e86 0xf4400f804f0836 0x99a00fc2a9059a 0xd84280875905ce) (w 0x127c3e0800b056e 0x1c439587430efa 0x3ec006840b0eda 0x13c0a987b6809f)))))) (q (q (q (q (q (w 0x201c0a8856a809f 0x13c42848a230102 0x145c1de83bb099a 0x194433584ed09ca) (w 0xd841cf83a904ca 0x128c3e087b7056e 0x1cac3e180eb08c2 0x3ec3a1804f00e2)) (q (w 0x99c3e0404f8eda 0x28c17784510816 0x3ec00680710e56 0x8440d44081809e) (w 0x14430b409b83de 0x7e00f8114826f 0x7a05fc189017e 0x23200fc1890036))) (q (q (w 0x17b40a6820313e6 0x1f540f085df0ade 0x73459a85c90b9e 0x2b4201823d138e) (w 0x1d64131850b003e 0xadc1b087c301d6 0x34038872b0f82 0x62400d80bf026e)) (q (w 0x1f0415b8361001a 0x2043db87c107f6 0x1db407d8743009e 0x7e17784688037) (w 0x2c408e843f0eb1 0x19ac0b687db0ba2 0x1df435a851d107e 0x1c4395801f0f86)))) (q (q (q (w 0x5b421f404f859a 0x20605883390eb2 0x5a428c866b0fb6 0x1df435a833b023a) (w 0x128416680710e56 0x13e00f87c3009e 0x1d643e0825b0325 0x199c198887b05f2)) (q (w 0x1f0c02787d50bda 0x6644c9404f803e 0x9242dc83ef05b2 0x1f4c4f984a10756) (w 0x96c0c987590a16 0x2b4417c81510f82 0x199c51083310672 0x1f542ef856f0bda))) (q (q (w 0x7c3e185c90b9e 0x1ad43be80710e56 0x1ad404040bf809e 0x1cac08e82cd0efa) (w 0x1ac11b408180e2 0x1c3c4844700b6 0x1f0412d82af07a2 0x32035c2cd023a)) (q (w 0x31c1a140bf817e 0x1f040d5848f0942 0x1d6456887df0fa6 0xb8c3d281df0ff2) (w 0x20403585e90bd6 0x7c3e1804f017e 0x1c4395800d0efa 0x1edc44380a2803f))))) (q (q (q (q (w 0x1c4395800d003e 0x55c44b8758803f 0x127c20587c10016 0x7c006877d0146) (w 0x1db407d801b0dae 0xbf2027c0710e56 0x82a035c2630a16 0x199c116851d0722)) (q (w 0x1f5428485070b8a 0x128c13b82fd0b9e 0x5cc11f80368103 0xcc419c8a2116e6) (w 0x19ac3ed85d10b8e 0x128c04084f10a2e 0x13c3db81530f86 0x6c36b801f036e))) (q (q (w 0x1df435a80fb0eda 0x3200dc0710e56 0x55c21d401f859a 0x13e0ab87f6806f) (w 0x32051c8990019 0x18406040bf80a2 0xc34591805b0c2e 0x1441718403087e)) (q (w 0x126c25187590f6e 0x2c3419884ed05d6 0x1b5c00681890d6a 0x6c2f58b9d0c92) (w 0xc140a7865c8183 0x17ac2ea83390182 0x306038872b0036 0x29b207dc16f0f81)))) (q (q (q (w 0xefc0a0866b0ba2 0x3407985eb038e 0x1d6417c83050326 0x7ac0fd81f70336) (w 0x1df435a876d01a6 0x1c439580fb0036 0x34e3e0825b09fa 0xf441c680270109)) (q (w 0x1c0668061076a 0xb3402882e30326 0xabc05a87b6804f 0x3ec16687c104b6) (w 0x2e7418840518036 0x5ec0b987d10bd2 0x244c2ea87e90172 0xbec13089090846))) (q (q (w 0x9dc05388a8810b 0x3043e885e10fba 0x1c3d28195010a 0x6c130877d0d6a) (w 0x34c5af80710e56 0x14407d850b0f82 0x49c3e080d316be 0x9c0db808080a3)) (q (w 0x1df409380510eb2 0x3ec12d801b04c2 0x1463e080710e56 0x199c5ce844b077d) (w 0xdcc19c40858bda 0x1f54053cb9d14da 0x6c038872b010a 0x17aa00dc6b50efa))))))))) (q (q (q (q (q (q (q (q (w 0x3400d80b581e6 0x3ec0698b5f00a2 0x1c4395877d0d6a 0x30c006401b8f82) (w 0x1c6230876480a3 0x2512060c0010ec1 0x15d2066c1db07aa 0x1cbc15b82ab03c2)) (q (w 0x265c17c80c1019a 0x43c38b84cb13c2 0xadc09940c18002 0x18dc33880c1073e) (w 0x1d6c28280f30baa 0x43c38b800d0d26 0x1a060c01b0002 0xf0c23b8827039a))) (q (q (w 0x1c5c0608070819b 0x30600d8001021e 0x1c5c24d86311595 0x1ea069c001021e) (w 0x118c068834304ae 0x1c00983c300b6 0x34c1a2826b0f12 0xb3406183d10682)) (q (w 0x408787170182 0x4e1f385110036 0x43b581470689 0x1d8203dc0130036) (w 0x7941ad8365105e 0x16402b81c50922 0x17143f0836912ea 0x17242e781df0ade)))) (q (q (q (w 0x109c09d893d001a 0x1cbc0ab83fd091e 0x415b875b0d26 0x8e403d81bf0036) (w 0x4c00d80010ed6 0x4c15e80628027 0x4e00d800101d6 0x1da202bc1890019)) (q (w 0x5d42d740598002 0x30607383a080f7 0x2942061c25b0861 0x10f45e140d3864a) (w 0x9dc01c846481f7 0x13bc28480b90942 0x14645ab851d115e 0xe63fc8ad10872))) (q (q (w 0xbf205cc1f50919 0xe5c23b410f836e 0x4ce22e8b92823b 0x4ca09bc1490019) (w 0x2eac14741338192 0x52656383288277 0x117409d81cb1025 0x1efc4b688d08277)) (q (w 0xcac10b8006829b 0x115c23b809f00f2 0xa0402c801b033a 0x257c0a680110276) (w 0x1da400882dd01de 0xcc2008c1330e7e 0x1cfa04fc1010bd6 0x1cfa077c76911a2))))) (q (q (q (q (w 0xd12099c2c90fba 0x1da09dc7b31142 0xb34171802704b6 0x536109889280ef) (w 0x320a7c2df0019 0x2cc0f1415385c6 0xc448b868a82c7 0x26412e402f805e)) (q (w 0x5a618189708133 0x6a0b7c2870035 0x5d60008173802a 0xbd40ba417b874a) (w 0xe320bac17b06fe 0xf1422d414d829a 0x5fe12d83d082f7 0x5f44768447113d))) (q (q (w 0x5e1a9801682fb 0xf840be889d0562 0xf1c0c3c4410002 0x2b43d1877b0d62) (w 0x1e8a0bfc7bf02fe 0xb3400680b7030e 0x1dec358817f04b6 0x28f42fb417f8f7e)) (q (w 0xd4c015836b00da 0x1e8c10483c907c2 0xac415d878901a6 0x9cc12d889d0876) (w 0x12c1a0801b01d6 0x5fe3df800102fe 0x6fc1a0807b1325 0xcba03dc17f0f6a)))) (q (q (q (w 0x15bc2f68351123e 0x5dc13f85cf0faa 0x82400680e7016e 0x6fc07583d1059a) (w 0x14520c3c0010036 0xaec03d8187015a 0x6fc12d889d0876 0x9cc3df817f0f6a)) (q (w 0x2b8a03dc00101d6 0xcc419681e105f2 0x17b4166837d03fa 0x1f54006816d0ade) (w 0x9fc5b385cb0b9e 0x6c28082bb015a 0x5fe07582730002 0x30c1dc860109d5))) (q (q (w 0xce417c800d02da 0x160c2f683311042 0x93a061c5cf0faa 0x39c564884d0302) (w 0xc7c11285450412 0x30c11e895f1626 0x140415d817f036e 0x6c075827309fa)) (q (w 0x6c10c8001015a 0x2082061c25b0002 0xf4c4af40b5816a 0xb04099823d1722) (w 0x3ac000801b04e6 0x12a40db85588267 0x17b419883390252 0x173c3ea856f0b06)))))) (q (q (q (q (q (w 0x2d40068b210266 0x30c3bc86ad0f66 0xdfa061c0ad08c2 0xc7c1048b130246) (w 0xf4415d82cd0626 0x6c12d82190876 0x5b40db80768247 0x12c0be856f040a)) (q (w 0xf441ef81330b9e 0x118400687b3059a 0x48c3bc86ad016a 0x30c00080eb04e6) (w 0x53403b40b592be 0x13c408d407785c6 0x128c0db80811326 0x9cc091877900ee))) (q (q (w 0x30c000801b01d6 0x2d405b800d12be 0x35417c85e680ef 0xfbc1ec82cb1152) (w 0x1f4c1c783f907da 0x177c0ef866710f6 0x6842e487d50c42 0x1ab416087a10162)) (q (w 0xf441ef825b0ef2 0x3ac139800d059a 0x288428582630186 0x2c603b89f313ea) (w 0xf441ef804b1029 0x2dc0bb82ad07e6 0x2d603b82630186 0x6ac459848f02f5)))) (q (q (q (w 0x1fe412d87df0fa6 0xb342f583d10fa2 0x9cc05a800d0162 0x1a03bc0770186) (w 0xc04227832b034e 0xfc2058c34d0822 0x5c05288f90356 0x1e841aa80b100f2)) (q (w 0x1ecc02586ad0ef2 0x1ecc3c480010036 0x7f200bc07708c2 0x6dc25481e112f2) (w 0x50c47f822514b6 0xe341b683b9012a 0x1c1e684fd08a6 0x824069802b00da))) (q (q (w 0xaec1a683c904b6 0x3ac10c87890876 0x400b801b04e6 0xc644af409580ee) (w 0x254006884d0302 0xac1e4806d01ce 0xac43c480d30412 0x10ec15d825b00ee)) (q (w 0x6c03d80170432 0x25607582730002 0x2965498355062d 0x10ec15d825b09fa) (w 0x5c10c80eb04e6 0x1a058c0010036 0x88a05ac31f0182 0x1d404e89c105e6))))) (q (q (q (q (w 0x8c006818f016e 0x57c05a816d073a 0xe6c1ca837906da 0x2c4549837f0696) (w 0x10ec15d809500ee 0x86412d84fd04e6 0x400d807b002e 0xc94060407581d6)) (q (w 0x57c03a8007071a 0xd2c1ca836d06f2 0x2c41bf8a930736 0x10ec27e82bb012a) (w 0x9cc00b825b0432 0x1dc000801b01d6 0x2941bf401780f6 0x2e4405683d11102))) (q (q (w 0x96c4458175054e 0x5c143843b0576 0x3ac13980010036 0x5c0ba81b714e2) (w 0x5c095817480eb 0x34005827a80ef 0x1d43bc87b300ee 0x54247828702ea)) (q (w 0x2e000801b002e 0x5400584151311 0x2e000801b002e 0x56005804d07d1) (w 0xaea00bc2190205 0x96c21d80270482 0x6c10c8273002e 0x194200bc00b009a)))) (q (q (q (w 0x130c09384e504ca 0xaec0728b1304b2 0x128c12d843b0562 0x5436a8273002e) (w 0x2c026801b0432 0xe3402f8142802f 0x824092809b0056 0x1c09481cd079a)) (q (w 0x86412d82cd055e 0x142c08781f70d7e 0x257c034800d04c6 0x5436a867b002e) (w 0x2c026801b0d8a 0x13400d82190206 0x9b417840178016 0x6a2013c1890852))) (q (q (w 0x5245288217027e 0xcb413582c5000e 0x135404c407586fa 0x85c2468237021a) (w 0x111c1bf80e9079e 0x1a432640778252 0x4741bf407b8c12 0x1d41898077000e)) (q (w 0xac4139802705e6 0x6c10c84070532 0x5400b800b009a 0x1cc196800e80eb) (w 0x6c10c801700ea 0xf42007c00b009a 0xec05d833300ca 0x3c0c68185020a))))))) (q (q (q (q (q (q (w 0x101c113802705e6 0x6c00b82190532 0x54139800b009a 0x7540e6807a801f) (w 0x9c006895f001e 0x5c10c8407002a 0x3e005804d0036 0x7ec3a0868b00d1)) (q (w 0x9c006895f001e 0xa6420380150562 0x13400d80170432 0x7dc398400f8016) (w 0x86414c82b1001e 0x6c00b840712be 0x32007c00b009a 0xd4c1f54027804e))) (q (q (w 0x80a01dc1090e6e 0xec0f4846706be 0x5442a184c309d6 0xcc40e3833905f2) (w 0x17ac31b85af0c92 0x13400d821901e6 0x21c06b403b8016 0xcc01680310d16)) (q (w 0xf5c1b384ea805b 0x150c3b882030986 0x103c2d686470bfa 0xc24043863d05f2) (w 0x1cc407684650336 0x9a018c33d067e 0xb416180310076 0x6c10c84070532)))) (q (q (q (w 0x9a018c00b009a 0x6c00b84070432 0x502013c00b009a 0xcba019c16901c6) (w 0xfac0a08163060a 0x29b401985d90afe 0x27fc0d7826104f2 0x17242f48443119a)) (q (w 0x1e8c1a980870b5a 0x1dec3a081e9004e 0x101c00a802d0062 0x86400b82990562) (w 0x2c026801b001e 0x560248a4a801f 0x17c4182808906e1 0x9840058331045a))) (q (q (w 0x17b45ce85cf0b8a 0x216200bc9110faa 0x11400840278552 0xb620380128023) (w 0x2aa009c2270025 0x2c20f403181b2 0xee00582648067 0x6a026c0450215)) (q (w 0xc7c00d40658a92 0x1d629f801a80d3 0x6a03bc1f90035 0xc8400d407b8646) (w 0x2260e9801a810f 0x6a04ac2190035 0x150c00d4099865a 0x2762a2801a8137))))) (q (q (q (q (w 0x6a052c5410035 0x14bc26e401b8a8e 0x2c6090800c8157 0x3205ac2ed0019) (w 0x17400640b78816 0x186030800c80bb 0x3202fc05f0019 0x60c00640bb8316)) (q (w 0x30e177800c8183 0x32069c2710019 0x49c174400d8286 0x35e093815c81ab) (w 0xaa071c12704b1 0x1b61be806d0182 0x77c3f681dd018d 0x121c5e640c786a6))) (q (q (w 0x2a41bd82570156 0x272055c1910196 0x107204ec0a5025e 0x130c04d40cb8112) (w 0x27242d9803281cb 0x13c0ad4033836e 0x18dc0df88bd0e5e 0x123c1fe40e78b5e)) (q (w 0x1a43a2826313da 0x26c17c893f0e5e 0x39c26184cb1322 0x55c22a40e78baa) (w 0x1f4443481110892 0x39e0df843501ce 0x3b615384270a49 0x9cc07582bb006d)))) (q (q (q (w 0xd040e241038526 0x2dc02880c307a2 0x16e432040c387ce 0x7941b1820f09ce) (w 0xda410282290586 0x127c0e28a1901ae 0x160c2e2856f04e6 0x20042e787e10922)) (q (w 0x5ac13a40d7837e 0x224052809b091a 0xb942138525105a 0x173c3f080c301ae) (w 0x40c36182931002 0x26441d9899101ce 0x30c0a387648187 0x2b415383d08187))) (q (q (w 0x12c06f83e101f2 0x11341a0825b0ec2 0x16bc2da88690b26 0x127c04982bd1326) (w 0xb2402281470eca 0x26441d940938186 0x30c01980ec8187 0x1cbc02786c31322)) (q (w 0xda061c7170126 0x24c39780c3056a 0xb8406f81788127 0xad44ba872f0b5a) (w 0x12c0228093006e 0x55c3b28761057a 0xd42734037828e 0x25d40e281e106c6)))))) (q (q (q (q (q (w 0x15bc3f0858306d2 0x123c213893d0b9e 0x1d941aa815707fa 0x1cbc01b8717028e) (w 0xcc0ab83b2806b 0xcc21383fe8067 0x1c5c01a804f0d86 0x39c3b24033806e)) (q (w 0xdc38b8033028e 0xd6034801a8067 0x1d94565804b0511 0x26a442b819116be) (w 0xaf412d80330ed6 0xd540554037808a 0x10c3b282b116be 0x114019876b04b6))) (q (q (w 0xde15e804b006e 0x2d7a021c1070579 0x10c39788571576 0xcc3b584a304b6) (w 0x1c5a01bc037008a 0xcc3b5803708c2 0x24e06683d08087 0x2ae028801f07a1)) (q (w 0x133c0498025085d 0x1dac021876504b6 0xe0c1c483410066 0x9402180a08127) (w 0x30e034809a8143 0x1b0a06bc3a705b5 0x1c5c05681b70116 0x1cbc01680a1006e)))) (q (q (q (w 0xdc38b80a103f6 0xcc267876a8117 0x16c44e440a18776 0x8b401685c30d86) (w 0x2840fd83910e5e 0x128401b8717036e 0x291a050c0330ed6 0x3443a284c30a16)) (q (w 0x1c4e783c3017e 0xfcc1fb83d1069a 0xe04021876504b6 0x22c019876b0942) (w 0x1472050c0a10776 0x128405083930cd2 0xeec04980330ed6 0x28610d80068127))) (q (q (w 0x128404983911215 0x24e1dd80330ed6 0x118c0688257027d 0xf0c02d811d000e) (w 0x1cbc0fd80430eca 0x2fe01680370e2e 0x3461a983e106d5 0xf0c22d83410ec2)) (q (w 0x10c3b2804b1392 0x2fc01b87170d86 0x199c2fd866b0b6e 0x1d944e4805a81cf) (w 0xdc38b86c30086 0x39c33585b7017e 0xf5c106803880b7 0x77c3f685d101e6))))) (q (q (q (q (w 0x3442fb85ff0bf2 0xd4c025847f0682 0x2f14066403987c2 0xcc3b583d107e6) (w 0x22c021876504b6 0x33401c8760819b 0x1a4c05f86c300b6 0x1c5c019876b0eb6)) (q (w 0x1d9201cc093006e 0x273a02dc0430f12 0x96c02d83d10626 0x1d9201cc0390116) (w 0xec423a405b8086 0x6441a1800706aa 0x121c17f408b8072 0xe40c8808b0127))) (q (q (w 0x22e3c4805b069a 0x2fe0df88b511a5 0x1c202dc08b00b5 0x562012c0250012) (w 0x10c3b281910616 0xf4401c8313139e 0x9402d825b06aa 0xdc38b803900b6)) (q (w 0x1da4012c0330ed6 0x175431b8bfe8067 0xe63fc8808806f 0x10e3ea862f15b9) (w 0x4f202dc14f0521 0x1fa038c0cf01a6 0x1cc1d3408b885a 0x84c16940cd85b6)))) (q (q (q (w 0x22405c811281a7 0x54c05882d48173 0x34e04380d28163 0x1eca03dc07b0161) (w 0xae400940b1808a 0x1cea076c7b301cf 0x25442b879d0262 0x4076850b04b6)) (q (w 0x1d420e40f98f66 0x21c0d1806d022e 0xd743ce841305f2 0x7c12d809507a2) (w 0x6ac39d80010f66 0x257c0a78bbf0522 0x1ecc07680cf01f2 0x2d405b813a80db))) (q (q (w 0x10ea036c06d0f6a 0x1ecc15a8001012a 0x26c17c837680eb 0x1ed425183370986) (w 0x5dc19c85ef0b06 0x2ddc4af82e101be 0x3b436780750e76 0x1e74000806d0162)) (q (w 0x1d943d98001012a 0x1d624380a480db 0x1ecc0008065007d 0x36c1e8403f8eca) (w 0xda2032c39d0732 0xb1c06581e1109e 0xc74243809b05f2 0x5bc15383fd00ca)))))))) (q (q (q (q (q (q (w 0x1cec13082990002 0x1ecc009804f036e 0x1b4391800b0d9e 0x1a009c765007e) (w 0x14409b846f00c2 0x1b3c02b8153003e 0x1b439187650016 0x8c47f800c807f)) (q (w 0x7c02880ab06fa 0x2c36780570532 0x1b4391803f0eca 0xcd404a40238f66) (w 0x1032011c7b30046 0x6dc00b403f80d2 0x1b439186a50946 0x1d9401180130f6a))) (q (q (w 0x2543fb40238e76 0x2c36787b3009f 0x8c03687230eca 0x17ac0534023866a) (w 0x14604280f30faa 0x1ed43ba86a50e76 0x8c03687230026 0xb436740138eca)) (q (w 0x1ecc03687230016 0x392009c7650026 0x1184009402385f2 0x544122808c805b) (w 0xce40da820509ca 0x27c2f585af0c92 0x1860dd84a70202 0xb2400880e70ed2)))) (q (q (q (w 0xb60758013005a 0x872006c1250019 0x7f419883390486 0x1f542b785ed040a) (w 0xfc3a040658b9e 0x17c09b80b7033e 0x257c069807b0056 0x9fc40087df015a)) (q (w 0x54c4af403f837e 0x1940df87df007e 0xcc02b80eb037e 0xb400980110592) (w 0x17e05a8528807f 0x39c3df816f016e 0xf40b240658592 0x9fc1028741015a))) (q (q (w 0x6ec2e885b706b2 0x1b424f82d680db 0x2fa036c1bb0f7e 0x28c247895f04c6) (w 0xd04036816f07fa 0xfc02b82a90156 0xb601680650026 0xb2400584610da9)) (q (w 0xfe019801300e2 0x17c02bc00b0591 0x17e0b780b7000a 0xfe0168033007e) (w 0x4a002c0050da9 0xc54169406180c2 0x142c0d285eb12be 0x8b443680070b82))))) (q (q (q (q (w 0x4dc14880550042 0x8600984a70376 0xb4a02ac4a70289 0x17ac04385c114ae) (w 0x30405d83390056 0x257c0a7802102da 0x4c25381bb00aa 0xfc03080cf003e)) (q (w 0x4c01984610592 0x33c54c83d08043 0x96c00582c9093e 0x843df8005003e) (w 0x6ec016803300be 0x8a2010c013007e 0x171c31780ef092e 0x16f433586670566))) (q (q (w 0xf403783bf022a 0x8140b681710486 0x16bc0e38339036a 0x6ec04f81010bd6) (w 0x32400887790d5a 0x118424d82c901ce 0xcc01080130552 0x464059857a805b)) (q (w 0x22dc4f78249075e 0x1394275849d06c6 0x68414b864509a2 0x7f41028491038e) (w 0x1f842c185ed005e 0xc0c18287e90ade 0x2d942e485cf0faa 0xa4c2b6880104c2)))) (q (q (q (w 0x8c272402f837e 0x10c2f6864b0662 0x254011c3fd091e 0xfe0df873f0e82) (w 0x13c3df816f0045 0xb240df802f007e 0xcc009802d0042 0x45415180e88047)) (q (w 0xf4197816d021a 0x26c102809905f2 0x121c3ed85b7014a 0x2204226837f0c66) (w 0xa9c1fe80270682 0x1efc0dd849f02de 0x8c07380c90022 0xb415480330026))) (q (q (w 0xb623082c88047 0xb601680570009 0x26a017c2dd0099 0x2a7436984c3012a) (w 0x17ac32482f91042 0x257c0178101013e 0x126c016829311a2 0x257c26180c2805f)) (q (w 0x1fe42c187d309ca 0x1cfc41085eb0bde 0x11ac35f403d8da6 0x10ec02282b50202) (w 0x22a01ec49b007a 0x257c1ed806905ba 0x40446787d30356 0x20842f588690ff2)))))) (q (q (q (w 0xf404a86d30e7e 0xbe016849b005e 0xf602583e11429 0xcc0098023005d) (w 0x5bc047402f8042 0xb409a80450f7e 0xbc00281770026 0x1601080330046)) (q (w 0x4e16e801d008d 0x7602280110da5 0xca010c099074d 0x1600280018002) (w 0x12011c0e1086d 0x20c002402d8882 0x140678232805f 0x3d42c781ec807f))) (w 0x12c0bb828f015a 0x21c769007e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127),(1,15369412773),(2,228),(3,1327236),(4,1121522214451314790),(5,4362510361),(6,66497782988262836293173276),(7,136904566120501),(8,12147957804),(9,104466155479084),(10,162734633574417),(11,267414695559591440732028895238),(12,140754199961781),(13,130856783429758),(14,12147064856),(15,1810460),(16,122605949403165),(17,1764733060227308270370662765346820),(18,2039872),(19,120959433875609),(21,11678236816),(22,101),(23,12617949332),(24,26599578080275078760833043),(25,64),(26,1071978769655718014),(27,15348154978575034277926),(28,229263006474348),(29,1950094376336465948),(30,89470841683948376630231065),(31,136351791357980),(33,9150413822408182145046),(34,16711589932),(40,37781367125939107276234758),(41,10201727113),(44,2031743),(45,842272647127662620),(46,79724056453148),(49,16711581748),(51,311979932621640288056757059590),(52,105015911309438),(53,562982392571469860),(56,12147064860),(58,1153051812507140222),(59,131403384602726),(60,16644907111),(63,12148031637),(64,37781367071893162431905820),(66,126941823042827803957633030),(68,131407411134566),(72,1135007171857055847),(73,130307900375142),(74,17249017982),(76,14966579326),(77,140753461821566),(78,1153050162366496871),(80,71335294169250961680269415),(84,130857454583910),(85,118760410390556),(87,84628054391811776824156179),(92,8707921657567206424678),(94,16711630906),(98,1031424932129742981),(99,1022576557413490129669049565209),(101,129203757367398),(102,855786744947286045),(103,12147925020),(104,12101528030948404437000),(106,1135011022428807197),(107,855786744947392541),(113,1135011022026154013),(115,16711590041),(120,12654930343812969840662),(121,15385147543714628083718),(125,1612345296145391651),(127,127558718529717),(137,130855172620390),(143,136351589875861),(150,136343133036567),(156,311979932621640291905249083398),(159,100067236438119),(167,103916399665180),(170,163421989087109479419942584324),(176,70729171052466017311842349),(179,9150616505835381342361),(183,17249050750),(185,16980476030),(200,136904835899494),(206,136355348521004),(227,175926222757905),(228,2028404384168011847711556643110916),(230,125905155678252),(236,11140980838),(245,56629211357231),(248,100616522457190),(249,100617059360870),(250,12215214247),(251,56629211390007),(253,56628540252205),(256,76170960743384612085202989),(269,71335294169250961680523367),(271,1053937981793255469),(272,1053944579064422445),(279,125907840032812),(301,2040025),(339,2072797),(340,1777817),(356,1474612),(403,21542256665),(417,1121526064956604518),(426,199),(427,15637995687),(436,162731278049318),(447,1917132),(450,1135037413930541101),(467,10604470301),(473,17181941948),(480,1135037413930401837),(497,16980582632),(498,17181941989),(501,196819494158383),(526,15973269606),(533,1117022465329389749),(537,24696946705),(545,19864535057),(547,15906676780),(561,1058437182904361004),(569,842273747377504358),(571,129757741097004),(605,1067482317055287450),(612,18444864046566870888793636277804122116),(637,208915598516253),(696,3547417),(705,3481969),(711,3449113),(728,3449129),(731,3547433),(818,31133086873885328309272598),(840,56630687752217),(964,15705350341),(968,77380587557302186238738580),(1005,3547457),(1014,3383655),(1020,3416445),(1028,208922041360492),(1031,12101528031499435769864),(1037,139104865853669),(1040,175926222757913),(1051,129757741351061),(1054,136904768397465),(1067,1153058408301519029),(1069,90714071629832),(1075,16644325508),(1141,3246789104153330368520),(1146,16643727385),(1147,125907840041101),(1148,35736544083976),(1165,3246919708542524112904),(1199,1523770),(1223,2695465),(1226,486437143636901896),(1279,19864535045),(1285,10330573013989153996817),(1325,1058448727910678691),(1326,10330573015638689914885),(1330,1445703861045239828),(1398,208915598770227),(1408,136354811256997),(1421,229256563884124),(1441,1031427680908894356),(1481,824258248618221716),(1506,208915598639149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2472780 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x10c0d588f511d5 0xfc0bb812d0096 0xb243b4873f057e 0xd5c065403f81d6) (w 0x116c22b87890172 0xfc00e4043800a 0x53c01740478592 0x2e422780a8809b)) (q (w 0x1e241aa804f8112 0x15600282a90156 0x107404c81f501ad 0x139417c84c30036) (w 0x19a43ed85830662 0x1e2202bc4a30cd6 0x15c4048027009e 0x1402a84a306aa))) (q (q (w 0x59c01c85ea804f 0x35417d8b430662 0xaa402a802712be 0x11c3b4873f0946) (w 0xb2436980c90002 0x9e3df8005007e 0x1201cc45b0009 0xd34002403f88ae)) (q (w 0x13e2298004808f 0x1202ac3490009 0x75c0024057839e 0x186227800480bf) (w 0x12032c4590009 0x23dc002406d9036 0x1ee117800480df 0x12041c7890009)))) (q (q (q (w 0x2c0400240878f22 0xe00180048117 0x12004c0090009 0xd0c002408d8322) (w 0x27e0628004811f 0x12051c0ff0009 0x80400240a58856 0xb601681c8814f)) (q (w 0x12054c1cd0009 0x11dc00240ab888e 0x2ce0ce80048163 0x1205acb430009) (w 0x20dc002400f801e 0x161f28004816f 0x19205cc057000d 0x13202fc04700be))) (q (q (w 0x118c1bf4065819e 0x2e4a05fc07b0177 0x27e064809f0172 0x14c04b80730019) (w 0x6a006c0470052 0x7cc150802b0132 0x17405380890226 0xd54147800d00de)) (q (w 0xc02380cf003e 0x14a006c065000e 0x11cc014821f019a 0x6e1bf81610746) (w 0x22425d80210069 0x29400380470036 0x3414880d500d2 0x8605580a48037))))) (q (q (q (q (w 0x3400d817710b5 0x1da4369804b0042 0x882006c00100fe 0x53c20e80770112) (w 0x139200dc0cf016a 0x20842f7858303b2 0x1da436984a30036 0x15c0f881a9017e)) (q (w 0x1efc04f8001001a 0xf02006c0270592 0x2404780550126 0x17c05c808d008a) (w 0x340318009811a 0x6e0548006801b 0x2e369800b0ed1 0x3c0314021801a))) (q (q (w 0x82012c025001f 0x5bc00240218a22 0x40368172800b 0x84014c7bf004f) (w 0x7c405480ba8043 0x2ac058800700f6 0x8400480248057 0x26010808d07c6)) (q (w 0x2cc058801b0085 0x14400b401b80b2 0x1efc39f84a3036e 0x6c01986ad0ef2) (w 0x6e0158017801a 0xec040866b15d9 0x19a010c1b70946 0xcc40e383690296)))) (q (q (q (w 0xb542f585af074e 0x1a401080e301e6 0x1efc0db806b12be 0x9cc01986ad0ef2) (w 0x5c149801b001a 0x92006c02700b2 0x24006808d107a 0x36054803e8013)) (q (w 0xef4221898f101d 0x2e4a00bc0090092 0x33c02d401b8116 0x3c00582c8804f) (w 0xbe401e400b8066 0x1f6c2b885b7065e 0x1a4009800a801f 0x297401640138002))) (q (q (w 0x23e43f6858f01f6 0xc441085e90bda 0x1a4439f801312be 0x12c3d0835307c2) (w 0x1ab43bc807102ee 0x9cc0198045003a 0x2c6a009c0090016 0x17dc2fc83bb018e)) (q (w 0xd041b5801d932a 0x2c00f80a307a2 0x4c25183530ef2 0x43d080790096) (w 0x10cc0aa402b8012 0x3640d681b907d6 0x23e431f865101ba 0xac0bb800f1236)))))) (q (q (q (q (q (w 0x1ab402586910e7e 0xcc3d083530ef2 0x3e00480130946 0xfd406e80410991) (w 0x2bc50580fd09ca 0x160c27d8bc501ee 0x17b42f787f90b1e 0x6540bb83390bd6)) (q (w 0x3c056811f019e 0x1ab43bc87a10946 0x3e00980330016 0x1cdc398801d01a1) (w 0x2f41a081f70096 0x96c00f806507a2 0x25400c84a30066 0x4c007800b0002))) (q (q (w 0x28406a401d8012 0x11c030804f0106 0x1fe440483d1005e 0x144400e88210bd6) (w 0x128c019825b09fa 0x2c00080950032 0x3e0048013001e 0x33c0bb8a651041)) (q (w 0x2c019800f015a 0x76026800a801f 0x1fe404d82f9006d 0xf441c28809090e) (w 0x7a425185110072 0x1afc00186cb06a6 0x96c00980950032 0x2400580010da6)))) (q (q (q (w 0x18405080828027 0x13f40018013008e 0x1afc0fb895f04b6 0x254019800b0032) (w 0xe00480010da6 0x1992009c5b10109 0x65400989ff0046 0xd4c00180cf00fe)) (q (w 0x7a40f586cb002e 0x1b4c04a80190d7e 0x400786c50cf6 0x3e00480330016) (w 0xf8439b401791ea 0x7419388208033 0x640fb81e912be 0x400b809510ae))) (q (q (w 0xcc00783df0016 0x7a4193401d8012 0x25442b80191042 0x400e80cf002e) (w 0x3c1ef80330016 0x1d404e40178012 0x8c07883dd081e 0x4c4ff8015016e)) (q (w 0x7a40f586cb06a6 0x1fc35f8285032a 0x25442b8501019e 0x1b1433d86d30006) (w 0x400783df002e 0xe004800b0066 0xa0c043400f8052 0x140404883b3054e))))) (q (q (q (q (w 0x25412d885709fa 0x2c0008003001e 0x22c01340038012 0x243b481f712be) (w 0x3e00d80028017 0x4e00180e70049 0x95403e83a70975 0x3200aca5b027e)) (q (w 0x2cc058886700f2 0xf42006c0090026 0xc1548083070a 0x1cfc0fd800c802f) (w 0x6600480130592 0x71c27282470271 0x17ac32483310672 0x128c010806b01e6))) (q (q (w 0x64149800d036e 0x1da43bc86ad0002 0x3616480130f7e 0x17a000c0010009) (w 0x4006800700f2 0x20a002c0090026 0x7dc4af80390436 0x324007873f0ed2)) (q (w 0x4c000800d0116 0x1e0018009000a 0x140038015002d 0x257c00580110116) (w 0x3c39f876903ee 0x400680130192 0x30012 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h24 h28 h30 h36 h48 h52 h56 h58 h59 h60 h64 h73 h96 h100 h105 h107 h109
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u84 := (R u20 Z970 20)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2472780 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R u20 Z994 20) u28 28) u52 52),Z2369,Z3661⟩,⟨(R u71 Z332 71),Z1325,(R u37 Z2703 37),Z3898⟩,⟨Z579,Z1557,(R (R Z3101 u122 122) u123 123),Z4006⟩,⟨Z785,Z1905,Z3390,(R Z4117 u107 107)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1073 u69 69),Z2468,Z3749⟩,⟨(R u71 Z370 71),Z1372,(R u56 Z2767 56),(R Z3925 u48 48)⟩,⟨Z628,Z1594,Z3200,(R Z4027 u48 48)⟩,⟨(R u1 Z830 1),(R u101 Z1939 101),Z3472,(R (R Z4144 u60 60) u107 107)⟩⟩,⟨⟨(R u36 Z156 36),(R u7 Z1145 7),Z2541,Z3820⟩,⟨Z478,(R (R Z1446 u84 84) u96 96),(R Z2805 u120 120),Z3944⟩,⟨Z694,Z1712,(R (R Z3258 u123 123) u125 125),Z4048⟩,⟨(R u20 Z880 20),(R (R Z2060 u100 100) u120 120),Z3528,(R Z4166 u60 60)⟩⟩,⟨⟨Z290,(R u57 Z1239 57),(R (R Z2615 u52 52) u59 59),Z3873⟩,⟨Z509,Z1533,(R u56 Z2862 56),(R Z3965 u96 96)⟩,⟨(R u71 Z742 71),(R u36 Z1829 36),Z3323,(R (R Z4071 u96 96) u107 107)⟩,⟨Z917,(R u36 Z2232 36),Z3591,Z917⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z1025,(R u106 Z2373 106),Z3668⟩,⟨(R u7 Z336 7),(R Z1335 u89 89),(R u101 Z2736 101),Z3904⟩,⟨Z591,Z1562,(R u57 Z3111 57),Z4011⟩,⟨Z797,(R u37 Z1910 37),Z3417,Z4121⟩⟩,⟨⟨Z87,(R (R Z1098 u24 24) u30 30),Z2482,Z3769⟩,⟨(R u1 Z398 1),(R Z1388 u89 89),Z2772,Z3929⟩,⟨Z653,(R Z1600 u96 96),(R (R Z3207 u122 122) u125 125),Z4032⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 (R u7 Z1962 7) 37),Z3501,(R Z4148 u48 48)⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R u71 Z1161 71),(R (R Z2563 u52 52) u58 58),Z3827⟩,⟨(R u106 Z482 106),(R Z1469 u30 30),(R u56 Z2810 56),Z3950⟩,⟨Z704,(R u106 Z1755 106),Z3291,Z4054⟩,⟨Z889,(R u106 (R u105 Z2148 105) 106),Z3563,Z889⟩⟩,⟨⟨(R u7 Z306 7),(R u57 Z1248 57),Z2627,Z3877⟩,⟨(R (R Z545 u73 73) u107 107),Z1543,(R (R u56 (R Z2883 u24 24) 56) u64 64),(R Z3972 u107 107)⟩,⟨(R u71 Z749 71),(R (R u36 Z1839 36) u52 52),Z3328,(R (R Z4076 u60 60) u96 96)⟩,⟨(R u20 Z926 20),Z2268,Z3614,(R u20 Z926 20)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1050,Z2394,Z3718⟩,⟨(R u7 Z343 7),(R (R Z1339 u89 89) u122 122),(R u56 Z2754 56),Z3908⟩,⟨Z596,Z1566,Z3158,Z4016⟩,⟨(R Z808 u96 96),(R u37 Z1914 37),Z3436,(R Z4127 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1120,Z2486,Z3780⟩,⟨Z443,(R (R Z1393 u89 89) u123 123),Z2788,Z3935⟩,⟨Z663,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z3231,Z4036⟩,⟨(R u20 Z868 20),(R u101 (R u71 Z1988 71) 101),Z3510,Z4153⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R u71 Z1169 71),Z2580,Z3832⟩,⟨(R u106 Z486 106),Z1487,Z2832,Z3955⟩,⟨(R u7 Z713 7),Z1765,(R (R Z3312 u96 96) u120 120),Z4059⟩,⟨Z907,(R (R u106 Z2169 106) u122 122),Z3570,Z907⟩⟩,⟨⟨(R u71 Z319 71),(R u57 Z1254 57),(R Z2643 u113 113),Z3882⟩,⟨Z561,(R Z1547 u96 96),(R u57 Z2925 57),(R Z3977 u60 60)⟩,⟨Z761,(R u37 Z1873 37),Z3339,(R Z4087 u107 107)⟩,⟨Z958,(R u37 Z2291 37),Z3619,Z958⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1058,(R (R Z2430 u107 107) u109 109),Z3724⟩,⟨(R u71 Z366 71),(R (R Z1363 u28 28) u59 59),Z2762,Z3918⟩,⟨Z606,Z1579,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4020⟩,⟨(R u1 Z817 1),(R u101 Z1934 101),Z3449,Z4131⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1126,(R u57 Z2497 57),Z3787⟩,⟨Z454,Z1436,Z2799,Z3939⟩,⟨(R Z677 u30 30),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R Z3236 u59 59) u64 64),(R Z4043 u48 48)⟩,⟨(R u20 Z876 20),Z2011,Z3519,(R Z4159 u60 60)⟩⟩,⟨⟨Z267,(R u71 Z1175 71),(R (R Z2591 u113 113) u122 122),Z3854⟩,⟨Z497,(R (R Z1498 u89 89) u125 125),(R Z2853 u120 120),Z3961⟩,⟨(R u7 Z722 7),(R u36 Z1819 36),Z3318,Z4064⟩,⟨(R Z912 u84 84),(R (R Z2193 u41 41) u59 59),Z3577,(R Z912 u84 84)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z2696 u84 84) u100 100) u120 120),Z3886⟩,⟨(R Z570 u28 28),Z1553,Z3097,Z4000⟩,⟨Z772,(R u101 Z1889 101),Z3384,(R Z4097 u60 60)⟩,⟨(R Z968 u84 84),(R (R Z2351 u42 42) u48 48),Z3653,(R Z968 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),Z2370,Z3663⟩,⟨(R u71 (R Z333 u69 69) 71),Z1326,(R u37 Z2710 37),Z3901⟩,⟨Z581,Z1558,(R (R Z3102 u122 122) u123 123),Z4007⟩,⟨Z788,(R u37 Z1906 37),Z3401,(R Z4118 u48 48)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1075 u69 69),Z2471,Z3752⟩,⟨Z386,Z1373,(R u56 Z2768 56),(R Z3926 u48 48)⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z1595,Z3204,Z4028⟩,⟨(R u65 Z840 65),(R u101 Z1941 101),Z3488,(R Z4145 u107 107)⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),(R u7 Z1146 7),Z2547,Z3823⟩,⟨(R u106 Z479 106),Z1447,Z2806,(R Z3945 u96 96)⟩,⟨Z700,(R u36 Z1724 36),(R (R Z3259 u123 123) u125 125),Z4049⟩,⟨Z881,(R u106 (R u105 Z2144 105) 106),Z3530,Z4167⟩⟩,⟨⟨Z293,(R u57 Z1242 57),(R (R Z2616 u52 52) u59 59),Z3874⟩,⟨Z512,Z1534,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3966⟩,⟨(R u71 Z745 71),(R u36 Z1831 36),Z3324,(R (R Z4072 u48 48) u96 96)⟩,⟨(R u20 Z919 20),(R u106 Z2261 106),Z3596,(R u20 Z919 20)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1032,(R u106 Z2374 106),Z3670⟩,⟨(R u7 Z338 7),(R (R Z1336 u89 89) u122 122),(R u101 Z2742 101),Z3905⟩,⟨Z593,Z1563,(R u57 Z3112 57),Z4012⟩,⟨Z799,(R u37 Z1911 37),Z3432,Z4122⟩⟩,⟨⟨Z88,(R (R Z1100 u24 24) u30 30),Z2483,Z3775⟩,⟨(R Z410 u41 41),(R (R Z1389 u89 89) u123 123),Z2773,Z3930⟩,⟨Z654,(R Z1603 u96 96),(R Z3208 u125 125),Z4033⟩,⟨Z864,(R u37 (R u7 Z1971 7) 37),Z3505,(R (R Z4150 u48 48) u60 60)⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R u71 Z1163 71),(R (R Z2565 u52 52) u58 58),Z3828⟩,⟨Z483,(R Z1470 u30 30),(R u56 Z2811 56),(R Z3952 u107 107)⟩,⟨Z705,(R u106 Z1756 106),Z3293,Z4055⟩,⟨Z895,(R u106 (R u105 Z2150 105) 106),Z3564,Z895⟩⟩,⟨⟨(R u7 Z315 7),(R u57 Z1250 57),Z2630,Z3879⟩,⟨Z546,Z1544,(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),(R Z3973 u48 48)⟩,⟨(R u71 Z751 71),(R (R u36 Z1842 36) u52 52),Z3331,(R Z4077 u96 96)⟩,⟨Z935,(R (R Z2274 u100 100) u107 107),Z3615,Z935⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1051,Z2401,Z3719⟩,⟨(R u71 Z362 71),Z1341,(R u56 Z2755 56),(R Z3909 u96 96)⟩,⟨Z597,Z1568,Z3166,Z4017⟩,⟨(R Z809 u96 96),Z1931,Z3437,Z4128⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1121,Z2487,Z3783⟩,⟨Z446,Z1423,Z2796,Z3936⟩,⟨Z665,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z3232 u59 59) u64 64),Z4039⟩,⟨Z869,(R u101 (R u71 Z1997 71) 101),Z3512,(R Z4155 u60 60)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R u71 Z1171 71),Z2583,Z3833⟩,⟨(R Z487 u73 73),(R (R Z1495 u89 89) u125 125),Z2843,(R Z3957 u60 60)⟩,⟨(R u7 Z714 7),(R u36 Z1773 36),(R (R Z3314 u96 96) u120 120),Z4060⟩,⟨Z908,Z2177,Z3572,Z908⟩⟩,⟨⟨(R u71 Z320 71),Z1288,(R (R Z2644 u113 113) u123 123),Z3883⟩,⟨Z564,(R Z1549 u96 96),(R u57 Z2927 57),Z3978⟩,⟨Z764,(R u37 Z1879 37),Z3341,(R Z4089 u48 48)⟩,⟨Z961,Z2329,Z3620,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1067,(R (R Z2434 u107 107) u109 109),Z3743⟩,⟨(R u71 Z367 71),(R (R Z1364 u28 28) u59 59),(R u56 Z2764 56),Z3919⟩,⟨Z609,Z1590,(R (R Z3183 u30 30) u58 58),Z4023⟩,⟨(R u1 Z819 1),(R u101 Z1936 101),Z3451,(R (R Z4140 u48 48) u107 107)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1127,(R u57 Z2499 57),Z3789⟩,⟨Z457,(R (R Z1441 u84 84) u96 96),(R Z2801 u120 120),Z3941⟩,⟨Z686,(R u37 (R u1 Z1666 1) 37),Z3246,Z4044⟩,⟨(R u20 Z877 20),(R u56 (R u36 Z2023 36) 56),Z3521,Z4160⟩⟩,⟨⟨(R Z269 u5 5),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R Z2592 u113 113) u122 122),Z3861⟩,⟨Z499,(R (R Z1499 u89 89) u125 125),(R Z2855 u120 120),Z3962⟩,⟨(R u71 Z736 71),(R u36 Z1822 36),Z3319,(R Z4065 u96 96)⟩,⟨(R Z913 u84 84),(R (R Z2194 u41 41) u59 59),Z3578,(R Z913 u84 84)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1312 u28 28) u58 58),(R (R (R Z2698 u84 84) u100 100) u120 120),Z3895⟩,⟨(R Z571 u28 28),Z1554,Z3098,Z4001⟩,⟨Z775,(R u101 Z1892 101),Z3385,Z4099⟩,⟨(R (R (R u20 Z991 20) u24 24) u28 28),(R u106 Z2366 106),Z3654,(R (R (R u20 Z991 20) u24 24) u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),Z2371,Z3665⟩,⟨Z334,Z1328,(R u37 Z2716 37),Z3902⟩,⟨Z584,Z1559,(R u57 Z3106 57),(R Z4009 u107 107)⟩,⟨Z791,(R u37 Z1908 37),Z3410,(R Z4119 u48 48)⟩⟩,⟨⟨(R u65 Z69 65),Z1076,Z2477,Z3756⟩,⟨(R u1 Z389 1),Z1375,(R u56 Z2769 56),Z3927⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1597,(R (R Z3205 u122 122) u125 125),Z4029⟩,⟨(R u65 Z843 65),Z1957,Z3495,(R Z4146 u107 107)⟩⟩,⟨⟨(R u20 Z158 20),(R u7 Z1148 7),Z2551,Z3825⟩,⟨Z480,Z1462,(R u56 Z2807 56),Z3946⟩,⟨Z701,(R u36 Z1728 36),(R (R Z3260 u123 123) u125 125),(R Z4050 u96 96)⟩,⟨Z882,(R u106 (R u105 Z2145 105) 106),Z3531,Z882⟩⟩,⟨⟨(R Z295 u69 69),(R u57 Z1244 57),(R (R Z2618 u52 52) u59 59),Z3875⟩,⟨Z525,Z1535,(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),Z3969⟩,⟨(R u71 Z746 71),(R u36 Z1833 36),Z3325,(R Z4073 u96 96)⟩,⟨(R u20 Z922 20),(R u106 Z2262 106),Z3610,(R u20 Z922 20)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1046 u5 5),Z2375,Z3675⟩,⟨(R u7 Z339 7),(R (R Z1337 u89 89) u122 122),(R (R Z2748 u113 113) u125 125),Z3906⟩,⟨Z594,Z1564,(R u57 Z3117 57),(R Z4014 u60 60)⟩,⟨Z802,(R u37 Z1912 37),Z3433,Z4123⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1102 u24 24) u30 30),Z2484,Z3776⟩,⟨Z440,(R (R Z1390 u89 89) u123 123),Z2784,(R Z3933 u60 60)⟩,⟨Z656,(R Z1604 u96 96),(R (R Z3209 u122 122) u125 125),Z4034⟩,⟨(R u20 Z865 20),(R u37 (R u7 Z1973 7) 37),Z3508,(R Z4151 u48 48)⟩⟩,⟨⟨Z178,(R u71 Z1165 71),(R (R Z2567 u52 52) u58 58),Z3829⟩,⟨(R u106 Z484 106),(R Z1471 u30 30),(R u56 Z2813 56),(R Z3953 u48 48)⟩,⟨(R u7 Z707 7),(R u106 Z1758 106),Z3296,(R Z4057 u107 107)⟩,⟨Z897,(R u106 (R u105 Z2152 105) 106),Z3566,Z897⟩⟩,⟨⟨(R u7 Z316 7),(R u57 Z1251 57),(R (R Z2641 u113 113) u123 123),Z3880⟩,⟨Z557,Z1545,(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),Z3974⟩,⟨Z758,(R (R u36 Z1843 36) u52 52),Z3333,(R Z4078 u96 96)⟩,⟨Z943,(R u37 Z2278 37),Z3616,Z943⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1054,(R Z2406 u48 48),Z3721⟩,⟨(R u71 Z364 71),Z1352,Z2758,(R Z3910 u96 96)⟩,⟨Z598,Z1571,(R (R Z3179 u58 58) u64 64),Z4018⟩,⟨Z811,(R u101 Z1932 101),Z3439,Z4129⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1123,(R u57 Z2490 57),Z3784⟩,⟨Z451,Z1424,Z2797,Z3937⟩,⟨Z670,(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R Z3233 u59 59) u64 64),Z4040⟩,⟨Z873,(R u101 (R u71 Z1999 71) 101),Z3514,Z4156⟩⟩,⟨⟨Z247,(R u71 Z1172 71),(R (R Z2588 u113 113) u122 122),Z3835⟩,⟨Z493,(R (R Z1496 u89 89) u125 125),Z2847,Z3958⟩,⟨(R u7 Z716 7),(R (R (R Z1813 u97 97) u100 100) u107 107),(R (R Z3316 u96 96) u120 120),(R Z4062 u60 60)⟩,⟨Z909,Z2188,Z3574,Z909⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1309 u28 28) u30 30),(R (R Z2646 u113 113) u123 123),Z3884⟩,⟨(R Z567 u28 28),(R Z1550 u96 96),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3979⟩,⟨Z769,(R u37 Z1880 37),Z3372,Z4091⟩,⟨(R Z964 u84 84),Z2339,Z3635,(R Z964 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1070 u69 69),Z2465,Z3745⟩,⟨(R u71 Z368 71),(R (R Z1365 u28 28) u59 59),(R u56 Z2765 56),Z3920⟩,⟨Z615,Z1591,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4024⟩,⟨(R u1 Z823 1),(R u101 Z1937 101),Z3458,(R Z4141 u107 107)⟩⟩,⟨⟨Z141,Z1128,(R u57 Z2503 57),Z3791⟩,⟨(R Z462 u42 42),(R (R Z1442 u84 84) u96 96),(R Z2802 u120 120),Z3942⟩,⟨Z690,(R u37 (R u1 Z1672 1) 37),Z3247,Z4045⟩,⟨(R u20 Z878 20),(R u56 (R u36 Z2030 36) 56),Z3524,Z4161⟩⟩,⟨⟨Z284,(R (R (R Z1233 u84 84) u96 96) u120 120),Z2594,Z3866⟩,⟨Z500,Z1531,(R Z2856 u120 120),Z3963⟩,⟨(R u71 Z739 71),(R u36 Z1823 36),Z3321,(R Z4068 u96 96)⟩,⟨(R Z914 u84 84),(R (R Z2196 u41 41) u59 59),Z3579,(R Z914 u84 84)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1313 u30 30) u58 58),(R (R (R Z2699 u84 84) u100 100) u120 120),Z3896⟩,⟨(R Z572 u28 28),Z1555,(R (R Z3099 u122 122) u123 123),(R Z4002 u96 96)⟩,⟨(R Z780 u48 48),(R u101 Z1896 101),Z3386,Z4101⟩,⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R u106 Z2367 106),Z3658,(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1023,(R u106 Z2372 106),Z3666⟩,⟨(R u7 Z335 7),Z1331,(R u101 Z2729 101),Z3903⟩,⟨Z588,Z1560,(R u57 Z3110 57),(R Z4010 u48 48)⟩,⟨Z795,(R u37 Z1909 37),Z3412,Z4120⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1097 u24 24) u30 30),Z2480,Z3763⟩,⟨(R u1 Z392 1),Z1384,Z2771,Z3928⟩,⟨Z652,Z1598,(R (R Z3206 u122 122) u125 125),(R Z4031 u60 60)⟩,⟨(R u65 Z849 65),Z1958,Z3500,(R Z4147 u48 48)⟩⟩,⟨⟨(R u36 Z159 36),(R u7 Z1149 7),(R (R Z2562 u52 52) u58 58),Z3826⟩,⟨(R u106 Z481 106),(R Z1468 u30 30),(R u56 Z2808 56),Z3949⟩,⟨Z703,(R Z1737 u42 42),(R (R Z3263 u123 123) u125 125),Z4051⟩,⟨Z884,(R u106 (R u105 Z2147 105) 106),Z3534,Z884⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1245 57),(R (R Z2619 u52 52) u59 59),Z3876⟩,⟨(R (R Z541 u73 73) u107 107),Z1536,(R u56 (R (R Z2882 u24 24) u52 52) 56),Z3970⟩,⟨(R u71 Z748 71),(R u36 Z1836 36),Z3327,(R Z4074 u96 96)⟩,⟨(R u20 Z924 20),(R u106 Z2265 106),Z3613,(R u20 Z924 20)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1049 u5 5),Z2382,Z3716⟩,⟨(R u7 Z341 7),(R (R Z1338 u89 89) u122 122),Z2753,Z3907⟩,⟨Z595,Z1565,(R u57 Z3118 57),Z4015⟩,⟨(R Z805 u96 96),(R u37 Z1913 37),Z3434,(R Z4126 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1115,Z2485,Z3778⟩,⟨Z441,(R (R Z1391 u89 89) u123 123),Z2786,(R Z3934 u60 60)⟩,⟨Z659,(R (R (R Z1627 u24 24) u28 28) u30 30),Z3211,(R Z4035 u96 96)⟩,⟨(R u20 Z866 20),(R u37 (R u7 Z1974 7) 37),Z3509,(R Z4152 u48 48)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R u71 Z1167 71),Z2579,Z3830⟩,⟨(R u106 Z485 106),(R Z1472 u30 30),(R u56 Z2815 56),Z3954⟩,⟨(R u7 Z710 7),(R (R Z1761 u97 97) u100 100),Z3302,(R Z4058 u48 48)⟩,⟨Z899,(R u106 Z2161 106),Z3568,Z899⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1253 57),(R (R Z2642 u113 113) u123 123),Z3881⟩,⟨Z559,Z1546,(R u57 Z2923 57),Z3975⟩,⟨Z759,(R (R u36 Z1844 36) u52 52),Z3335,Z4082⟩,⟨Z954,(R u37 Z2285 37),Z3617,Z954⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1056,Z2418,Z3722⟩,⟨(R u71 Z365 71),Z1358,Z2760,Z3913⟩,⟨Z605,Z1572,(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z4019 u96 96)⟩,⟨(R u1 Z814 1),(R u101 Z1933 101),Z3445,Z4130⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1124,(R u57 Z2493 57),Z3786⟩,⟨Z452,Z1430,Z2798,Z3938⟩,⟨(R Z676 u30 30),(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R Z3234 u59 59) u64 64),(R Z4042 u107 107)⟩,⟨(R u20 Z875 20),(R u101 (R u71 Z2000 71) 101),Z3515,Z4157⟩⟩,⟨⟨Z261,(R u71 Z1174 71),(R (R Z2589 u113 113) u122 122),Z3841⟩,⟨Z496,(R Z1497 u125 125),Z2850,Z3959⟩,⟨(R u7 Z720 7),(R (R Z1814 u97 97) u100 100),Z3317,Z4063⟩,⟨Z910,(R (R Z2191 u41 41) u59 59),Z3575,Z910⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2675,Z3885⟩,⟨(R Z569 u28 28),(R Z1552 u96 96),Z3096,Z3999⟩,⟨Z770,(R u37 (R Z1888 u5 5) 37),Z3382,Z4093⟩,⟨(R Z966 u84 84),Z2349,Z3652,(R Z966 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1072 u69 69),Z2467,Z3746⟩,⟨(R u71 Z369 71),(R (R Z1366 u28 28) u59 59),(R u56 Z2766 56),(R Z3924 u107 107)⟩,⟨(R Z621 u5 5),Z1592,Z3199,(R Z4026 u107 107)⟩,⟨(R u1 Z828 1),(R u101 Z1938 101),Z3469,(R Z4142 u107 107)⟩⟩,⟨⟨(R u20 Z155 20),(R u7 Z1143 7),Z2511,Z3792⟩,⟨Z477,(R (R Z1445 u84 84) u96 96),(R Z2803 u120 120),Z3943⟩,⟨Z692,(R u37 (R u1 Z1678 1) 37),Z3257,(R Z4047 u60 60)⟩,⟨(R u20 Z879 20),Z2052,Z3525,(R Z4165 u60 60)⟩⟩,⟨⟨Z287,(R (R (R Z1234 u84 84) u96 96) u120 120),Z2607,Z3868⟩,⟨Z503,Z1532,(R Z2857 u120 120),Z3964⟩,⟨(R u71 Z740 71),(R u36 Z1825 36),Z3322,(R Z4069 u96 96)⟩,⟨(R Z916 u84 84),Z2223,Z3589,(R Z916 u84 84)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2700,Z3897⟩,⟨Z575,Z1556,(R (R Z3100 u122 122) u123 123),Z4003⟩,⟨(R Z782 u48 48),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3388,(R Z4116 u107 107)⟩,⟨(R (R (R u20 Z993 20) u24 24) u52 52),(R u106 Z2368 106),Z3660,(R (R (R u20 Z993 20) u24 24) u52 52)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
