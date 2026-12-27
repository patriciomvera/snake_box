import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2274727 : Store4 := (node (node (node (node (node (lf 57349) (lf 106115691405487) (lf 3424537) (lf 126458870415456)) (node (lf 117110136316053) (lf 6241755205) (lf 3375481) (lf 117110136316053)) (node (lf 11208532131) (lf 6510321755) (lf 12215091228) (lf 11208532131)) (node (lf 16040452263) (lf 132507192058031) (lf 1966262) (lf 16040452263))) (node (node (lf 1237127) (lf 1441187619047604256) (lf 3309873) (lf 1237127)) (node (lf 119307280490633) (lf 53331750395977) (lf 3383707) (lf 119307280490633)) (node (lf 3557072901) (lf 69825498701915) (lf 102265856147496) (lf 3557072901)) (node (lf 132503030833321) (lf 25502253148) (lf 13893107776) (lf 132503030833321))) (node (node (lf 9887797121270329483268) (lf 1630279) (lf 3522881) (lf 9887797121270329483268)) (node (lf 86322065875085) (lf 1761367) (lf 1695879) (lf 86322065875085)) (node (lf 1333091880732508168) (lf 7315431461) (lf 109962706092076) (lf 1333091880732508168)) (node (lf 103366241058964) (lf 17114603713) (lf 116561655005256) (lf 103366241058964))) (node (node (lf 7674638256168252833928) (lf 8560262142083443769540) (lf 3490133) (lf 7674638256168252833928)) (node (lf 1318945) (lf 136903762043033) (lf 98966247473176) (lf 1318945)) (node (lf 102816082649251) (lf 136905372803241) (lf 117659824472116) (lf 102816082649251)) (node (lf 106115557187757) (lf 3482023) (lf 1966287) (lf 106115557187757)))) (node (node (node (lf 9518817198302440767492) (lf 140200686117047) (lf 3195163) (lf 16108011622)) (node (lf 10256777031044682629126) (lf 14832738501) (lf 3506553) (lf 10256777031044682629126)) (node (lf 1368227) (lf 53332555767837) (lf 10469629980) (lf 1368227)) (node (lf 35737416622121) (lf 16175177961) (lf 12482797626) (lf 35737416622121))) (node (node (lf 22541666164741) (lf 565315) (lf 3424565) (lf 22541666164741)) (node (lf 1269787) (lf 123709085556881) (lf 11275395112) (lf 1269787)) (node (lf 99517413531813) (lf 140202833862871) (lf 11274936360) (lf 99517413531813)) (node (lf 106114751733905) (lf 25502253148) (lf 126456722931776) (lf 106114751733905))) (node (node (lf 9961593105864873607174) (lf 963883583378350214) (lf 3342663) (lf 9961593105864873607174)) (node (lf 1302559) (lf 122060287959238) (lf 14362402902) (lf 1302559)) (node (lf 792726454291169416) (lf 195720318058532) (lf 126455380754476) (lf 792726454291169416)) (node (lf 12752183446) (lf 16175079617) (lf 16107765832) (lf 12752183446))) (node (node (lf 1220629) (lf 647245) (lf 3342687) (lf 1220629)) (node (lf 35736342732825) (lf 136903762026649) (lf 109961363914776) (lf 35736342732825)) (node (lf 11068532859376786292772) (lf 7315742763) (lf 136351522422836) (lf 11068532859376786292772)) (node (lf 106115557138605) (lf 3178765) (lf 17047347326) (lf 106115557138605)))) (node (node (node (lf 1409392645) (lf 140200551866527) (lf 3408169) (lf 17047617662)) (node (lf 819742003801809030) (lf 647239) (lf 3375485) (lf 819742003801809030)) (node (lf 2751766563) (lf 6241820701) (lf 123155772080156) (lf 2751766563)) (node (lf 35737416572945) (lf 991319) (lf 117660227125306) (lf 35737416572945))) (node (node (lf 79790579942186610048679940) (lf 5704851525) (lf 3359035) (lf 79790579942186610048679940)) (node (lf 102815008792731) (lf 186923151433748) (lf 1490951) (lf 102815008792731)) (node (lf 100617059377319) (lf 1585320401457348640) (lf 123156577386536) (lf 100617059377319)) (node (lf 1482805) (lf 17114718399) (lf 14227767363) (lf 1482805))) (node (node (lf 927837191354318982) (lf 1477224663142154308) (lf 3490121) (lf 927837191354318982)) (node (lf 4228112411) (lf 123709622509781) (lf 15436144742) (lf 4228112411)) (node (lf 1044931881915957384) (lf 1071984270166769830) (lf 12215287860) (lf 1044931881915957384)) (node (lf 1531963) (lf 3195139) (lf 14228774996) (lf 1531963))) (node (node (lf 46732801122323) (lf 12175328519692063703106) (lf 3514795) (lf 46732801122323)) (node (lf 53330676293657) (lf 8265118743802991411352) (lf 123155503644696) (lf 53330676293657)) (node (lf 1433647) (lf 7315742765) (lf 1491011) (lf 1433647)) (node (lf 864795044787617948) (lf 3211535) (lf 16107864148) (lf 864795044787617948)))) (node (node (node (lf 188423) (lf 35738356162593) (lf 3326251) (lf 188423)) (node (lf 1261025489527685140) (lf 1695943) (lf 3473789) (lf 1261025489527685140)) (node (lf 29139809902597) (lf 123709890928845) (lf 139648446742556) (lf 29139809902597)) (node (lf 132503030849709) (lf 2039929) (lf 136351925076026) (lf 132503030849709))) (node (node (lf 110512261243017) (lf 97926090784102505085681668) (lf 3375425) (lf 110512261243017)) (node (lf 10478164982626875818004) (lf 990910679573102740) (lf 12886007872) (lf 10478164982626875818004)) (node (lf 8486285992611741450374) (lf 1925351) (lf 139649252048936) (lf 8486285992611741450374)) (node (lf 169328347742228) (lf 17114800353) (lf 1966147) (lf 169328347742228))) (node (node (lf 5435957257) (lf 119310502125765) (lf 3178833) (lf 5435957257)) (node (lf 10671579287) (lf 136904298930391) (lf 16644104312) (lf 10671579287)) (node (lf 10994736874783114616866) (lf 136904835915977) (lf 109963242962996) (lf 10994736874783114616866)) (node (lf 855787295844155546) (lf 3293443) (lf 15034081376) (lf 855787295844155546))) (node (node (lf 46730922074117) (lf 1794255) (lf 3285391) (lf 46730922074117)) (node (lf 88521223381137) (lf 14832853147) (lf 139648178307096) (lf 88521223381137)) (node (lf 16040468655) (lf 130307833036972) (lf 14228570196) (lf 16040468655)) (node (lf 69823350956091) (lf 3211543) (lf 126458199326806) (lf 69823350956091))))) (node (node (node (node (lf 155655) (lf 106115691405471) (lf 3473689) (lf 16107962464)) (node (lf 117110136348821) (lf 7315497029) (lf 3408249) (lf 117110136348821)) (node (lf 11476967587) (lf 6241869909) (lf 102265050841116) (lf 11476967587)) (node (lf 16040583343) (lf 140203773452463) (lf 16644489336) (lf 16040583343))) (node (node (lf 1368199) (lf 175926222913568) (lf 3326257) (lf 1368199)) (node (lf 972865490711134356) (lf 53331750363153) (lf 10201653272) (lf 972865490711134356)) (node (lf 95119098552483) (lf 69825498701911) (lf 105564391079976) (lf 95119098552483)) (node (lf 106114751766673) (lf 3113068) (lf 116561118134336) (lf 106114751766673))) (node (node (lf 112711552966797) (lf 56630687899719) (lf 3547567) (lf 112711552966797)) (node (lf 121506572230805) (lf 122610110881943) (lf 14227767303) (lf 121506572230805)) (node (lf 1333091880732491784) (lf 23891640388) (lf 116559775957036) (lf 1333091880732491784)) (node (lf 105015642742935) (lf 16712081633) (lf 117661166649416) (lf 105015642742935))) (node (node (lf 1543675923) (lf 7969930299079227113608) (lf 3539285) (lf 1543675923)) (node (lf 35736342749213) (lf 136904298930389) (lf 12215058456) (lf 35736342749213)) (node (lf 129205167022243) (lf 132506789159081) (lf 123157382692916) (lf 129205167022243)) (node (lf 103916399665325) (lf 3514795) (lf 16643981391) (lf 103916399665325)))) (node (node (node (lf 1335431) (lf 105015911309487) (lf 3326235) (lf 136354877866086)) (node (lf 100615985504407) (lf 15906480325) (lf 3539321) (lf 100615985504407)) (node (lf 1400995) (lf 6510321741) (lf 13892812828) (lf 1400995)) (node (lf 35737416605737) (lf 8892402629997261095088) (lf 12482895930) (lf 35737416605737))) (node (node (lf 22541666230281) (lf 581699) (lf 3473717) (lf 22541666230281)) (node (lf 32437539397651) (lf 132506252353737) (lf 11543085063) (lf 32437539397651)) (node (lf 94569275629730) (lf 140202699612375) (lf 13892911144) (lf 94569275629730)) (node (lf 132504104607913) (lf 2089087) (lf 16107700288) (lf 132504104607913))) (node (node (lf 1302673) (lf 1035941177416278150) (lf 3375433) (lf 1302673)) (node (lf 2214846491) (lf 122060287959190) (lf 15033171975) (lf 2214846491)) (node (lf 1044931881915957412) (lf 195720318058532) (lf 16107536428) (lf 1044931881915957412)) (node (lf 12282282134) (lf 139654621561024) (lf 136352864600136) (lf 12282282134))) (node (node (lf 15944596496403) (lf 745551) (lf 3408225) (lf 15944596496403)) (node (lf 53328528777241) (lf 136904298930377) (lf 13892780056) (lf 53328528777241)) (node (lf 11068532859376786243596) (lf 16040943787) (lf 139650057355316) (lf 11068532859376786243596)) (node (lf 106115557138589) (lf 3195149) (lf 117661971955796) (lf 106115557138589)))) (node (node (node (lf 4630618117) (lf 140200551833775) (lf 3424553) (lf 139654620758136)) (node (lf 963857191877664902) (lf 778319) (lf 3391869) (lf 963857191877664902)) (node (lf 3557072931) (lf 105180088500219139439820828) (lf 126454307012636) (lf 3557072931)) (node (lf 11215841098488869093392) (lf 1040487) (lf 123157785346106) (lf 11215841098488869093392))) (node (node (lf 92919001391241) (lf 4899512325) (lf 3277119) (lf 92919001391241)) (node (lf 120409073885339) (lf 186922681532436) (lf 1491079) (lf 120409073885339)) (node (lf 127005875314855) (lf 12986944728738600452128) (lf 126455112319016) (lf 127005875314855)) (node (lf 20669964324) (lf 17114587327) (lf 14362001475) (lf 20669964324))) (node (node (lf 1187857) (lf 1477220814650114056) (lf 3195211) (lf 1187857)) (node (lf 4228112407) (lf 119311441764553) (lf 1966087) (lf 4228112407)) (node (lf 1044931881915941000) (lf 136905372803303) (lf 102266661453876) (lf 1044931881915941000)) (node (lf 172627486793770) (lf 3227907) (lf 14362001487) (lf 172627486793770))) (node (node (lf 29139004497941) (lf 1695949) (lf 3391845) (lf 29139004497941)) (node (lf 53330676293649) (lf 1794139) (lf 126454038577176) (lf 53330676293649)) (node (lf 3288719403) (lf 893005) (lf 13423263816) (lf 3288719403)) (node (lf 1564735) (lf 3244303) (lf 136353669906516) (lf 1564735)))) (node (node (node (lf 319495) (lf 175926223028272) (lf 3522861) (lf 319495)) (node (lf 1261021641035644936) (lf 1827023) (lf 3506557) (lf 1261021641035644936)) (node (lf 3557105701) (lf 123709890928797) (lf 94569274638376) (lf 3557105701)) (node (lf 106114751783081) (lf 3080313) (lf 139650460008506) (lf 106114751783081))) (node (node (lf 900803498022609030) (lf 117111747322053) (lf 3408193) (lf 900803498022609030)) (node (lf 10478164982626875817996) (lf 120960776315028) (lf 1105987) (lf 10478164982626875817996)) (node (lf 1384489) (lf 1892515) (lf 98967589650476) (lf 1384489)) (node (lf 12617949348) (lf 17114800321) (lf 16643981379) (lf 12617949348))) (node (node (lf 5436219409) (lf 128106595147973) (lf 3391829) (lf 5436219409)) (node (lf 12819095707) (lf 123709622509721) (lf 17046683655) (lf 12819095707)) (node (lf 102816082665643) (lf 136904835915945) (lf 12080242740) (lf 102816082665643)) (node (lf 104466222637226) (lf 3350935) (lf 15435874383) (lf 104466222637226))) (node (node (lf 46732801155093) (lf 1925327) (lf 3342703) (lf 46732801155093)) (node (lf 106113677861009) (lf 122060556427418) (lf 92369446043676) (lf 106113677861009)) (node (lf 11745452199) (lf 13503516619794991923246) (lf 14362787926) (lf 11745452199)) (node (lf 69823350956079) (lf 3227927) (lf 16107880534) (lf 69823350956079))))) (node (node (node (node (lf 286727) (lf 106115691372719) (lf 3490073) (lf 136354475212896)) (node (lf 116558702772373) (lf 5167947789) (lf 3424633) (lf 116558702772373)) (node (lf 1351843) (lf 6241869853) (lf 105563585773596) (lf 1351843)) (node (lf 1450033) (lf 9372026984762365821102) (lf 17047142526) (lf 1450033))) (node (node (lf 1630343) (lf 12953575613) (lf 3375413) (lf 1630343)) (node (lf 972861642219094152) (lf 12396576851988690042896) (lf 10469212167) (lf 972861642219094152)) (node (lf 99517145063587) (lf 53332690001951) (lf 11274838056) (lf 99517145063587)) (node (lf 132504104607917) (lf 3113052) (lf 117660629778496) (lf 132504104607917))) (node (node (lf 253969) (lf 98531217821735768159698950) (lf 3227973) (lf 253969)) (node (lf 8117414157133615939732) (lf 119311441649815) (lf 14228185172) (lf 8117414157133615939732)) (node (lf 92919941079177) (lf 23891640356) (lf 117659287601196) (lf 92919941079177)) (node (lf 104465886920854) (lf 16712081601) (lf 123158724870216) (lf 104465886920854))) (node (node (lf 1812111379) (lf 8560226109437932765320) (lf 3342685) (lf 1812111379)) (node (lf 35736342749209) (lf 123709622493337) (lf 102264782405656) (lf 35736342749209)) (node (lf 1053937981860438178) (lf 136904835670185) (lf 126455917625396) (lf 1053937981860438178)) (node (lf 103916399665309) (lf 3547567) (lf 16644694136) (lf 103916399665309)))) (node (node (node (lf 1327238) (lf 140200551866551) (lf 3391773) (lf 139653412798566)) (node (lf 118209782161559) (lf 13758931085) (lf 3187075) (lf 118209782161559)) (node (lf 1351717) (lf 6510321693) (lf 116558702215196) (lf 1351717)) (node (lf 26941055115281) (lf 1040505) (lf 13893058618) (lf 26941055115281))) (node (node (lf 40133852274697) (lf 1613893) (lf 3506485) (lf 40133852274697)) (node (lf 50031738724379) (lf 1744981) (lf 11543830572) (lf 50031738724379)) (node (lf 1368103) (lf 9371954918371161129118) (lf 116559507521576) (lf 1368103)) (node (lf 132503030800529) (lf 8523604031) (lf 136352327729216) (lf 132503030800529))) (node (node (lf 1695889) (lf 1035945575865442438) (lf 3424585) (lf 1695889)) (node (lf 4228128799) (lf 118761685827734) (lf 15033491552) (lf 4228128799)) (node (lf 8560081976655523119240) (lf 1892455) (lf 136350985551916) (lf 8560081976655523119240)) (node (lf 104465886920854) (lf 139654084690112) (lf 139651399532616) (lf 104465886920854))) (node (node (lf 29138736029715) (lf 876623) (lf 3440993) (lf 29138736029715)) (node (lf 53330676293661) (lf 136904298930329) (lf 116558433779736) (lf 53330676293661)) (node (lf 6936768500368374268044) (lf 1941613) (lf 12483739706) (lf 6936768500368374268044)) (node (lf 103915996946589) (lf 3326221) (lf 123159530176596) (lf 103915996946589)))) (node (node (node (lf 1105927) (lf 140200551833759) (lf 3457321) (lf 1105927)) (node (lf 1253401) (lf 909391) (lf 3416479) (lf 1253401)) (node (lf 29140078370853) (lf 123709890978005) (lf 16107405340) (lf 29140078370853)) (node (lf 97318524526761) (lf 1040471) (lf 126456320278586) (lf 97318524526761))) (node (node (lf 110511187435657) (lf 5704884293) (lf 3326271) (lf 110511187435657)) (node (lf 119857371906203) (lf 1531274456545656852) (lf 12482723847) (lf 119857371906203)) (node (lf 127005875298467) (lf 1585320401457250336) (lf 16107503656) (lf 127005875298467)) (node (lf 20669964308) (lf 140203706269886) (lf 15033172035) (lf 20669964308))) (node (node (lf 1140957193) (lf 1477224663142154248) (lf 3244363) (lf 1140957193)) (node (lf 6375858207) (lf 136903762043093) (lf 1966215) (lf 6375858207)) (node (lf 32438613270563) (lf 132506789404873) (lf 105565196386356) (lf 32438613270563)) (node (lf 172627486793754) (lf 3252619) (lf 14362992726) (lf 172627486793754))) (node (node (lf 46731190542357) (lf 1794253) (lf 3424613) (lf 46731190542357)) (node (lf 88521357631641) (lf 6376104027) (lf 16107372568) (lf 88521357631641)) (node (lf 4228259887) (lf 892973) (lf 1491023) (lf 4228259887)) (node (lf 35738356244527) (lf 3260687) (lf 139652204838996) (lf 35738356244527)))) (node (node (node (lf 581639) (lf 175926223028256) (lf 3178801) (lf 581639)) (node (lf 1261025489527685128) (lf 1958095) (lf 3539325) (lf 1261025489527685128)) (node (lf 2751766533) (lf 121510330736797) (lf 98967321215016) (lf 2751766533)) (node (lf 132503030849705) (lf 16712016089) (lf 109964048269376) (lf 132503030849705))) (node (node (lf 24740957921293) (lf 13691846853) (lf 3440961) (lf 24740957921293)) (node (lf 10478164982626875768844) (lf 118761551593620) (lf 13422878792) (lf 10478164982626875768844)) (node (lf 10920688686960707141640) (lf 1925283) (lf 12215222316) (lf 10920688686960707141640)) (node (lf 12617949332) (lf 17114734817) (lf 17046683715) (lf 12617949332))) (node (node (lf 10805715081) (lf 110514274869385) (lf 3424597) (lf 10805715081)) (node (lf 12819095703) (lf 136903762043081) (lf 17046757502) (lf 12819095703)) (node (lf 102815948431523) (lf 128108608430249) (lf 13893009460) (lf 102815948431523)) (node (lf 104466222637210) (lf 3416479) (lf 15436734566) (lf 104466222637210))) (node (node (lf 99516339658901) (lf 128657491869900) (lf 3482023) (lf 99516339658901)) (node (lf 1335331) (lf 1810525) (lf 94568469331996) (lf 1335331)) (node (lf 16040452267) (lf 140203907735787) (lf 15033876576) (lf 16040452267)) (node (lf 69823350956063) (lf 3277079) (lf 136353804124246) (lf 69823350956063))))) (node (node (node (node (lf 286739) (lf 106115691372703) (lf 3522841) (lf 139653010145376)) (node (lf 1237015) (lf 7315628109) (lf 3449251) (lf 1237015)) (node (lf 11476983971) (lf 6510321749) (lf 10469531676) (lf 11476983971)) (node (lf 35737416622125) (lf 16175194289) (lf 105565599039546) (lf 35737416622125))) (node (node (lf 1122313) (lf 12953575585) (lf 3391797) (lf 1122313)) (node (lf 972865490711134344) (lf 114912724066449) (lf 11274616839) (lf 972865490711134344)) (node (lf 99517413499043) (lf 105785658223678075989245982) (lf 109962437656616) (lf 99517413499043)) (node (lf 132503030833297) (lf 25502253148) (lf 123158187999296) (lf 132503030833297))) (node (node (lf 647199) (lf 127008023060679) (lf 3227975) (lf 647199)) (node (lf 8117414157133615890572) (lf 122609976533143) (lf 14362001415) (lf 8117414157133615890572)) (node (lf 128104447402149) (lf 23891312676) (lf 123156845821996) (lf 128104447402149)) (node (lf 12752183462) (lf 16711950529) (lf 126457259802696) (lf 12752183462))) (node (node (lf 1812127763) (lf 8560262142083443769480) (lf 3318163) (lf 1812127763)) (node (lf 53330676293663) (lf 136903762026697) (lf 105563317338136) (lf 53330676293663)) (node (lf 1417261) (lf 1080992019110232232) (lf 16107601972) (lf 1417261)) (node (lf 103916399599773) (lf 3227913) (lf 17046683727) (lf 103916399599773)))) (node (node (node (lf 872488965) (lf 140200551866543) (lf 3522845) (lf 16644964472)) (node (lf 118209782210711) (lf 663631) (lf 3219847) (lf 118209782210711)) (node (lf 29139809902627) (lf 6241820749) (lf 117658213859356) (lf 29139809902627)) (node (lf 35737416605713) (lf 991335) (lf 116560715481146) (lf 35737416605713))) (node (node (lf 40134926082057) (lf 5167980613) (lf 3522869) (lf 40134926082057)) (node (lf 10404368998033204142098) (lf 186923151433796) (lf 12080021511) (lf 10404368998033204142098)) (node (lf 100616656707747) (lf 1843297) (lf 117659019165736) (lf 100616656707747)) (node (lf 7084346957107568115856) (lf 1720444884026638398) (lf 139650862661696) (lf 7084346957107568115856))) (node (node (lf 1695919) (lf 1646665) (lf 3457353) (lf 1695919)) (node (lf 2080595991) (lf 122060220711062) (lf 15435874311) (lf 2080595991)) (node (lf 1044928033423917192) (lf 128108608413863) (lf 139649520484396) (lf 1044928033423917192)) (node (lf 104465886920854) (lf 136355549806784) (lf 14227767375) (lf 104465886920854))) (node (node (lf 46730922074131) (lf 876635) (lf 3490145) (lf 46730922074131)) (node (lf 35736342700049) (lf 136903761928345) (lf 117657945423896) (lf 35736342700049)) (node (lf 8707709974640019669132) (lf 893035) (lf 12886392896) (lf 8707709974640019669132)) (node (lf 864795044787683500) (lf 3162383) (lf 126458065109076) (lf 864795044787683500)))) (node (node (node (lf 73735) (lf 1581121) (lf 3522857) (lf 73735)) (node (lf 10330320810210796666888) (lf 1712335) (lf 3441021) (lf 10330320810210796666888)) (node (lf 3020234789) (lf 121510733455517) (lf 136349911810076) (lf 3020234789)) (node (lf 106114751783085) (lf 843863) (lf 16107651130) (lf 106114751783085))) (node (node (lf 110512261177481) (lf 5704818693) (lf 3350935) (lf 110512261177481)) (node (lf 1286173) (lf 120960776315076) (lf 12483354682) (lf 1286173)) (node (lf 6715398561535624495238) (lf 1585320401323032608) (lf 136350717116456) (lf 6715398561535624495238)) (node (lf 169328347742228) (lf 17114800369) (lf 15435874371) (lf 169328347742228))) (node (node (lf 3288473609) (lf 1477224663142137864) (lf 3342667) (lf 3288473609)) (node (lf 12819112095) (lf 119311441764505) (lf 16643981319) (lf 12819112095)) (node (lf 58827831877675) (lf 132506789404841) (lf 12080144436) (lf 58827831877675)) (node (lf 172627285327898) (lf 3260675) (lf 15033172047) (lf 172627285327898))) (node (node (lf 29138736029701) (lf 1925325) (lf 3457381) (lf 29138736029701)) (node (lf 106113677910169) (lf 14967087323) (lf 136349643374616) (lf 106113677910169)) (node (lf 4228243499) (lf 7315497005) (lf 1695926) (lf 4228243499)) (node (lf 35738356244511) (lf 3326223) (lf 123159664394326) (lf 35738356244511)))) (node (node (node (lf 1122439) (lf 1441187619047604256) (lf 3244337) (lf 1122439)) (node (lf 1261025489527668744) (lf 1712209) (lf 3359103) (lf 1261025489527668744)) (node (lf 3557138469) (lf 1826911) (lf 12215189544) (lf 3557138469)) (node (lf 97318390276241) (lf 16712007896) (lf 12885549120) (lf 97318390276241))) (node (node (lf 9887797112474236461060) (lf 14228750533) (lf 3506497) (lf 9887797112474236461060)) (node (lf 88521223397525) (lf 120960574849172) (lf 1105999) (lf 88521223397525)) (node (lf 1333088032240467976) (lf 15705358498) (lf 105564659515436) (lf 1333088032240467976)) (node (lf 12148048020) (lf 17114734785) (lf 13893173320) (lf 12148048020))) (node (node (lf 11879456905) (lf 119310502125705) (lf 3473749) (lf 11879456905)) (node (lf 14966579351) (lf 119311441666201) (lf 92369177608216) (lf 14966579351)) (node (lf 129205167038635) (lf 136905372803273) (lf 116560312827956) (lf 129205167038635)) (node (lf 103366643761306) (lf 3449251) (lf 1966159) (lf 103366643761306))) (node (node (lf 117108525703317) (lf 6241787981) (lf 3252619) (lf 117108525703317)) (node (lf 2885984291) (lf 53332555817045) (lf 98966515908636) (lf 2885984291)) (node (lf 12819226791) (lf 140203907735783) (lf 15436529766) (lf 12819226791)) (node (lf 11732696719070832476190) (lf 3408153) (lf 139652339056726) (lf 11732696719070832476190))))))
set_option maxRecDepth 524288 in
private def p2274727 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x19aa393c4ad03651c960fc86488e470b140e5471d836a07e438e4721895a086a38fc11b06891c76256821c865b0cb4166471b83e6081e09682068dcb07ec0fe837a8993105c1f284c8899b157413e44c982860504086812d037e072c0348087013513160e381cb01ba024a260c0f101d21442196c08f065a0b2225fc07506120ac225ec2dd09770d641cf44a984620d1a0c6c029027d00f60c6803d02d5128e09381ba891f13cc226c33b08fd110e0c5821a87ef045c1a2420185220fdc12241e1822e050a0ecc30d01da02e20d1c443089a0f520cbc1e1032e068c10081d900a10be617c81de891b0f4c1b98454890f1334006447f8946003223ec4b3001911e6262800c88e31324006446789ba0032228c4a90019113e25e800c889b12fc0064447802a0032221c4bb0019093614c824c84930a64124424b8532092a21bc4c100190916148822b048910d621b8434884710dc2114419886e1062205c43708150fb621b83ec8013119c004432788f20c9a1fdc47f07f5106e23f844687a3123c1e843eb891e0faa024c48d0091105e221841687e7110c20d43ef890e11321ecc47108a10f5e23e844e80930fbc024437b87e60122004c3d900110c9e1eb8008854b0a3c1524295852a0dea11cc293064d08a611482388063005c0184245803a0912044c019011100ee00f803a8127008404940918042024209cc023027104de0118136865b0a6c1964385853a0e120bec17d0dc9194e010865287eb0fd40244485890a121c38cc4970e2f0c1c1d2471580f606d21e8c3d100111c4e03d871089430e342f44431894210c2388c3070dcd102616d84088e1f0c1c24941a7871a16ba0ccc1a70332014225cc4b9020a0032386c08f03911c2e36a83a48e1312e435047078042008c0e2442f888610bc31e47058236137a381c07b07b91c0624b86ff85fa0e921fac47907e9124e24983a48dfb0e342c246fb872215ea0afc15f03b51be614e829906a11bde268800c8d770e3435d46f583e6081e04381cc840b081c10280508de7008c0128350892b0b6c24a46a18cfe071a10ac213042a014224ac3290d41124e249849509060e6a378c1c90ddf008400643df87be06ca376c1c70262014404581c88dd70234374c13303951b9e1ef81b48dcb0dac0b2444588fe11121f3c47f07cd191e0da86470561115e18683a484e3115c13846e3873e0d7c1e64405813a1abc111417f813e1014238842d0369035e0e581c902fe035a311c6230735097612e82bc8dc31b6422ec45d07491b7e0f981ce8dbb021c35943a7874e1b6e23b83448db30c1c15846d784620d0a36ac45d05611b4e097865e83b302c40ec468388ee0d0a33dc3a108ef1a0c23b44078cf61012200c48708010f961f2840687e30fc402446d1810206f2367c08303791056021816e87c30f8420a46cd8266071a239c47306891b2e31681428827121c20946878d0e0e6a364c0870d2d18b6316841288ab1154138464981d2087222dc64908b51b1e04682cc8d8b0b841cf46c386121b0611882b48d7f03ac35ec02f013d1aee1c7860c8d7302340e446b780f60aca35ac12f038d0f761ee839a8d670e6c04c84890d6311c420246af8c5a1002356c08d03951aae1d1863304351aa6078865d0745187e1cd861f03651a9e02481ff07ea11e421946238c460e8a352c19d00a11a8e19d800c8d4302341654251811a1a2202cc25300b20942315c3470c5606ca0c0c11b0ad105e60c0817902a11a7e319821e88bb125c214c48708b90f7e21483df092e0e9234ec15d03b5080e0ae81de8403080410144498892076a107c20f03b51a6e1ba83a88d3307cc10f469783e6072234ac1510202054a349c20d03911a4619e827c881b125420641b9895a06e2347c1290d1b06840a9468b8266053a344c24705991a1e24283df087a088a342c37507451a0e23e84988d030b9c1cf467f825e0032101c20300a1188609886208cfb04bc0e2467b88e2126a06bc0d700a119e609781ca8c4308140e2440f87ca103a239c62108e519de24a84728ceb04940dd467385de19c61b2839e8cdf0bbc1cf440986520b2a1fcc3f9091e102226ac4d5001919b625c86188cd71364006466985fa0aea333c1b708560f8423b8346895b187421d42ab895a0032133c2ab04cd199625c800c88eb121c23a434987be11d41a446638bda17d41dc85f285130a2411e4661820a06ea229c04904e20fc424784528cbf071c0e580dd01251976319822288df11c4237465b85d20e7a32cc331092612542354657861203b4198449f8942127a32ac4870909194e06c80908ca30c8c198464f8266071c1a8833903060e12326c1b50c970f942174649892a0ffa323c3e30859191618883a48c87020c0e0444982ba00321fbc44907b701241ed83f6822b04540d94641823e06ca31fc1ad0066054231ec11b03651186078821c87c70f8c230463b8c66087231cc0f10c6f087431ac3a50c6710ec318c495092518be093800c867f041419f462d890e10f21eac00900920f4424783f087a700241ea83d28c5710ac213c47d08ed0f7624183dd084e06d2220c3e5088118a624a845a8c4f002413883d308fe1152312c3df0851188e2498621892a120a30fc4830c3b1254213441d8092064c1f7848d0839186e09481ba8c330494006461784620aba30ac1030019) (ReplayFast.packedGroup 6 0x43c1e9444786b6190a192c2930649068e22381a28ea7179c3a947518bbe1d4206bc02301ad1b4e00586d2840307b43b2401d803a08021eac7bd07a91cbe2f2827c849b0094126424b804a092a2ccc4b70b310b0e0838138846708cc3974263858e0b0c13147d78d6a19aa3eac7290c151f4e097866a8fa3008401282cc849304cc262420b804a0922098c1310416071a36bc6d7055d1f3e3d582d506b6092c13ac78304ea0cb21c3c13306a20e1c0a5427784ee08f201dc05f00751f3609286f68c87190c1cf47cb854603cc19b43858e9611520a7c1ed0d9d00ee01d814e81bb072c06e81c6857b19fc0e5428985120af2011c0210046072a109c1310426071a1c1c38307091f260e3867f804619fa336c66d03751f1e33a84868f8b049415547c3824a119a1a4c349092d1f063db85af0f7f0edc2d547bd87860f1c2d547bb8c120f142d447b98b4a0f142fd47b787760f1430843d58b4e0f1430142618b4608fe1e285f082a709cc14b8299047e098201bc03702a503fe079821903a603fc0b983d481b303c435e409381b2024a391c1350395197e18882b080bf052c02f814e82f304cc0bc81c706b60e7c32f81838306007e099835b070a007c1c381508cbf04cc1ad84e50de60924177865e87630c342c7417986b60e7c3218133003e05440bc838702660e1619c81c707620e12321c1330e46139200fc01f0d45142e285827c895b0d741238350839b07b432141a9823e187a0cdc4ad056d022e0d4819b040a014404581cc8f6b023416b82cc8f670c34373c0730dcd0d1636d8684860b0c141d242df848e0b7c363428386fe0ed2114c347068a0a0c11447b18576199e15b8069045a199a37ac6f504391ebe08983d2835706ac0a547ad85a60b223d5c2d5073d1ea616a82ba86e30dc41d147178c621c5a334c1b50cd20e923d3c30706611e9616a809082230dbc08886268adb01bc03c83d0896f12dc2b642b980fe0ae2341c231060e1a0c1d447a3821a052a3d0c35b073d1e7e18083a488ab0e941d18287060211523c5c1910f151e76034879b821a06fa334c0690cd11e6630e81b28dc301b40da434b823612641a5465983f607f4229459b86ca1a0225bc4b70f32166a2cac3070dc112de1ca84b68b270d7c340458f8cb20e922c3c21d0d5e0272272c35b06a112de2cb83b70b360f142c384b709ca0f0c2c980f10b22165416a858f0f1f0c1c31c83a5093611bc1d683308b2b165c1db859b073e1e6c1c985948ed31d2c2c546d78ed2095a338c2dd0ce111de23b86d6896f12dc170878f0f330edc2cb478f8b220e542cd44b7896e0e7c3cc808d0f36165c1af878e8f330e7c3cc85950f370d4c2cb4799872e16423bdc353073d0bde16583b3039109d613a82f70ef51e5e1af839e8f2b06d43c9c06905751bfe37f82ba8f230e8c1d283db06020a1c1b78270874f06fc08683a68f1f092c166432586460c94353478d810206fa256c22d06850fa60f481ba81230b3404882c881bf12b4230409181be024201fc04907d200fa3c5c0f3044512b625681b48efb08c403d877c85130a2415d41418c5a0502365c6cb04451e2600880408f0f039c10e47858ece14fa3c1c2d5059105960bd810702c91a960d686a48f0304a40f181ba8eff02e405e80d100820fac1f8477d8236199a3bdc23d056d197632e83a88ef3118c32587148eef07b40dd8775824e11e23b9c3f706ea1266213849907451dc618383a508b7125c214861687ef0dd41fb409b8566116c04d440b83aa019c0e981d506d202bc20582708edf01d407486bc8edb0c0c3b5c75b07491da61eb845e8ecf07b43b343ef87de125a3b3c1bb0ccb049c332476583761d8e09384d48c730c1c31c47618cba0e923afc07506221b54322475d8c620e923adc49708520aba3a7c5d70e9d1aa62e282470bed188e0c586a88b171d343ad44b58736120c3188684819707dc10e80cb03a9069e0d384b50b2e0efc1c6859a896b188c0d3858709ca12d42c7458983161d0a25ac39b09161104241863106de0dcc2cb83a50e9a162c2c484b5060e0c0c2c983bd0b361d6e3ac845301ca07f410e4759831207ec10d4757877a164a0d3c1a70eae13b211bc237023a0d1a3abc39b090618c41d2830709e213d41de838d09f11d56044809c834f069c2f88755077e1d5a3aac39b090618c424584410b9e16c426185a30e621ccc3a683a3074a0f6c143875504e20c042f683bd0eaf0e342fa47558736120c318874b86de0e8a0d3c39b090618c40d383a5060e1d2c1e483c1071a18423a5c603077e0e3430341a78736120c318874b0b560e9418385a7077a069a3a5c4830c62122c220873107460e94183828706060dbc399874b0e9a1d3c3a883bd071a1d4e26d85bd08a51d4626985b908a51d3e26585b508a51d360c880ef04451d2e2eb85df071a0ef42f347498a2a07b42a547478a2207b42a34745819e0752103c20701391d0e0788222840f081c0a047418412071a39fc65508791cf608883448e77034c359402b805603bc04f47398202071a39bc0ed04390bfe17f83308033006400b809c887f1ac421f821c8cab19541cd47358d6212241cd428f851e0a4c19a428185620a04159473381ca07dc10e4731831207d410d472f82420d1a25dc2eb09751cb609681c68e570e542fe4699876a03c434c47298676)) (q (ReplayFast.packedGroup 6 0x46c0d98799035e1094312843b03120644218849701961e42098c189043a027406986a681bf0cec23340c38e96044c246404984e6012406183950af60b542bc82dd054a15ca024c0c3072a0e4c02485f905aa0b641644049818601241ca809501be0b64124852e81bf0bcc03d815901860e3418982dd0262166406f871107a90c4e03d83950b2a17da179c0c305e60b5417ac33b08f10bce0ac813306b60e542f585f70f7217ec34880f105c70e1c08681c703e6190a0acc0c300920e54297853105aa1c4c29640df80f607e40da80df085a17141f181588263111c098801e859f0b54262429987861602061c39305320a5c1c9829901860b262f787130c010a661c9839500920a6425e80c30f4214b429382a58ef2056214ec33b08f9030e0248393071a030c2998153073d030e1c98049072a0a6414e824f0f4214a429284a70a6a0f0c1e285310a4603c40e182fd061a0c2c18087a909f601a438e817f01be06d42288521005a07ec0fe86250186114c24b83710a3502461238090853b0a74299859b0b8d0a761cf835b06b2149a14cc52f0f4217e214ac0af0b3101261c68049036f0e4c3ea4049836e012409d8295072a1ee40d883c5032e09fa14ac3950536169213fc27f05fa0f7a13fc2d50cce1ea2113c227039109be1f0813e84cf18c433441b784ce012413785a30b5601ec08d81b7085a0f0c1f186d90b4d09be133804907261eec1ca826704de17ec2f8877d097a1722137c3c504cf0e3413385f2815f01340b6866a80cf019c05783f90111099e1c6807b0e2a10b41f186d90c0a01242d683c90c1d086609a866a80930e3413f85e30b76135c02482990be50126024838d04fe181410c82fd06360e9428b849d00e6193210cc395071a09fc2fe80490c0a0b443ca8625092e0e941ca838d04fe17f4024860505a20e4c30583a3050e099c3c9821884cf0b44013802f0b96091c307835504cd08660da8625087a10b4358838d04fe160c10c821d0d92025a10cc625087a1d343ac842b07c2109424f838d04fe0124156858303620e4c26b85e301ca03a41ed846508f60c4c13782f503020a541d781f304321cb409e427f853a09fc17182a50c4a18f2152c27f092e0e9417e811b0f610a7613f8049072a17dc14dc2d5023606cc3d886250e0109fe13f804905361df42f6429b84fe1df41e185f084ff01241c9827f052e180214cc7150c4a10f424b83a5061e0c0c3b442978786182213fc049072a0eac08d81b30c4a10f424b83a30e960dcc13f85f7099616d42eb857d0b8a1aa42c582dd05e60cb213fc3c304f70cec26a42798676121a139c393071a1f52024c11b0091070e2c783a5075a18ea024c0f1009206be39382228093012407881b3085a1894237843d08c20eb4198827f066901260c8818901e20e540d9842d0c4a1ac4237843d00320a3c23081fd075a1b94024833507f6116415286bd005e01b43aa41a586760b4c377868882b308c435b41538c160d84304414182b2075a09bc27f08a5013e03e81bc809b01342f0804f078a1682027c04d0bc204dc1db85e90aee0a640274137809a14ac09b85e1052e0a740a985bf034a0d4c37c838b025a06141e185d90ee2174432d84eb005e05043a14153809a17841af83c30d02054c33783b70bb2174416e84eb0bd20c1c2ea80f10646163a0d2c04d0bc20edc2f4804f87261772026c1c3053a0a5c09b85e104f20e2c2f2827b009a17942ec84eb030a0a6c14e81a50b420f2c1cd848b08821a62026c04d04e61682026c04f009a085c16481ae84f7178413d85e4853304cc35541c38aee179414c829b0722070a164c38f0fd61be42ee410382060702145c11b0c3d09e62f282790bc2176413dc38d077a17a213cc5e504f2178414d829d051617a41da81f3071e0e442ee85d506aa16fc1cd877109161744220827b043a03c4275428b865e09e410b83ab079509e613c85e484f70a6414d82d7059109e62d085e104e70efc25041c38fd2175209bc5e1071209cc2f2843702760a64027829b053a09e42f4838f0bba1be419d83b5026e070c16783910ba909e6139838d0bc909ce13d827306f210dc2f082790fde0db4145855d069a09ec19f81ba84f30db413c83b70bd109e613c83c30bb109e61d1849d0882192c1e285a104f218f42ae427984f209ec13981ed03c6142a21bc5e10a561c7c3f884368a17163428581f90e6d10de2f287e703420d840a58123086d1fc62f0852b0fe21aac1c785dc8fe314ac3f5c38f0fd51fbe2ee833b086d1fb60c784528fd7177409985768fd3023416747e78aee04bc21b471f84f609cc1bc46ab86ae1be2348c7ab0d02082a175c2eb05b2082a319c3070cb9126610d86330d0910562f8856709ea1c4c301428b89321c7a101c11b0ac906661ca8560832f14d408d856682db079c34e81e7040605740b6810502dd05b60b6800b0516036c0cc815d032e06140f9836d0d5616aa145c15d03ce077a0b6c20302ba079c082816c8407080c0218690839b049c0e640c382ba079c144828b056e030c0ef428b82ba079c11e828b020a10523f2c23b063a0ada3f1c2e105de082a3f0c4db0772132a3efc5af0772169a3eec6130fb718141de860e8407079c0598202856301bc158447388e60e6a031c06301111f661b9830b0751190e393821c8233008c351410f8232) (q (ReplayFast.packedGroup 6 0x13e41ca84ee826316bc1ca85a4808b001c1e680450227012406182e1011a0b343cb824a808b0f341a980450cb604c42fa85390226181a098c3cd06a60114362839506a6196c29785f70bd6044e183811b07bd01161a9800709e213e41ca84ef0f560112065c2e1011a0e7c06582cc819f1ed4065c34f0d59030e0ac839301130e542fc404989f20e4c279404589da0c1c38283de800f01140038049026200241de804501120e3c304407b877a1602022c0450112030c00383bd07ba01ec2f840c3811201140038091000e0b440d7409187220ef42fd4089800e04c41c540458092037a004c6bb0c25001e06583af008a0e3c00380090afe082435a86f680130024003c045071e001c036c2790c01001e022838f000e0cd404480450722001c1d780cb02660cb438185eb0b9e16c4261809100da1702048c4ad06fe17c2044c045000e1c0c2bc407781aa1a9a033c0cf00cd011609886050662001e1d78007008a01dc1c783bf0c1101de09883af000e032c2c182090fad016e02d838f072217e202dc5fd072e182a022c00700130ebc14e80cb02661d02003c3af019600241c780070b5216ac1ab837f0de61a8a003c00907220e3c02284cf0c0216dc2ed800700da171a003c391071e17e42ed85b7000e01a432a8088808b00241c88095008a016c2be84b10ae215d4048857300db050403b806d07360b8c241405b875e016c1bf80cb06ae01140048133034a0d4412080c30b8a0e6c0d4848b090612242a3864b0c620f640d081b3074604341a0814d004e094a061c0f10736122c241844104ce087416286de80b7002430180f107ba0e6c03b806d0916120c244864b07ca18c423781b300320e8c1d2828f060216e4061404580120e441d780cb0df6174c2d985f702661ecc28785fb000e0d5c1bf806906720d441058045062e0b3a022c2bb04b20afa004c3af019604ec09885e30b76135c2d6860501e208a416083cb00b6172c0a0807700da05fc0d986410226002419383d308420ff41c2849d08820f943a1821d02ea01120bfc1310bc616ec26b8605075e08a416085cb028201b407880cb027610b431286b1087a125c3a1821d07460e940ba828706020e143a5837507f609c42118045832601140168754828303c402481b502fe10942168625005a10c4358843d092e02643a1821d07460e9422b80d302ea0a1c18086a708a6019c1b481d680b704c411482c101e2135c2dd85e3019604ec003806900ee01cc0368517011218940d98641022600241e98421070a127424d844108de1d0c10e81f302ea064c02d82d306160aec17e831706661cbc18f837d0769022616984970dfd001e07880cb027601240da8425085a189421886b1087a125c3a1821d07460e9422b83850e9605d4143837506020fec1388419084610d40c9804500ae07fc04b808900ce001c0a0422981e204c426b85bb0bc60ab406585fd072e182c2c1813307960d5c1bf83510416093c1f0806900ee01b411481b30c8204342a681a1029a097c12e4229885618942138497070a11141e9811304510f860da842d0c4a1ac421e86f501310f2e098860e81230b4c04843af809204c41d6c613070f037c35d430b85a61f92065c0cb02620c2a167c31d04f9032e14580cb0262012430983bf0c1d032e1d683af070e0eb41d780cb07220b3c29743af85160eb609880cb07170cbc02487dc826b04d426243878e0614b219ac7030bdd0cc638985f2819704c4065830b8a6e0e3c14a853285c718c43cc87af07090a5619d845081970a2c06541af86761f4400640cb826216b430280f10262135c2dd85e3036206043cc81b3035e10ec21286250322062c0c48431092e15341d284570e960c2c180851708a6032c14a42038406187a167c2d10736099c2414131826201242c2827f876e16020b6c0d3013904c6098827f077605b419883bb012a166c167824b070e1e0c1d9870882db09fc1dc83b7012a06c420a827f077204c41db80950b360b3c125860306f203c416a82cd02da099c04383ff00d2026213fc1310092025417185af078e09fc19a87130be90cd626e859b066905660ac860c85c7012417185f50e260e22171c049026218441b083c30d221eac30385ff01e20e5c306813305c50cd63e785ff072e1834167c7a102660b3a13fc3c70776181a098c27f076e04c42c0427f826201242c24131826209fc189c3b70772180a13fc13100920e22098c131076e09fc02487c10a6a03c40d885c9005e18f40cb842d0856189435883e1087a027409f871b043905b612583790f0605b43d4413184fe0124098853882b30e5c2ff41318092173401787c10092179c26d80f1023605643cc81af08760ffc0c8813084ff012413f8335055a0e241db83b906250e2630383c30c210cd61cc80490cc6164c340835907160ee4298829b066909fe389838906b20d7c197827f06250e2e024861087130cbc02486810bea0edc18943878b4a0e5c2d4427f8362065c13f837884cf187413343798c120d561cb85fa866b18041cb85f6866301243ef832d8e26168a189c09503621052179c04d08a105b617e831f0b1d0136026816c8117013404542c9809a1a9213ec04d04f908160268204842b013410a42a5809a1bb206bc04d01ad09ce026864e80a301340284249809a05b4006415981e201242f385bd09b6) (ReplayFast.packedGroup 6 0xd4c1e1839f002e19bc17080590ee217da00bc4f10ee2005a065c4f50bf6032c304415989c6160c0d081590b020b843bd41418c1606642c1407180e21e8202ac2e100b9012611e83cc802f01240a084f7097a13a2007c01700aa003a11ec3c304e5048e0058122811f0a3411e40218042023c02842c98592089a152c70705490ce6187837307410cd6322851485a7039416943338cea1352198c76f065b1abc3924257823a0f4a09bc02f0872112c248874d0e661d6412b83a50e9604da193c0e900ea0264322427984f21452190c5df09a612ec2e4823105ee152c1008515002703a418880130edd02662038098859303a4145414b824a052a01bc363059200dc028431983e61f5a18bc68506ea11da185c39f07860d9a17fc4bb089d054e1cf87a102a50bde3428375022e0d2217ac3110eb61912175c1330f420b64262427386b61e84175827285e70c0c1d24125824a14da161c1bf05860b8e09487c485870b0c28d42df84a2153215cc18705710b4e07783f0853707b414d42cf86221d82163c1bb038e040424342c583da18bc0dd42c3824e114215ec2dd0dc501e638b846a805301e401442b584620d241d042858376008c30a425d84ba13ea01fc6750f020aaa007c00f007d078607e866a817b062c0f0401380ea0ffc200840d0c5210f405e82b5044608743ac874d00260a140c5877e85730dc43f6429d812e1d741ff429b8a221304145c3110c6d00a6014809e83bf153c34e8466814302840df40b583b602d40ef41cd839a19aa051c0ed0145036e24b8456816b036c05a42878a9609e602684d484cf0d64337426185ea17ba12fc18b09310976179851a84b314fc33281c084a3049c335422187360884241424f8ee6153a06bc35f0c210296052803901ad029604080a5037e008430c424186c21a32119c3610bf508a60a884fe81af020414440a38c76115a02ec08d014a028c02e80d6844318c422b419f86420bfa0cac3610c21048e0918149032a067c0284219811a0af20e7c5fd05d217aa0bdc1db038e05ec1614107839e041c0ed421586f61b940c48220840704940df4199811a08640e5419786460542038c1330fc60d6c038415181da0ec2092c1250cd503fe3a2840a81f70e7c1a983cc81bf03c43c740918cea19aa032c3950bd501662e68045872a170a018c72b0c25009600381990ad5001e012838f00620e6402d800709e615fc022808d0cf21bda022c025071e00c40d882030a6500c6022803100f6016409980650d5a065a032c031008a024401240598062037c02280250722001c26f84950a5d00c614e8031026601943568031026601940228025000e13d41bf835706a21bcc1cd848b00b2085432581ad0f4606ca02cc3b5058e073a018c06501be14c401280df0a4a14a400384df05be149c3b8852d07361ed424584830912090432586770c620f640d9823307460e141a083e704a60164018406581be011401283910a5e04cc3a0819701be011401283910b4a131c2e985b30bee14bc07d81f3041a164407f80650b8503fe099803906ba1a2c0a8810d030a1c840d940fb804a0e4406f86cd0a5d01961cd83dd0902122c24184310882192c33b81d5043608740d9823300ca03fa06fc28b00490116012838d01bd0096003802509ee011407d805b0c160e4c30981af0b05089e057854c84171b6c1d141af84121ae2057c0af0a2d03ee012872881ef03ec07b8050806b0e542fd4025808a001c1dd81af0092030c0d082e1011a0b34012824b0392089c1028035014d06960d28610835f011400383c5078e085c10584f50c06160406784bd035e0982105c2170f6e06961ca87b8829b181c1ca85f6808b01140a68582832f001c2264183876e14d2022c14d04fe01120a6c007030613dc0a68197011a1f4c0e5414d8306001c27b8045034a023410585370362060400384f70366189424b814d0749082e2048604829b0c1c2f982d7029906a618c872e834b060c0cbc72900b5060e0228197034a060c0d441b580a2085438641a5836a06920ebc023042a0a920dac1a902660edc3d087e3070613920d4c007076e13d20cbc045077201140cb81a5036a06a20e1c2e10d8d06d604682e105ed06a600384df09e21c140d9829b0c4a1c6427641a5876e0de20cbc1a906a606941ac81b5073a0d4c30181b1032e18ac0d9822d0c4a125c22b83a50a2a0bf415c41a9808a0edc0d440ff81ce03fa0d4c1a9034a196c0dac6030be206be3b885c8835319bc0d2c00709e90116022829d034316141c9857e82b31614079c3950af50116003804501e6184c27b8393072a182c37585fc81e7001c079815903070b8404682cd073e05fe1ad8365049505660038179009103ce061835b026605043d087e300e30d440c181c6808b001c0d880450c2613dc29b8393072a182c2fe807105b606041ef81b305fa10ac21380f30f6217ca079c00709ee0b6c25482510b9501c60228613072a17f42d68537000e13dc26b85bb0bc6181407982d70be60c1c03840f3800e13dc0d8818107be0c1c0a685f280e30f7c1d286470386127403880e701e61104087875906f5053617e830d057601fc28b4045808a0f0c308804507860e4c3048045078614d4022814d07860e542fd84bd019e046c0d985f10856109c1a382310b91033e06787aa829b001c1e184f48283)))) (q (q (ReplayFast.packedGroup 6 0xa042294005806200fa000c09b0e760002001c003002a1a9a001c02b0d5e1d32000c09b03a201940ff843301460fd40008003000a12ac252804d0345028e34380570e6a027a04dc069011f00c40de40898fc2135a039c54f0a8e0ef42a54067867a09f201cc36300721a3a032c38d0027004c0db4017800e1472009c0130756019c10b83cd06be1a0403380130756085c1e6835f073e004c16e8067002e01941d580df0299005600a84ab04921292033c013078612ec031c3930c11017e01884ff03ce14ea018c1e503c613f200ec65305f5006e181870a8027006c2c1801d0025008604182028027006c2c1801b0b96005c29b802f0026181407885e30b7600842cc81f9014611842c38439087610c431883a3074a0dcc18080fe8043006c00986050a6e172c0108031002e028c28b81a90a9a178c26b85bb0ee211842f9843b0c3a18c41c2810f039a15a2018c2c1002e14dc2f184d70b7607ec0fe81f3005e03c4018843b087a18c420084130f220644103403183f607f401780f10f1608543c883fb093a0f9406c80630139008600d8017002618140d4854d0bfa065c05740138026006c2c1801d8036050400d860f027600c41c9860b02660d5c010819d0295004e00d85370282006c009859903f2005c12f854d0b9600bc26c801d0be6029410e843b087a18c420083a505fa1cac16882bb001a01a404b8087059a0cec125401d8036004c2cc81f9002e097c2a685cb005e178c26b85bb066208c428b876d03da04dc21880310582007407081d50ed602a403382fd018a01a404d401d8b0e019c0ea40138036160c009801b003a050202cc685023e03ea00ec01b0b960074018805f0be60b443c0854d0cd60dd4342833d092e016423a819a80bf005c18b82c8804304ec374813306ae0084092805e803b006c18c40138036160c00b801b0a6e1364044825f0a9a004c2b4818100e6092428b4013803614dc00b808904be153401885cb09b2004c2f982d1026a078c10e843b0c620e8c1d2836d05fa0adc006808f0039022600d85cb002e14dc01785e309ae16ec0f981110ad206040e38089025a064409f86e508221874087411183e6006c0a185368027178c26b80170462004c0884143803613643b9854d03c61122018c3ab003600c209ac54d014b03a4052411185ee089a022c0230089043e0d986e1021d03ee24e864b036503ce29886b5090d02260a187990821006e003801a80e703a403981b904390116369800c803b049c0ae816e8037007400b801b008a022404a87a504960b543d0851e81130114079404983ca1b3a022c01b003a005c02283ab042e0e4c0238095052e0bac14a404580360e4c0448179072a14ba01ac15901061e6a00dc01b0ae600741d58217008a011c1e185c88037005c00e80950756085c00d80f305aa1e94125829901f5006e00e801b0756085c02382d5027600d2023c2d500de03ec1254035878609ec185401b8726007400d83950ac2143c36781e503da16642a281f904bd006e00d85b90b660f0c0cb85b48037005c07480b7005e01240a980350d96006c0c481910526011c134826b04da177c0a883c30e9d00d600b8095021a045c0cc8549026a0aaa00dc0e9005e04440438035013a006c137840282a7159c1e18563064608a2088c1c9039607cc096821d0c5a04fa024c5fb0786131c2e9802f0bee012401ac0e90b0e101404e819107fe18c401a83a280df0b5413a4049810e1a5c05140358e960c141b98658803b001c00e401f845e0dcc1a5401d803a00d400b80950756085c1c9815305e201bc2f78579003e0122037c1cf0726037c3018601003f111c1c0801e803b00d400b801d0abe12bc2ab855b0ab214742b1802f04620c1c07886170dae118c22f842905420f94213846d01b200a42548343033e01bc088401d802e007429681a10bd9007600b801d039f037c2be401d803a149c3b88530803b073c00e80df0b8900760b38395072600bc11882f5047a118c22f842909920f5c21384970312064412984a9068608ac1488245003a04341b7841b03fa06ec22a829a847b0acc1578069060e1d1c0de41cf839e15040d485c4839f08c417b87710a8d06860d481a10a8506a61ba86228343005c2e0852d005e068201ac3c3006905661ba8344806b05641c9803505b2054a0acc017078605620d0c7770a1a1dd40ccc01701d206ec0df81e300d21664196809e82b30e4c2f885670a6a0c843044059862a06a200bc059002e0506003856882271ad426a402584f6182200bc0590226005c00383ab072600942b280cf0aa1005e0038059002e157a08cc2e10049044e02c80cb800e1382052c1cd0a2d016602c8583014a032c17480590756085c08980fb0341044e1e180590b01032e00b80590af102962718059802e0eac02c80cb022617cc29b80a505ae00c2089c0170196016410b811905d202940898534823314b403883930bdd032e02c801709da13dc26f80cb073e0d8427a40cb85aa1b4c23f4059802e085c1c980cb00b2044c30583ab033200c2089c3ab07860e54089811901f501661d5821700b20f3208cc2e1039d01660658393002e016408c82ed0102182425d8288823304642f740cb8726123a02cc5f300b21dcc2a64059810209440df401787560e4c00b84f7028200c200bc39507260eac0ac80cb0226) (ReplayFast.packedGroup 6 0xaf408680910b390296003866d0aa9028e25c81ba806b07c40f7853f014600d42d140a38b5607bc29f83b707aa1ef4183809f00f2169424b82bd08521674360879d0121027e1ca87c080ab027c2d1808100a9027e04f82670b521efc1c985ae813f167404f805580aa0eac3e04055826201542b7409f80d201f428287bd0b4e1b0c04dc42901b502661b783a0812f0c4422e84be81230dd415a408f802617d400084f881130b5415b407b800e155203cc6850a7d01de011800d010604140df4075822e01ce1ba847280af062c29a4029819a05b200dc0210306006a00ec32b003a015a010c01b0042025403a827f00350086010801b803614dc2c18141012204a40f681bf0a2e01a4074866b025e19e435a80dd010e07cc0918027087e025a00dc01b076e14d400d8029012a01cc03ac04502f2166c12582d50f061f441d986a080e7006c010c001076e17c200dc01b0a6e00a428b83ab042e1f7418680210dce15a2010c09103e21a4c10686b50ddd006e010801b076e152a00dc02103060dd4014807301e21f240f9801a80e70c4c010c5370a9a008402c85688043000401085f280c304843d7405786560b2a000c00100ca0e1c00080650c2201940008613078601cc303400386ea1a0a000c0010005014e03a865e800303a4000828a807f0e6c2b44003800600fc03980070ac500fe00183bd0057001c2b34015800e1542001c003000218e41894003802a01840d88001055a025401580030a0e1294284839b0902122c2418431088218c410e821b01ca03bc01f805f0a06069c20e817303a5000e015800300e6014c3a383bd0e91014e000873f0885000e015839103ca015c3a485fb0b2e008c26985350bbe16e410981b500a6000a02bc02300e6015c1de85f70a62084c0da80530e8e01cc26585d70b6a000e34280010922127424b8431088210a410e821b0e66061c169800303a5015e0f280730ead00ae00086390fb5006e31d83a2802b018400a839100e600ac02b839b0996175c2da80010916120c2208631043a086c3a680e5003501ce000863880af1f1c298402b800200ac28384a50a120e6c2458483088218c410e821b01ca03bc01f84fd0c3613ec00dc189003500ae1568095077a17ec0398077055a025402b802b050d01de10681a680e70ccc29a4015802a000431c860480c301ec00086390af900fe01f82f3057100a62c083b70b05000603280290002001c2b54031876e159a014c007000200a4156809500620edc20a4031800200a410b8569079e00040148563060e03c40f9858f071e0c7c14185648053001c00083bd0acd000600081f300ca00a4018858500ca025415681a70a721ad42334031805200040f9803100c20ab404a839b090618c41d28307034e03ca030c3bd012a0ab402bc38f0c121b340d38534806300a41cc81f3042e01ec2be80f1060e0e3c2c7857f063e0ed41bf83ce805300040f9859903ea07dc01480650b0a184c0e384dd055a0254018860701e20c1c1d2858f093a125c24d8441085211bc19b829f00ae16543af82af00d2146411681bf058a153c2c485390d9a051c0a2824d073e099417840578c0e0c1c2f384db042e0b0415e85cd0f960f6c234823904621db2018c065011d00a6000859903ee07d40f98029077209fc01881c9010e0edc02b8201064e145202bc6030a960c1c31a8588806300a41db81130a6900a62c185e309ae16ec00a860501e20c1c1d2849d092e11041f2842905621f5c29b878b00520dec0f083d2802b0cbc002c0650fb9000e0ab81550ada0052000c0010006175c0788079051d000e03285e7077a177a000c1f300ca000407480050062077c0f9800101d2001401881dd012a000c16080930062002c29e81070555000e07480f10062076c001803100171a74378847c8007151c2a2853d06520ed400181c6800b002c1c8800101e203a4032800503e601940ed80570216119a02bc00101e207cc0ee809500ae15ec049810708e1015e0f981db0056042c243402b83b6059c194802b076900fe18780a28057042c0be400b800203c407481f300ca002a001c36b02c9000600082cf000207440328175064e034c00140018002088c21d803f03e6019438b800b813e076c00583130fb9002e1428584800300040ba818f030a00fc0e880650132002c030805701aa00aa030c49d09360f94237801900ee1e9a005c09f03a207cc15680950112026c05481dd03b61a9c05280c901a601a4039800b02c2058c04280510166030405f827d05520184013829c813305d40e881f3060e022435380d301321a12054c2c70af9026604d80a500d20262052c09f03b6040c039405785e6015c051c3770751027e0f285190a2a0edc28b409b8c0e023e30883c30c2501ce24383b90cd5015e0c783710ea61d4402b82b9076e135a02bc3b70b7500fe25a8000800b079428c8515077a1442000c00103a200140ba82ce800b0c9c069831100ca1d84001c31100ea07fc219875d07fe006404f805707e9000601881f3000205c40ba8223087610f42008687000a09740478069044e1c5c35e80030376071c163810105fe04e2001c53d0a0215f402683c309a90006000800301aa00ac1138065006201cc13c81bb024e0f0c243402b8e2e11ac3d3401b85e61d2c19c845280070194002825d0136074400140158036)) (q (ReplayFast.packedGroup 6 0x427a80210a6a16e4269803d0152078c2cc84570ee2127424b85c9081e11d41778037046e01241b7837306aa017403481d909aa03f406f4049860e0e9c0348594807b16ac28a80ed000213d4010853509a6059c02b8375022e07c405081d10092127424d85fb08820fcc2378657043e00f40b481770649013e00084f5004206ec02787650a2a02a426a837501da015c39c80a103e61a7a04dc37501a501e6022860f06260114307805380f20132022c5f1008a1c3c27a839b0906160431880530182022e1c885fa80e302a40f4876480a701f419a40458736008429a84830cee0fdc05487630be200042d5802587d202a2010c02500420e3c30740218732008402685ab019213d402280710b0101161cc8021009a16ac06484f50ce6028c1aa81c30b01008604f80450ace0e6401080950136014c28a404580f21c4c010c23f004216040458044804319c4010409f873213d404f8580813707ac19940538c1e13d400085ab00f2026c02984f48173056c054400b83c6002a055c38f091d00fe018803e809b1844009803480130024054401b8732004c0018539074a12741f281bf0b2601a435f85cc8013035c07d82fd076e013425b801b029e041407884d30b7214541d2849d0b0211042078417037e1e2c39984610e6201a426a81f3020602e407e81c7015604b400483d0820b03ec1db8104803703ec06b810700361e3426f401b8732006a083c0fb0732035c1db80c9020b1e3427a404d83c600340ae82f90099035e06b803481f7049c006405580aa139a06bc1e909460032067c2fd022900c61cc80cf0aaa004c018856a808301041f6810681a70c34076865c819f0f142b340af80b6160a054c023071e152c2a683b7078a153c009853e80b714dc3e98141024a016c0e382250375016e2d6805b09ee004c00d861280b714dc307805b015e02a4067405b8a6e00cc160805a800b00142d640cf813e16b400986130c7e075a060c0fb00b9029e3c5810a80cb14e405385f500ca17343b88388814f02040df8467024e093a032c0d70cdd00ce10c803300ca17ec1c780a880cb00cc11985fc806711c403281d700661a540d685fa80cb022c2d280650bfd022e00681050115027e060808d0c42033c33c80d3013e029a060c0c106aa008a060c3bf0182008a067c08b028a00cc06781c4813f0b84335408b8cfe022c0a48033019e0a9201dc09f0a09002608e818c80071f0c2c28009000613e400085f5001a04bc08f86130b36065401d411f8b0a002400184f9000217d40df800d0106146403480e90caa10f432481f30dba19f2004c5af0c221edc2c28009015e02a43e181aa822b01b415d40a186120ea2001c0030c260e3c1c886fd015e1ab42ff40038f86000c2a7861104820d84050839e800719cc00140df815602b406f411383ee1e1a035c0ab00d602e2001c5cd0c220dd41d1849708ea000c2fa865b06c20fdc29c40038c22000c07240df81be189a007c0df001d044606f83848217037c229410781be09c2081c0df07e104061bd80df81be036c2f140bf817e1eb2004c393001103fe19783cc80db0b4403640fb85b601b207bc32900d903ce1de806c81df0c6c03640eb879201b2072c3c300d9038e172806c81c30f0403640df8732177c1db85e700260f142cf40618dc2018206cc42f091501b6036838f01b103760f481bc81b3036430240db871e008a06cc3990626181c06ac01307a9032609d801a818b0234062800c816b0b5c02e406f83ee038c10e40218f5605fc09d83990b021ed427a806f075600843e0406f8f5605fc1cc861100de004c3de404d82ba013405a402380460322069c02301ed022e011808a819f008c102405180460142006c023001900de133803680e301c401b40cd869a05ea064c6a3006d0316391803680b70d3402d40c38d9a00da004c34d001103061a680c2817f091c01b40af826600da054c357006d02961a6833e81470d34125404b86a600da011c023096500de051857f017e182c35d86f7006e082401cc109038d00de01c80370c020ef430440398c1a01942d44037817e182c1c6860d006e17bc03b8513017e08843054037814a16a400084f303ae012c10980c1017e0cbc18383cf007215241ba83a9092e10a43e684d1006e185c2e34039860e07b401c85130b8e116c32240a58b5202fc3058533015206fc05780a4815302a403a8548818316a400084f3017e182c02780a5814a144a05fc0bf042e1eea05fc3990b52004c30683b70c1102be041807d0bde000427940a9824e1bda052c0a504421802052c60907320e341de80088147001c2b2406180c206ca04fc09f0e1e168a04fc0070aaa01dc2b74097806a16b2031c0630be102461fb83750cf501e610b83d480c7018c03c80cf0b0101e610b83bb0349018e1dd80630c21019e15b823b00cd01260468692808f025c28240358ade1ef42d583b700f2139c1ea87c1006a141404b85a301d60c342c9858f0646011a01ac0350ece01ea01ac56f013e1ef42d583b700f2139c01a853f0f820f5404880490b26141418680eb0d0a126c2378651008f011c2d24091813e01e427380350a7e0f542d18091012e0794282409f8aaa016429f407980aa01ea01ac0350a7e029429180a30aaa0454312849700f102462d583b707aa1ef42d18007060e027c2aa85a50376) (q (ReplayFast.packedGroup 6 0x155c009800d0aa61d343cf874b0fb21ccc022400d800e025402f800d007a01fc03e805d010e077404e80850126009c017827d0ab20a9c11d8263017d004e015839a802300140d4800100c6001c018804f003a01dc0e0400f800a00d401d8221012d000e001800f09be0044023804d010214dc0e0810d00e60162008c017001f003c00980ab0021004e0078003000a00441108075003a1b42008c7730071003e0078003002a032c002802d000e155c25780750736122c2418441081e18c40088013003e154a008c30d01da1cdc182809904461e2c3ec8189021603440ec80bb00220102009c03300fa017c03c805d03ba010c04284cc801f000c04b84e70ade01ec04080b507221692001c00300c6001400780290e1e016a007c063000a1c3c001801300c6001400380310072045c0c5830706ea1a6c0698633093a125c073844107e6105c214821b02d605a40f98177038e04b4157813d046a003a009c097000a1c3c03140038026000c03180050e1e160a001c003006d004e01f80058026001201cc00900ae13da00dc13b015d00360248050800b020c00d804b001a001401c84f501d20e4403485fa801701f4005404b8036001401c858100c2022a022c731021500ae06c855080370034031831109260012006c01b0072003200dc01b00ea0016002804b0c1d006e01c801b01060114031802500550116000803909e900b600380308037006c03180e3005a00e4015401b8072006c156804480a301940368050810700e42d5401b800a006c3074061811a018203cc08f01220144024806480bb01f403c40438112010c02e407f80fa0722034c38d00c2021c359849300d2033a036c07f0092020c0ee402d809e00b2030c06d00c20b2a016c02d057500f6024807d0199007601e801c812303d400e408f81f20072021c0430039022618e801c810b02cc00e408381620072009c0e1002501fe108801280fb0834009407780120b7a00dc3130035015e004805680e3135c00184d280cf16ec00185b880cb0194009403f80c6001c242803e8093012400e40658172083a020c3050e961f64020406384c20e3c031401f87460dcc1b787310226007a031c5f3000617c2030c0f70025015e02b807d003a02042f983110c8a02042f980690da90176063801c80af0b7c0df4005800603ac00240558a4600042964031806215a2022c045005500ee01d85ac809f020c00e404d808e19840268071001101360dd8047808e0034027804d077e148a029c3bf002501360268521096a015a026c1d1042e014c05b804d0a5a017402a873f0c92137c02cc081058501560fc801300aa03cc00640558442014e026852d003a01dc28f404d809a014c023852f0002137c1c780c50a3d014e1c88046809b148c0f5801d0ebe011c2918391009a013e1c68012809b14bc26f81af0a3d012e1898012808f00a429b403981e6004a00dc01b000600e415680368073004c01c839901a900e6001806301fd00860018020806701fc00e402d81de0072014c0030019004e0098610804b028400e401f8f3e029a00ec023003a0e3c28b401d80061452009c3ad0007009400e83b70732004c04784f90b261734072801f000600bc1cc80130b7a136c088849d08820f943a184610e9a00a40c481008007007c07283b70732004c00e808f0b26173427c85bd0a720d8400187ab006217fc016843b0c620442016c539083e1d0c230817500b2064c01682a303e616f42c280c3048604441f78254803f0edc1cc8013003e14e4001801a803f00cc1db83990026007404785930b9a13e407285bd09b600bc2c480090062046c087801f041610b4312874308c21d341b786b1092e0624014879f021500ce1db83990026007404785930b9a13e42de84db087610f430e8413006614e401780bd0012043c0184033876e0e64009801d09f216f426d800300c200c200ec0e5076e007402583c5006a00cc1cc80130006011a019c119073d007600e83b707320f1401a80130b0a14e41cb8032803b0e6400e8013004b0f1401a401d82760edc00e8065006100761db81b10232046c0d98625092e0e9417e83070f6217d200dc00700610036010853480130034004839900360134047801d0f0a021200dc0090732025401c82e3004a0154009801b000500e604a8009003a00e402a40478732004c032401d80120f1401b400d813e0034161804700390136004801a808f002409d80398732004c00d8064803b0e64004808f00370edc01b400d8012014c02a85a304b200f402340098152002401280348013014c1cc80130012000c00e803d0a32019427c800d009e0c341cc82170036013200ec0090732004c04884668013008c0298009014a020400680c105aa022400e8039073e0ecc3c1825b0145007616a87a50146007403340c18046014c00480a5001a042404083b7098a1602052c2bb057e0b9c0df82770149014e18980e50732014a054c04f001902860a780a88017002c054409f81ba02a2048c4a3015101e60af80a880e3059c0954043808602a202ec16703e1015e0f180a8809f049c054404983ce02a201ec1ed015100de022860f0be201e401b804d00e20c1c01e4037808a183c1dd8036807b00840488534806f01e42f880210a6a16ac2c0804f006e02dc3b98748806f17c402280790b0216ac28a860f009e) (ReplayFast.packedGroup 3 0x10726008a000c023071e000400187b70c1d000e02980018002008406d801a80030014001800100aa001c28e8047009a14dc0de8221009d00060018005001e0004004818b013500260038005044200c4078807100ce0024005859908ae1274220874d00de1cc4006810307d6115c24e840f061a0dbc1b9810b015a02ec3c481d8801b03c41868457093a103c03584410e620884038874d00de040424b847500ce1cf412b86db08ad002600485828003000c007800100c600140088075004a03c41cd848b07ca00642418631088201d40008063000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2274727 : (runProg 5 (evenMask 217) (s2274727,get4 s2274727 0) p2274727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h30 h44 h50 h52 h56 h58 h59 h61 h62 h64 h66 h73 h92 h113 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2274727 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1581,Z3434,Z4148⟩,⟨Z482,(R u37 Z1910 37),Z3858,Z482⟩,⟨(R u65 Z840 65),(R u62 Z2332 62),(R Z3963 u27 27),(R u65 Z840 65)⟩,⟨(R u71 Z1174 71),Z2839,(R (R Z4046 u27 27) u56 56),(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1631 u28 28) u64 64),Z3550,(R u71 (R u65 Z125 65) 71)⟩,⟨Z587,Z2022,Z3881,Z587⟩,⟨(R u50 Z884 50),Z2385,Z3983,(R u50 Z884 50)⟩,⟨Z1221,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z4069,Z1221⟩⟩,⟨⟨(R Z270 u5 5),Z1765,Z3619,(R Z270 u5 5)⟩,⟨Z683,Z2170,Z3920,Z683⟩,⟨(R (R Z995 u28 28) u52 52),(R u50 Z2560 50),Z4005,(R (R Z995 u28 28) u52 52)⟩,⟨(R (R Z1339 u89 89) u122 122),(R u128 Z3300 128),Z4105,(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨Z386,Z1865,Z3713,Z386⟩,⟨Z758,Z2259,Z3942,Z758⟩,⟨Z1060,Z2691,Z4026,Z1060⟩,⟨Z1528,Z3335,(R Z4125 u56 56),Z1528⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1586,Z3443,(R Z4158 u56 56)⟩,⟨(R Z519 u27 27),(R u101 Z1936 101),Z3863,(R Z519 u27 27)⟩,⟨(R u113 (R u65 Z853 65) 113),Z2342,Z3969,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1187,(R u128 Z2896 128),Z4051,Z1187⟩⟩,⟨⟨Z155,(R u37 (R u1 Z1666 1) 37),Z3566,Z155⟩,⟨Z599,Z2052,Z3900,Z599⟩,⟨Z901,Z2414,Z3988,Z901⟩,⟨Z1225,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),Z4074,Z1225⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1813 u97 97),Z3651,(R u7 (R Z317 u5 5) 7)⟩,⟨Z705,(R (R Z2217 u105 105) u123 123),Z3924,Z705⟩,⟨(R Z1017 u92 92),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z4012,(R Z1017 u92 92)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R u128 Z3310 128),(R Z4110 u56 56),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩,⟨⟨Z440,(R u37 Z1873 37),Z3757,Z440⟩,⟨Z770,Z2265,Z3948,Z770⟩,⟨(R Z1098 u30 30),(R u37 Z2710 37),Z4031,(R Z1098 u30 30)⟩,⟨Z1537,Z3372,Z4131,Z1537⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1595,Z3509,(R Z4164 u56 56)⟩,⟨(R Z540 u73 73),(R u37 (R u7 Z1971 7) 37),Z3873,(R Z540 u73 73)⟩,⟨(R u50 Z868 50),(R u62 Z2348 62),Z3973,(R u50 Z868 50)⟩,⟨Z1199,(R u59 (R u57 Z3002 57) 59),Z4057,Z1199⟩⟩,⟨⟨Z162,(R u50 Z1726 50),Z3589,Z162⟩,⟨Z628,(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z3905 u27 27),Z628⟩,⟨Z948,(R (R Z2458 u44 44) u64 64),Z3992,Z948⟩,⟨Z1288,(R u128 Z3246 128),Z4085,Z1288⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1839 u44 44) u52 52),Z3658,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z719 7),Z2250,Z3930,(R u7 Z719 7)⟩,⟨(R Z1021 u92 92),(R Z2645 u123 123),(R Z4017 u27 27),(R Z1021 u92 92)⟩,⟨Z1447,Z3319,Z4115,Z1447⟩⟩,⟨⟨Z450,(R u37 (R Z1888 u5 5) 37),Z3763,Z450⟩,⟨Z777,Z2271,Z3953,Z777⟩,⟨Z1129,(R u62 Z2762 62),(R Z4036 u27 27),Z1129⟩,⟨(R Z1550 u126 126),Z3384,(R Z4136 u56 56),(R Z1550 u126 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1614,Z3525,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z569 u28 28) u44 44),(R u101 (R u71 Z1997 71) 101),Z3877,(R (R Z569 u28 28) u44 44)⟩,⟨Z878,Z2366,Z3979,Z878⟩,⟨Z1212,Z3052,Z4062,Z1212⟩⟩,⟨⟨Z187,Z1734,Z3614,Z187⟩,⟨(R Z675 u30 30),(R Z2165 u105 105),Z3910,(R Z675 u30 30)⟩,⟨Z966,(R u121 (R u113 Z2525 113) 121),Z3998,Z966⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u128 Z3296 128),(R Z4095 u56 56),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 Z341 7),Z1846,Z3689,(R u7 Z341 7)⟩,⟨(R u71 Z742 71),Z2255,Z3934,(R u71 Z742 71)⟩,⟨(R Z1046 u5 5),Z2681,Z4022,(R Z1046 u5 5)⟩,⟨(R Z1494 u89 89),Z3325,Z4119,(R Z1494 u89 89)⟩⟩,⟨⟨Z455,(R u101 Z1895 101),Z3823,Z455⟩,⟨Z795,(R u101 Z2311 101),Z3959,Z795⟩,⟨(R u71 Z1165 71),(R (R Z2804 u114 114) u126 126),(R Z4041 u27 27),(R u71 Z1165 71)⟩,⟨Z1557,Z3424,Z4142,Z1557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1582,Z3436,(R Z4149 u56 56)⟩,⟨Z485,(R u37 Z1911 37),Z3859,Z485⟩,⟨(R u65 Z843 65),(R u62 Z2335 62),Z3964,(R u65 Z843 65)⟩,⟨(R u71 Z1175 71),Z2850,(R Z4047 u27 27),(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3551,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z595 u92 92),Z2029,Z3896,(R Z595 u92 92)⟩,⟨Z891,Z2388,Z3984,Z891⟩,⟨Z1222,(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),Z4070,Z1222⟩⟩,⟨⟨Z293,Z1773,Z3620,Z293⟩,⟨Z685,Z2203,Z3921,Z685⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z4008,(R (R Z996 u28 28) u52 52)⟩,⟨Z1384,(R u128 Z3307 128),Z4106,Z1384⟩⟩,⟨⟨(R u1 Z389 1),Z1866,Z3715,(R u1 Z389 1)⟩,⟨Z761,Z2261,(R Z3943 u27 27),Z761⟩,⟨Z1067,Z2692,Z4027,Z1067⟩,⟨Z1531,Z3337,Z4126,Z1531⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1590,Z3449,Z4159⟩,⟨Z525,(R u101 Z1937 101),Z3864,Z525⟩,⟨(R u113 (R u65 Z856 65) 113),(R u62 Z2343 62),Z3970,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1193,Z2908,Z4054,Z1193⟩⟩,⟨⟨Z158,(R u37 (R u1 Z1672 1) 37),Z3568,Z158⟩,⟨Z605,Z2054,Z3901,Z605⟩,⟨(R (R Z913 u66 66) u114 114),Z2420,Z3989,(R (R Z913 u66 66) u114 114)⟩,⟨Z1226,Z3211,(R Z4075 u56 56),Z1226⟩⟩,⟨⟨(R u71 Z320 71),(R Z1814 u97 97),Z3652,(R u71 Z320 71)⟩,⟨(R u7 Z707 7),(R (R Z2219 u105 105) u123 123),Z3925,(R u7 Z707 7)⟩,⟨(R Z1018 u92 92),(R (R (R u50 Z2567 50) u52 52) u58 58),(R Z4013 u56 56),(R Z1018 u92 92)⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R u128 (R Z3313 u126 126) 128),Z4111,(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩,⟨⟨Z441,(R u37 Z1879 37),Z3759,Z441⟩,⟨Z771,Z2266,Z3950,Z771⟩,⟨(R Z1102 u30 30),(R u101 Z2742 101),Z4033,(R Z1102 u30 30)⟩,⟨Z1538,Z3373,Z4132,Z1538⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1597,Z3510,Z4166⟩,⟨(R Z541 u73 73),(R u37 (R u7 Z1973 7) 37),Z3874,(R Z541 u73 73)⟩,⟨(R u50 Z873 50),Z2351,Z3975,(R u50 Z873 50)⟩,⟨(R Z1205 u56 56),(R u59 (R u57 Z3010 57) 59),Z4058,(R Z1205 u56 56)⟩⟩,⟨⟨Z184,(R u50 Z1728 50),Z3610,Z184⟩,⟨Z635,(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z3906 u27 27),Z635⟩,⟨Z952,(R Z2459 u64 64),Z3994,Z952⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R u128 Z3247 128),Z4087,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z334,(R (R Z1842 u44 44) u52 52),Z3663,Z334⟩,⟨(R u7 Z722 7),Z2251,(R Z3931 u56 56),(R u7 Z722 7)⟩,⟨(R Z1022 u92 92),Z2678,Z4018,(R Z1022 u92 92)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z3321,Z4116,(R (R (R Z1469 u25 25) u30 30) u61 61)⟩⟩,⟨⟨Z452,(R u101 Z1889 101),Z3776,Z452⟩,⟨Z778,Z2276,Z3955,Z778⟩,⟨(R u7 Z1132 7),(R u62 (R u50 Z2770 50) 62),(R Z4038 u27 27),(R u7 Z1132 7)⟩,⟨Z1553,Z3385,Z4137,Z1553⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3534,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z570 u28 28) u44 44),(R u101 (R u71 Z1999 71) 101),Z3878,(R (R Z570 u28 28) u44 44)⟩,⟨(R u50 Z879 50),Z2368,Z3980,(R u50 Z879 50)⟩,⟨Z1213,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4064,Z1213⟩⟩,⟨⟨(R Z189 u66 66),Z1749,Z3615,(R Z189 u66 66)⟩,⟨(R Z676 u30 30),(R (R Z2166 u105 105) u122 122),Z3913,(R Z676 u30 30)⟩,⟨Z970,(R u121 (R u113 Z2529 113) 121),Z3999,Z970⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R u128 Z3297 128),Z4097,(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z344 7),Z1847,Z3708,(R u7 Z344 7)⟩,⟨(R u71 Z745 71),Z2256,Z3937,(R u71 Z745 71)⟩,⟨Z1051,Z2682,Z4023,Z1051⟩,⟨(R (R Z1495 u89 89) u125 125),Z3328,Z4122,(R (R Z1495 u89 89) u125 125)⟩⟩,⟨⟨Z456,(R u101 Z1896 101),Z3825,Z456⟩,⟨Z801,(R (R Z2325 u105 105) u125 125),Z3960,Z801⟩,⟨(R u71 Z1167 71),(R Z2829 u56 56),(R Z4042 u27 27),(R u71 Z1167 71)⟩,⟨Z1562,Z3425,(R Z4143 u56 56),Z1562⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1584,Z3437,Z4150⟩,⟨(R (R Z488 u66 66) u73 73),(R u37 Z1912 37),Z3860,(R (R Z488 u66 66) u73 73)⟩,⟨(R u113 (R u65 Z847 65) 113),(R u62 Z2339 62),Z3965,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1182,Z2856,(R Z4049 u27 27),Z1182⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u128 Z1636 128),Z3563,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z596 u92 92),(R Z2034 u56 56),Z3897,(R Z596 u92 92)⟩,⟨Z892,Z2389,Z3985,Z892⟩,⟨Z1223,(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),Z4071,Z1223⟩⟩,⟨⟨(R u7 Z304 7),Z1791,Z3635,(R u7 Z304 7)⟩,⟨Z701,Z2205,Z3922,Z701⟩,⟨Z999,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z4009,Z999⟩,⟨(R (R Z1388 u89 89) u92 92),(R u128 Z3308 128),Z4107,(R (R Z1388 u89 89) u92 92)⟩⟩,⟨⟨(R u1 Z392 1),Z1867,Z3749,(R u1 Z392 1)⟩,⟨Z764,Z2262,Z3944,Z764⟩,⟨(R Z1072 u69 69),Z2693,Z4029,(R Z1072 u69 69)⟩,⟨Z1532,Z3339,Z4127,Z1532⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1592,Z3452,Z4161⟩,⟨Z529,(R u101 Z1938 101),Z3866,Z529⟩,⟨Z864,(R u62 Z2345 62),Z3971,Z864⟩,⟨Z1194,(R u59 (R u57 Z3000 57) 59),Z4055,Z1194⟩⟩,⟨⟨Z159,Z1712,Z3569,Z159⟩,⟨Z609,Z2117,Z3902,Z609⟩,⟨Z917,Z2432,Z3990,Z917⟩,⟨Z1227,(R u59 Z3230 59),Z4076,Z1227⟩⟩,⟨⟨(R u71 Z322 71),(R Z1817 u97 97),Z3654,(R u71 Z322 71)⟩,⟨(R u7 Z713 7),(R (R Z2220 u105 105) u123 123),Z3926,(R u7 Z713 7)⟩,⟨Z1019,Z2594,Z4014,Z1019⟩,⟨(R (R Z1392 u92 92) u123 123),(R u128 (R Z3314 u126 126) 128),Z4113,(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨Z443,(R u37 Z1880 37),Z3760,Z443⟩,⟨Z774,Z2268,Z3951,Z774⟩,⟨Z1123,Z2753,(R Z4034 u27 27),Z1123⟩,⟨Z1543,Z3380,Z4133,Z1543⟩⟩⟩,⟨⟨⟨Z88,Z1598,Z3512,Z88⟩,⟨Z546,(R u37 (R u7 Z1974 7) 37),Z3875,Z546⟩,⟨Z875,Z2356,(R Z3976 u56 56),Z875⟩,⟨Z1209,(R u59 (R u57 Z3011 57) 59),Z4060,Z1209⟩⟩,⟨⟨Z185,(R u50 Z1729 50),Z3612,Z185⟩,⟨(R (R Z647 u69 69) u73 73),(R (R Z2143 u44 44) u58 58),Z3907,(R (R Z647 u69 69) u73 73)⟩,⟨Z958,(R (R Z2460 u44 44) u64 64),(R Z3995 u56 56),Z958⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R Z3263 u123 123) u125 125),Z4089,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1843 u44 44) u52 52),Z3665,(R u7 Z335 7)⟩,⟨(R u7 Z725 7),Z2252,(R Z3932 u56 56),(R u7 Z725 7)⟩,⟨Z1028,Z2679,Z4019,Z1028⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z3322,Z4117,(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩,⟨⟨Z453,(R u101 Z1891 101),Z3778,Z453⟩,⟨Z785,(R u37 Z2278 37),(R Z3956 u56 56),Z785⟩,⟨(R u7 Z1137 7),(R u62 (R u50 Z2771 50) 62),(R Z4039 u27 27),(R u7 Z1137 7)⟩,⟨Z1555,Z3386,Z4139,Z1555⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3545,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z571 u28 28) u44 44),(R u101 (R u71 Z2000 71) 101),Z3879,(R (R Z571 u28 28) u44 44)⟩,⟨(R u50 Z880 50),Z2373,Z3981,(R u50 Z880 50)⟩,⟨Z1215,(R u128 Z3095 128),Z4067,Z1215⟩⟩,⟨⟨Z261,(R (R (R Z1761 u66 66) u97 97) u114 114),Z3616,Z261⟩,⟨(R Z678 u30 30),(R (R Z2167 u105 105) u122 122),Z3916,(R Z678 u30 30)⟩,⟨(R Z991 u28 28),(R u121 (R u113 Z2532 113) 121),(R Z4000 u27 27),(R Z991 u28 28)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R u128 Z3298 128),Z4101,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),Z1848,Z3710,(R u71 Z365 71)⟩,⟨(R u71 Z748 71),Z2257,Z3938,(R u71 Z748 71)⟩,⟨Z1054,Z2683,Z4024,Z1054⟩,⟨(R (R Z1496 u89 89) u125 125),Z3331,Z4123,(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨Z478,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3830,Z478⟩,⟨Z811,Z2329,Z3961,Z811⟩,⟨(R u71 Z1171 71),Z2834,(R Z4043 u27 27),(R u71 Z1171 71)⟩,⟨Z1563,Z3427,Z4144,Z1563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1585,Z3439,Z4152⟩,⟨Z493,(R u37 Z1913 37),Z3861,Z493⟩,⟨(R u65 Z849 65),(R u62 Z2341 62),Z3966,(R u65 Z849 65)⟩,⟨Z1184,(R u128 Z2894 128),Z4050,Z1184⟩⟩,⟨⟨Z141,(R u128 Z1642 128),Z3564,Z141⟩,⟨(R Z597 u92 92),Z2050,Z3899,(R Z597 u92 92)⟩,⟨Z895,Z2408,Z3987,Z895⟩,⟨Z1224,(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62),Z4072,Z1224⟩⟩,⟨⟨(R u7 Z315 7),Z1799,Z3645,(R u7 Z315 7)⟩,⟨Z704,Z2214,Z3923,Z704⟩,⟨Z1000,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z4010,Z1000⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R u128 Z3309 128),Z4109,(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u1 Z398 1),Z1869,Z3756,(R u1 Z398 1)⟩,⟨Z768,Z2263,Z3945,Z768⟩,⟨Z1076,(R Z2696 u114 114),(R Z4030 u56 56),Z1076⟩,⟨Z1534,Z3353,Z4130,Z1534⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1594,Z3458,(R Z4162 u56 56)⟩,⟨Z538,(R u37 (R u7 Z1962 7) 37),Z3868,Z538⟩,⟨Z866,(R u62 Z2346 62),Z3972,Z866⟩,⟨Z1196,(R u59 (R u57 Z3001 57) 59),Z4056,Z1196⟩⟩,⟨⟨Z161,(R u50 Z1724 50),Z3570,Z161⟩,⟨(R Z621 u5 5),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3903,(R Z621 u5 5)⟩,⟨Z945,Z2435,Z3991,Z945⟩,⟨Z1229,(R (R Z3235 u61 61) u64 64),Z4078,Z1229⟩⟩,⟨⟨(R u71 Z332 71),Z1818,Z3656,(R u71 Z332 71)⟩,⟨(R u7 Z716 7),(R (R Z2222 u105 105) u123 123),Z3929,(R u7 Z716 7)⟩,⟨(R Z1020 u92 92),Z2630,Z4016,(R Z1020 u92 92)⟩,⟨(R (R Z1393 u89 89) u123 123),(R u128 (R Z3316 u126 126) 128),Z4114,(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨Z444,(R u37 Z1885 37),Z3762,Z444⟩,⟨Z775,Z2269,Z3952,Z775⟩,⟨Z1127,(R u62 (R u50 Z2758 50) 62),(R Z4035 u27 27),Z1127⟩,⟨(R Z1548 u126 126),Z3382,Z4135,(R Z1548 u126 126)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1606,Z3515,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z567 u28 28),(R u101 (R u71 Z1988 71) 101),Z3876,(R Z567 u28 28)⟩,⟨(R u50 Z877 50),Z2362,Z3977,(R u50 Z877 50)⟩,⟨Z1210,(R u59 (R u57 Z3013 57) 59),(R Z4061 u56 56),Z1210⟩⟩,⟨⟨Z186,(R u50 Z1732 50),Z3613,Z186⟩,⟨Z652,(R (R Z2164 u105 105) u122 122),Z3908,Z652⟩,⟨Z964,(R (R Z2461 u44 44) u64 64),Z3996,Z964⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R u128 Z3295 128),Z4093,(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1844 u44 44) u52 52),Z3670,(R u7 Z340 7)⟩,⟨(R u71 Z739 71),Z2253,Z3933,(R u71 Z739 71)⟩,⟨Z1032,Z2680,Z4020,Z1032⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z3323,Z4118,(R (R (R Z1472 u25 25) u30 30) u61 61)⟩⟩,⟨⟨Z454,(R u101 Z1892 101),Z3780,Z454⟩,⟨Z790,(R u101 Z2304 101),Z3957,Z790⟩,⟨(R u7 Z1143 7),(R u62 Z2773 62),(R Z4040 u27 27),(R u7 Z1143 7)⟩,⟨Z1556,Z3390,Z4140,Z1556⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1630 u30 30) u64 64),Z3547,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z572 u28 28) u44 44),Z2011,Z3880,(R (R Z572 u28 28) u44 44)⟩,⟨(R u50 Z882 50),Z2382,(R Z3982 u27 27),(R u50 Z882 50)⟩,⟨Z1220,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4068,Z1220⟩⟩,⟨⟨(R Z269 u5 5),(R (R (R Z1763 u66 66) u97 97) u114 114),Z3618,(R Z269 u5 5)⟩,⟨Z679,(R (R Z2168 u105 105) u122 122),Z3919,Z679⟩,⟨(R (R Z994 u28 28) u52 52),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z4002,(R (R Z994 u28 28) u52 52)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R u128 Z3299 128),Z4104,(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),Z1853,Z3712,(R u71 Z366 71)⟩,⟨(R u71 Z749 71),Z2258,Z3940,(R u71 Z749 71)⟩,⟨Z1058,Z2690,Z4025,Z1058⟩,⟨(R (R Z1498 u89 89) u125 125),Z3333,(R Z4124 u56 56),(R (R Z1498 u89 89) u125 125)⟩⟩,⟨⟨Z479,(R u37 Z1907 37),Z3854,Z479⟩,⟨(R u1 Z817 1),Z2330,Z3962,(R u1 Z817 1)⟩,⟨(R u71 Z1172 71),Z2837,(R Z4045 u27 27),(R u71 Z1172 71)⟩,⟨(R Z1579 u27 27),Z3433,Z4146,(R Z1579 u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2274727 ok2274727)
