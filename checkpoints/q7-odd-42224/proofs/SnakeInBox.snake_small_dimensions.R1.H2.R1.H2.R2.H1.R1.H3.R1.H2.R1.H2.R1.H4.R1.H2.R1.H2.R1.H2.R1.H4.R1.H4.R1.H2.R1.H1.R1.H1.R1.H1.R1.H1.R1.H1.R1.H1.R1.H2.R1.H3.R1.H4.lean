import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s1724098 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 40136939708425) (lf 3326223) (lf 9518817198302440767492)) (node (lf 117108525670547) (lf 1843401) (lf 123155772080156) (lf 117108525670547)) (node (lf 11611185285) (lf 486445941139456068) (lf 139652204838996) (lf 11611185285)) (node (lf 102266595197074) (lf 1007699) (lf 102266595197074) (lf 102266595197074))) (node (node (lf 581639) (lf 1794243) (lf 3211601) (lf 581639)) (node (lf 10404369013426501148690) (lf 68725987057693) (lf 647222) (lf 10404369013426501148690)) (node (lf 96768164659336) (lf 130857387704486) (lf 96768164659336) (lf 96768164659336)) (node (lf 139100905906333) (lf 2056315) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 1302673) (lf 1695943) (lf 12483354682) (lf 1302673)) (node (lf 6375596055) (lf 1826911) (lf 125356808634426) (lf 6375596055)) (node (lf 8707709976289488486540) (lf 16980484331) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 140200551866543) (lf 2072701) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 11879587985) (lf 14698586323) (lf 548888) (lf 11879587985)) (node (lf 53330676293657) (lf 15101321425) (lf 15033172035) (lf 53330676293657)) (node (lf 35737416622125) (lf 13503516619794991923246) (lf 35737416622125) (lf 35737416622125)) (node (lf 1613893) (lf 140204511707326) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1204359) (lf 57729796874249) (lf 3277089) (lf 1204359)) (node (lf 30238650343447) (lf 6376087579) (lf 11543167020) (lf 30238650343447)) (node (lf 56628540137507) (lf 129757741859012) (lf 139653010145376) (lf 56628540137507)) (node (lf 1531963) (lf 2056419) (lf 1531963) (lf 1531963))) (node (node (lf 40133852209157) (lf 6241755205) (lf 3342687) (lf 40133852209157)) (node (lf 120409073885339) (lf 123709890977949) (lf 15301640246) (lf 120409073885339)) (node (lf 102815948431523) (lf 7449976939) (lf 102815948431523) (lf 102815948431523)) (node (lf 35738356244527) (lf 8389615675) (lf 35738356244527) (lf 35738356244527))) (node (node (lf 1695919) (lf 53331750363153) (lf 1695879) (lf 1695919)) (node (lf 12819112095) (lf 6510338079) (lf 1597504) (lf 12819112095)) (node (lf 7449485359) (lf 16980484325) (lf 7449485359) (lf 7449485359)) (node (lf 35738356162593) (lf 139105000063196) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 1543675923) (lf 50583239802948) (lf 14227767320) (lf 1543675923)) (node (lf 123705863938193) (lf 6913040483) (lf 116561655005256) (lf 123705863938193)) (node (lf 1450159) (lf 17114718439) (lf 1450159) (lf 1450159)) (node (lf 55531042021381) (lf 3227907) (lf 55531042021381) (lf 55531042021381)))) (node (node (node (lf 873787397950718084) (lf 468418346611163144) (lf 3309873) (lf 873787397950718084)) (node (lf 3691241495) (lf 1810525) (lf 123156845821996) (lf 3691241495)) (node (lf 15503515811) (lf 1892455) (lf 15503515811) (lf 15503515811)) (node (lf 9224227824150620029098) (lf 1859763) (lf 9224227824150620029098) (lf 9224227824150620029098))) (node (node (lf 9731907717) (lf 14832738501) (lf 3252619) (lf 9731907717)) (node (lf 8117414157133615939732) (lf 139103322218709) (lf 12482773050) (lf 8117414157133615939732)) (node (lf 1417261) (lf 1941613) (lf 1417261) (lf 1417261)) (node (lf 35738356211743) (lf 16980599019) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 2214731785) (lf 15101206733) (lf 15033491552) (lf 2214731785)) (node (lf 14966841503) (lf 140202833862875) (lf 14227767360) (lf 14966841503)) (node (lf 16040468655) (lf 16980484269) (lf 16040468655) (lf 16040468655)) (node (lf 4362469408) (lf 139104060407996) (lf 4362469408) (lf 4362469408))) (node (node (lf 1677893651) (lf 14832804037) (lf 16912449560) (lf 1677893651)) (node (lf 15235063971) (lf 6913024035) (lf 14228774996) (lf 15235063971)) (node (lf 1450129) (lf 16040960209) (lf 1450129) (lf 1450129)) (node (lf 117111747289221) (lf 3178761) (lf 117111747289221) (lf 117111747289221)))) (node (node (node (lf 7231862348606289805445) (lf 936859236700815496) (lf 3195211) (lf 7231862348606289805445)) (node (lf 13745371906056) (lf 53332555767885) (lf 524342) (lf 13745371906056)) (node (lf 1450151) (lf 4353927054535982596166) (lf 1450151) (lf 1450151)) (node (lf 9224227823600260169882) (lf 8523800631) (lf 9224227823600260169882) (lf 9224227823600260169882))) (node (node (lf 112710479126669) (lf 647239) (lf 1105944) (lf 112710479126669)) (node (lf 1302559) (lf 139103053717709) (lf 12482895930) (lf 1302559)) (node (lf 486415151055273996) (lf 68726792429645) (lf 486415151055273996) (lf 486415151055273996)) (node (lf 34638576148527) (lf 17114816731) (lf 34638576148527) (lf 34638576148527))) (node (node (lf 5436219409) (lf 8265082710607389065360) (lf 11543085080) (lf 5436219409)) (node (lf 35736342732825) (lf 1843297) (lf 16912449600) (lf 35736342732825)) (node (lf 12819226791) (lf 139104127393965) (lf 12819226791) (lf 12819226791)) (node (lf 1614019) (lf 572024230804963390) (lf 1614019) (lf 1614019))) (node (node (lf 1677893637) (lf 64876689539094) (lf 102265050841116) (lf 1677893637)) (node (lf 6778363941) (lf 15772475619) (lf 123159530176596) (lf 6778363941)) (node (lf 417811) (lf 15973613744) (lf 417811) (lf 417811)) (node (lf 6912811079) (lf 3211535) (lf 6912811079) (lf 6912811079))))) (node (node (node (node (lf 1106053) (lf 44535120453641) (lf 3211543) (lf 1106053)) (node (lf 117108525670533) (lf 15034122440) (lf 126454307012636) (lf 117108525670533)) (node (lf 15369347237) (lf 486445941139456036) (lf 125359358771296) (lf 15369347237)) (node (lf 531458844581576742) (lf 811091) (lf 531458844581576742) (lf 531458844581576742))) (node (node (lf 1368199) (lf 1925339) (lf 3211615) (lf 1368199)) (node (lf 102815008792731) (lf 68725718556749) (lf 1695798) (lf 102815008792731)) (node (lf 32438613270563) (lf 127008761233574) (lf 32438613270563) (lf 32438613270563)) (node (lf 103916332482716) (lf 8523849851) (lf 103916332482716) (lf 103916332482716))) (node (node (lf 1433745) (lf 1827023) (lf 524295) (lf 1433745)) (node (lf 6375858207) (lf 6510338139) (lf 138550948364346) (lf 6375858207)) (node (lf 8707709974640019669132) (lf 15906726061) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 140200551866527) (lf 8389607532) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 14027202705) (lf 14295916691) (lf 1597464) (lf 14027202705)) (node (lf 53330676293649) (lf 15101305041) (lf 15033983072) (lf 53330676293649)) (node (lf 35737416605713) (lf 13503584176538449985582) (lf 35737416605713) (lf 35737416605713)) (node (lf 55531042054213) (lf 140204511576254) (lf 55531042054213) (lf 55531042054213)))) (node (node (node (lf 1335431) (lf 468418346611163204) (lf 3309863) (lf 1335431)) (node (lf 2080579607) (lf 14967087323) (lf 11543248940) (lf 2080579607)) (node (lf 56628540203047) (lf 129757741858980) (lf 139653278580836) (lf 56628540203047)) (node (lf 549473243359494170) (lf 2056403) (lf 549473243359494170) (lf 549473243359494170))) (node (node (lf 40133852274697) (lf 7315628109) (lf 3285391) (lf 40133852274697)) (node (lf 1286173) (lf 139103053766869) (lf 15435874358) (lf 1286173)) (node (lf 129205167038635) (lf 16040960235) (lf 129205167038635) (lf 129205167038635)) (node (lf 35738356244511) (lf 8523833403) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 927837191354318982) (lf 12396576851988690042896) (lf 14227767303) (lf 927837191354318982)) (node (lf 14966595743) (lf 8523604059) (lf 13422362688) (lf 14966595743)) (node (lf 4228243495) (lf 15906676941) (lf 4228243495) (lf 4228243495)) (node (lf 35738289045536) (lf 139105000063164) (lf 35738289045536) (lf 35738289045536))) (node (node (lf 10134659219) (lf 50583239802900) (lf 15033171992) (lf 10134659219)) (node (lf 123156108132496) (lf 7181475939) (lf 123158724870216) (lf 123156108132496)) (node (lf 11879686289) (lf 17114718383) (lf 11879686289) (lf 11879686289)) (node (lf 97926681079912863791333380) (lf 3252619) (lf 97926681079912863791333380) (lf 97926681079912863791333380)))) (node (node (node (lf 872488965) (lf 468418346611146760) (lf 3277119) (lf 872488965)) (node (lf 84022336846697872777953286) (lf 68725987057755) (lf 126455380754476) (lf 84022336846697872777953286)) (node (lf 15503581351) (lf 57731273252903) (lf 15503581351) (lf 15503581351)) (node (lf 9224227824150620029082) (lf 1728691) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 13490069641) (lf 15906480325) (lf 3187075) (lf 13490069641)) (node (lf 8117414157133615939724) (lf 139103322218701) (lf 12482797626) (lf 8117414157133615939724)) (node (lf 26941055131661) (lf 68726792478821) (lf 26941055131661) (lf 26941055131661)) (node (lf 69823350956087) (lf 16980599003) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 3288473609) (lf 15101206729) (lf 17046683655) (lf 3288473609)) (node (lf 1318945) (lf 140202833862815) (lf 15033172032) (lf 1318945)) (node (lf 11745452199) (lf 15906480301) (lf 11745452199) (lf 11745452199)) (node (lf 565315) (lf 2089087) (lf 565315) (lf 565315))) (node (node (lf 5704425491) (lf 990909030104334484) (lf 17046683672) (lf 5704425491)) (node (lf 11476983971) (lf 15504023779) (lf 15033172047) (lf 11476983971)) (node (lf 450611) (lf 16040960177) (lf 450611) (lf 450611)) (node (lf 125908377182341) (lf 3293449) (lf 125908377182341) (lf 125908377182341)))) (node (node (node (lf 73735) (lf 12175328519692063703106) (lf 3244363) (lf 73735)) (node (lf 17593863946248) (lf 68725987057749) (lf 548918) (lf 17593863946248)) (node (lf 1450149) (lf 4353927054535982596134) (lf 1450149) (lf 1450149)) (node (lf 103916399599773) (lf 974951) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 95118293049477) (lf 778319) (lf 442375) (lf 95118293049477)) (node (lf 2214846491) (lf 121510330736797) (lf 13893058618) (lf 2214846491)) (node (lf 130303739076749) (lf 68726792429613) (lf 130303739076749) (lf 130303739076749)) (node (lf 34638576148511) (lf 17114816699) (lf 34638576148511) (lf 34638576148511))) (node (node (lf 10805715085) (lf 696403) (lf 442392) (lf 10805715085)) (node (lf 53328528777241) (lf 53332690051105) (lf 17046683712) (lf 53328528777241)) (node (lf 16040452263) (lf 9298226494919463764140) (lf 16040452263) (lf 16040452263)) (node (lf 1630403) (lf 140204578693311) (lf 1630403) (lf 1630403))) (node (node (lf 5704458261) (lf 64877494845462) (lf 10469507100) (lf 5704458261)) (node (lf 6778298373) (lf 15504007331) (lf 125358553464916) (lf 6778298373)) (node (lf 3959873587) (lf 15839396016) (lf 3959873587) (lf 3959873587)) (node (lf 927851487757353094) (lf 3244303) (lf 927851487757353094) (lf 927851487757353094))))) (node (node (node (node (lf 1335429) (lf 44535120437257) (lf 3195163) (lf 1335429)) (node (lf 30238247673875) (lf 1794139) (lf 138548935098396) (lf 30238247673875)) (node (lf 15369281669) (lf 468429893160960036) (lf 126458870415456) (lf 15369281669)) (node (lf 531458844581576726) (lf 679987) (lf 531458844581576726) (lf 531458844581576726))) (node (node (lf 1630343) (lf 1053962173398220994) (lf 3244383) (lf 1630343)) (node (lf 120407194837147) (lf 68725718556701) (lf 14227767350) (lf 120407194837147)) (node (lf 10994736881380318601250) (lf 130857387475110) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1564735) (lf 8389615723) (lf 1564735) (lf 1564735))) (node (node (lf 1302663) (lf 1958095) (lf 1105984) (lf 1302663)) (node (lf 10805829787) (lf 69825498701915) (lf 139650460008506) (lf 10805829787)) (node (lf 8707709976289488437388) (lf 139104127639781) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 105015844126878) (lf 8389607516) (lf 105015844126878) (lf 105015844126878))) (node (node (lf 7674638256168252833928) (lf 14698569875) (lf 13422362648) (lf 7674638256168252833928)) (node (lf 87046201075363972919820304) (lf 1013431976714698912) (lf 17046683715) (lf 87046201075363972919820304)) (node (lf 1369121227842879504) (lf 16040943847) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 46734143692805) (lf 140203706269886) (lf 46734143692805) (lf 46734143692805)))) (node (node (node (lf 1597587) (lf 360328107062231048) (lf 3195179) (lf 1597587)) (node (lf 3691192343) (lf 16846135515) (lf 109962706092076) (lf 3691192343)) (node (lf 10846928735012479320070) (lf 125909249589412) (lf 139653412798566) (lf 10846928735012479320070)) (node (lf 105015911211163) (lf 2056371) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 9739988966106397196292) (lf 14027432133) (lf 3309935) (lf 9739988966106397196292)) (node (lf 144131132739452940) (lf 121510733455517) (lf 16912449590) (lf 144131132739452940)) (node (lf 1053937981860438178) (lf 16040943787) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 69823350956091) (lf 8255266875) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 1187857) (lf 12396644407632502292496) (lf 14228185172) (lf 1187857)) (node (lf 12819095707) (lf 8523603999) (lf 647232) (lf 12819095707)) (node (lf 7449468967) (lf 15906676909) (lf 7449468967) (lf 7449468967)) (node (lf 4362584112) (lf 139104999932092) (lf 4362584112) (lf 4362584112))) (node (node (lf 7748434236364146507923) (lf 46734747664404) (lf 15301640216) (lf 7748434236364146507923)) (node (lf 2886000675) (lf 6778806307) (lf 139651399532616) (lf 2886000675)) (node (lf 1450157) (lf 140203773485287) (lf 1450157) (lf 1450157)) (node (lf 125907840344261) (lf 3326211) (lf 125907840344261) (lf 125907840344261)))) (node (node (node (lf 4630585349) (lf 14027399367) (lf 3350935) (lf 4630585349)) (node (lf 144128933447761928) (lf 53332555816989) (lf 139649520484396) (lf 144128933447761928)) (node (lf 1035923583015338118) (lf 61029808365607) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9224227824150619963546) (lf 137454121795762) (lf 9224227824150619963546) (lf 9224227824150619963546))) (node (node (lf 9887797112474236461060) (lf 15906611405) (lf 3219847) (lf 9887797112474236461060)) (node (lf 8117414155484147122316) (lf 123709890863261) (lf 13087752250) (lf 8117414155484147122316)) (node (lf 486415151055323172) (lf 59930565189677) (lf 486415151055323172) (lf 486415151055323172)) (node (lf 69823350956079) (lf 16980598971) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 5435957257) (lf 14027399313) (lf 17046757502) (lf 5435957257)) (node (lf 35736342749209) (lf 140202699612319) (lf 15301640256) (lf 35736342749209)) (node (lf 12819226795) (lf 139104127590605) (lf 12819226795) (lf 12819226795)) (node (lf 680003) (lf 572024230805094494) (lf 680003) (lf 680003))) (node (node (lf 1946361877) (lf 64877494943814) (lf 94568469331996) (lf 1946361877)) (node (lf 8338730055520019054755) (lf 15772459235) (lf 17046683727) (lf 8338730055520019054755)) (node (lf 483379) (lf 15973843152) (lf 483379) (lf 483379)) (node (lf 7822338331541218279556) (lf 3178765) (lf 7822338331541218279556) (lf 7822338331541218279556)))) (node (node (node (lf 188423) (lf 1794253) (lf 3342667) (lf 188423)) (node (lf 17593863929864) (lf 53332555767837) (lf 1597494) (lf 17593863929864)) (node (lf 1351817) (lf 4353900032388126785574) (lf 1351817) (lf 1351817)) (node (lf 139100906021037) (lf 7986798647) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 112711552966797) (lf 909391) (lf 1105974) (lf 112711552966797)) (node (lf 4228128799) (lf 139103053717661) (lf 116560715481146) (lf 4228128799)) (node (lf 6936768500368374268044) (lf 68726792233005) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 69823216705591) (lf 16846250171) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 14026940557) (lf 6107603027) (lf 12482723864) (lf 14026940557)) (node (lf 53330676293661) (lf 53332622934048) (lf 14227767363) (lf 53330676293661)) (node (lf 16040583343) (lf 1957999) (lf 16040583343) (lf 16040583343)) (node (lf 1728707) (lf 140203773386943) (lf 1728707) (lf 1728707))) (node (node (lf 5704491029) (lf 1843413) (lf 109961632350236) (lf 5704491029)) (node (lf 11611185315) (lf 15772442787) (lf 126458065109076) (lf 11611185315)) (node (lf 12550824099) (lf 974931) (lf 12550824099) (lf 12550824099)) (node (lf 1035941177349128326) (lf 3260687) (lf 1035941177349128326) (lf 1035941177349128326))))) (node (node (node (node (lf 1597573) (lf 57729259970569) (lf 3244315) (lf 1597573)) (node (lf 1677910035) (lf 6376104027) (lf 139648446742556) (lf 1677910035)) (node (lf 1368103) (lf 486444291670442020) (lf 138553498501216) (lf 1368103)) (node (lf 531454995955236886) (lf 549504032302579762) (lf 531454995955236886) (lf 531454995955236886))) (node (node (lf 1122313) (lf 6241787981) (lf 3318163) (lf 1122313)) (node (lf 102814874558611) (lf 139103322218715) (lf 15033172022) (lf 102814874558611)) (node (lf 102816082665643) (lf 57731273498697) (lf 102816082665643) (lf 102816082665643)) (node (lf 35738356244535) (lf 8389615707) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 1695903) (lf 1712209) (lf 1597575) (lf 1695903)) (node (lf 10805829783) (lf 8523620447) (lf 548928) (lf 10805829783)) (node (lf 3288719399) (lf 139104127639725) (lf 3288719399) (lf 3288719399)) (node (lf 139650795946142) (lf 8389492828) (lf 139650795946142) (lf 139650795946142))) (node (node (lf 1204243) (lf 1744981) (lf 647192) (lf 1204243)) (node (lf 123705863954589) (lf 1859683) (lf 17047249022) (lf 123705863954589)) (node (lf 11879702701) (lf 17114718443) (lf 11879702701) (lf 11879702701)) (node (lf 55531042086981) (lf 3195139) (lf 55531042086981) (lf 55531042086981)))) (node (node (node (lf 1597603) (lf 468414498119122952) (lf 3178801) (lf 1597603)) (node (lf 3691175955) (lf 9224371956933029675162) (lf 116559775957036) (lf 3691175955)) (node (lf 10847144912193109417990) (lf 129757741613220) (lf 139654889193596) (lf 10847144912193109417990)) (node (lf 7010609527555859234970) (lf 1859795) (lf 7010609527555859234970) (lf 7010609527555859234970))) (node (node (lf 9740205138888510980100) (lf 15906513101) (lf 3342703) (lf 9740205138888510980100)) (node (lf 6936696433977169445004) (lf 139103053766813) (lf 17046683702) (lf 6936696433977169445004)) (node (lf 1053944579064422562) (lf 9224444023324234498218) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 35738356211759) (lf 17114833147) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 1140957193) (lf 14027432137) (lf 15033171975) (lf 1140957193)) (node (lf 14966579355) (lf 105785658228184424664121374) (lf 1695808) (lf 14966579355)) (node (lf 12819243183) (lf 16980484301) (lf 12819243183) (lf 12819243183)) (node (lf 4362584096) (lf 1139548160517701820) (lf 4362584096) (lf 4362584096))) (node (node (lf 1220629) (lf 50583239688212) (lf 15435874328) (lf 1220629)) (node (lf 3615787041520735256611) (lf 7181492323) (lf 14227767375) (lf 3615787041520735256611)) (node (lf 11879686289) (lf 9372022478413690945710) (lf 11879686289) (lf 11879686289)) (node (lf 125908377247941) (lf 3350935) (lf 125908377247941) (lf 125908377247941)))) (node (node (node (lf 13221798021) (lf 14027399365) (lf 3342661) (lf 13221798021)) (node (lf 17593863946260) (lf 68725718605909) (lf 12482723894) (lf 17593863946260)) (node (lf 1368229) (lf 56631493189671) (lf 1368229) (lf 1368229)) (node (lf 9224218816401005428890) (lf 1040503) (lf 9224218816401005428890) (lf 9224218816401005428890))) (node (node (lf 95118293082253) (lf 663631) (lf 196615) (lf 95118293082253)) (node (lf 8117414157133615890572) (lf 139103322218653) (lf 109963645616186) (lf 8117414157133615890572)) (node (lf 486415151055323148) (lf 68726792478765) (lf 486415151055323148) (lf 486415151055323148)) (node (lf 69823350956063) (lf 17114816747) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 3288604689) (lf 15101206673) (lf 10469212184) (lf 3288604689)) (node (lf 53330676293663) (lf 1008928926708908190) (lf 15435874368) (lf 53330676293663)) (node (lf 16040452267) (lf 130307497500845) (lf 16040452267) (lf 16040452267)) (node (lf 811075) (lf 572024230805094462) (lf 811075) (lf 811075))) (node (node (lf 46731190542357) (lf 64877494943766) (lf 10469425180) (lf 46731190542357)) (node (lf 6778298403) (lf 15369789603) (lf 17047347326) (lf 6778298403)) (node (lf 417827) (lf 15973843120) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 3162383) (lf 8412634141899923931268) (lf 8412634141899923931268)))) (node (node (node (lf 319495) (lf 1925325) (lf 3178833) (lf 319495)) (node (lf 10404368998033204142098) (lf 68725987057741) (lf 13422362678) (lf 10404368998033204142098)) (node (lf 1450121) (lf 130857387704518) (lf 1450121) (lf 1450121)) (node (lf 139100906021021) (lf 974903) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 9961593105864873607174) (lf 1712335) (lf 12482723847) (lf 9961593105864873607174)) (node (lf 4228112407) (lf 139103053652125) (lf 123157785346106) (lf 4228112407)) (node (lf 8707655931444491223180) (lf 15906726117) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 96114251522628260181950494) (lf 16846119099) (lf 96114251522628260181950494) (lf 96114251522628260181950494))) (node (node (lf 14026940553) (lf 745555) (lf 524312) (lf 14026940553)) (node (lf 35736342700049) (lf 53332622835744) (lf 14228676692) (lf 35736342700049)) (node (lf 1450033) (lf 69826438324327) (lf 1450033) (lf 1450033)) (node (lf 1859779) (lf 140204511707358) (lf 1859779) (lf 1859779))) (node (node (lf 5704425477) (lf 1745097) (lf 116558702215196) (lf 5704425477)) (node (lf 15369281699) (lf 8634112179769926238370) (lf 138552693194836) (lf 15369281699)) (node (lf 12550824083) (lf 1007715) (lf 12550824083) (lf 12550824083)) (node (lf 1646665) (lf 3293455) (lf 1646665) (lf 1646665))))))
set_option maxRecDepth 524288 in
private def p1724098 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc2c08181a3056e0f240a9839708ba125c2d7c08d0b5d138e2e284e3068e16e22e3c3b3079917161e583d1076216e22e1c281096d16e625d82ab0b71170606d8096846308c41874345897617041d983b1068a110415983d08b830f341e582a7068916fe2d683de868b12ec1a28355088116f617983228b7715e42c145b9857211022dbc497075212b206bc1b101ae073a2dac07b0b011616070858482b705640ad83e08b6701e404e8015802a09b20c9c17f014e064a0b4c17102d116c60fc83188b5f05cc0d981848a3f022c043851e8b5b0d7418c45ab872e0b1c1ea45a985360f122d2c1bd0ab906e60dd81b906dd062e27985a4817706ac0e780bb0315169e1b383b707bd106e20d82ed07d5169622784e10a5d15a62b4843a89e3052c0c340c589e203122d1c0dd039d077e0ee81df072908de11b823b05bd08a6135822904d90a1e06a80c1012d097612e828704d5168611e823b07a9166e0f1859a8b3f0b6414140c5800e03122a7c4cf0a9d16760d681ce8b37096c2b5458386920f222bfc3ab035a0f622bec0e101b212022afc4a3001e001c006841480ef01dc14e826a8abb0eac1ec454983c615221ecc39707b10b6e046825b080e0b6c1354441800e11022abc1730ae5153e007800d000e0ffa273c3e30582101a271c4bb09ce138a28cc1a106a20f42273c3cd07a20ec41d98359000d138e1e683d107620ecc1ac8441801e003422040c5801e031226fc2e7070d13262b98407093b069416083e286db0db418f4463833600dc09e445189c213cc227851e889b095c1bd440183361002214c3ef085106460948191001d11261df828e844305fc0be822082f305dc0bc83ea888f00c4032443582fa065a1c9c39304e510ce0b98184884f13c4094812b000e031600683fa808b01140624407873e101a008c4510021106621c8418882b10f420a43ff888a0ffa1fdc44d09bd090622a83fa844b112411241db8482076a0fdc24103f508962238224801f003c1124007800e0892006c00d0449004627180108833118c0084415893a00421ffc4c900210fee27380108443088400841dd83ba00420ecc1d90021077e0ef801080031054000403f884e00fa1f9c42707e50fde21a841887cf10d41f343ed88660fb201fc3ff007d0fb61fb803e86df0fec01f400187da00021b1c01d0af90d860eb8582818b011c062402f803600ba196c1df0a3104360bd8556803f007c0864093803a024a087c01f021d0bfe11e8362849708dc12541eb83a607aa167c23d06c1096611d82ce805b006c016424d846e093211fc245065907d60ec81f4822b08fc12c4023804604520fbc1d903ed0b5e0ef82fe83fb090c16b41db83b607f20fdc1db03f5055e122836e825b055c096453b8afe0f12203c25b011a09da1c6c38d007d100e000855d08050fa615283c487cf0f9c000406180c214ea0b7c16f0a9d06461de8190813f01fc04f800107d2101a146c28d05160f8a215c36707c10b361de832b07c10b2e16682cb0a5d0ff60838182871b10ac1fe419586d2157c2c3418f832a0e340c7459986d20de22c4c1070b11165e1d183c48b2b008c01283248b2703e42364591848a08fc1bc458f84b609e22c6c2f30b0d0cb617982f506dd04b6196812c8b1703f4094813c84bf097c16182748b1306940c1458786d20c7a20ec39f095d0a8615083c48437107410d458580f60272108c2490421160e17782f10861160614d826a8aff0e04135457d8112021428f430183c60c022bdc1f906390fe61fc803e8af30ebc23983b5098a12bc26d857782f615d60d38573811a0e7c0c24571845a0dea20dc41b0435152e06c81ce86030ba41804153875e139c27b854b069e054a16dc2db012d13b603d81ed81c2025a0a9c3af03da0ebc26d81530a1613b4284847301c2025c04684ae89db0a04276856f83c614da0a9c3af02a607b603d847282a70ebc27384f70a960e24184815303da13b22b6c30903c209ba0a9c537071207840f181528ad701ec13641538612142a097c03d028903ce0a980f3025d14661c482f50a320f222b4c01d003e061a209c30306fe0f0a0dfc03f037e0ff421584128acf04140f9830c8acb0d9c1a083748ac706cc0e6416982d2012a2b0c33f05ea0c222afc38907c115061d785408abb10d41f3455b87460f0a2acc25b04ed015610780550415155e1cc81bd0309106620c821a8aab05ec0d3818a8aa707040e1804a8aa306f426d45478252065a1ecc2c707b103160628193032e03242a3454f82ce012a2a6c19f0799152e1d883b30449152617483048a8f0554025454586920c2a2a1c16d06a20dea2a0c36907c114fe1d783c88a7b0e8c19d83c28a77053c064804a8a730d441e5453784b609b229ac1030241101621a84048a6705b4245440d886a103226fc4df002112d622684f10095110625a8441002114c61d783de862b0c541eb452f807e086c1fc8435083114b615e83cc8a570b1c16e452984c20e521f8c37105c900be01f802f07ee10cc1f84401806e05121f7c03f07de1002293c2a105b914961a6830a8a4705cc0c1452181c2073a28fc001007e0f9c21a83f887d700041f4c3eb07d114760b9808d0309146e12d826a8a330a9c15982248a2f010402181c48863000410d83e90862106a28ac3a90785144e12b817106f1144607480e70095) (ReplayFast.packedGroup 6 0x7a4136437d833e0ed41e6854707960abc1a080c4825705fc053812b0019059601f841102c90dd61d184df09c50d5e2e983cc80b3015c02c435582ea0e1a1a3c0bf04ed016602c82de833b067429c420f857e1732010c48303f211f200ec01d0042163a067c33b0825032e06780cb015d00b6107805500590cbe15c830d800e003c186430f8776064a186c00d083101de03b82fd873e116a122c3af07c1018e1ba806306ed090e0d2835d05820f920f9c4490abd03ae15782bf0abd031e05880b5018e016c07541ef801a001c007801083b307cc0f78225001a003c0ec422785720d5429f41c783de0d5c187414586d6012a0a1c3cd068e0abc0624077865e0df403d80770b02071c0a1407780ee071c197837d028715ac0f0837d03f60bf41cd85c90486091417985bd022e0c3203bc22705b20644197837d00ee01ec135829105060e6c0a1814504860ebc1e6819f06d21504147859502d207142cc8159042a0c921c8c505073a129a0e3c281038d0cbe113832d873e1292190c3690641089e113839f0931089e0c8827f03f6089c1cd824307ea065217ec39f093d09161cf84a881e309c4187830901e20e4417a800d044a001c0ef4243873e12aa116c39f073612aa113c27d038f0e7c2534191872e1072023c10305e61492002c047000906060238180831f011c2b34169808e05a2003c047000d0036023800c801f011c007417d808e154a0b7c04702dd057e023832c8097011c025415d808e14420a2c39f08ed050e1cf84ac8277067c09d4141895a129415e847682530b7411382de819b07e413a40a382020512024c10907cd011e2678049008e090c12285910146057c25181c50ac6033207ec3f702c2058c1fc40cd87ca13da059c173036615ca051c4cf0b22057c251856309ee0eec25c4061850207ea002c0050336002c09480cd02fa050403080fd02ba050c05180b2828304a40a0417d800a066c0058129019a063c051816f02830d4c0a040058336002c002822d0252033400784350146177c0058005045a0d0c00740b3846a02ca034c07f00e6100c03440cd80160014116819b007a03340c8415d801605bc2c5413b876a14b207ac39f08650336094800b000a08b40cd817d007a00dc007855305fa10d41de80cd038e03d40ae813b065d177e0b781408a8f0f2c11a83cc845b066c05483bf0442151a10bc30f06f608b410b81148bbb0de411783768bb70cc42ad45d9869e157a0a2c03b0289175e01f842c88570edc21543d987460f6221ac3bd08690cfe19f830a827b0aec156855e824f049c09e45d5855e0f322e9c3cb087e0abc1a0855e8a17142c0d984a88a3f06940d383e30776005a28dc0a901690a7614e807d0a3511260548448897715e415583c882a30d2c0a84211805608420edc3bb076e0ee40ed44418536165a0fbc23b03ed0b0e11d82c286db007428f401580fe0052165c23b0595055e1cd8156832305f40c8412f86a604ba022c04100890be617c836c83b712ec2204025804a076a2e6c4f7000e17322b6c2910ad906e6152826a832f0fac0dc412b8256065a19ac33505fd17460d384328b9f02342e045cd89ee003c006824084f30ba4193830282af055c13c41fb804a07ea2a4c3270a91172e0cd80a7016915ee19382e90af5171e1ce85b08b8703440fe45678ace07cc2e182f505760ab400345c38ace020c1c7827280d7098c03582728b7f037414e82dc8b730a441e644bd86d60f8225cc24504860f7a259c0790052027220dc2d107720f8a1bfc07d00ea11a2150c3a3054105560fc8397058e0c641bf83d481eb05540ac80f48303003c0068007044a06040ef42c5874a0ccc1e14295852a0b1416e42eb85d6106a18dc149028e0c6a21fc2bf069e0f3a097c16d025d0a3e1b483df01a20f82052c0a5051d005e25885b9097212cc21f80170986125c2df84bd00a6103c290845c881f06bc0d883ef07da103c2e18293053e086c0b285c5874a0cdc1e145c387da103c1e283c7074a0e9c297833d02c916fe22e83830b7312fc2e184bd08ba125c25c839f011a096c03d8433002a06bc0d8858f012e15ac06f8201005d12f625e845d092e0266046807b013112f625e85b904fa12fa2dcc45d092e12c4070808d013516d60fc827a8a77108c12c4385870a09e21ccc1b30732148a271c39906460b26083852281c707340e880d7035e038c29742c385920b0c29744c1858216fa25bc35d0b5511e603a80d901390fd607081a5039d0e0e07081d086e701ec29d4345852209aa130c1b5036e14ba049c25b0b6901a6034809283ef0b1c16481be806b0fb41fa803483d7096c13a415787060c6200bc45d09620d1425f8497002e15e4013c1b30a41005e24b817309620d1425f845d01c212ec1cf808d05b607ac25e84b703460af42c183c906820d3c22082610866061c04b809b034a06cc083806f004e131413983e104fe07dc1b9801702410546184822d06f60dd40a88156847f0dec1ba8151047d105e14882dc83d712c41a284bf01c2023416d84bd09c6068423c8075012d00060f58001082d12de25d85c506820d3c2dc85c708810b6e03d82da868b170c14084b708ba0d142cd84c0868b0d241a24301864e0c021a2c3450b8709f425e4345868a170a2e4c1e30ad5170e26085c30b3611721a2c4b109760d14196827d097a)) (q (ReplayFast.packedGroup 6 0x54c1f182c100f607b404683cb033e03ae2df8476802703ac0a440018262068c0558013035a04dc09c812301f200020d6c053005d067612d8077004e0694049815307c60b0413b808d048a129c20d819c812701940d68093034e12b20d6c065035a12b20dbc4bf034e129a0d9c34f057e14fa0cec367033a157a00dc225003505162a38144833b0d3c159853e8037003400d414587960cac2af4093875e0eec2614065804e0194257802700ca01dc03d825b028a024c27a8453035e02341358297080e025c12c80df0851055611d8154828b030c1a34065834a05140d381b507520fa41e184770662106c21e819d076e157c128806505a6052a0a2c145036606d604984a68367005c1dd81ad82e613220cec3e106d20f8c16084ab019a0a0424f419180f6059e0468096829705a41bd4145802e0eec0d28167029606bc21e83e108360d9c1b4855f09560a0424f815109520d2c0a24167802e0eec0d283e307c20b041b4822d02ce02fc2ac4167802e0eec0d2802709ce128421d8166828b0f8c169814502d211320b3c43d037e01340a2406584a20ad41f282e506d6057201cc03900c9055611c81ea828b0f8c1f082d3028904a619e83c68167095c22340ad80a60592050c183030a042c084836280d7014c0b0802e806b02840564027804e09fc16440278592009c035823f045600d400b81750a4202be2b984a6806b099c0ea8557094e168c23b402780d608fc0d681b3002e00d41da8077004e129405784a701c20b1c20b8582815f0ed41588582806b06cc24f81b3015e02ac0cf8034815f06cc0b383b504fa15f40ce84a9094210ec25380f908ee0b1c03a809d0052025c094829505be021c0f98209040a0c12053c33d066e086a01bc037015e118a036c3ed083e0932035c23f0762055411f82c9045601ac00b81ad07b202ca035c3d303220b2c05983d903f60e8c0d981b7036a127c24d843b05420f1423b8291031e092425582f302220c7c20a836504c605fc04080a700da0b3c03542498746038416383c505260a7c124835f0b5502ce05984a685d70d2c18442cf872a0efc0ec4249849214ba162c1030a49098604682ea82cf01dc013816682ab08fc0aa83b0845709f41644155847e0f4c19182c9047e09f40aa849f045613aa0aac31500ee0b2c0d9849b0876129c130815505890b2e1d185a084c3037c163824984920b7a0aac32703f201dc07082c702aa097c09482df06be092413042c5836a06dc1d18077007e10b42ad82c506720b3c16583d4864712a42858556862b0f642ab84a685eb0204041801085d70e142b942c980ee009c11f80b30949091e17a833e847f08fc2388077004e11a413e846b08b60e5c22b8077004e07541ac423f80ee009c234827d08d6116c115c1b307b1082e17984b7063d07d604080830831077e01e82bb02570ab4095401b800e003c0ef40138036004a067c0f9019d013e03b83548027013c00941f383ae0baa0f7c19b0455075609d837c83a701dc2e8418d8342074a066c39b019905461cd857a8257066c095411780ee148a013c02704ce082c08b81d5069207bc08283e703fe07d4128811b06f5045e013820b02a20bcc03085bd020e045c1cc8323095905460c6815107ad0636013820b02a211bc22d81b300c20b242de41518416009c1e98267062205440ea834903de04140af824682a30c542d78027062a12b41ba820b06e60a4412d83a307d211dc18881ff02a20b9c0f9835682a30f4c1338151064604140fa818c83e7009c10583d3071e0bd40f985db047d07ce12882e103e50c8e2ed830a862b11c4194845a848f054414081f484170ef418a820b07ce166c01383e703fe07ec22d846f036605cc12d856f00fa115c10f801707560d5417383fd0645082e013831507a2166c0f1832705d20c140fc80f908b2150c123820a87cf009c1e8c37507a10f5e2d784aa87a30a042324315862a0ef623683d30952142c28e4315862a11c41d8c0b309590dd61408374862b0c5401382810b360dd62d7849e86af0d5400b4315804e116c0d9817304b60c54237828103f60dd210fc2b70291054610f81508653096c18a418d8bb60c22057c18d015d08ae05380b105520ad4095c12b077a00320f7c34902be0c22066c25b019907561a4815f0a89009e1338026818f0d0c0f7403d814e031c2e5806d007a0e2c132812a83170d341bd403583160ecc1d885d90069062e1ab8476806b11dc07583d08027004c01a4027804e134c22f84d105b612620a4c3b50a99009e0a4802682cf06cc252414982ce07541fa850707ce0e8c1eb81cf039a156c2cb814901be03541158329052e062a1fac16703aa024c29081b309590756235844108e1059e0b3802788d213e401384a482cf059c23581d507cf06cc25341d58a3a129a0b3c1d501c2167400b83e703660fd40cf816708ed0fd60ea80e10b3a005c1da85b90a550f9e29081d583aa06cc22d43cf857e0abc18641d58b46115c0ea819f0aba11720eac1d506b315fc22e41d583aa059c22b41d5876a10fc1e683cb055e0d0418641d3857e0d641e740fd83aa074c26e856b08c1038e06b80fd01c50bee19d83c682230bec0884315874605cc0d98387062a0e620b3c2c70b7d04460888322824f059c093439d82fe0e520cec19d09110e5e0d985a284db0ed40ce41e980fe) (ReplayFast.packedGroup 6 0xf201fc2f501060384037808102ce105201bc19b000a0bd4008817f025600f201ac03500de000401484a506fe11fc0528001000a066c02680d301c213e401f81ef0382070c1fd8003020200da026c001009a073a01fc3bb007e0f8a026c19b000a0eec0d2851f03260fec01d803f009a032c0fe404d851a146a01fc0050776066c0c983fb020200ec093841b05a612d401d810102d6100400c84630466109a017c02f039d00d600084a5006a03840b3403580520004252808d03a6005c2ab81a509f2147c16980350776000406980d908fe066c002819307f6040401d8127096a05ac0594035800202342ab81b1035e112c277813103a202b404a402f835606a40e880ad013900ae0ec82ea805300bc0268001014200a4244808900d900a606c83d3075e000405884a5093610ec250806b04fe0b6403b8075010a127c25480f908f200a40158097010e022c05381a5039605841b683ef07f200fc0bb82ed085e101420580af0956043c1b4828f01de0f7c0fe812302660a1401a40af864e07e413c83350631029e122854106ba12ac17483270b61021611383af07a60d2404284bb01e10286000847f08ee09fc03b808d0aae069428f854100430b04010827a805f0134057802f095a1214044c0750b9d00be02680af016a00bc24480890a9500be02680af07a600bc24d843b0942029c05040b5809a11d40178476815f0004057806b016301d406c8166815f11fc13e848080cb0da40ca858700ca0c92053c383015e029a050c515014102be19e833702ea0ea40b18161078a0a4c05d852e814f0cf419b80e100ee058c0b082c305be0b740e78293037e0fdc05f842104f6026c101824a81430e0c070807702c605840e783c303ee06fc1c08346809b000402680a1091e029c24440a1800201341d783c101560284252814102760f241988085095203e413f849f03f609e4255854106d20a3c0e281590649028602680a1014f04ec052c577002d0286000804d0aae0ebc0d281a7002e067c0a4854707960abc16680c4810b0ebc2c1404d809a038404281cf095a00042528489034a0284254833b01f209fc24f81fb032a09e425540a1800212940c780770002129416c827f093e07ec2c684ab03f2097c1c184ad0912128421d849b087a0004252816302c2028400b85b703560fbc05383c2814306941e98189077606fc1f083e3017207f405482210a52066417b812c810b013407081cf010a022604680770002123c0d380170776069413f851f07c21234160836904f607e42494085809a00be07081cf0a3e0b041c181af03620e7c04680e102c609ec04b809b046e0b7c03c8203005d01360268001010a005c2bb806a810b000404284ff04fa141a042c00100d6000403683bb031202142ab817300ee000427c81a507c2022413f83690a0613ac282833b012703e413c4089800213e428f82c104fe07ec275808d030e09ec08381f90b7a1412042c55701be035400081a5035e072428f83e104fa13bc225832d07f205cc046840d010a13ec19d80f9030e04d42e280ed02490216169841b06d60d9c25a80c502e20d2c226404d809a005c04281b7039d021613e80010aee1292026c3bb00020134035406d891e09f4248406b894a09f4253404d800201dc02684f904fe13ac0fd808d039e069428f8195058216d4282404d82ce01c403c827d039e00040d281af0362147c1f0841b05a60d74277844b09ba0dac1b38369096a031427e804d02e211341b7828106960fac27484fb05da0c9c2e3405b85aa029201bc04b02ba05ac01b4031816a016c05840198062040400c401380f6160c1a4815f0ad9000600980270002155c2574015809605f425e40138026036404240138002004c2ab84768027009c00981530002022400a82bf055e01b405040158002004c0138153011201ec03b83cd0292068404981550b7602bc070858509da072c12d85570a6e022c00a84890952078c03540a18aae157a044c2b70a7e087c0d983410112060407382d1083607141b58530812705cc0ba849681130adc29f821f03660d040c082d107e214c2042c001039d01b61b385a70b860f82030c39f04c1007606481c48027004c00085570959004e009806100020072030c06106d2161c2ca8195064a144c032c389022605f414781c4802700040098281003b155c0da4013800201940da801309d60e4428284e109e6113c03d817301ea0224042801d022e0274084810b01be11440f2806c80cb000401382d9045a019406a8557093610ec250849f095601ec12d81f9019a163c29b822904ba096404381e506c21094211817907ee0e941c3406d84de0a8c036821306260832032c22d0002064424f84ab039601ec250843b05b2009c0328287019901960fc825b00f603342c784b3013a14dc114825d010e00ac103836104b20c6c214401d805600a405040138a4200060138001002603640c884ae80270004013848704b60194287807b0026067c0138001098a069c257401382a60d141e64001804e0694049815307c60b0403b807b033a07b4043808d01c2099c12d80fd068e007412284a101d6004c00b81a904d616cc04e829d05220a6423b82750a6e14fc0d082010662000424440eb879a0a340a24013804e0694049815307c60b0403d819d03da023412281370656004c0754137804e))) (q (q (ReplayFast.packedGroup 6 0x34619380d0801f088c1db8034801b003c00640e989321294000845a81b7036c27d400d801a001c040c0810831036e07484d4816b02d406d40e381c6036a02ec05d01b5028605080da808704c402141038316036a00cc01901b5040613680da81fb071c06d4005800a036a041c08301b503d62a180da807700ec06d40f38342036a078c34301b503261a980da818b0d4406d40c382da036a05ec19b01b5027e1d985d480e701cc04f40b588ba001420c40238186008a045c5190b76164c06d406d80da11cc013845e80db01b405a80c50ac901b61d7858308da14fc1a78341061a02e404b8331014a02bc232830108d100ae012806d012e169c1c483b9061a00ac08c85dc80db0f6c04580b900c608bc05e806d061902d606480b5061903be160802708e6116c28f85a2813b0d3406d403f84b600fc04e82910b0611c2076c2b90a7d03ae14e83cf08ad03a6000846c81cf040c06d40d3853e04a2068c2e903f20e6c073402d86d60de40a783e0803f007c01683f3081500d61b380350b4d02ce06980b2806b0f840688034802b02fc00a401f86320c740a6801e81b7036c22c40e78982033206dc48b004e004424a408584520974042853a81230a2c01a406d83f601b2044c2630111015e07a8117012207340e7814700ae036a032c45d08ae01940fa40a383ce028a022c4db01ce0af402240e781ce0d042bc83c881cf039c26d84c502ea12bc2ba847281cf0524157820e803b0f8c00e8014816702cc02540e5812e01c401a40e382da0dea045c0bb07ba022c1bc40df814a07ea051c0a30861036e051816481b3028c07140d78146103a042c0a307ed017e042805e81ab0b6408a401585ca0052069c0e70029032e154801481930a9c00a40c785c20052062c2e3002902fe12b8014817b094c00a40bb85a6005205cc2d1002902de1288014816b0acc00a40b381d20052057c27d002902b611a8230814f0e2403080710095029614080148147119c2668027002213d202fc5bb05720aac13885610b99017602e805f027e03cc09040a183361004043830e813b01f40dc4099804a0f8204bc02507bd018e01283e107be0ddc03180d1010e053c0e24015802a009c269401589a61424008846a8007000c00a40958006052a045c00302d1022600181dc810f000c0be4083800605ba025c003009502060138011048100ae190802a80f704440154079832a00aa03ac541005501c6147802a80df1634015406d85f200aa035c59900550186089802a80a30c94015404d863e00aa012c3690055002e18882d680130c4401240038016000c004804d07fe009c22a404d8016000c00483ff002210e201fc07d04d500ae26b80270056143201ec25b04d100d616c81fc805f0a6c17d402b802211ba009c45f0932004c265828104fe134c16d84d0802701dc24c845f03fe07ec046801309b200d426a802f09a60a0c03684db0b1a135c0fc8557034a09ec16083e30b4e0e241dc802b0a9d00be046817300ee110c26682d904fa134403d809701ea02640178051017a1024278838c806b004c0ff81fb0932117c030803d006a09f4026403589b2117c04681ff03f6134c141803f00d600d201ec499011a12c401e855101e901ae035853d09b500fe2e0847a807b01dc24c8445007e135c0fc83270079018600984d908be12640ff81fb00f601d4038807909a211ec13e84d300c2136c0358035096202340b98077088613342638557030e06940ca84d703f20c9c0848211032d01ae07c833b0aae09e40d2819509ad018622f807b09a209f4269807508f601ac258853d0069004e22f8499011a018426d801309a209f4269806f00ea11ec0ea810d096101be04b80f501b606f423d81d50961004e0ff845f04ce01ec2ab856f050606f426a84b1076a004a030c077093205cc04683af0ae606941f18541058216d426b4035891614cc01a404d8ade134201ec08d00c2055c121827a806b00140cd8035009a00f41ff406d84fe0e8c26581fb00da082c26b406d80ee023416385b480d7169424c4065800a116202cc2ab065d0136002803501060ffa023c027008b1404000847280870874111835a806b0204026402f84b601ec0c88557013209ac05e8051054a0392014c1bb0047030407a4021847a175c17f4011802200a4010826d075e0f4c1a8816d0a7e12ec1bb82b906ce0602010c001075e008423f80b1094900860d0818d02860f2a008c0210022005c01a8029026205b413f802303f6010c21d84a1094e12a424f80e1005e073c0378075034a11dc0ca84ab03f20c9c022838b07720edc2af813d06a615c4139404585d201dc2d683e080870044052403f832a145c032402184fa00d2008c011006a09f42be827f0776008423b84ad094e149c24e81ce804307ec2be8077007e01d404681cf034a147c0ca8020804705b408182c5069a011c17b837b042e017c02180230a6900fe2be81668033066c080803b024e000c0f882bb00320e4c05b80450095004601a8029000a09f401f819b02da004401ec1010076028c09780370686001a008c029006a09f4002803f009a004401e8414809b066c0bf81de807b038403b8029026205cc2b48237039e0e0c06b81af0a3e05941608058802309f40cd8011007600dc080816d025e031c0514037855a146a008c19b000a00dc00882bb02fe) (ReplayFast.packedGroup 5 0x17c03b800d09760cc400e81fb08ca116c236817301f209e401280750b120142006c0130006007c00d834f0019007e1d780350029006e1e984bb01da0032004c189075e000400a801307a6000c02f800f03f60024012807500e2014403081c480130044232846d00b214fc19880930189000e000859f0029000600a801307a609fc0018255049e006c00083af0012003c10a81a5001a03a41cf817b002211a414e825b08ae027c1e780f30b7614fc04580db06620dc401183df00960b040ad827500a2060c18b83130605006e001824f04aa004c00b81db010e0022000c0010025002621583e107c600341b582d50095000e00980290006005c000c27f002a00041d480110b5211a2001c02b0052007c13f80130776021c001842b07c60b54000800d00120dec1a580db00420052004c01f0776021c04c8009002609fc01480150022006c08f82188037078400d402b803e004c07180f1019200ac1dd808700060f8c16a800c8057005c01480e3066209fc0098515000100a607a801f075e00b402580130aca09fc00a80230a7e0044075846880470ebc038839b00260cc41a4834f01b60034174828505aa0f8c0d281c301d2005c0bd8011086e1184234825b01f207a402783ad030a045c183808f0212028a00fc27f008200cc00f80db004600a4015833102e201ac00482e90432078407c83068057010404a4029810603141bd402384fe00cc0098041002a008c041806b001208640f080110035008e009801504fe000400f80db004300740178468800311c400084fe803f010404a801504fe0cc41a4801d08e211a414d83c6803b0044009401b88e211a414d803c802b0294009801108ca006c0098011002a02bc234401b8026004406f802b00f100561338013002210dc00f802901b6006c123803f08ae008401183df07c600541b581c5003a0dc405b830b03020e3c02d40238172031c05d830d0696025200ac3df07c60dac04380b30029008605680cb0619006e1338013003e0044074846101b60f4c02a825b086e006c08280ff074a0e9c0408067019a0b04011851f010a096408b807f0092108a00dc3d30026004421b801f00aa008400b802904b6099c03b80db0236041407f811d01d202040b9803f02fe115c1c380cd05ce0b041ca85a707be0f8c132836b010e006c05980bf007100861d4802080ab01b4238402987a60e841dd80170043096c0fc8077009e075c17882ef019a163c060808500fa01a42aa828900e5007e2a48011003e03441d78470803f004421b80f701f60c9c0f182e904b607e403b83d301a20eec00b8275003e00a402a830102a20c64199810b0041)) (q (ReplayFast.packedGroup 3 0x1340288517014d000e002801700ee004c0018015001e000400e843708ca1184238845b03f2097c003846d0012145419b833d01b1002606180e701fa0274081805d01a9001e0d38327019e015a002c3bb0006000400a8013001e07ec004801d08ca11c422d82fd000a01e40318071012e0394037807b010e0244054804303ea02f4018400581560eec0c481f904be00342368327019e019405e80050016004400c803b006e001a008c005031202d4044839c801b118421b818f001a171406980d8801b062404e80c301ce028405a40098026004400a801308ae0374001847101de149a001c00107a6002400b81010006) (q (ReplayFast.packedGroup 1 0x12bc009802708e60234287847301c2139422981cf03a2026c02980d68007004c00080af008d000600a80030002167a001c001000a07ec001802500f2) (ReplayFast.packedGroup 0 0x400980270006121c23980b1095d000e00180130002009c0228013004e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724098 : (runProg 5 (evenMask 217) (s1724098,get4 s1724098 0) p1724098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h43 h56 h58 h64 h84 h90 h107 h120 h122 h123 h124 h128 h154
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u154 := posOk (f:=f) (i:=154) ((endpointIff z 25 (by decide)).mpr h154)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u124 (R u120 (R u84 Z2691 84) 120) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u108 := (R (R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124) u128 128)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u124 (R u92 (R u84 Z1429 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1438 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1440 84) 92) 124)
  have u44 := (R u108 Z2223 108)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s1724098 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1822,Z3390,(R (R u1 Z18 1) u5 5)⟩,⟨Z473,(R u124 (R u108 Z2266 108) 124),Z3973,Z473⟩,⟨(R u84 Z902 84),(R (R Z2562 u58 58) u178 178),Z4139,(R u84 Z902 84)⟩,⟨(R (R Z1282 u90 90) u91 91),(R u57 Z2924 57),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u101 Z1898 101),Z3690,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z625 u5 5),Z2345,(R Z4039 u91 91),(R Z625 u5 5)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z2642 u116 116) u123 123),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1546,Z3105,Z1546,Z1546⟩⟩,⟨⟨(R u71 Z320 71),(R u101 (R u71 Z1997 71) 101),Z3908,(R u71 Z320 71)⟩,⟨(R u7 Z723 7),Z2382,Z4059,(R u7 Z723 7)⟩,⟨Z1126,(R u120 Z2781 120),Z1126,Z1126⟩,⟨Z1594,Z3158,Z1594,Z1594⟩⟩,⟨⟨(R u71 Z368 71),(R u121 Z2096 121),(R Z3946 u76 76),(R u71 Z368 71)⟩,⟨Z777,(R u108 Z2466 108),Z4089,Z777⟩,⟨Z1184,(R Z2829 u56 56),Z1184,Z1184⟩,⟨Z1712,(R (R Z3259 u123 123) u128 128),Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1837,Z3472,(R u65 Z25 65)⟩,⟨Z499,(R u37 Z2291 37),(R Z4000 u91 91),Z499⟩,⟨Z932,(R (R Z2588 u116 116) u122 122),Z4152,Z932⟩,⟨Z1447,(R u121 Z2939 121),Z1447,Z1447⟩⟩,⟨⟨Z156,(R u37 Z1910 37),Z3757,Z156⟩,⟨Z635,Z2359,(R Z4044 u91 91),Z635⟩,⟨Z1054,(R u37 Z2703 37),Z1054,Z1054⟩,⟨Z1555,(R u57 Z3112 57),Z1555,Z1555⟩⟩,⟨⟨(R u71 Z332 71),Z2029,Z3920,(R u71 Z332 71)⟩,⟨(R u71 Z739 71),(R u43 Z2389 43),(R Z4066 u96 96),(R u71 Z739 71)⟩,⟨(R u7 Z1139 7),(R u120 Z2790 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1614,(R (R Z3205 u122 122) u128 128),Z1614,Z1614⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3951 u76 76),(R u1 Z389 1)⟩,⟨Z799,(R u57 Z2490 57),Z4105,Z799⟩,⟨(R u120 (R u84 Z1215 84) 120),(R u120 Z2837 120),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z1732,Z3321,Z1732,Z1732⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1843 u44 44) u164 164),Z3550,(R (R u65 Z34 65) u69 69)⟩,⟨(R u43 Z512 43),Z2329,Z4010,(R u43 Z512 43)⟩,⟨(R u84 Z947 84),Z2594,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1495,(R u121 Z2943 121),Z1495,Z1495⟩⟩,⟨⟨(R u84 Z179 84),(R u101 Z1936 101),Z3854,(R u84 Z179 84)⟩,⟨Z701,Z2367,(R Z4050 u96 96),Z701⟩,⟨Z1076,Z2753,Z1076,Z1076⟩,⟨Z1559,(R u121 Z3136 121),Z1559,Z1559⟩⟩,⟨⟨(R u7 Z339 7),(R u120 Z2051 120),Z3926,(R u7 Z339 7)⟩,⟨(R u71 Z751 71),Z2411,(R Z4070 u96 96),(R u71 Z751 71)⟩,⟨(R u71 Z1165 71),(R u120 Z2794 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z3210 u122 122) u128 128),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨(R u26 Z443 26),(R u108 Z2154 108),(R Z3958 u76 76),(R u26 Z443 26)⟩,⟨(R u65 Z847 65),(R u57 Z2503 57),Z4115,(R u65 Z847 65)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R u120 Z2888 120),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z1756,Z3351,Z1756,Z1756⟩⟩⟩,⟨⟨⟨Z87,(R Z1867 u116 116),Z3663,Z87⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z2340,(R (R Z4035 u91 91) u96 96),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z2615 u179 179),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1499,(R u57 Z3012 57),Z1499,Z1499⟩⟩,⟨⟨Z288,(R u37 (R u7 Z1971 7) 37),(R Z3896 u76 76),Z288⟩,⟨Z705,Z2372,Z4054,Z705⟩,⟨(R (R Z1102 u30 30) u150 150),Z2770,(R (R Z1102 u30 30) u150 150),(R (R Z1102 u30 30) u150 150)⟩,⟨Z1564,(R u121 Z3143 121),Z1564,Z1564⟩⟩,⟨⟨(R u7 Z344 7),Z2059,(R Z3941 u76 76),(R u7 Z344 7)⟩,⟨Z770,Z2435,(R Z4077 u96 96),Z770⟩,⟨(R u71 Z1172 71),Z2799,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z3234 u64 64) u191 191),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u26 Z454 26),(R (R (R u43 Z2194 43) u44 44) u171 171),Z3964,(R u26 Z454 26)⟩,⟨(R u26 Z882 26),(R u121 Z2525 121),Z4133,(R u26 Z882 26)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R u120 (R Z2910 u116 116) 120) u128 128),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u43 Z1773 43),Z3384,(R u43 Z1773 43),(R u43 Z1773 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1825,Z3424,(R u65 Z19 65)⟩,⟨Z484,(R u108 (R (R Z2271 u76 76) u107 107) 108),Z3975,Z484⟩,⟨(R u84 Z903 84),(R (R Z2563 u58 58) u178 178),Z4147,(R u84 Z903 84)⟩,⟨(R (R Z1363 u28 28) u155 155),(R u57 Z2926 57),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u101 Z1901 101),Z3752,(R u71 (R u65 Z126 65) 71)⟩,⟨Z628,Z2346,(R Z4040 u91 91),Z628⟩,⟨Z1028,(R (R Z2644 u116 116) u123 123),Z1028,Z1028⟩,⟨(R (R Z1547 u90 90) u96 96),(R u57 Z3106 57),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 (R u71 Z1999 71) 101),(R Z3909 u96 96),(R u71 Z321 71)⟩,⟨(R u7 Z725 7),(R u43 Z2383 43),Z4063,(R u7 Z725 7)⟩,⟨Z1127,(R u120 Z2783 120),Z1127,Z1127⟩,⟨Z1595,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z1595,Z1595⟩⟩,⟨⟨(R u71 Z370 71),(R u121 Z2100 121),(R Z3947 u76 76),(R u71 Z370 71)⟩,⟨Z778,(R u108 Z2472 108),Z4090,Z778⟩,⟨Z1196,(R Z2830 u56 56),Z1196,Z1196⟩,⟨Z1726,(R (R Z3260 u123 123) u128 128),Z1726,Z1726⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1839 u44 44) u164 164),Z3505,(R u65 Z26 65)⟩,⟨(R u43 Z500 43),(R u101 Z2304 101),(R Z4002 u96 96),(R u43 Z500 43)⟩,⟨Z935,(R (R Z2589 u116 116) u122 122),Z4157,Z935⟩,⟨(R (R Z1470 u30 30) u157 157),(R u121 Z2940 121),(R (R Z1470 u30 30) u157 157),(R (R Z1470 u30 30) u157 157)⟩⟩,⟨⟨Z159,(R u37 Z1913 37),Z3823,Z159⟩,⟨Z652,Z2361,(R Z4045 u91 91),Z652⟩,⟨Z1058,(R u101 Z2729 101),Z1058,Z1058⟩,⟨Z1556,(R u57 Z3118 57),Z1556,Z1556⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z2034 u56 56),Z3921,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z740 71),(R u43 Z2394 43),(R Z4067 u96 96),(R u71 Z740 71)⟩,⟨(R u7 Z1146 7),(R u120 Z2791 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R Z3206 u122 122) u128 128),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3953 u76 76),(R u65 Z415 65)⟩,⟨(R (R Z809 u76 76) u96 96),(R u57 Z2493 57),Z4107,(R (R Z809 u76 76) u96 96)⟩,⟨(R u84 Z1220 84),(R u120 Z2841 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1735,Z3322,Z1735,Z1735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1844 u44 44) u164 164),Z3610,(R u1 Z36 1)⟩,⟨Z514,Z2332,Z4012,Z514⟩,⟨(R u84 Z950 84),Z2604,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1496,(R u121 Z2944 121),Z1496,Z1496⟩⟩,⟨⟨(R u84 Z186 84),(R u101 Z1937 101),Z3866,(R u84 Z186 84)⟩,⟨Z702,Z2369,Z4051,Z702⟩,⟨Z1079,Z2758,Z1079,Z1079⟩,⟨Z1560,(R u121 Z3137 121),Z1560,Z1560⟩⟩,⟨⟨(R u7 Z340 7),(R u120 Z2054 120),Z3937,(R u7 Z340 7)⟩,⟨Z758,Z2418,(R Z4072 u96 96),Z758⟩,⟨(R u71 Z1167 71),(R u120 Z2795 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3211,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u26 Z450 26),(R Z2168 u122 122),(R Z3959 u76 76),(R u26 Z450 26)⟩,⟨(R u65 Z849 65),(R u121 Z2516 121),Z4118,(R u65 Z849 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u120 Z2889 120),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z1758,Z3357,Z1758,Z1758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u37 (R Z1888 u5 5) 37),Z3665,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z2341,(R Z4036 u91 91),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z2616 u179 179),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1534,(R u57 (R u43 Z3013 43) 57),Z1534,Z1534⟩⟩,⟨⟨Z290,(R u37 (R u7 Z1973 7) 37),(R Z3905 u91 91),Z290⟩,⟨(R u7 Z707 7),Z2373,Z4055,(R u7 Z707 7)⟩,⟨Z1121,Z2771,Z1121,Z1121⟩,⟨Z1565,(R u121 Z3144 121),Z1565,Z1565⟩⟩,⟨⟨(R u71 Z362 71),(R u57 (R u43 Z2067 43) 57),(R (R Z3943 u76 76) u91 91),(R u71 Z362 71)⟩,⟨Z771,Z2439,(R Z4078 u96 96),Z771⟩,⟨(R u71 Z1174 71),Z2804,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3253,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u26 Z456 26),(R (R (R u43 Z2195 43) u44 44) u171 171),(R Z3965 u96 96),(R u26 Z456 26)⟩,⟨(R u26 Z884 26),(R u121 Z2529 121),Z4134,(R u26 Z884 26)⟩,⟨(R u57 Z1248 57),(R (R u120 (R Z2911 u116 116) 120) u128 128),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z1813 u107 107),Z3385,(R Z1813 u107 107),(R Z1813 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1831,Z3443,(R u65 Z22 65)⟩,⟨Z496,Z2276,Z3978,Z496⟩,⟨(R u84 Z906 84),(R (R Z2565 u58 58) u178 178),Z4148,(R u84 Z906 84)⟩,⟨(R (R Z1364 u28 28) u155 155),(R u57 Z2928 57),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u101 (R Z1904 u69 69) 101),Z3753,(R u71 (R u65 Z127 65) 71)⟩,⟨Z629,Z2348,(R Z4041 u91 91),Z629⟩,⟨(R Z1049 u5 5),(R (R Z2645 u116 116) u123 123),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z1553,(R u57 Z3110 57),Z1553,Z1553⟩⟩,⟨⟨(R u71 Z327 71),(R u101 (R u71 Z2000 71) 101),(R Z3910 u96 96),(R u71 Z327 71)⟩,⟨(R u71 Z733 71),Z2385,Z4064,(R u71 Z733 71)⟩,⟨Z1128,Z2784,Z1128,Z1128⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩⟩,⟨⟨Z386,(R u121 Z2109 121),(R Z3948 u76 76),Z386⟩,⟨Z782,(R Z2485 u128 128),Z4101,Z782⟩,⟨(R (R Z1205 u20 20) u56 56),(R u120 Z2833 120),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1727,(R (R Z3262 u123 123) u128 128),Z1727,Z1727⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1840 u44 44) u164 164),Z3519,(R u65 Z32 65)⟩,⟨(R u43 Z503 43),(R u101 Z2310 101),Z4005,(R u43 Z503 43)⟩,⟨(R Z938 u20 20),(R (R Z2591 u116 116) u122 122),Z4161,(R Z938 u20 20)⟩,⟨Z1487,(R u121 Z2941 121),Z1487,Z1487⟩⟩,⟨⟨(R Z162 u20 20),(R u101 Z1932 101),Z3824,(R Z162 u20 20)⟩,⟨(R (R Z673 u30 30) u142 142),Z2362,(R Z4048 u91 91),(R (R Z673 u30 30) u142 142)⟩,⟨(R Z1072 u69 69),(R u101 Z2742 101),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1557,(R u57 Z3123 57),Z1557,Z1557⟩⟩,⟨⟨Z334,(R Z2035 u56 56),Z3922,Z334⟩,⟨(R u71 Z745 71),(R u43 Z2401 43),(R Z4068 u96 96),(R u71 Z745 71)⟩,⟨(R u7 Z1148 7),(R u120 Z2792 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z3207 u122 122) u128 128),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨Z436,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3954 u76 76),Z436⟩,⟨(R u1 Z823 1),(R u57 Z2497 57),Z4113,(R u1 Z823 1)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z2843,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z1750,Z3327,Z1750,Z1750⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u108 Z1849 108),Z3613,(R u1 Z39 1)⟩,⟨(R (R Z567 u28 28) u140 140),Z2333,Z4016,(R (R Z567 u28 28) u140 140)⟩,⟨(R Z969 u91 91),Z2607,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1497,(R (R (R u121 Z2945 121) u122 122) u123 123),Z1497,Z1497⟩⟩,⟨⟨(R Z269 u5 5),(R u101 Z1939 101),Z3868,(R Z269 u5 5)⟩,⟨Z703,Z2370,Z4052,Z703⟩,⟨(R (R Z1098 u30 30) u150 150),Z2760,(R (R Z1098 u30 30) u150 150),(R (R Z1098 u30 30) u150 150)⟩,⟨Z1562,(R u121 Z3138 121),Z1562,Z1562⟩⟩,⟨⟨(R u7 Z341 7),(R u120 Z2056 120),Z3938,(R u7 Z341 7)⟩,⟨Z764,Z2424,(R Z4073 u96 96),Z764⟩,⟨(R u71 Z1169 71),Z2796,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z3232 u64 64) u191 191),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u26 Z452 26),(R (R (R u43 Z2191 43) u44 44) u171 171),Z3961,(R u26 Z452 26)⟩,⟨Z859,(R u121 Z2519 121),Z4130,Z859⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R u120 (R Z2906 u116 116) 120) u128 128),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z1760,Z3372,Z1760,Z1760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u101 Z1891 101),Z3670,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z2342,(R Z4037 u91 91),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z2618 u179 179),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1535,(R u57 Z3014 57),Z1535,Z1535⟩⟩,⟨⟨Z293,(R u37 (R u7 Z1974 7) 37),(R Z3906 u91 91),Z293⟩,⟨(R u7 Z713 7),Z2374,Z4056,(R u7 Z713 7)⟩,⟨Z1123,Z2773,Z1123,Z1123⟩,⟨Z1566,(R u121 Z3149 121),Z1566,Z1566⟩⟩,⟨⟨(R u71 Z364 71),(R u57 Z2070 57),(R Z3944 u76 76),(R u71 Z364 71)⟩,⟨Z774,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4085,Z774⟩,⟨(R u71 Z1175 71),Z2806,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3257,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨(R u26 Z459 26),(R u124 (R u108 Z2261 108) 124),Z3968,(R u26 Z459 26)⟩,⟨(R u84 Z891 84),(R u121 Z2532 121),Z4135,(R u84 Z891 84)⟩,⟨(R u121 Z1279 121),(R u57 Z2921 57),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z1817 u107 107),Z3386,(R Z1817 u107 107),(R Z1817 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1834,Z3445,(R u65 Z23 65)⟩,⟨(R u43 Z497 43),(R u37 Z2278 37),Z3979,(R u43 Z497 43)⟩,⟨Z917,(R (R Z2566 u58 58) u178 178),Z4151,Z917⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R (R u57 Z2929 57) u58 58) u185 185),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩⟩,⟨⟨Z141,(R u37 Z1907 37),Z3756,Z141⟩,⟨Z631,Z2358,(R Z4043 u91 91),Z631⟩,⟨Z1051,Z2650,Z1051,Z1051⟩,⟨Z1554,(R u57 Z3111 57),Z1554,Z1554⟩⟩,⟨⟨(R u71 Z331 71),Z2011,Z3914,(R u71 Z331 71)⟩,⟨(R u71 Z736 71),(R u43 Z2388 43),(R Z4065 u96 96),(R u71 Z736 71)⟩,⟨(R u7 Z1135 7),Z2788,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩⟩,⟨⟨Z387,Z2117,(R Z3949 u76 76),Z387⟩,⟨Z788,Z2488,Z4102,Z788⟩,⟨(R u84 Z1209 84),(R u120 Z2834 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1729,Z3319,Z1729,Z1729⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1842 u44 44) u164 164),Z3545,(R u65 Z33 65)⟩,⟨(R u43 Z509 43),Z2325,Z4008,(R u43 Z509 43)⟩,⟨(R Z942 u20 20),(R (R Z2593 u116 116) u122 122),Z4167,(R Z942 u20 20)⟩,⟨Z1494,(R u121 Z2942 121),Z1494,Z1494⟩⟩,⟨⟨(R Z164 u20 20),(R u101 Z1934 101),Z3825,(R Z164 u20 20)⟩,⟨Z699,Z2365,(R Z4049 u91 91),Z699⟩,⟨(R Z1075 u69 69),Z2748,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1558,(R u121 Z3132 121),Z1558,Z1558⟩⟩,⟨⟨(R u7 Z335 7),(R u120 Z2049 120),Z3925,(R u7 Z335 7)⟩,⟨(R u71 Z746 71),Z2406,(R Z4069 u96 96),(R u71 Z746 71)⟩,⟨(R u71 Z1163 71),(R u120 Z2793 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z3209 u122 122),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩⟩,⟨⟨Z440,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3955 u76 76),Z440⟩,⟨(R Z833 u145 145),(R u57 Z2499 57),Z4114,(R Z833 u145 145)⟩,⟨(R u120 Z1224 120),Z2858,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1755,Z3328,Z1755,Z1755⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u108 Z1855 108),Z3641,(R u65 Z71 65)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z2335,(R Z4034 u91 91),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R u92 (R u84 Z998 84) 92),Z2610,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1498,(R u57 (R u43 Z3011 43) 57),Z1498,Z1498⟩⟩,⟨⟨Z287,(R u37 (R u7 Z1962 7) 37),(R Z3895 u76 76),Z287⟩,⟨Z704,Z2371,Z4053,Z704⟩,⟨(R (R Z1100 u30 30) u150 150),Z2762,(R (R Z1100 u30 30) u150 150),(R (R Z1100 u30 30) u150 150)⟩,⟨Z1563,(R u121 Z3142 121),Z1563,Z1563⟩⟩,⟨⟨(R u7 Z342 7),(R u120 Z2057 120),(R Z3939 u76 76),(R u7 Z342 7)⟩,⟨Z768,(R Z2430 u107 107),(R Z4074 u96 96),Z768⟩,⟨(R u71 Z1171 71),Z2798,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z3233 u64 64) u191 191),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z453,(R (R (R u43 Z2193 43) u44 44) u171 171),(R Z3963 u91 91),Z453⟩,⟨(R u26 Z873 26),(R u121 Z2523 121),Z4131,(R u26 Z873 26)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R u120 (R Z2907 u116 116) 120) u128 128),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z1761,Z3382,Z1761,Z1761⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u101 Z1892 101),Z3689,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z621 u5 5),Z2343,(R Z4038 u91 91),(R Z621 u5 5)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z2641 u116 116) u123 123),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1536,(R u57 (R u43 Z3015 43) 57),Z1536,Z1536⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 (R u71 Z1988 71) 101),Z3907,(R u7 (R Z317 u5 5) 7)⟩,⟨(R u7 Z722 7),Z2375,Z4058,(R u7 Z722 7)⟩,⟨Z1125,(R u120 Z2780 120),Z1125,Z1125⟩,⟨Z1579,(R u121 Z3150 121),Z1579,Z1579⟩⟩,⟨⟨(R u71 Z367 71),(R u57 (R u43 Z2076 43) 57),(R (R Z3945 u76 76) u96 96),(R u71 Z367 71)⟩,⟨Z775,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4086,Z775⟩,⟨Z1182,Z2817,Z1182,Z1182⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z3258 u123 123) u128 128),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨(R u26 Z460 26),(R u124 (R u108 Z2263 108) 124),Z3971,(R u26 Z460 26)⟩,⟨(R u84 Z894 84),Z2537,Z4138,(R u84 Z894 84)⟩,⟨(R u121 Z1280 121),(R u57 Z2923 57),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1818,Z3388,Z1818,Z1818⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1724098 ok1724098)
