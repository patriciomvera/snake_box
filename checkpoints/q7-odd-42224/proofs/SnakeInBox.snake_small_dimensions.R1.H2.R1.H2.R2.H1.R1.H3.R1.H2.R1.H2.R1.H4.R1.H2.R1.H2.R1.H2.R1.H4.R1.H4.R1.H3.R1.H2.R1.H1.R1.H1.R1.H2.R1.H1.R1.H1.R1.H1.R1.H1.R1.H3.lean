import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2479467 : Store4 := (node (node (node (node (node (lf 155653) (lf 11476967587) (lf 114912455598217) (lf 8523833403)) (node (lf 1302673) (lf 8560118009301034123400) (lf 52232641470535) (lf 3277083)) (node (lf 10256777044239291965458) (lf 106114751766697) (lf 139103053652125) (lf 3309935)) (node (lf 990878240020267148) (lf 34638576148527) (lf 16040927463) (lf 990878240020267148))) (node (node (lf 4630814725) (lf 95119098552453) (lf 6241755149) (lf 69826438225983)) (node (lf 14026940553) (lf 1417261) (lf 1008925627905638600) (lf 3309867)) (node (lf 13745371906056) (lf 34088551858198) (lf 123710025195735) (lf 139648446742556)) (node (lf 10671579287) (lf 35738289143840) (lf 130857723322538) (lf 10671579287))) (node (node (lf 40134926016521) (lf 10846928735012546469922) (lf 6510223433) (lf 3195139)) (node (lf 15944596496403) (lf 7449485359) (lf 68725987057755) (lf 3293509)) (node (lf 10404369013426501156891) (lf 34638710399019) (lf 141302345490649) (lf 117660227125306)) (node (lf 35736342700049) (lf 55531042021381) (lf 69826438324271) (lf 35736342700049))) (node (node (lf 42334217805837) (lf 26940786647049) (lf 1744981) (lf 3211535)) (node (lf 954848893111279762) (lf 3288719401) (lf 105181121531399715726917660) (lf 3244369)) (node (lf 51129505521685) (lf 68723839311901) (lf 6778798116) (lf 139653010145376)) (node (lf 106113677893777) (lf 179226167279687) (lf 811091) (lf 106113677893777)))) (node (node (node (lf 1204357) (lf 24741763391523) (lf 8560262142083443769480) (lf 8389607516)) (node (lf 1187857) (lf 58827831861283) (lf 47834259308566) (lf 3178789)) (node (lf 118208171548823) (lf 864788446912544936) (lf 53332690034775) (lf 3219847)) (node (lf 2214846487) (lf 69823216705567) (lf 128108608430249) (lf 2214846487))) (node (node (lf 13221601413) (lf 774711505958748292) (lf 15906513101) (lf 69826371108926)) (node (lf 1543675923) (lf 270240719472721932) (lf 1794139) (lf 3244349)) (node (lf 88520954929289) (lf 12282290327) (lf 140202699579551) (lf 1490998)) (node (lf 18144022470681) (lf 106115221553312) (lf 139104127590605) (lf 18144022470681))) (node (node (lf 9740205152083120300036) (lf 100616656707747) (lf 12396644407632368042000) (lf 3285391)) (node (lf 46731190542357) (lf 7449600047) (lf 68725718605853) (lf 3227975)) (node (lf 120407060603027) (lf 4501284809600976371738) (lf 9445746397716005126304) (lf 138551351017536)) (node (lf 87045020344130017658339344) (lf 125907840344261) (lf 131407411994799) (lf 87045020344130017658339344))) (node (node (lf 95118293082253) (lf 26391030841352) (lf 51132995510293) (lf 3326223)) (node (lf 1237015) (lf 3288703017) (lf 139103053766869) (lf 3178845)) (node (lf 3394471143134332141588) (lf 11658900736126696767516) (lf 129757943210148) (lf 3394471143134332141588)) (node (lf 123705863905425) (lf 14362935495) (lf 2089191) (lf 123705863905425)))) (node (node (node (lf 1089541) (lf 55528357437477) (lf 1925325) (lf 140754468831452)) (node (lf 3288604689) (lf 102816082665643) (lf 119311441764553) (lf 3326245)) (node (lf 963857191877664914) (lf 3691405331) (lf 53332690001951) (lf 1277980)) (node (lf 4228112411) (lf 96114251527134608856825886) (lf 128108541313192) (lf 4228112411))) (node (node (lf 7231862348606289805445) (lf 30239321546787) (lf 13758931085) (lf 141304358772929)) (node (lf 1812127763) (lf 130303739125901) (lf 6376087579) (lf 3162431)) (node (lf 7969714099905612644488) (lf 101717107875993) (lf 53332690051105) (lf 1736788)) (node (lf 53328528793625) (lf 1153027619828400288) (lf 1957999) (lf 53328528793625))) (node (node (lf 110511187370117) (lf 127005875364007) (lf 123159329734856) (lf 3178761)) (node (lf 10182981046450943836164) (lf 11745452199) (lf 68725987057741) (lf 3162443)) (node (lf 120409073868947) (lf 12550750362) (lf 6778806307) (lf 139651399532616)) (node (lf 106113677910173) (lf 125907571875973) (lf 901200) (lf 106113677910173))) (node (node (lf 112710479093893) (lf 97318121824393) (lf 414377900465750036) (lf 3277077)) (node (lf 30238650343447) (lf 35737416572945) (lf 139103322218709) (lf 3244383)) (node (lf 88521223397525) (lf 35738356244527) (lf 1062977070777794724) (lf 88521223397525)) (node (lf 2617548835) (lf 44535120453701) (lf 1892535) (lf 2617548835)))) (node (node (node (lf 1409392645) (lf 10773348923200854310916) (lf 5436448837) (lf 16980476124)) (node (lf 9731940489) (lf 102816082649251) (lf 123709622493385) (lf 3326247)) (node (lf 13745439023113) (lf 34638307680279) (lf 69825364418591) (lf 117658213859356)) (node (lf 6375858207) (lf 35738356260897) (lf 8255299691) (lf 6375858207))) (node (node (lf 40133852209157) (lf 56628540153895) (lf 1712209) (lf 141304291655872)) (node (lf 10403094675) (lf 1062946280693858444) (lf 14967070875) (lf 3350935)) (node (lf 7969822190145161560200) (lf 101717040758936) (lf 53332622934048) (lf 1884262)) (node (lf 53328528777241) (lf 55531042054213) (lf 8523735143) (lf 53328528777241))) (node (node (lf 110512261177481) (lf 1384489) (lf 5704933395) (lf 3178765)) (node (lf 86321931657349) (lf 26941189365801) (lf 51132995575837) (lf 3293515)) (node (lf 18143888236565) (lf 68723570860077) (lf 13060772241828668530722) (lf 139652204838996)) (node (lf 123708011454623) (lf 1026932878649892996) (lf 655408) (lf 123708011454623))) (node (node (lf 253969) (lf 6789194545579406164104) (lf 120960776315028) (lf 3277079)) (node (lf 47832446984211) (lf 91880723694654925561987088) (lf 139103322218653) (lf 3228003)) (node (lf 121506572230797) (lf 35738356211743) (lf 60480052543558) (lf 121506572230797)) (node (lf 6644097059) (lf 43985364631620) (lf 8389615707) (lf 6644097059))))) (node (node (node (node (lf 286725) (lf 11476983971) (lf 7969930299079227113608) (lf 8255266875)) (node (lf 1433745) (lf 8560118009301034107016) (lf 52232641372183) (lf 3178785)) (node (lf 100615582834835) (lf 97318390276241) (lf 9298167940976811344076) (lf 3342703)) (node (lf 990879889489035404) (lf 34638576148511) (lf 1071984270166769830) (lf 990879889489035404))) (node (node (lf 10000343173) (lf 125905692598437) (lf 414375151351136268) (lf 69827176546398)) (node (lf 11879587985) (lf 33538393350181) (lf 1008925627905638552) (lf 3178801)) (node (lf 17593863946248) (lf 30239925518358) (lf 140202833862875) (lf 1376296)) (node (lf 14966579355) (lf 35738289045536) (lf 139104127639781) (lf 14966579355))) (node (node (lf 40134926082057) (lf 10847144907794660253730) (lf 53331750363153) (lf 3227907)) (node (lf 46730922074131) (lf 7449468971) (lf 53332555816989) (lf 3342661)) (node (lf 87421711769747) (lf 34638710399003) (lf 9445746397716005191888) (lf 126456320278586)) (node (lf 53328528744465) (lf 11953868503918762827780) (lf 69826438291503) (lf 53328528744465))) (node (node (lf 9887797121270329483268) (lf 26391030841380) (lf 51132995625029) (lf 3244303)) (node (lf 954846693886673028) (lf 4362477615) (lf 123709890978005) (lf 3342673)) (node (lf 51131384602653) (lf 68723570745373) (lf 55531914428452) (lf 139653278580836)) (node (lf 123705863938193) (lf 179227241021511) (lf 811059) (lf 123705863938193)))) (node (node (node (lf 1335429) (lf 55528088969251) (lf 745549) (lf 8389607484)) (node (lf 2214731785) (lf 10994520702001000833058) (lf 51682885550102) (lf 3195173)) (node (lf 118209782161559) (lf 864788446778294416) (lf 69825498701915) (lf 85772107743256)) (node (lf 4228128799) (lf 69823216672815) (lf 128108474212521) (lf 4228128799))) (node (node (lf 11074183301) (lf 1026915284316102818) (lf 14027432077) (lf 140754603065566)) (node (lf 1812111379) (lf 97318390292645) (lf 6376104027) (lf 3277117)) (node (lf 119307817394327) (lf 101167352037526) (lf 1008928926708973726) (lf 1523770)) (node (lf 35736342749213) (lf 140750441873584) (lf 139104127590573) (lf 35736342749213))) (node (node (lf 84122371432581) (lf 127004935774371) (lf 114912724066449) (lf 3293443)) (node (lf 46730922074117) (lf 11879702699) (lf 53332555767885) (lf 3260743)) (node (lf 120409073885339) (lf 1532074) (lf 9445746396616225063072) (lf 139650862661696)) (node (lf 87046200935750735069642768) (lf 112713432342661) (lf 139654017663206) (lf 87046200935750735069642768))) (node (node (lf 112710479126669) (lf 26391030824968) (lf 50583239802948) (lf 3178773)) (node (lf 17044108140563) (lf 35737416605713) (lf 121510733455517) (lf 3277149)) (node (lf 3394471143134332141580) (lf 11658900734477227884572) (lf 1062977070777794724) (lf 3394471143134332141580)) (node (lf 123708011454617) (lf 15436677319) (lf 2089175) (lf 123708011454617)))) (node (node (node (lf 1409359877) (lf 55528088969221) (lf 1925339) (lf 17181941996)) (node (lf 5436088337) (lf 129204361732267) (lf 119311441764505) (lf 3211559)) (node (lf 963870386419851410) (lf 3959840803) (lf 69825498701855) (lf 100066027552796)) (node (lf 6375596059) (lf 96114251522628260181950494) (lf 128108407095464) (lf 6375596059))) (node (node (lf 1122313) (lf 56627600613411) (lf 15906611405) (lf 141304224555201)) (node (lf 5570224147) (lf 1062946280693907620) (lf 4501428942933745877018) (lf 3211583)) (node (lf 7969822190145161576596) (lf 106115288604825) (lf 53332689952801) (lf 1753174)) (node (lf 53330676293663) (lf 1153027619828400288) (lf 7449960551) (lf 53330676293663))) (node (node (lf 110512261111941) (lf 819750800968704162) (lf 114912656949392) (lf 3211529)) (node (lf 86321931657363) (lf 16040452267) (lf 53332555702301) (lf 3195211)) (node (lf 981871590655615122) (lf 35738222026797) (lf 7181492323) (lf 117661971955796)) (node (lf 123705863954589) (lf 125908377247941) (lf 901168) (lf 123705863954589))) (node (node (lf 112711552835717) (lf 128104984289447) (lf 50583239688212) (lf 3326229)) (node (lf 47830836387863) (lf 4362477609) (lf 123709890928797) (lf 3277151)) (node (lf 88521223397517) (lf 35738356244511) (lf 1892455) (lf 88521223397517)) (node (lf 2885984291) (lf 40136939708425) (lf 1761463) (lf 2885984291)))) (node (node (node (lf 4630618117) (lf 95119098552483) (lf 6241787981) (lf 2089087)) (node (lf 10805715085) (lf 129205167055019) (lf 123709622493337) (lf 3162411)) (node (lf 18143619768329) (lf 30239992635415) (lf 12913153249393756520478) (lf 125354795368476)) (node (lf 3468267126628559306774) (lf 35738356162593) (lf 7449960491) (lf 3468267126628559306774))) (node (node (lf 40134925950981) (lf 30239724199971) (lf 53331750395977) (lf 141304157438144)) (node (lf 10403111059) (lf 1433647) (lf 122060556427418) (lf 3178821)) (node (lf 1269787) (lf 105565532782744) (lf 53332622835744) (lf 2064508)) (node (lf 35736342732817) (lf 46734143692805) (lf 7449927727) (lf 35736342732817))) (node (node (lf 110512261243017) (lf 26940786663461) (lf 6107619411) (lf 3195149)) (node (lf 117108525703317) (lf 35737416622125) (lf 68725718556701) (lf 3342667)) (node (lf 51129505521691) (lf 68723570860061) (lf 1876069) (lf 125358687682646)) (node (lf 88521223381137) (lf 1026937276964839556) (lf 1007715) (lf 88521223381137))) (node (node (lf 385041) (lf 8560118009301034123428) (lf 118761551593620) (lf 3326231)) (node (lf 47832447049751) (lf 97318524526761) (lf 139103053717709) (lf 3309923)) (node (lf 720662262378037388) (lf 69823350956087) (lf 60480052543526) (lf 720662262378037388)) (node (lf 6644129827) (lf 40136872591368) (lf 8389615675) (lf 6644129827))))) (node (node (node (node (lf 286739) (lf 93469629776035) (lf 8560226109437932765320) (lf 8255135803)) (node (lf 1433759) (lf 1400875) (lf 51682885648454) (lf 3211553)) (node (lf 118207768879251) (lf 106114751766673) (lf 8265136760400524181660) (lf 3252619)) (node (lf 1302559) (lf 69823216705591) (lf 128108608659657) (lf 1302559))) (node (node (lf 11074084997) (lf 125905424130181) (lf 14027432133) (lf 69827176546366)) (node (lf 7674638256168252833928) (lf 26941055082509) (lf 977398781112287384) (lf 3178813)) (node (lf 17593863929864) (lf 34088551759894) (lf 140202833862871) (lf 138549740404776)) (node (lf 999887088878043286) (lf 35738154827808) (lf 130307900350637) (lf 999887088878043286))) (node (node (lf 9740061028098951421956) (lf 10847144912193109418018) (lf 5436416017) (lf 3252619)) (node (lf 46731190509587) (lf 4228243495) (lf 68725718605909) (lf 3162439)) (node (lf 102815008792731) (lf 4501284810151336230954) (lf 8302034753247350751392) (lf 117660629778496)) (node (lf 53330676293657) (lf 11953940561512800755716) (lf 13503584176538450182190) (lf 53330676293657))) (node (node (lf 86321394720901) (lf 216195324652584968) (lf 51132995624981) (lf 3260687)) (node (lf 954848892909928580) (lf 35737416605737) (lf 139103322218715) (lf 3227987)) (node (lf 51131384569877) (lf 11658630518499585654812) (lf 6778552356) (lf 51131384569877)) (node (lf 123708011454621) (lf 179227241136199) (lf 679987) (lf 123708011454621)))) (node (node (node (lf 1335443) (lf 55528357404707) (lf 876635) (lf 68727664771132)) (node (lf 3288473609) (lf 10994736874783114616866) (lf 999917878962077846) (lf 3227941)) (node (lf 100615985488019) (lf 3959873587) (lf 53332690034719) (lf 1245208)) (node (lf 6375612447) (lf 69823216672799) (lf 128108541542600) (lf 6375612447))) (node (node (lf 13221666949) (lf 1026915284316102788) (lf 14832738501) (lf 141304359002337)) (node (lf 3422724115) (lf 97318390292621) (lf 8255152219) (lf 3309885)) (node (lf 88520954912905) (lf 106115288719529) (lf 1843297) (lf 1572928)) (node (lf 53328528793629) (lf 140750441873568) (lf 130307497500845) (lf 53328528793629))) (node (node (lf 92918464454789) (lf 100617059377319) (lf 123709085556881) (lf 3326211)) (node (lf 46731190509573) (lf 11879702695) (lf 68725987057749) (lf 3293511)) (node (lf 102815008776339) (lf 1532058) (lf 6913040483) (lf 116561655005256)) (node (lf 87046201075363972919820304) (lf 125908377215173) (lf 131407344877742) (lf 87046201075363972919820304))) (node (node (lf 112711552868493) (lf 97318121824421) (lf 50583239802900) (lf 3195157)) (node (lf 30238247673875) (lf 4362477613) (lf 139103053766813) (lf 3162463)) (node (lf 3394471141484863324172) (lf 11658900736126696652828) (lf 127558718357668) (lf 3394471141484863324172)) (node (lf 123708011454609) (lf 15436792007) (lf 2089143) (lf 123708011454609)))) (node (node (node (lf 2483101701) (lf 55528357404677) (lf 15705260236) (lf 17181941980)) (node (lf 5436219409) (lf 102815948431523) (lf 123709622509721) (lf 3227943)) (node (lf 1253401) (lf 3959840787) (lf 69825364451415) (lf 109961632350236)) (node (lf 4228112407) (lf 1581121) (lf 1925227) (lf 4228112407))) (node (node (lf 22541129293829) (lf 30239724216359) (lf 14832738445) (lf 141304291885280)) (node (lf 3025491222364862709779) (lf 1062946280693907596) (lf 14967087323) (lf 3277119)) (node (lf 7969822186296669536392) (lf 105565532897448) (lf 53332555735073) (lf 1835104)) (node (lf 18143888220177) (lf 1613893) (lf 8523735147) (lf 18143888220177))) (node (node (lf 92919001391241) (lf 1035923583082487970) (lf 5839167571) (lf 3227913)) (node (lf 117108257235091) (lf 1071953480082866342) (lf 68725987057693) (lf 3244363)) (node (lf 981886983952621714) (lf 35738222026781) (lf 6913024035) (lf 125358553464916)) (node (lf 106113677910169) (lf 125908377182341) (lf 7382630448) (lf 106113677910169))) (node (node (lf 112711552966797) (lf 97318121808009) (lf 120960776315076) (lf 3211543)) (node (lf 47832447000599) (lf 3288670225) (lf 139103322218701) (lf 3318163)) (node (lf 121506840682651) (lf 69823350956091) (lf 61029808365639) (lf 121506840682651)) (node (lf 6644080675) (lf 44535120453641) (lf 8523849851) (lf 6644080675)))) (node (node (node (lf 2483200005) (lf 125905424130211) (lf 6241755205) (lf 69827243663455)) (node (lf 14026940557) (lf 129205167022243) (lf 119311307448473) (lf 3244331)) (node (lf 18143619751945) (lf 34638307581975) (lf 12913288357932669026334) (lf 126454307012636)) (node (lf 10805829787) (lf 35738221944865) (lf 549499634860179498) (lf 10805829787))) (node (node (lf 22541666230281) (lf 56628540137507) (lf 5436448841) (lf 3162371)) (node (lf 84672462880915) (lf 3288719399) (lf 1810525) (lf 3195205)) (node (lf 10404224882845128286226) (lf 1531963) (lf 53332488618016) (lf 2080894)) (node (lf 53328528777233) (lf 55530236715013) (lf 8523735087) (lf 53328528777233))) (node (node (lf 900812294115631236) (lf 22542605918217) (lf 5839151123) (lf 3244301)) (node (lf 117108257235077) (lf 3288719405) (lf 68725718491165) (lf 3178833)) (node (lf 51131384569883) (lf 35738221912093) (lf 55531981545509) (lf 138552827412566)) (node (lf 106113677893785) (lf 1630279) (lf 1007699) (lf 106113677893785))) (node (node (lf 385055) (lf 8560081976655523119240) (lf 120960574849172) (lf 3195163)) (node (lf 10256632915856673923090) (lf 106114751783085) (lf 121510330736797) (lf 3211631)) (node (lf 990879889489084564) (lf 69823350956079) (lf 56631426072614) (lf 990879889489084564)) (node (lf 3615787041520735256611) (lf 43985364631560) (lf 8523833451) (lf 3615787041520735256611))))) (node (node (node (node (lf 141839281831940) (lf 1351717) (lf 8560262138234951729288) (lf 2072701)) (node (lf 11678236816) (lf 58827831877675) (lf 51682885648406) (lf 3326241)) (node (lf 100615985504407) (lf 106114751733905) (lf 1826911) (lf 3187075)) (node (lf 2214846491) (lf 69823216705583) (lf 128108608659625) (lf 2214846491))) (node (node (lf 13221568645) (lf 125905692565637) (lf 14832771277) (lf 69827176415294)) (node (lf 1204243) (lf 216197523944275980) (lf 1008925627905540248) (lf 3195197)) (node (lf 88520954929301) (lf 279253416822489110) (lf 140202833862815) (lf 1409068)) (node (lf 1318945) (lf 141300197630113) (lf 139104127639725) (lf 1318945))) (node (node (lf 9740205143287027277828) (lf 96218610196643) (lf 6510223377) (lf 3260675)) (node (lf 15944596496389) (lf 7449468967) (lf 51133398294557) (lf 3211591)) (node (lf 102814874558611) (lf 4501284810151336230938) (lf 9445746397716005191840) (lf 123158187999296)) (node (lf 53330676293649) (lf 117111747322053) (lf 140203773485287) (lf 53330676293649))) (node (node (lf 95117487743109) (lf 22542538801160) (lf 46734814781461) (lf 3293455)) (node (lf 954848893111279748) (lf 26941055115281) (lf 123709890977949) (lf 3342675)) (node (lf 2213753419977885646860) (lf 11658900736126696767532) (lf 129757943210180) (lf 2213753419977885646860)) (node (lf 106113677861009) (lf 127008023060679) (lf 67076786634802) (lf 106113677861009)))) (node (node (node (lf 10872832132) (lf 24741763391493) (lf 181426532859980) (lf 8389361724)) (node (lf 5435957257) (lf 10994736881380318609451) (lf 123709622509781) (lf 3309861)) (node (lf 819742003801809042) (lf 3691405347) (lf 69825498701911) (lf 139648178307096)) (node (lf 2080595991) (lf 96111964126363120197550110) (lf 128108541542568) (lf 2080595991))) (node (node (lf 13221798021) (lf 1368103) (lf 15906480325) (lf 141304359002305)) (node (lf 5570207763) (lf 130304007577771) (lf 8255168603) (lf 3326269)) (node (lf 6789122479188201341064) (lf 106115288719513) (lf 53332690051153) (lf 1638472)) (node (lf 35736342749209) (lf 140750441808032) (lf 139104127393965) (lf 35736342749209))) (node (node (lf 92919001325701) (lf 127005875314855) (lf 123709085524113) (lf 3350935)) (node (lf 10182728842672787832836) (lf 16040468655) (lf 53332555767837) (lf 3342663)) (node (lf 120409073901723) (lf 12550750362) (lf 7181475939) (lf 125357748158536)) (node (lf 88521357631641) (lf 117111478853765) (lf 7449747505) (lf 88521357631641))) (node (node (lf 95118293049477) (lf 92919941079177) (lf 46734747664404) (lf 3227925)) (node (lf 47830433718291) (lf 3288702993) (lf 123709890928845) (lf 3211615)) (node (lf 3394471143134332092428) (lf 35738356244535) (lf 129757741613220) (lf 3394471143134332092428)) (node (lf 1335331) (lf 1646665) (lf 1892567) (lf 1335331)))) (node (node (node (lf 4630585349) (lf 10773096719422698307588) (lf 1679437) (lf 140754468831452)) (node (lf 2951695242168969035784) (lf 129205167038635) (lf 119311441666201) (lf 3309863)) (node (lf 18143619768341) (lf 1499191) (lf 69825364451359) (lf 116558702215196)) (node (lf 6375596055) (lf 35738356260913) (lf 7449960547) (lf 6375596055))) (node (node (lf 22541666164741) (lf 56628003282983) (lf 8707854109071898083468) (lf 141304291885248)) (node (lf 10134659219) (lf 1062944631225090188) (lf 14832853147) (lf 3326271)) (node (lf 7969822190145161576584) (lf 105565532897432) (lf 53332622934096) (lf 1867876)) (node (lf 35736342732825) (lf 55530505183301) (lf 7449960495) (lf 35736342732825))) (node (node (lf 110511187435657) (lf 1035927981531652258) (lf 6107603027) (lf 3326217)) (node (lf 117108525670547) (lf 1450033) (lf 68725718556749) (lf 3260747)) (node (lf 1286173) (lf 68723839311931) (lf 7181459491) (lf 138552693194836)) (node (lf 123705863954585) (lf 954875284611965060) (lf 7382630448) (lf 123705863954585))) (node (node (lf 918828891648401540) (lf 128105521160357) (lf 990910679573102740) (lf 3227927)) (node (lf 30238650327059) (lf 4362477585) (lf 123709890863261) (lf 3342687)) (node (lf 121506572230805) (lf 35738356211759) (lf 61029808136231) (lf 121506572230805)) (node (lf 2886000675) (lf 44535120437257) (lf 8389615723) (lf 2886000675)))) (node (node (node (lf 4630683653) (lf 125905692565667) (lf 5167947789) (lf 69827243532351)) (node (lf 11879456905) (lf 1053937981860438178) (lf 123709622395033) (lf 3260715)) (node (lf 17593863946260) (lf 34088551858214) (lf 12913288357382577635358) (lf 138548935098396)) (node (lf 10805829783) (lf 35738289143856) (lf 16040943787) (lf 10805829783))) (node (node (lf 40133852274697) (lf 56628540203047) (lf 6510223437) (lf 3187075)) (node (lf 1220629) (lf 4228259887) (lf 53332555817045) (lf 3227973)) (node (lf 10404368998033204142098) (lf 34638710399027) (lf 123710025212065) (lf 116560715481146)) (node (lf 53330676293661) (lf 55531042086981) (lf 69826438324327) (lf 53330676293661))) (node (node (lf 1155085) (lf 26940786663433) (lf 12470404365078758055954) (lf 3162383)) (node (lf 117108525670533) (lf 35737416622121) (lf 105180088500219139439820828) (lf 3211601)) (node (lf 33537319477269) (lf 68723839311917) (lf 6778798148) (lf 139652339056726)) (node (lf 123705863938201) (lf 56630687899719) (lf 1007667) (lf 123705863938201))) (node (node (lf 148437157003280) (lf 8560118005452542083208) (lf 1761367) (lf 3244315)) (node (lf 10256777031044749778962) (lf 106114751783081) (lf 139103053717661) (lf 3285391)) (node (lf 990879889489084556) (lf 69823350956063) (lf 60480052314150) (lf 990879889489084556)) (node (lf 11208532131) (lf 43985364615176) (lf 8523833435) (lf 11208532131))))))
set_option maxRecDepth 524288 in
private def p2479467 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf7424648e58b36238e00386a105191f0e058813f0f8603fa415c2e510552086021882091c308d4118886291bf0ba42ec48dd8462082413348db8cd20f9246cc2ed0bb1235e2b68569085e0f5a0b4c4d5037e05a246ac1a10176044a3f2c3030fc9234e14a821b11a309241024709865e1c1c1d482fd0d46041c382470786020ccc1d44705865617c41a5829504a91bfe45984148df712342f783ea8df310cc217847c8d731ae41a646f5809a0292376c54f0bcd1b9e2a885e68dcb183c30584c909ba17dc36a46b982a2003a35bc6b90d6d1abe35c86ae8d331ae434c46918d721a42343c6b90d0d19ee35c867a8ce71ae433946578d72195a207c6f5081d01fe37a807e800f1bd400346c18dea1b02366c6f50d99191e37f86468ccf1c14333445f8e0a117a34ac7050d291a36382868c8cef1c1433b466f8e0a19ba364c7050d911b4e38486d28c831c2432046bd8e121af2353c7090d4d19b6384866c8cb71c2432d465f8e0e197a358c7070d611a6e383869a8db31c1c37646c58e0e1b122acc6fb0ab1199e37c855888bf1b9422f46638dce117a207c6d9081d01fe333807e8cbf197c03f464b8cc601fa003c64b000d191e3238006914b0bcc452485386ba214a2b5c5870ad51b4624e86d09027169c40947ff861a1ffa3e4c32d0f9122b631885270c5622b42a448cf8872175a466c5b9119715342bd48c988aa03d4243486b87ce21aa332c66500fd231631285d305c22312463c4590bcd231631185d303320bd435ac6b5071d230e07a83228f63103c3d886ee8c83190400348c18b72189245fc5d10bb216d417a87b2917b133430448bb8bc6158233fc2950695190e09f80070c8619fa45cc433086a0ad245bc10b091922d602d813891670a5c1a548b18a3214543d948af88ce11aa341c68300fd072603f81c90d07197c3838682915b10e42d885d6915708e42dc857e91531a4c345c7090d15229e31f86ba914b0b8417a88a387221ad635a807e8ccb1bfc33248a186720ea225bc4b70699227e034817a913b021c17e83ae9137115423548998bba1822233c5e108ce158a2b5c2230ad51f1e18387c6912f042c09b489588aa0f7c244489380aa0292448c60d111f1774235488d87ba222e22a8488911311042ec48878bea1832442c2950409220e22d8509090922062fa862690ff01a40ed81828c7b1c1c31e80068d7f1c1435f487d81ea048243dc0ed02411956382865490f30cb43e6487786020eaa43ac5fb10e7135430646db8db6103a438c4e9097521be22183fc90db11541dc846e90d7016c20348698aa615543bf4867899a11b242ec03310b921962ee846c90c703c4076878690c30ee441f485f88820ffa42ec22f04d1216e07a832090b30f7c2be46a3860a0bf404342f985f21a8c03f4857837214f242ac2ed07491986330807e90a70bb4424485187be213e2a68578909b0b941d2415583460552425c07f0dba1c1c32f4849837e0e92423c45508d92116220853c90870d5442046d58daa103a420c1b7074120fe2a6855e907b0ee42b2483b838a047a41cc5630bc211ba41bc3b908e520d61da84729067010c09248318b0e15a2417c12904f120b6107826a90570d4c1cf46d78dd6192620786490dad20a611a8381063d209e0218120904b0f442b648238bb61582409c297056d1e6e2c3881283af075c3cd482188820ff240fc5610bb6182a40ec23904c5206e11c8266845b13a423e422b8456002c1164153896e054a1c9c07f07261ad633286ff0d69028e051808690330f4c23a4817879a16142b64815844a0f542b64813843a15a2408c37b0c4d203e2fa8608901b037423d46d180a20f3c20342cf81460b3c043463f8c7e1b44207480b8b72143c31448098a9a1582403c2f7100b111c2ec480388aa121a400c5df0c4d1fae18087ea8fff0e1419047fd8bbe18323fdc7f70ff31fa404347f785220d2a3fac2ff07511fce1e685668fe316e42e847ef8c5e184a3f6c14701791b4e369840e8fd7086c13c47e9828a0d323f3c50f0c4d1f9617d80868fc717cc39947e1893a036c09847df8f761cda3eec28103fe0a0a3edc21d04fd1f662d585688faf093c13f46cb8dfe1b2a3eac5f50c151f4e1ae83a48fa317ec30647cf879a15b23e6c24d06551f2e124832a8f930bfc12682808f8f0bfc04347c58812101c21283da8f8719d433ec7090cf91f062d586128f7f133c23947bd86661cb23ddc54d0ac51ee622a846e8e8f18b43a3469f8dfe1a7a3dbc3850c4d1ed62dd85b30f6701fc20786610f631c2436947af89fe18523d6c37b073d1eae26787a9837e14e23d3c1a10176043a3d2c5b90ba51e8e0db83a48f4308e42bd479f81aa11e23cec4db0c191e6e0f480868f3301fc024865f0e0e19423cbc57b0bc60c8a3cac069057119a6367864f80fe193c334479389aa14e23c8c239063d1e3e0e283a08f1b06fc1d0478b8a9a1e2610885608f0f001c03f86410e121982322c0070c871914321478589d21e0e27d84148f030efc3bfc007081e190c38286d48efb17ec305464d800e193c326477b8bf60d5c30546a38cbe1c1c351477983c6074c043477783ca0eba3bac3b908d50806100800e8ee708e42bd87718bc60c7a3b7c23f0b7615ea3b6c0fb0a220de43b5c4870bca0c823b4c43f09a614f23b3c4c30a1214e23b2c3cd08e9) (ReplayFast.packedGroup 6 0x1aec0e6807d031a0624401882702420f8422480370ba217641e285c504be11bc4acc5e10af924c613588698c7a264241cc2e112b11a1e06586448b931b542a886448293052439545b7899a221a1a0c31d04d10c4e369896f12621eca0a4c1490e190a4e1e0821310710996122826484a30c344d24149812e1cc42fd860b06820d6c38883590e4e26b41ca85fb117e182426684c50e6a1b54318873d0aba02fc06180cb08ca060c0be864500d201bc03a81ef062616dc00785e70e5205240a18869082a1a8c043873905261724128455d8bf6182426284cd117e1a1c36e828886830d6c4d683950bf622fc30484cd0e6a18c439e89330b6a174c311862505ea06641c283410c9615742ce80c30196155c32249ad8ef61cb24d5c3570e5926a61868790934f0e1431249a5870a0d224cbc091024924fe22b846a8d0f1b4c37786db0d0e20ac3d981cd070e20cc08f81250c4e00dc28d84550f7203bc4ad45c18b8218922aec6430cc2192c419811f024a1af433b80370aba24fc1e28005132d15762a7855d0ac1268e17889a183820e924cfc2d70ba525b60d880f102451b5e2da862489bf1b5c26f496180860ff2144c5fb0c12131445f89a1051122fe26b86088dbb0bd404985d88b6f08c44b6831f06460b8417a81950f650a26092803d006e20cc45f8289081e1b4c31f87010d8e1b7c35d8449078a17442ec846f0f720b8412f85e107c215f42e24289824a00f408f883312c20c4c2ab82890b3a16dc4cf865f0dba11242ec826104be07f24cfc195031e0d224b0c125007a00dc08f8833133e0b8449f8983032a063c31e86bb0dba0f14224846f0ba217944b0418792d6268c17082f50c8606240c38827024200dc1308561124a15942f185e1016a256a45fc93310660494415803d12fa22fa4d0c5fb0c12133426284d712d6268406180cb08d2157c2a7877e934326844b5c55112d5268e2ec85d30126268c0c48187104e048422480370dc2191418a84590169268e0e686430d0a16dc36949a19066047c0928037007a267c17082610ac224942b285e10f66260c4ad499f8bb2174c22486e10dbe1b7432286d301d616dc32f499d8b0a15a24cdc4c50f65025e04b8722933316cc2bc49978f7204024cac9930c8a20b601b882c93270824118826291c30c7c470832093231a2410c48ad861a0c8244ec8ad1139263e2ee86030c0a1bac36d498d80de00c24c5c26b03e209a2128c25105a926260dc811e93030914134455d841626042ae4097812e1cea4c3c3830641261612282629307030c075811e93030c54322497f8ba61764163897d9096112204bc731012e18524bdc2e704d506d601e81b5024925e62d5872692ef0bcc0e283a492eb25c42e9497391de1c9a4b8c2d7075d025e04b872a92df0e341c5866092db08c41878323023209a24b5c20b0ac125a60ca811e812f025c3864967837a14f2481c5d91206111c330496586aa1e32270c6eb09c10056131801504d1258e32086450cc216dc36a49618b360d223b0c4bf0a711d2e2aa857c8c6718bc31987608e8f1d1c3a5495f88361064239495d85c20b242e9495b8db618fc32686bb0dcf0c4c37383c492b316dc2e94957887e132c29b46eb88da107423744e18c921bac27046e9928a197c33286e90de6146c22a87b908da1074270495582c611b24a9c9450a35025e04b89370e7a18b439a81c505e60e8c1b789518bda1ca24a6c3730741252e16f8371073d24de39e862f0e59210e31987349057180449e8389023d025e300809706ea210c41586250b621c443938949126e02fc06180cb030605f403a806f129619044a681af129f0bcc1d1494d926619824a5c13b03de0c4c007834902920a1420a85a70b4124de1ba89490c02189c4a3893692930bc40e083a2928f06bc0cb811e926f18041ba8627128a189449b89330b6a198433286d30de6146c423841d0f71251622b84ab08d924de1ca89358c3624ae2968638812f1cb43198735127224cc49580bf0192030c06587110306017c49a86610386025a49ac6010e6a02fc0be813b1286190449a89370e4e24bc39b494388ae12fc28584b2925724cc39a89390c02248c47d866112561cdc49a8941925e1c9a258c50f0e6502c625880b0871318040cb8388927f197c33086bb0c821164236846f083a0f1249ec18b031a189a321c683039902c60588642927717bc39c4097807a0bd42238096926f0c4c49b49398c02144c1c449378416154423385e6926b0ba4481c5d90ba610fc48149338c020e1c498c5bd0c4924ae49585e506260c5423783c10c8124be2d5861892571574492892b1071157610582130c8211642f3855d08dd24b6492856512570efc369490b86ea242a494c5b90c45249e29d85cf0c5124962a785609247115c25f846c924316d42e943898712189a48fc3b5086d0f261e485850acd24762d1861892370dd442149198362047a48bc63f0cb124561be837f0c95244e2d485a30829244630083750fcd243e2f5873c921b0324267846c92171804460490985d22222483c375073d241621c8548920716d436949018c961b241f148ff8a9a15f247ec50b0a261eca47dc03d0386049247cc04304d523de092811f007a218a47ac03704cd23ce22c80ed016923c622c846c91df16bc2d3841491db03a43ff48eb887e1eca474c50711cf)) (q (ReplayFast.packedGroup 6 0x16b42b84b2b8066100a594c3cf08ed2c9e33a8100964b06540914b23845e0caa590c53d0956147a58fc2f307491dd62668774963b12dc20a4b1b88ea00b423c4b1989221d9258bc3cd08ed2a1629c841b0a751c7e3ab8a850e3d2c56176835316270dbc1cf4b11838a2152587c1bf10892c3617b89a096170bdc1d14b09811e175a4b3c44712cd2c1e074832a960b19343674b03897a203a580c0070d1e085a57fc3df09092bf61df855e95f713743074af986c21e8a57bc16502be14e2088c11106552bd619781dd07512bce0dc853894b7296c122495582be2552578c5dd12512bbe28787aa95db03a4245496586de2592575c0470caa192a574c1c70c9d22461dc889095cf08e41924ab584422ad2572c5fb06b2182a571c0a906452b8617587b295bf0c44076832295870c345614add8882174256dc4cd0c1d2b660d383a2955308e45544ad784260f042b24ad58a921cd2442c24b11092b4e39c8ad190121cda567c2f30e452b362fa87e695972b2c1d14ac78b4a2b1a565c1c50e192b264778618958f16b420a4ac591821ce2437c6130866185204dc04110dd01de0be8181013601da561c385063d2b06065829291e3030c4784abf8c821a4c1224abd89f2185255dc29d06a12ae61dc8a6e956f052c0bf4ab580de0ae2559c6270592188a558c14b06992abe332867902012ab6268860e8d07195c36741cb8d06072a442c21b11092aae01e8a4a91e700fc437430b818623ca184c30901060c2a501c50f1405289e17b8a2690eb0d6c43a4a1985c228624d9c3590e55250e2fc89b291e70c44479416986c205a23a3c5ff128518ce31987469333115c22c864d0d9e1b6c1f0899895530bcc1314a45807a00dc5224aa7852e0d42552c3cd08f52a8e2d38612931303d44c44aa18e5e2a443994a9f884a114a006c00d00121ae254ec3df13e727cc2444a9b8b560ae2088c5f30221272e287850b13952a6616e85d2952f0f3454ac58b0acd2a4e2d18612952316e41294a8f805a15b2221c4430a752a362a6885895170edc1de877e9513143c3f385dd09092a1e2fa8622850f16cc143859c950b13f42758414950711ec23c842d07b1044605d811095030df42e1862494ff08941414a7d8bea230253dc35f0fa90f6e21783da94f325bc33085130c4d29de47585cf0b3929d633286810f6604fc301834682230684088427f81b6127423b409f84f6027c13f4a73844a0874007425585e60e7a129c3df0a1e15e42ed8622833b094c2f88254814706740514a47948e0c8a538c8650c1129be23785e10abd29b6261850b0a7129ae22085368b93153c2e44a698b7215ea51bc4c9146d299e0af81650a792996261850b0a6d298e31e86bb07851f5e19887d694c308bc13e4a5f81ba003a52ec331020e04da0cfc139033e04d252dc6950c95296616082bd0af5295e0f08a5694a713b45294a5783a2021a52ac08d011e17620adc15b023d294e2808414945f28bc3054a51811e022c29d495992b21212527c3df09152936377851c9497070c0914a49846a08c43c34a4784ba0482521c0f507be290a522c9c10cc1290e1918a418bca122244ac0f5112928fe0908a3d8186032c3204a3b818604821a0c341024528e62608a378bf2183251ac39f074a276c1bb81c70f6528ce17881c7074928c628885090f6528be2ed855e945b28442af4a2b86fa28a61bf87b2944f0b8c3d98a258bee182a511c5bd0b6a1eca510c023005609fa50fc4410fe1035e06b80df001d1e4e0dc8792943b08bc2bf4a1b8082111450b4a198b76175a07ec0a901f9285e1ef83fc942b19dc07e4a138b72213a428c5b910a128462ed8608941f0ed42af4a0d86be0e7a505c4410a75282629985d6940f23042ed8578940b173c47585fd0c49280e1d186290fce06cc2de8a018bfe240a4f5c9eb0acd27de2fe89f693ff115424249fd86fa27ee17183a293f316e446086290bfa23f24fbc5ff0f6527d6074848c93e717842bc49f189d211e24f7c5ff0c4523ae22388ea93db03d442d85e5090d27ae01783d693d311042eb49e789d218524f2c1c50745039e2ee89b881c3038400480e693c71dbc43148f985e623e24f0c0e913bf141c37d49dd893a11ea4edc37913b306cc1d049d786460c7c32381950cf203fa4eac3570e55274e32089d18d8e0f824e6c2d11399273e0a3834c939b080c14f49cb87c21b2436a49c98af615e411b866907c1043e0cf810e938f11d423c802d07b1031e01b80c7024927162ef862493870a74102481d84220ba440e49c1861e0c4432049bf87861af432949bd81ea0c924ddc23904d126e62878622936f0b9c43149b58abe178423549b3898a18323d1c2f30f45165e2cb85e6936317642e987b5888e10fc3da49ad899a11542878867090e045c29c497587060e04325489d89b6221a3bbc4cd0c1905260a4872a830f153c3c441498e1a1cc404b877d012e05244d683590e4e1a1438885fb117a1cd444e873d117e0e5430484c512ea16d40c386db017e030c065864d030605f40f7806f001e050c3518776913b22743bb49af8312065c29c489d85ae0c1444e4991862a231a414c2c70582098a342c5fb06b61e722aec21904cd0a262a7855e84bf0c3441441cd861a03c44c341878bf6182426b84c5099a182c1ad82890aba1b4c31f81870dba1b1c34286df0dfa) (q (ReplayFast.packedGroup 6 0x6fc1ae83a095d72bac39a4b9981aa297a4acc3df12b12e5e2878a6a93c327843134b95837e0d841d04b798e521cec5bc87329727143c1bd88110bbe17f42ff831f0eda18a429d82c711d52e4619089e111012d3e2fa837b110e2d3c408473f8b721cfa5c7ca2313ee18925c6c6290c4e17fc5114b8b8c52189c2de895713ed2e2622a845901fd2e1e028803093eb08e42bf879707ba27d2465c23911952bae575872c970b271418f4b83838e0bac1d14aed84262bb25b1c015008d2bae3918b7b06f62bac5b14b81858e0c7a575c72316f611fc08a8aeb12752636028898c96ff034c0824ae983662ba25bec88f0c492dee258872896f3143c5bd4a158e522de42878b7b0e750f6601483d88fdb14e450a8536820b04143f64b7b8bea2042582cb0507c52dde2fa88bf14452dc63238671019d2dbe1728a0c96db0efc2b24b5582962d525b5c09303951ea604887a8966716c4117858295db0f042b14aeb86f608e43c88ae70ee60c4440085c30a2603fc33a867913821994178801494532a0c017847a896312c439e4a0f8aee175a4a6c1b3129926361e887d7844e263239fc57b0bb624a2258c4b10e691c6e110800e89631cb42f884b08e2f161c53987d689631c6c39f85f307da1c5c25887e30a1e1ce43888a290a9a06fc02d853b08721f6e5078402880f016c203471b8e7e17cc1f6871709621c6c3ed805b0e6e101e1e6858b080d1f6e2f98aec8e371cfc2f983ed0e2e0cc4258871b15da016c2c584070fb60f440078103026e069c5b887308e7f1cfc2f987390e662bac287871700b62ccc0748af195e2121a39fc5f30e2e0cc439f4b338e2e0cc425887e9026e2ce4599473f8e721cbc39f873295db1ccc514c50f14511cfe287871d87be1c7231cc6390e7d2a46081800e8e7f185430984ed12251c76576873e8e2b1c745488714913b0d8444e4b65850a081259bc195090d2b2638880db0e61276606d871092232b2439347178e2e21fe2f887388e8705145b247178e2e1cd23a0c3550e551c5e39687170e5624443f147178e861cc438b80db0e221d045a6873a8e8306fc2f987330a1e2d1429c47178e2e1cec2f987330a1e27641b08b6b167e1c4425e887e8e2f1c8c3a187310be61ebc38b8740950f0d7442649d98bea143c44384d109822a0454389d90b7e1ecc0e383a50f53025429d47178e861ccc28788b316861ea43c2871695131cec59f85b68e871cb43f18317022a2a243a1873a8ec3142c3b044b189621cf2591c1f10af92b3610d87e504f12a262878acc8eab0d54388471b8e361d52527c24d04f112c639a84b10e591cfe24285e1164615f20e7c04f01b22dd409781cf010d12c65b785f116f61cfc074810b09621ce43978a4f0e651cfe5b7873f0be22ddc2508a8915d628a406d8b3706622dd43e587cd039e2db2514ca290e712dee24e873096f3124c3994a898a1e2ddc3994a298e5e1c4439983df037e094c2df85c31512220c0de8a8514511ea625e87a896ef124c3984b7580aa076c0974b73839e2cca5b7cb6f01d22dcc24b84430e652dbe5b9849716de2dc40df871096e31ccc2878b7096df1cfc5b9805b16ea0dd4395833106561fa44e787cd03b604bc06c8b6e96eb17c45ba8738967b2cf41cf4b7596e6125c405873296e32dc429c4b7388c217cc250461d8bb618742bd4b71899e1c425b7c249001d1f363e6808696db04bc027800e969f14c41d04acd8b6e13345b5473f8e7e1cb250ac09303911cfe39a873f0be20c5c08a873d0e721c8c39d85f30e66143c566837f169e1cc424e872f07be121404d848b08ba285448a4b4f899a2d3a5b5c88116d30e6429c4b6793ee179a39fc73f0e592d960e7817a96c31444245473f8e7e1cd25a3c08b03951cfe39f873c95d71ccc501c9110e551cfe391873f0be617c408a8aeb093a1ccc2878a0306fe0df439c872f0e22094c1ef81bd037e16fc441864f150a1b6a575c7310e661ce418b874396c2202a3a0c727168e1c4239fc7af0be62bac2f88317022a1d0c1ba874116c21cfa3a1c7330a1e244431485b90e852bae575834b053a294c5a14aeb95d61c8a5b1ca030e652ce619582d106952bae59c8aea94070bcc5014b39869a052c59c489f828e227c0434aeb8be617c42508317022a273c57587310e662d865a28b4f86fe143c42388030a7203f40e3867712292bae1f781150e721cc43938733001e2d3c172850f00220e8c31481b3038e170c2bb8aea96bf0054575caeb04d12ce64778b3896bb16ac2b74b5b8c721f025acc72716af0d743884b5589da05f25a9c5a71671110e2878802837b06f42214b51835606ec32546cd8d9a1a5a4ecc37f13b12d3e28789fe969b13545a5c361110d2d261ba872a968f0d741728848968b12f45a1c6390c291ebe31c87ae9683051c0074b3f8e760d7c3934b3d8e560d4c3934b3b8a0222be0388182906f0ee44578836967318e43094aef836614e2335c9d50e7518f631e866a8e371d6c577871a9663034c5984b3782061fb2406c0d90096076c09841e787aa20320eac1e703aa021a4c6c0d913191f6611187d8966b0ddc171839e9667076c0434b3181b2003a3edc2490fb5015e02b8086849f0cc4127832a90ff21fc3fd4795860616bc3ca48e981d223a2597c5a30add0fe620e83f88e3f11843c2871e87a70f4c20a4b2d87a6) (ReplayFast.packedGroup 6 0x17c439c85b915de22a2457c3750e5603f40a1810112be0d2c303870d0e221c8c27c81df1562273c3f4898b0e6e2454044808705320a6c598800f115e105248ac39706fe0df41bd8375122a199434a86ab130a0daa4c5c9130c3126163c5896b042226124afc0fd06fe0df4080852d159e0e940b3cb6b0bb103f61bd872906ea257c395870d066217cc2f887330e7203f417b87a481fb1e941cb839b06fe0df4330865b122a19dc1bd8101074a0bb439387f7069a04ec00d80bf01fa075c4f9872e803711543dc86eb02ce006c031495f86ea1cac0a181010e462b3c4af808903762a1c39388b30fee0d34043814f082a13d450a495f8e460dfc1be837b122a195433b898b0fc628ac06680c502ca257a4c5c6770caa1c8c1d287e3131628ae22a88470dd6131c4d1c9210f65262e06680c502c2257e07e86451136222c4c583f3008d1d8633286f30ec2254c31189a31446257c2ec416d8cca1bcc3b089530c46268c51184d902da11ca4d1c457098e12ca469c2f7083f06ec1d2416d883e05b23b0c5dd11a513862708627128e1d824cdc9c1064124160e081010a5a06dc064889d13fa03d407886650de6254c3138b8d09b22192469c6eb13ed22760db80c9023d050e0a1873a8bdf18a431c85df0bfe0c84241851a828717d446981431102189445f85b50b7a070456288b105ab17bc39941c183822c2a0a1c3750e56050c53d889d06f617d430d83950c6e040438887270e521f541cb82d48b9717c456945498f4a21fa16ac8b31562105427b861b0be21ce42e585b91252175c28384390a92074c3bc87e5049a0a4416a48d38e1a234c33587d491a7040444e85f514f61c4439381df0cfe2cc45a084bd0c1122a638687110e4e077c55888d311662cc45d344e18bfa17fc27047618c4a189c2de86e889c3177427041438e761c8c5d785f5174a040429689050286253c31286270b7a07040d782f313b62ddc4a2811d131628f20a1ca7b0ab60bcc1bd837d06fe266c1cc8761028609a4135898b043222a412241438bea22fc17981430bb1266e1bf837d0bea22fc4438a251346266a482c5f50c360e5431b88bf120a28ac39b49058bea0bcc080894f120a189a515c2f314552ebe39185f50c360e5431b810105e62ebc31383a3120b141c0d38904975f29ec2fa879d06ea1c3439587270e2219fc45981df16622ac45d3cba716812eb63698692920b203c2ec84bd120928ae490837d06f60bcc407896b0bb2131436d8699048a09a40478a2a975716e417985d297530dec4604ba789ee10525d2c5b9159e174a5d1ca6f0abe030c06585c8973b157c14485510ee22e6e3698b938d26090a4edc1af13b51b8e02386e308912e4655e8b570e4e184c30a886f0b4e139420a4b8b809602920e5c18d039526064c5898097070d140fbc1f704852d0633f818302fa01bc5a04a2b85e624845154b79808609a25b4c6f70a35050e01e804312f90436086814301792bbe17685d283af127c0eb81330272041c02b4aeb89b20efc23548b7892a22da3cec3610f3927ce38e83df0c4227ca502c71d07be18842bf410182021cd24edc1c10cc11e561a688b302961fec3ca8414935b2b3c1d143d7899a203a014c02907ad040630d839502011d860658aea82031d84082870d0e7607142fa84cd0b6e276c4d6873316d209640808aef14092da638681c50e46253c1bd8b538be61ca25a2c50116a513862708864924f1abc36d47618e6a2da40e2876116f228d44938b4502030dfc1bd81c513fa14e429e88f1108a143c22389150cee0404091811f00261e62493c3a305ee249a5bcc73516d207143b08259159e0e8c4fe837f12052da6082870c96b7288c2e8457b858a15ea5a9c5a90c311b8e32b86e2969f10fc4b14b4394a2048a575c03702492b8635f83c28567169c14b82b2956f13b455b4a89877e11ca51ac4cb087e14f2493c9fd07462e3c2898926942b16bc30c4a05940a1892503c41d0ac9276e2ff850b16d2189a082c1050e79241e4ed8a2515c228d2331c66311151f5e0208a488f1b016c1e580308cc71b1c1f14105820a1cd231cc5b9140d086e10d824b04f912c61768906820b041439641e78c9a198a082c78d09622de425886390f1a2854575873b0e522d3c39d837b169a1c4406d89d5167e041433f800f009e088403781e700621cdc1da83cf17221ebe2f1855e8e2b1c5438c478d896218e43d7872906f61f5c3c687108f5f1ebc388835d0e4e2d0c27484fb16a610523ebc7af0c731cc431c8aeb09621cb454487290fae2e2c39947d78fae1ca2544c89d0e751f5e54481150e761c4426685b716b627542f2831116fe19fc235800f173a0ed402787d70e6d2df622088d88c731cc431c872c96f707c41214b5b97162df231ccb7b022a2e2c3998639168a0dec5778b5b0e6e2df42ef8311100218945ce850b037e28125bec37b17422bbc18f8b7d037e29b41d18b930a7918e65a2847f06f61c9c5c18b9b022a2bbc5be8311173a18e439b4b7d863e2df41904b9d8bca0c3c236846b07822dc231cc37b0c722e72577c51315dd28161d1853d058228125c9c2bd14092e2e1bd850f17261db40e38b8a9743071c1d180950a792e7e1dc855e973b1c9c5cd871096fb2df423685dd1712189433c82c70cc92df605480ff0cea19e43368665019e0b1c00f8b7c9737)))) (q (q (ReplayFast.packedGroup 6 0x1cf415787110946227407a8950855f2544157859f09461cd444a8397119214242f489b10e71167e4b486a08a3b03242678846896b111c29e42af855e2542257c415096a1852157c4a301ea2274586889508aa0abc00d837701ea2324330864f0dee12bc0e28a3510762c7c0918a3101962a0c3cc859915b912be07a84550dd2147406584af15050b4e2cf82d30b9925a63168abc8ff7115c23647798422098a350c2af0e75128e2f58732889b01fc35086650de6192c32a81251246113428f828b1416000c024444d8cca1bcc49181250a3e14ec5058799002e11bc2ee85e114ed10de2658a88855f006c251873c805b062c4b440238c0e0d844ea8b3f06961c443fb87fb116619fc03489cf15621de420a800f09ee11345a0802d004610dc15780a4912b06540cc8802894717b44d083990e5227b439a84cd0a7a10e423081150bd617a439984a307da1ce407a889b112a048c1da8b2b0e5d27b64d0872906c21c444ea8607167e0d7c1cc85eb15620d2c3998297052203d420a877913da047a4d0c72906ee0de44d04a83947a29064e081f90bcd28ae465873693db13dc4e249a1928628944f087b3144e26824f5c7b10a3907e60fc832293c3135c30749c5817e2616388894796821c9a49fc5c90ac5091e12382048b0717242af44318b061ce2014c431005124164f5856887cf1ce41f38732916f0a8459f47d786c21cea3e7c4c5127d1e5600d87308ec3011c135471b8a1e27b2382c30d10b51a6627484148cb722c45c645f189520f4a2f7c5530af10f5607a83d48a9308bc46645178c0227843ff44e187b211da1eaca4110b50b56255845b0909059e07a816716660c92101c58b0f9d075e06e8b28833b0f540ce41bb85e2107a0cec0dd08ed00be017800e82db00ec3eb410180b6013c54140e1811609aa04bc6990e05006e23080fd022a050c303801b01c20404395891b0e2213e404b825909c2032c30088c10e7217c439481bb05a9025e5678ad9012d03865a4801b828603f400d810101c2138405f80c301961c4427c816d0e4e2d043fb877882db070417683a3034e06bc5aa898b0e6e2bbc2de864b0c8a08342a8856081c3006c0a18711139e03840b687270cfe1c6c3ca416d86f6152439440e186f61ca41a6834b01fa04541ca833b02220b44101819c8037050c07e81b7019217bc12c89fd024a047c00d81c107460bb4482872701c2251c31385dd0bfa17fc43286eb08de18fc25e80170ca224bc0248ab90e6d03860eb851711e22aba00dc37f01fa06dc0648125006627f4080852d0bde118408a815701c2006c1cb835d06960d343938291052e0a5409d816d011200fc043872f029a053c007841504420f2c039803082db28ac3b0401b86fe03f40db89fd01920e9417b82ed0cc2196c1a6813b003605b22f7c0fd036e26b407e80c9036e04541ca837b0676047c0748723150e1ca43938b390e09138607e81c1020214b40a1860709c1075e06480f30a2e211a0ddc0f510b6059c192830f138216f45c9416d86fe03f406481b713fa040429682f7072e05b20b3c9c510b503f607e816702862bf4080852d037622dc0eb8b0b0e4e1cac186860115861ffc4998ac5071227cc39b85ef05ee2612585cafd0e4522de15082ed1679059e07e81010a5a06ec0eb8b0b02ce04040dd81430e1a077c45b416785da0e8c0b385bd0ba52c2e0dd87108bdf01fc32786650d2e1bdc33c85ef1712090c0f881f916da2d9a57ec2f30376040429680fd03ae08d44c2c3a302cf06240b348b78e221c9c27c88b68313062449e85df064106ee0dd874115f922be186860117062b0a0ebc1d70e5108d62de823517091ebe0c9818f10020c8228bc4c709b22e3a0ddcafd03ae03f428b83a303762d7228bc35d0286040416b82e305e622bc4c28b0b018a033439485171002189c18f85db0ac207c45804517832e145c19083bf0f5d2c2e080814306ba0b5c1798985115e0e741718b0b09b2057439485170c52066c2dc80fb17370b5439c49858e4626143934b0b85e60b8c54487291616145e28b819706420c942ef830f0c4a23042da8b9a96bb2bf407e83a302be058c0d580fd020214b442385d30b7a193c37b8953161721943134afd83ae03f41cf83a1035622be0a182ed05c60bdc0808acf0e521c9c296864f0dee17bc39c89f30e6e22bc296864f0dee17bc39c8afd0a2a0b5257ec64f0dee2e3c28d84d9077e226a2f7c5b90bde23024f9c5870fb1075e0eb89f295a716e457749f381fa1cac30085f11589072e1d0839f0122072a4ccc455133121ae2c4886a92bf087c5ae490786be241a143c603050d052612c814890d7125c435491589da24ba1ecc43107b1075e0eb814302021c342a487270e2213e40ef88b78cfe2cc45a0454985da1522454c5b910fd075e0a180fd02021c34454891506ba17c439c85b90c72189431483dd0bba141c45b87330a3225541d189fd05ee075a48ac14301fa1c344548101073e0e8417682f705c606ac0ebc2d706621c9c33087f7122a02fc06680c503ae1904397895f130b1cdc497822309ea1394159841492bf15445cf4915922a13d427286fe922b24bc39b86190b5e169c20a84a9171e136454444718bc211c2454c8a9159e0e8c0b1815f108e1f8a457c627171a176c57e48a9959e0e7a07ec37b0e522d2445780fd0202) (ReplayFast.packedGroup 6 0x3cc0cd42af86be0e940c585d3055e0b240934bc18d7a0f0a50bc3df0882285c244848b0072117428887869773022c321431b8bc60c6c42c47f38b0a1fca4d4c4f10c2922be24f81eb0a951cd61b089a88b8306e42e04705870a22ba1c3c601070d18ee0c587048313062c0c445a58666169231ac49d1771042e197810a820b0cb41d64083810604120ebc49d03ad14b62968634894314b425045058a5a1412281c52d0a05129e29684a68c6314b431d44518a5a1142295c52d0a5515162a287348a8f151c39a45438a861cd22a5c54b0e6907a60f4873483db07b439a41d383a61cd20ecc1d90e691486290873489cf139c39a44e589ca1cd2271c4e30e6907ae0f58734891f123c39a4495892a1cd224fc49f0e69113e22787348a7f14fc39a45278a4e1cd2291c5230e691496292873489df13bc39a44f789ee1cd227ac4f50e6913ce279873483bf077c39a41e383c61cd227cc4f90e6915062a087348937126c39a44f189e21cd2316c62d0e6916a6318873483cb079439a449989321cd21e4c5a907911ce61118738977f03d4245482f8876134429e4345870a0d122d2c1d5049a20bc43c42b7852e169415b4995932a09a401e864a94ef10641e18a7708912b8630585db0abe15843078afb0dca008426d8ae0904b162c4124bbd86b21f525ddc29b010d2ee61e68203043a089400780d508f52ede1ae8854976b0b8c1bb83a281470cb41d5834d075a0bfc0514bb38b462a5a5d8c1d5026d2ebe15185d2974f0ccc5d2c7c7143b041c19547758b720f7c50e8774973f0ea41a681450f8d2e4e07a87fe972310e446f42478532091a5c6c27b04f201642c64b8585a617a2583c0c9108d1d2e1f0874a9133144c49e853890630ba42e947758b722c1c54e4573899a22643ba42d38ae60b4a39cc8310e71059e0b3873893e727cc39c421b84361ce238ac5730e291c5e38b873890d721ac39c424f849e1ce2442c8850e710f261e48738933b267439c456b8ad61ce23cdc79b0e71205e40b87388497092c39c45c78b8e1ce22f4c5e90e71161e2c387388b13162439c45858b0a1ce212bc57304ad16062c0873887db15cc1f6458f8ae6163a2c6c5730b190fae2b983ea8b2315cc2c84b83875e0eb4180833888a713143fd416182c2048a215c42b08a52dee355836496db098c04682669037010c40d4b67967226c2366c3e30d9a090a5a1c1c316852d9640480210abd2466078891896bb0d6c3be4b0586660eb204bc0970b89225e58283a48217016c085889710f207525abc7090fee0752532c44705ea176244ec44114ca2e5c28784d30a7606f40d68a23113a175a1cbc1bf072d04ae0ea812b10f1101e24e840696ab016c19982829657133c5954b49944622742e94897892e225a5a3c333075529fe0278a7e9683124c23c4b3f8cae1c0a59ec361083d2ce62fc84c10c1120b6174882c846b0e2c11a4025804a02923dbc6010f6d215e078811f005a06343b547bf81e206a408f45c1899e0324092811f0f7e248c432853910ae0fdc04780f1002e10641e286bb0db2197c31f851f07161702599c4db101d2cae0d6853890af133c42b4b2986be28ba592c19706412c2e1168414855f2894305860f0bb217e429a82ae960b0e7c131826b03160b145a349598422207a04dc23907be256442c88830afe14442f185550aa61dc419182c901f2026a57ecac70add055625c815495b30b8417a8664959b1354543409b81361ecc330843b0c8200ec1fe4ac586460c7c0ca80fe883f2cd457d812706f226a2093ca25146e2bec3d98a27083d043e09380b7021d097612e8b7a957b16ec11b857e956b0104557c2f504d1145e1c28516934f18044d34a4b807e292a05cc0b906992a2617a82e10f652a1e1b1860e950717dc3044a778d7e1b8251ac3570fa927b60c58b46868b0c3418f8345045e2d924d6c5d30bb216ec5b548cf919e10122f7c5b30bdd26a651b839f074206ac51347d3837e1f4a4d0c0c913110e1e1c38345058618924b4c4551006121407c8b04927f121c24280fb12011de6174877891df16e411c8796913b188c31482bf13ed22561248acc90770d843c7c4d50c1d1c4e1b789a88e0b0e640e4410583d2075408246f583162c92374c43d088a2e3a350c30d06de216a16dc37705b62832343c0230e61167e309861509d223ba226c5a50ad10e5e26a884486d70d7c58842af8836137a011c01b0e7a17b401185eb055e1cac39487050e65008e2f6859f004606dc38840238b3e0cf40118397055e2d5c34383a306d60324394844d0e690dae15783a305c607041cb8b5706d61c4a343c023072e18b45c8444d85ee0b8c157894f0036047c07880f50899167e2cf81c50e6a25a4011459f855e0e8c0e082ed05c61ca40ab833d004625a41b5c2af0c0e0e5c39a836b0d521aac33280f113060c8441d830f0d0d008e011873b072e0d843884023872e008c3354171899612fc234893e80470abc0118735038a26b41cb8171167d008e39d8023072d05c633f89cf06962ac41a6800f05220a5c20a814500de021c1818ab5085210bc37a8171009914265088560809b01341108030872f006c39e8397036e167a1cbc5090e2225a439d82af074206bc1cb45098a121cd21cbc2af072e0e7a2e6c20b0c81167e15783a08a130abc3c7439793c2250c51342af8036)) (q (ReplayFast.packedGroup 6 0x16fc1db8bad0481040e081804f093603f40804103809e126c1988135033e04e408181df0252003c44a812a837b13c423c41298662013c24d81350206002c094802f08f504a6198804f0936067c09c81e9010e077c094812b96b211e4278873b0bda1f5439e410d8dd625144f540fd817a1f8c198811501fa1cc4203872f0eea21fa05ec5ed0e79013e3f185ed0e7a143c02780e9090e177445489b880ab0884393404f86621f2c195824d009e1c440868b7316620152027c04f010717b4136405586621f8c23f8274809f1f8c19887cb009e003c06a85ed0e7a015405e8a0280ab0154041812e809f06fc198804f01ba04bc09a849d0e5e17b43f18767049e0cc439e80830a1e094c3e68a85037a170c2df81850f65043619887110256073c06b8087021a003a13ac133025e016c250426f80361cf2136c7950e7904ae3888b3116e902f605e814d0f9904a617d8a4e82170cc4085826f025609d409483a883ff0f7c397410b8be607fc198810b065209b4095821d10fe081c568426d825609b419881eb027200ac54885a484db07fc198840304da040c1954403825608740ff8331143a1f1c140810b10fe163424f8329865603a42f6873308861cf2136c00f10fe04ac103822515a107fe095824d03aa0cc413683a88217042c39881ff025621fc19885f308061b44015832901d2041c3e38281045e1ccc3ab872e83ff04ac19881ff174a1f72368c715001d100e43f85f307da1c543e481d5066212743688a5d001e1f1c3ee410b90fe1c84085858b07da1cc424e874d080610e42f6812b040e21fc40487f10ec5169619885a48e9b162c1da874c8e9f18044dc474d90fe04ac10387de8e431cc43908715001e04ac43f821d0b191c8643f812b044a163238ac10301aa0ca22d2c87917610ca6198887903aa04ba137c12b066209bc19542738e2a1c82138c05b093e04da095c12b020a039c2d2412b84e60ca4139824d03aa0cc4095813704e20ea238dc7c7075109ce1988ba70ed504ae095833107521c6c421849b093e16a424a812b10fe0cc43e38ba7020e08bc1398271025e1d3405f874f151e235a3a7c87f0e9e1d6c43687590ec51c6e09583310ea61c6c3e38ba7020e17cc1248271025e2e64250475390fe042c1f6849d00b604ac198871b05ae1f1c5d381070bda08bc1248273025e02fc441875f0ea62cc42dc8719119e133c41a488390fe0e54441852c8e3704ac38d4883900224da3adc75b0ebd2096400875b919a1d6a400c50f0e7d1d6643f83310ee91d3e3a788cd0ea11d5e1ef88590bc212223a6c5f30bda0cac296822f09361d643ab874d0ea617d450288c08ed716941d4471b86620ea238bc477153e0204050813902621e7c5a0832f0225101e02d85f3080e0fb438b4577973211ea210c49b09e21e7a17fc49f116907de0a7834e82db117407c848681cf0bfc0ea400381ce1cec2fa800307160e344dc880f0982134451189bb1205039e0fb816d00060e2c1c6837b01ce26ec4024369844a2092154ca010a71039e28782a9120224fc44180e70b6a288c4758a850a6e134c0e442a98a1e22740e48a0a83ef05b4001838b071a143c07a848709162d0c2ee845b120226e40fb8043169d07de28780f50916000c18c832302da121c2ee89b907160e345a1807f0d2e25bc353890108b6181c1c2837b048607dc0f88b97113a288c210890306d20aa417c43198bca0c6424344858a1e178424285db0aea26e20b6c0030a1e2bc418e873e80f3016c24e813880071c6c287876b0fce18a440080fb01f217742ff85fd063e1214163857711d614dc03c865f00fe24fc4fb86510d2e10741ff816d008a000c12140798a1e18a4400831f058e01e2500c0930a6d01e603c87e7137628025a7c44114d6288c20e83fe9377143c3d442f185e226ea576c32d108604140ec87c70755291608f8bb9024117562e285d48e9703d4078864b10c61b243a54471819a0f042388aec94772a0c4b586090bb6157c576878091eb0c1403382b882e3084c47a411d95820474131820b15be191451d8aaf0c9605c4491811912ba0c920b8c5d9169e174a08eca3b155e2b041708261124a2f6c08e8923086e2464544411d823204740b88323064a14e40cc8a4494772abc560896d147609a410582e1147f218c51f8660955f00f45574bdb88b2030c375892312321eca51dc96d04d6099c17082f50462218c51d8a4895eb0d3457a811097a310445e842cd859a095a5ecc3b90abe2ae42b282890bc2154400e80c508d6193426384d90db518462788610806b0bd401a826a8e2f093c0818716941b0abc506485d8a0e10e42a1443183c6021a204c43110ba10222b1c215077a158a5ebc1850f8d1b0640e82e9042212c42ec85d304d620a40c38565088210fc00b85c507861b043804bd585d2084425882350bb209ac3c48565088210fc22380170bb60f0c35e8a78813f153404488090abe1764103821514ee0fc41f788ff0b1a08bc04f44b184220ba413585650bb2295400b83f714ed0d4e1a984b097a70d4c5884bd1882614125e7c35b146d21061b08840970b0d2c5c2862a83db07640f68086936f08e4021881b16f2237410782d9136d2f360f283ae80b3016413e44f589ca13d420a4bcb89c61d92365c6cb0de52f2648e8bc7968a10525e2c8a7078526fe4df80489787) (q (ReplayFast.packedGroup 6 0xe6e1e6859915f90dde1bb82f30bae09a404783f516bd0bc654984f483ff1ccc0ff857e84e72bf4393404184721e5c3d0857f0ee606542aa827306ee010407c848305e609fe00a82690c8a294432540418ee609cc3d085550bc608e43cb81950afe232c1a0811504fe0ddc1bd823900820e6c0e38263002a1a2c10c404184720104332807f0c9e1bcc33c868f0d9e0d0c56283e100020fd42ae404180820bc213fc2e504fd0106047804106861b2c1f04343964214ea139c83104e61e842a985550bc2176c3b982390f2e06542bf88cb0682045420b800301f2120c1a18263002a21a21a1c2bf05ea2b6445286ab068617c44758b390966130c1b645f18a6e14ec0b181c8882f09fc15f82f50c9e1b3c56e83e084ff27a42eb83e1088e1b3c32b845e84e728ac3d085db068209fc3968a2b0f42154c3b982390f2e06541a08259062e1cec2d587ef0c261cf43ac87cd046e09cc24b85d7092616445448417120916ae2d588e70ba509fe3bb88730c1a12f4398871101b62d04399809b0e5e0f3413f43418e1a0d0411c80f50f2d0d063868239155e28ac12c83410f421e5c1f7804316f2206c2a980f1136e164417082070e4e20d4008802107fe10f446b856d089a17c43d9434184722abc56f87a10afe1e5c2aa834107c203c4170866886832de400a89d2822f046408b827906820afc43148e785d21c9a3abc54d14261dbc3ab48e1861a179a467c2ef0e39231e1df888f117d22d61d383208ecb12643b248ab89e21862160c5d905821742314c04f0e5115e63bd872a8447162c1118b54846f16e42208447087e1f34455873f0c52188c11b85db0bba17f44fb85790da60de44e848ab8b721104223843f0a1e144c4e4855311fa272c55e419b8a260e344d787af0312066a331c0f5147a198a454c9150e4d087e10f8726913b088c39347dd8fba095a44acae50e7512b647585d0850f154c14343798a222cda16dc72d06be183c396837905b6106c46c437986be12b430542db8e5a0d7c51286d305b622541768b3d073e0e941bc89db16d6236244ac35f14720b6c55689068f632ac437f447b88f611e41da84bd14591bee423889b003e033a1fec4d10c11023622086d30f661b1c1f283fd011a2222212c4530f62254a087c55b091e24a42f984750a0e1b444e386fb084a043c2a248838a32189a43ccab305521982119c555046629a242ec43915a920d611c87a10f2e1554431423f87be23cc52180f5047a08fc50b482587be17bc52c8a3101e520164898610863b008c3864171863a2abc0b888628ea317d430485d10c4612f442e471583e6085a245c2fb0ba509fe25e84d504fe1c4206bc0d70e2110d648b806288232cc43884273847223bc39f8801115603a428388e70e6507a626688f1167228ea088c54d07720efc4cc40a395da0cb42f6810b014621fc1a5834d03d204442458435139a104420985a3123a12f428285f3152e09cc550870f0e2a1d42245c10b065a0d34088822f0bda21fc57685f3104a1cf221ac92f0602088c54d843505662c7222dc64501f6192a079c3df15fe122c22d80f30f651f7e2cb86d28fb7013c38647cb8f9614f23e6c50b13dd1f2e255853a838f06cc0e386608f930a8c40447bb897e11aa3bec46b08b2115c3bf457b859215ea218c48f0a2d074e0e984308dd31ba42ec476b97aa1b023b1c2ef10091d7e10e82028e9f16e43a7475b8e6e1e2c39147598e6624dc00187288eaf16e41f086cf0fe2174c04a843f0c9e0e344fc41e9865a07a45cf47538e52000c399474d90fe1ca21a2c60106891c860cf872c8e3b11142ec40e781ce2c1231cc5b91182177c31c832111d218a2198c2390661110e0d8838d08851c560dc8844863326f418c83228a57031c47b44b98972068c29546eb83561eca368c48f08f1166624c8bca8b2f16642cb466f86ee2e0230ec1b306f20e8a163c455100e0efc1e085c3176a0ddc17185d30bb20b1c299831f061e25a22e1ca31127d16964d78379064112d60e384b488bf2d8c134444381e21ebc289819a880f07bc43144038786007c00b8124874f008c5d089af0c9619bc33b8b8908d611b400f80a9019d0cc639f850713e90cae2e882c105f10ca60b28163023d0986545855e808b11042e882c107fa295413080450ca2197c07d8b6085f7157c144854d0b890b462838afe859717dc2fc86d484f3004c00e826684eb0c4457141cf8ba6073c2e842538622231a127c30f12de2382124c6230c4a0e3428d422183d60eb20f4c34b074e295c1688af4839f025417c419f908626a209ac54d0b72284c2af83f10ba104ae2e1823706fa2a0430e862882530f7c16a848915fe1b4c0798a4c8207096c2e940fd89d211d206ec0b301ea117a04fc1110699020e395866b0ef9013e04180fd009e1f8c23f8129026a21fc04f80dd0e6e15341f6849b0fb6163206ec44f0b19027e07e887f026a04a4198810301ba0354007812b020e2254393824908c21cdc027828105ae027a09ac87f009e03f439b81290662040c06e80d5001e04ac083889501b62d642f6873d010e1f5439d84f10492126c23a83b5026a09e41658204826b081c3dd412b8206037406a800f04920cc419541298206037406a800f03de03f439b87e306620c5c12c803300b61cbc2f6887f0e7a15341ef871d0a2a23fc2bc83fb0b86) (ReplayFast.packedGroup 6 0x1ca416d873a8a371cc400d872c827f0c3428d86ef0cfa1b4c09f859b13491dce2488aa483bf077c388477186020eca3a5c57b0332073a3a3c4bd09aa276423b4745840e267239fca550f3104863cc81208e73070c52a81248e4f13cc38841e583ca1c4204bc2110ef220a40c3896b012e091238cc3330e451c4e1ad87d08c23210c308470f86be183a26fc5610abe08541068a62883b107426f441b86960d3409b8151029a021c24a85ff00da0ae21fcc2ed14190b5616a84df08360fe2157cb6f05ca0aba111c30104451c2e2fb88bc8e1328443c4470783d60f52376c6030dd91bfe49383648de716e4378c99f07510bf619783ad03aa0bf41d546e7846e1fc236bc0270e5509ce10f82728327064c0b540ef81de030408f46cb827e19f4330463b8d7e192a2dbc4cd0bea143c2db87e70a720aa455983630c751af63ee82808d670f3c24c84f108e91a8e18689af130d1a3e22c80c508d91a2e29a85d88d0b12d44928bb5146104461e081108cff14942b4442f885e10cc23a41ff83fe1c9a1cdc39b0e4d088e11187268cd31ec43934657942a1c9a319c8f50e4d0ade15b87268bff1f9439345f18e721c9a2b5c56b0e4d086e10d87268b9f221439345af95461c9a2d6cb570e4d0a865c1872680ef0a8403b404d809a1c9a2cfc59f0e4d113622687268b532a9c39345a793e61c9a159c2b30e4d165e4c687268aff227c393457592be1c9a2aecb2d0e4d154e3ec87268a4b2b1c393451f8cfe1c9a184c2a10611130e43b8726895f0a844e644958dfe1c9a20bc7070e4d102e351872687eb22e439343d58e121c9a1c1c8b30e4d0dde409872686631fdc39343058fd61c9a034c0690e4d019e033872685630ac439342ab85561c9a156c2ad0e4d0bf617e8726852f0a5c39343038b4e1c9a037c06f0e4d0a5614a872686030c043934229854208a214fc2a1053d0ad615a872680eb01d4393407380e61c9a036c06d0e4d0b9e2d6872685b316bc393422b854208aa15cc2b90e4d089e113872685230c0c393420f860a1c9a104c03d12f500de11c8adf00020a44104826716da20a401b874b15ce0c8c4e082d8841308e456f820f0412190436382e70ee20c942be80f507c10b9e104823915be083c32082c905b20c8c078886305ce265216cc2c90d661b1c01185e3061a15f41f088c90c4206641c842918472010c40d89b716f223741078ae705ce0b6432286f50c9509fe061887a83970f541ee8166839312542a34159839606644f5413d8f821c9a08dc493023504de148872682371e7c58d800e81cf039c5a3411788ae142c2ff840b0c4616f43a3889910f2248c3dd8a6b055214e432586bd0cfa007c0ac80ab0c8a1b9c09e40dd8b720002048c5fd0dad010646a834c804f0c34389825f0f220e0c0138041026e037408b811b01221cec098c5fb1179046e08a80010b6218bc31585070fda026e25e86148123009c020813701ba045c00087110e620244397809b0945024611c830d06461e440ee871304be0e0c08a808b01d22b0c3f0803304d21cec2fd82f501210376389872d04722b0c0138875026e1c4c00085b10e76046c06e872682371cec49b862b154621bc25741178e261cb206ec1370472009c18687910646097c00085b10c5e18ac2f585070e6603e406e82e904c503761c1820f0412191413f82e712e9036e423892308da2e2433c86770cca1bc428f82a8814303d41a1853d0f961bc437784d1099a03743ef404184722b0c020873c8123199437985b30b9e0ff41a18a310a750106020870c81170724045809104d1010611c8027061a0c8c12f8713000216c4050862b0a0e0102050c02704720c3419180f50f220e0c12f8713000217ac3a2862f0eba16cc55785fb0cc20ff459c86d2808301043968239062e069c08d826905ae0964450404184722abc29d8a0b0b9e00543a5402784722b0c39e80270e761c4c11c8ac3061a0c8c01380010b620284315852300821494283873301f211542cb89ff0aea179c302861312261cdc4048b6504161e042af40a18c6616a43a440418e5a16a439889a90e75009e11c87130bf6045c1988041004e0d6c3054027861a0c8c07482590e5a16a439881eb0e22126c27980db0a9611dc09884010142009c02e433184722b0c000873d04720c3419187910706097c38985b1047216cc3868ae50e4e03d4557833106ee0d6c5e78afb0f650cc62f58744822f17ec1868791070608e41918ac304be1c4c00085b10d0a0cc445f8ae50e4e045c1bb872c822f00042d982390e1e2abc3d9845708a6179c2aa811686ef16a431585250a4e1a8c5e6870b01ea1c62198c713000216c419881368683115c5c4867b0db50cc639681eb0b5218ac29381ff0c0e225439341ff8d460eba09bc23900832b0c39e40018002243c1a080410002125419840b7826e02dc09c4001847215fc1bb800103fe0f7c39941ff8ee608e43cb819503fe15fc1a080410ba60b8432786cf05ae07ac1f084830e7e0ebc10cc5a90e7907fe17a8b0880030d0411c81150ee61e5c0ca87a10aaa178c465826704d20ba417a8ad905c2192c33c868d03fe2b14000821883ff08e413482e10ee61e5c0ca82f50c960ba43938267040e1e842aa88cb008203e4322827900421ee439b81ff07370e6c398437784720d0408a87730afe1e5c0ca83770e59))))) (q (q (q (ReplayFast.packedGroup 6 0x1cec391875506aa255c0388539055214dc1cc84410e5e007c39b897900ae165403b80810ba501de0118076810320a42dd8744803f006c39e896b0ba6007c2dd85e8803f14dc22082a90a7201cc01181c70cbe19b4328801f08be26c41d388ad14b501de0e387b30cda007a038c0730e46008c25e84bf12821cdc038868b129d01c61b8836f073214ec50584470cbe19444b589b114b6117a036c06d0a5e2b3c2ec406d80121cac03283550e461cc400d873d00e201b2039c1b306e60e8a038c371129e14cc50c85e880db006c39e85ed0e520c341b788b480cb0024395826d159e2c4c4a8405791522f1a00fc4570c0a248c23584b3003e02ac067404d80121cac1368b1512a1012e394804f0e450026025871110a61cc402b873700961c443d581bf099e1a3c155873b00ca02243b4800905b20c0c20a84a9009a1c8c567894f08e225ac2e9819912c50136155873b00120c0c16c841509521cc4011870d00ca012c38884cf00ae1e540df87690e6e1a3c0278729176a013435c825903de173c2a6880916ca2c02026c2590046004403385c90ac2157c58083b5061e07c402685a5064602fc06d40098e62019402582ab0e76015c3ca873d0e6e18645e884b7082a01b400482d70572081c40485e880131c442678b0f037e1da439b80890f561a3c01183a30332147c004800f0bda1ca45da865f0ca201ac391841b040e1a14251406b88e2292422f4009810200240a9834c80cb1cc401180570f2a1cf428f8331010e1cdc0258711099e06fc29e84390f561c3458787690e5e0d2c1a68297029a053c007841500a201cc1e585ed0bd617a4394873307da1a144238405040e02fc3c6858e80af012c02b88530e21015e02582ab0e76250402b8065096e1412032c94112f210b42b7405780960aac39d873112822f4409e87110f5606fc267833d040e227439184b7082a015c30d8acf096a2c3c4a782630e5e0b140cc83c915520e4a02bc3951255012e39882ab0e76008c38683950096019402b806b16e62adc4c584bd1226184c4958669076a15bc1a589cf040101ae5a2834b15620a6c20a4057809601ac155873b0e62008c38687f9010201945b98ab700960d2c4e7800f0a3e0a745298415030602fc03b807100ae166a03bc7310e6e2df43978a6f0896247a038c0710e620aac39d80230e1a2dcc032834b0096273c007829d14a6060c05f8923156e105428f87f9072a0f6c21480a505da2df4184872f009e1ca4435861d136101c639882ab0e76008c3868b7300ca0d2c02587950e7a273c007829d14a6060c05f8923156e105428f87f90e6e0e54399886d0e5e112c05282d70612013c3948aef0bb218743da85e880cb012c03587e900c901ae1a589cf0532003a032c2ab0e76021c034806b013201940388351029605e44c5407185561cec39880230e1a2dcc0258071001e0a7c5588b7f12262f2439984bd11360ed4597856704522a5413b84a1016d01c614e807080cb021c035806500e32ac420a4065810e01ac034805f06961cc4011870d053a2cc439880230e6e012c0ab870d050a0a7400780a716fe051c399807708aa12f4236846b0df6007c33882ed0c8e0834153404b9562012c0388065082a0d341a581451775012e398826f0e62008c38680d905561cec2bf8ab10096060c4c58b730e6e0d2c14d841516fa1cbc02883cb0062081c1158925009e0b1c394404b8bda0aac39d8a530b2a12f439880230e1a03643a1857f00120e54394834d069605d414d8087009619a41da8031040e17ac089880d025e128419a836907cd19a644d84a287cf1cdc163c2ed107a176440485650e5e10e4163858907ce10122bfc73100461c3406c833116e62cec33442ab8e621fbc4ea836106be147c2cb800f0afe1c2c59c82aa8b2f273c388457f8fde1cc426688c70e6e0d8438880230e1a0d7c2cb872f105e0e7444442ab8fde0d84388873100461c344ea835f0a3e2cc426686db0ce60aac37d800f00de1d0c2bf806f15d214f41d1843905ae0cc45b98b8b010d15fe3f789d506be0d843888731099a0aac3698653057615fc3b087f70a6d1bee3868711014e2dfc37d87328fef141c3038395003618c43f8cb850e791d863f7839d06c21c4439880230e1a27541af851f16622dcc4a384cd1742181c21c89cf001e0044037874302f6021c0a5804b1716140c148842d0e4600c422082070ec115fe39884cd0fde27541af83610e2227ec155c73100461c3428f8b3107322ac41c1853d0a72105421c819900ea1d0c47582bb16e615fc0438947001e0d2c216804b17160aac01847ef95b61cc23edc7db0e511f0e44e829511a101fe32f807f0d761c04201848a886b28dc5128aad0869063e0c787c28e07066457b802c85f7201c0e282f313ca17642e9888906e60dc421f865f0c9e1aec381840305f5168614b85a08d9710642b24117897e045a1c3c3870d960d1a3f6c49b0fd7138c23c47e595621c423f0cb010aca249454547df83061c42178c84305e21852276c4ed0e211f762fa89b889d713ac38844f3897a13cc5a587108fb313bc40c47cb826e07b415045218aaa2c8a0e4c52103911f0639b8ab90e5d1ee606487308f630ee41df83c112b51e86386873100461cb23cbc9a90e611e2611a89028f0321742ec4777917a1cc233ec8890e5d166e5be872e85b7) (ReplayFast.packedGroup 6 0x276418c821b027204cc0be8401017605542a242ad828a0ab210dc7270936276410d422b80d2078411582c300561f7a161c2d905850ac60a5817f05620d3a0e4c4e503d60722219c0bf085110be2e985b1167210b42218788885b07e448784b8885708f403a87de8853291449e811e884f17d43278b770dee0922058caaf05ea08c4498406d966617d445f830d177a2b0c5c987ff070a269c0e687b7046203b40488425019601b40584423869a051404344218a0e0bda20dc3ad03a2102c1d543ed83c2021a1e5c14506990e863948bbf0e190e6e39883cd0736087c2bb4279847209d413c83a107c215f42f1855513ad0e8636386cf138219ec5624061887601821bec1ef0f8d0d0e39784a7088211fc1a1435382961052033c04310bd00960338433084e009415c42e7844e0b9c3194309812e20c2166c21907610a9603780d90fbd002e0058a21059a29fa0e0c9a10b81027e126809e835f1c9c24781e5012713843ef40118e76024c008415184c61862008c7950022098c30c81510e5600441ca890b0f2a098c30a893506d2070438683ed0e6505463ca801104c60e5439780ab0c3224d40a881c10e6606bc24d89d903be086e1528318835f2b4c38688d9088a0bac0d741c1891e0c220a8c79504c61864055804d02a2052c4e3854110e106be04882ed15de23641d185bd087a06bc32d4151809a0df2008c3950e5e1cdc3ca84610436167c49a84f106a60f2c02684150952271c24d848f0a821c3439984bb036e03bc428813b02a227f417583a3012207044a78acf0b9e003c00887e10aa2157c1db87b311622f0a1a9c72b0e820dd4499890b12360e841cf8b510e1a2b3c1798695009e1c14394421b85da2df4258835d074a1eb439181b70fb502ae1318614812702ac10d879509e2126439b80930796013420a80fd0d660ed42af85650bc61534103887f12761ca4399837b063e216c117870d0842003c14a8204812712641f7846105da2b4c2ec843905d60e8c0d380930a8a141c31385db0abe15840108a7685d70dec3a6421b84360d4c395421b8f2a0bac395873306ea242c10d870d07db1a843a6421b89e2126421081d7001e0f9c3a0839f05ae2b3c02d858904350f9e4ec89f112210bae395890b127502ae3ca83e70e1a1cdc1ca82eb01560fb2202c419178902ae0e28405097a098c055893a880b124423a83b5107e24ea175c1c5072a0baa1f6c9350b3d0f9e3ca839507ce06fc1f682eb8e66143c29c84bd05d50fb649d85f30f2a1ca41bd849d0c710f9e13182ea87b70a8c2b243cb860622aa1bec30308290bae49a8614854b0f643ef416f8496270a055c35d10120e841d2820d042a0df41bf82eb054a192c0b5816f0156191214fc0a916e1035606a822c83ef211c39940858826021414f81f680c3134c03083b708450ece19981dd07650e9e1db87b283131cbc56984a910fe1ca41bd82ed15de16f41d181890dd10dc644e855d089a10541b884e912810dc644e873b06e221fc40b872906f624ec39983e9167a000c0b383690e190dc639d889d0aba113420a85f50b7223041bf837d0c46049c28384eb06e10d261ca813d128224d427840b18c020d240588626873301a40bf420984220824560883d05d21de446f882312d61b2c224897f0dc224f44c1864486e3052c25d42ad82fe0ab41a7436989362764393847886ab037c007433589d611e218cc9d90e4e11da184c42f138d06360a3800e806301bc018408b831a022a17bc5b103f10b8e0a385a8858f014406c8138858701d415c42bd846a14aa155c4ed082904a61ef85ef02510a6e069800e853305140d2415784de1052072c15701c905ee0bd871082ff05fc388418183021c420bec17d0e21078e0f1871084ef13e4388426f89ee1c42136c4e70e2107460e8871080d301a4388406f80de1c420bbc1770e21036606c871081bf037c38841e183c21c420edc1db0e2107760ee871084c713fc38840d381a61c4203ac0750e2108f627e871084571404388414b82961c420a2c1450e2105ce0b98710828f051c38842298c3614b2100c61b0c6d07e6315873c83df149c39e41d38b8e1cf20e3c5290e79065e317873c830717a439e412786c2049a0bcc54d16c905d626b88c682a706dc5db414d843e19fa089c4570f75036e1978220819f005c4df40a58bea189204ec38d0f5d02662f181f881030274215407781ea0c62039c6150c260c0c27a40718a9a0bb442a88610abe17640d583bf12f901b616188e480cb074c38840578a461cf2026c4fb0cad007e316873c80130aac398873b00121cac026801f00ae008c386804f0e520dbc186831f0642259403282bd176a19bc5044065832e008c1d384bd097e132c298894107461cdc17b86650f6619e45c486ec80af0134155873b00121cac39880230e1a007c027872912ca0dbc186832104b2255c02b82e30f520e9c25e84bf12821cdc0368071036601942a787b280e3008c386804f0e520dbc186896506420b8c1d384bf0f52255c12c8a0b0e5e2e741da846310d61bb42e1873280db0dbc186831f0a9a08f4404855f16ca085c23484630d22263c2f34065873a06cc53a87b30c06264202bc0230e1a013c394836f07460c34190896500ae1a2c1d3405780461c340278729061a19bc2e9401f809a00243958731055601940368acf00e6)) (q (ReplayFast.packedGroup 6 0x13439b89d9082a08b41da831c82270ee408989b50996100212bc9af0a22200a0e9c3bf1369053e18181d281131cec39680710112006441d877b0e56147c1e581bb066217fc05e811500321cdc19b81831012095c1038b8c81131cec39680710e6e1c3400480891076053a0d9c3610c1d053e0a7872e81130e5c4ec877b16722224395808903660e7413b429793b2076a13bcaad144d099e59c8a2d0a122a0c0108bc503b210fc0e181b1048b0cac2ec419388822ce429e8a2d1506070c0d883a6829f276424e847a8113211425e81da80330064391406b80de2e1a00cc737089601ac038873700321cb401181c5129e0bcc1d2873103261da4381804d05e60714011874106620d2c1a68297082a053c04d80870abe0224444895d0c76100a0c9c01900d61cb4011873100e21cdc02682630c320c0c17d84150fca1caa035c73700d61cb4038800908c208443608809061101ae00c806b0e621cb4386819300e20bcc12288490e82013430c825d89d21252122c2d90606105427482f3037e0e943a0851f11121cbc24e81d70f3e003a0c9c70d00e2098c026861906060bcc4ec8889082a1cbc24e833480d7118403940078416001c32086450d5a194c32e84cf12ce11c43478bd9136a0efc03181930c960b840354193899e06b43518b2b06ce064a023c4cf08e21a3c2b283bf124a20dc4b3880912d6001c320877f0d2e194c023826b04ce0b841228a490a1a2caa0e9c1d30b41076e041898480331c8c39d80190e5a01c405e872903b615e20c0c14b0301076e1798631085e0d320eccb390a7a2a0c2028a2c82d32ce428485650ac213442a7810d914e100a00cc7230e761cb4039870d00e21cdc0ec8019021a19ac3958a33144a2ab451c894b129a1eca00cc4d5037e0d845ca8a3715060e945198aad05be1ecc0c8816902d6006421a41d9916e2562086c9d901060e0c1a6842b06a5026e2a681828107076c0dd40738e5a0024038c073010601c410c83ad03b207e429f861480e7020c038807306661c3419682190e6e26a4487809b04ba1cac3dc87290e661cc418680f508aa200c42b86ed0219097610c821784ee185204dc0710432020c487807313520ccc38681ff0e621ccc04d8b0683ff086410b837d06bd07be4b9861680e702f4039833883c708640f7853f03fd01ce03880730e6e060c0f1872880e7020c038821900e5078e40e87188107020c39d415b86020d7a041c0bd010504a60f182cc8107020c038873707560b3c1d5821902b6130c1b181e3076207ac0f6870d0576243c3078ae10c162bec39487330992177c2ee85f70da604a4411808f11861a4c12e41e38432078a0adc3ab066611341b1870d150e182c517881f0dca1ca42ef85dd0042083432280c101da056c05a444d84321f2c1a543ab84320d7c0f1c2d703c61f1a167cb5d0e5507661d683ab03b20b3a10bc2190fe1020e39d8723089a01c410c821706be2d7439583310105085e10c8216883b136c1fbc0c914e10d7e0f283ae85ef12f45c888ae85cb2b94395421785ae102c0f1c5d303de0bda0b0c21901b5023e07a816110f9020e0f683ae80f70cbc20d407180e20b9439d872d01061cdc03d808f02a609641b081b7074a210415f8a37144a2bec51781270dca207c207802115c21bd4346870107ee0fcc10b85d10a421712047c1e30e5a1cdc0388461011d078e39681e300e1055e3e8872a811f0d7c30585f90e1e289420e8b2881071c34396807b0c520c5c16d873b0e5a2cf4038872d00f6077c04189d502ea086a041c0710936023c39b407180f6020c39b81570e5a1cc4011870d0c520bb4011870d003e176421c844f093e01c40ef82770a9501c61ae8b3511a601c40c1444f8e5e0ee418ec83f0305055e041801f00e5020e396873100461c34041872d00f6013e02782da81071cdc03d80830e59025e136815681071cc4011870d0e621cec04b808283770f2c22b408384b21dec39580830e5e05d60ef83cb066217fc0438069089e224a062c17511e226d42848a830c120f0410685f90efd023e18c83b5145d020e1dc89b50f9e135c200407b8e46020c03d82e50e75020e396808306c2289451b81bb04aa2c7c57d895d0dd501ee39b872d010601ec00f873b003e1f5c39884db011d01ee396873100461cdc04180c50e762b3c03d8072818b1cc404bc4db06c2023e4488ae080f7084441e878b04d6061c2b2896b002e01ec4968641098e03143fd407b8ca61bf4023807b011e1752041c7230e5a020c18e870d00461cdc577876b0eb6025a1ccc8f90e5d0c76041872d063a1cc4172873b01061cb418e873103c71c9c3bd872b01bf0cc41e5808700d2078c1cc87df01be10ea22bc331010d0fd61fa860e81071c8c041844d8e6e112e10888090305020e041872285cb007c4d4408381061cb40ef82f30e76007c13b861706060b6420a80570f01020e08a87370e5a020c391835f04220b9444b440187722ae42b2855f051200742a8863f0d12085a041c72d0c0e100406c80d3001e147c04144018e5a181c0ef84010fbe05f403780830877147c0c644018e5a181c25e826d04de10541c1866b0c1d0fd6516860915060efc2fc85fb0dfd0a56196810b0272027c0f6417b83ca08641d6402580d21f7c0bd814b028e140c1fa8025052a003a09cc301065a0ea205dc7270936) (q (ReplayFast.packedGroup 6 0x210c003820901b61c320cfc2e90e6e0844003876b0412237c13585650d960682044c00700220614044819f0e61033e00387370b72153440485d3019e17420cfc72d033e1cea044c723000e0044396873b030a022457687288113001c008873b030a1cdc0d8870d0112070c106821512761ccc07a8663111621f41f18a550d0601220e1c089000e1cdc45d85610aa224ec399885b118603d41c586cd1115022600387370b72153440481790ede174c2e8855f041a0bbc20c844913c6022436f838d133506c639688430e3208820d0ca55002e1b8a0c2c737030a1e2c3a680198e6e084400c876a830b06140b680070e6e1c8c39d872901461cac49c89330ec6192c34a85cb041a09040c9c8cd10fd0616003817380061cdc39987571275006639b8007022e1d8c00c8823124a24b4189807d14f105b6003814180221cb2090c96f1101033e2af821505de29da03cc1dd00f1028606781b111ed01fe53d800680e3179c30f831e80bb180447040338c921dfc34081410615006626581d2800f1cdc003807100ba01fc26a81b90032031c20e884503b10066003807100fe01740198019072a1cdc0dc84d5108a0fdc133407f80e2001c02e87370066006405080bd00fd046e3d9866117820a2203fcb3912d61ca408d85fb004e0c3412f81cd00fe0ff444480670882208417a8a89077a174446d86ed12c612040b6411b84b2045419c872b030a083c0dd407f8e5207a459c85fb004e0c3412f81cd07fa02ac03f8aab0646084c52387b3149202bc37640a18e6e01c400c8033000e017405e839501421cac08d812108820b040c9411b8a3e12f42668731023605a64c280b906a904861fa826681431ca42fd830d039a182409081691112110416085d10142292c17c41698e5207342fd8609024222f41fe830d167201fc0b480ab0642047c0918381003a1cfa0b4c54d0ede05e42af81cf0b662f12090c1c30a6a091203fcb3902d201fc49281c305821eca035c173069d01760038033003201c439b812105061c3402e80bd0555017612c806b03ba12f426681d50e6201a403789d902fa0ea420581a1026604bc24e805c80d70e5428482070426082c03542838e1a0484038800700320cbc14182ab89aa1ca443a8b390c12177c0c182390f220c8c0ca88a513610a0e39b8007024201c400c832f00660e540ee872912d60a0c103821300d612f426681d50e6201bc4ec817d08761cac013818280d72ce4541860907ea183c51685fb0e620ed4395836513b2147c35486ab0c8a192405383b7001e01ac3974283967214242b289251012207c26684d1076a1b4c36d87310dfa1abc3a38365093a097c39785c515b9075625e84cd15921f7a090c1210e1a00cc00c872305061cac20b833103a90a0e003887500e10486019801902421c320c2c11b075104860ee84170e45046e0e881e108ad033e47d843712461ecc4318a471249011e2e48560800f001c39d80330032065c2cf40078e76033c003873100e2133c3868b070201001e0198019032e033c1ca80710e6e045417e811b0e621ca426784710d1e001c3988115008d046e00c80330e460ccc0cb84c2819f033c39d411186020eca067c0190066065c2d7886f018b0aac30a40ab81ea2e6a022c0450ec62ce4411892502d201fc1fe86d303620b04330409b9672174421f807f042a2ebc5178a25178901fe284853502d101860e883ec806700cc0c14045899a0312019c09b00e21cdc022870d0e76202457282070422083410a87230ec602f439487370a9a157c0388019072a1dbc4f18061015606140d8896d0f8e01fc01983ef07e6163453088fe8157228c4cd866080ff076409184d1019d01862a6857300fd011639b878b00321cdc04d854d00e202ac3868045088201843b185d9121e209439940ab832e153438680bd0e5220243b18179041a02ac398886100fd026e39b809b003201c42c6872f08821e2c40487230e32081c2ec82d704f608bc5468101921e1cca06ac10114520a0a04dc75b0e6e01c400c809b07de035439d836315c1035600c80c1832e039a04dc33303ba026c03c873b01821cc203cc9d900f1030626688bd1012183c2fc82a313622f5c1d4409b83ba0ccc0cb83ac808b15340dc8809041a157c3b48763008a137c06780c102490116088890c80331cb400c804510a601c200cc0190e5902263cc8a3e80ff1dbc4f1807f147a194c330804912d901fe48c8120803301c40448737008a006412c800908c20bb438681c511b21104223843f07462bbc164807f0dea00b4067801309162cfc02440898e5a01c404480450012098c4ec8b7d0e5e127423c4089808a01c4044872d116e2c443864089808a0064027872c808b0114039c0bd0e510116396807100e6022400c8737008a00240268965037e2ed4386872b0706105404d88070abe0ed411680fd017e24644c4864f0e661bdc2488342808b259408a8009009a1cac06a854d07061a6440481790abe0ed423a8493093a1ccc397888907be011206ac04d12ca0b3440381bf0d3225945da872b082a173c254811b0e661db43b487b305120ed406a8a5f04590b360a7872a80e71cb403880890e6e01cc01181c50e62098c02686190606201c20a8bb50136157c2b083b5004208b405f80d7080e047a13bc06f00aa0dda039c08900e61c3413186190606) (ReplayFast.packedGroup 6 0x1cb4179809b0bb210e42a1850710221d32044c03f000e00d43ea83610e5900fe0b6803580321cdc0038017006a00fc0f58727093627644c280bb021e0cbc2fa817d02760c641da808903ae1594394872b12d60a241038213046a2b0c12888e3045e0a140538205001d00d6003810f019e005c05a810f007e126c00c8707000e2c0c39b83ef08c2001c0eb8729101e137426480350426024c5cc800f08ee029c1da8582806b1cdc00382350aca24942b086d3178a178c01a866112de2c9409040b5816a005c06d8007019f1cac1ad87d4816b005c06d80071606005c01f87070e6e036c003801909361cbc39487d5101e057426e84c902ca08d44b58047019e11dc1da85650abe0a2410985e30bc21ecc3bf80f70169033e00b803f0a3e2e62049c0170a3d02061ad8344807f001c08785f500320e5401f808103ca1c34049872910fe026e39b80070b72202408188cc812700643938007002e037411a80ab0ffe10a44e2872a81030e54040831707de001c2fa84610faa203c1ad84dd09921c3439b896b02ca058c00388c50652031c0da85bd0b6a1dfc075811a81031c3439b800712d61f54407816502c60af4394403f821e033c43f803e808f0bd438e403f8032001c087803f0e1a09640f28727002e0e5419c8729008e02fc0d7817d0e662e4c39583a9028a102a023c00700321cdc11a896b0e5e010c2fa842910fa03a40b887331102123c4ef403f821e006400387d5101e058c0b2870d10661cba01cc0f908b500663918007007200fc00c80470102026c3ea4081800e17d400b872d0c52203c59e8ba9097a27640ef85cf0101011e0038141003307ac19982ff00b6005c0038737173200642a48304807f00fc01c8093008d026e4d5872a8127001c303820109321d442dc858910fe1cb449d807e808f001c0a0803f872a043c0238093021e001c1ca870d0e561ca43ff803f0155024e00b8295021e001c1ca87d5101e12f43868729007e02ac2e78329012500e601c816f02da001c396809b0fa905be01c81eb002e105a0b4c8430ee100e600b8007007200443ea880f06c20d5c25e872b019e173c032c0d701020cc4032413580de003a01cc0390e5a043e00b80db8e76210c068c4f113ce07ba023c0070bea005c39682950c161cac1ad81e5027100fe39b80070bea005c2a685b914fa1d2c4944039800e203c25e85f50c16005c386872d0e5e033c01f848f008e1cac14a85cf0e5200e4049c1e502d102063ef817d00de0632023c7330e1a005c003835b17260794068403f819e1cbc3968007101e12f400b80810e560a542e787290072079406b809280731cdc003880f0bea182c00b816302ca1374264811f024a1efc076803f00721f840238a23062617240f9859c81031cbc3968007101e12f42fa860b002e0d6c0f280810a8a141c3db80d182721ca2040c0070bea182c1ad8933101e12f400b8439010217643ef80bf10560be401f8996819f1cbc39b8007101e12f42fa8851021e1cca04dc3610113077c10d407f8e1a1ccc394837b039501e639583750e5901160438137069d00661258304802f1cdc0448045042225641b18565076a01e400b807f0e1a126c18c401780f2118439b804501b602243848211140e15940c3896b0f160ba400c890916722f1436980170d26099203fc737000e011410484b080f3011404480070e6e08443c585f50e6222f441e819f0e9901163918045000e02242fa807908c2203c305813506c621fc394809b0e1a033c03f8733091e05ba03fc0070e6e0224022880f019e036c2fa860b06c601fc1ca80f5085206140d085e108ba158c2b080d1041a18f20d0c0070e6e02242fa860b0912121c31085d30ba20fc41ed4185800e02242fa87370122189c42d84ab0bc60c3c188826082df022400385f50c160d8c03f8045101e04d443f872900f2026c38680cf03ca036c25e83ef072a05bc39980f5085202fc049416f808a04d449d40cf898213443b1844108862d6a04dc04507de01fc0448607000e077410d822911120b5c5a34079808a001c04485f50e6e203c30581350e6220f455c88bf01b60ee4262887f041a0854151855f05121ca43bf85d90bc61b4c05484450d2625bc1218326808b01e403f81850e4611843978045019e0e5400380890bea1cdc24c81a106c60d6438681e50e4e1cac43f87290156036c21480bf08ee05f41da83c7079e052c0a38565082a003c103816e808b0224003873703421c3440780450136130415185bd0b72240c43f84430e5106160d08737000e02242fa80790eee01fc1ca836306b21c34398880f098a135c5d183c108d2061406d887f0e52070c214820d054603c449080328343001c3ea808880f301fc39781a100f21c8a0d0c1a10e4501e600380890bea01e41b1860a80f30ccc03c41a18e6201fc00380890bea1ddc0f58333101e136c3978185093e016c13882c70b1224ec07487c5111a1cca0c2c007011217d439b860b0f921e9203fc08900fe1cb206dc0db000d04d600381350e6d036e2de8a9881131cdc04480db030a1c8c108883d09610616044873b000e004439680db10861e5c42183ef0e6e0ee44da84bd14de2f6405f81e50fbe05f40408ad503461f1c1d740db800e287c3a6800700061ccc0038a1f1275022600380110e6e061439d872d011212c40cf87290e6e)))) (q (q (ReplayFast.packedGroup 6 0x24e419f86ed0142010c0578abf0c82079c13489bb0cc102be05980af104d028639b801912d60154043811b01662aaa010c01706ca1a9401086b100861bd41c7403d8032134426080070bea005c32486d30d56026c559860b007a24e41b2409b800e00642878b9a811b01c400b800700321c8c1968229083501c639d8729072a027404d80708043015439b86a90d561afc324854f0512158401083c280e3001c00c87370886000c2fa8055002e182c05c8b3907fa01c41b2838512661edc53e8091173a14c4046810c810f015439b85c914c6157a035c1d103c2102c043813700d60ad204ec055013a1c340508730813b027438680170032001c114807a813b0274049870d0143098c00b81dd13b21f7c05083d9045a2442050c263093a0f9a04ec70d013a006400b800701421c8a05cc80f000d02861148110813b1cec04dc729072a1cdc00c80070bea182c11a83fd12d62ce453280cd12720e145c7409380aa1cc203fc6770176191202ac00708c21e543968055062e024c003801908c21e5408b807f099e06e4064896710ca1da444c809d1446189435a82bf0ba501fe39b8019002e01fc05a8093013610dc39c809d800e006449c8933022e02842308795002e0be44d1409b8142001c39b801700aa01fc05a80930196030c04d8b0103e2064a04dc0930186001c30080190e6e045c04e407f802e0154050807f0032001c1148725065a106a02ac00708c21e543968093000e006402a84cf037203244b388650ed222643948019000e045c5118625014211843ca801706260e2c17c892080ab015400380190e52000c4d387330b7224ea02ac01701360284049800700321ca4391872b0886147c03780db00aa02e400740db8e6e001c00c801701421c8c03780bf086e0c04049811705860acc20a84ed029612ec39c8507169101be18080a900de015413b82c3082a13b40c040a98a3e029e2cb800e8143001c23087950e5a028418b80070e6e00640498ac1002e045c053809b016a133c34781b90192147457980a9023e144c59340b58e560cc41c1834d0796147c3f28423028e102c007822b0829029e00387370032024c3738117158224cc49c80a7007a02a422c80c3062a299437684370f6500f63498661007a0bd44c040a7800e1cdc00c893901262b0456187ff01da029a050c0070e6e00640498ac10e52110c11a811d0462029c06183110141029e00c8a651491024e386800708c21e543968093014e042c39140938e1a001c23087950e5a029c04980170b5a1cac0038737003224e449980b5099e259c34781170cc202a62e6892c814f029c00c80070e6e024c2678117016a259c34787290006036c0cd82350f0d024e00384610f2a1cb438680070032005c049832f03ba0f5439589391266045c1d482d71205024e04980a78e52029c39b8019002e044a053c00702e60062049c7290126006400389330c0201fc2308795002e000c1868ac3134e1edc1c287ff046216d4285818f04a20d1c146836d0d361a92049c00708c21e5439680070e6e006400b870d01520a4c21b8923014e1ca4001809301b702ec105892d0ce902ee118830f1589029e0ee80a708b211b425e82a50e5602b628f800e815302ec39480070e6e006411a820b0426045c5b880ad015209d4190825b071a240a05dc7290e6e15940038737003208d408b8925077e11a436d819b0c9e23ac54480e10a79027649284670f62159204dc73b00ff00641eb8006807f0ab420540358efe00cc04e830a80330064398803f00fe026c43f800700321e5401a807f0e6e02ec2fa88bf0c1625ac40784c5019a026c56b872901261ffc07c8b9a819b005c5bd8017000e1cdc34f86490a9e16d42ce8839051502ee01a873b0113210c10b407f807e01fc391803503ca005c09c407f8e4601fc39b8089000e203c26b84c50bea182c01a81e500321e5400b870d0e5201c4200833306ca1cbc476827080ff0224003880f09ae131400385f50c1600d400c8795002e1ca4038807f06c902263918035002e1cec421815a80ff2e4c0e687ff0f6e269c076813e80e31cdc00b80070d521aac34686490a9e249414485b50b3a008438a403580321cc403f873700e21c3405d80c9006a11cc1df87fb11e2211c560873316a61cdc4b58092806b02241f784d9098e01c438680c90e6e001c05d81b5158225ac01a8a230ba2174c22482e1109502ee04480710e1a1cec01f80bb0e522bb439140bb8e6e032401f8a6f0782210c1f78071002e0c5c3df82a1034e07b409282bb0e7d0226038870d01921f02038c07f0e6e02ec01f8007002e0334238873b10860bf439480dd046a036c074845515d61a3c038869d01121544105830f046224940fe805d051d022600380dd0112024a038c455000e1cdc364864507c61544187823100e227fa074c843002e1ccc0e489730c25036e5ec8736819b1cdc05d8007007e07ac00b84bd0e76210c17e86170e5225cc06e8bd912d607243978733093e151c05a850712d102ee03f803f000e00643ca801703d61c8c39d87bd02d102d606682928127001c3bf86410122248417a896e811314544b4407f9666001a01fc0070032146a01ac0c9035200b44c180910efd00660038019006a096401f848f093612642c9809b10fe01fc396403f81121c9c01a8007007e181c10085f50032) (ReplayFast.packedGroup 6 0x18842a284390ba100ce467880f098a17d445f81e5072a0114019805f00fa03c4214405f9446109c1c580a4806712f405f80cb08d211940a787df0bce07ec2ab809900be07d40788119054e00cc04a83fe808b1794187814f08de0eec01a89c10089053e0658a3d006a011637780418b6a0922014c0450051008e01e804100221cc439682db0e76008c386877b02ea1caa020c03d00821cec0ff82e5028708640ad4041808201c6008873102861cb2020c03d008201c4394404180821ca2038c73b072a036c0a780710259053e2fa80110e620fbc38680b1829e2e6a020c03d01621cec49d873301b607942fa839507de053c38683330081053e22a80f51192072c445851907160f8c52286c7019629043314041808209c2022c0c704da0112097c96f0121023e04783b501ef133444788bc818b21bc07b80c4823b1afc037411b80b6105c2668a710c1e02fc4d98041025d04260ee833307521f1c08481c7053102c6008873080671b4c3d9803312de0c3c11d831e8127017404e86d48053004409d83010052046a022c14b056207840e8804480e31cec5de872a805300a415c401190fe060c0088071012602844554093802201c404980b103121c8202bc05702a9038639485170e5502c643f80110162038408e872d0e521c8c395836f04aa1d04081c2630221038600880e1029e1e1408840e18022047c03888aa81630044058811f00e2184202bc05709c6151a058c197022d024e08180ef01c2024c20a400b80860fea001c00b0005001e00380b082cb0b9c00141638736000a0afc007038105761a4800282ab2014001414d8f86000a0a0c2f1000504fe3b98002827b089c001413b913a000a09bcbb3000504b61118002824b16ac001411f92f2000a08ec5a70005046e2b58002822f04f40014113829a000a088c9410005043e5528002821b1d7c00141038fe6000a07bca93000503be2cc800281db080c00140eb856e000a074c635000503861e4800281b7161c00140d5800e1702067c5850005033658b8002819309cc00140c78a4a000a061c19d000502ee4c58002817315d400140b58aa6000a059cb19000502be46b8002815b2a5400140ab94e6000a050c9130005027600386668137001c2ac40938b46000a047c56d0005023610e8002810f0894001408187a2000a037c0070789019e2b4800280ab15c4001401d879a000a00bc58b0005004643f873b002e1c34394801105b6060c001872d00de126c3bd84f30e5606743cf80ac8023060c008872900de019c1b4401183061ca40378011003a0154001849b043e2e643f587d908f212f438984950e5501560088729003a126c02a87eb1732020428f872a80ab000c292856f0ad20f4c06785810b4100760f5849b13b21c9c0be879f130a055438b8544802f1cec00b8183022a1cb4394877b05b61cac02a87230bea0dec4a48087002224ec3978733008603d442d887d11060c941888399003a2922043c37b159e2b2a02ac0030b0e0dc40c14017802e015401e87290306021c3978043173603d4047887d0246057c44340878022019e1b187d480ab045412c8339007a05ec39483950bea08d402a872f008624ec39980f5024624f436e864280ab000c3938499015610cc58b403d8e5201bc0c14017802e060c394880f0faa02ac19440178e52005c0c1402195ca1c8c0ff872a802f0e542fa806f03ca005c57280030e4e0064391872b0b0e205449d83e90e6603d40b3838b085202fc0be814702960d2c007829d0f361be420a40198eca000a00bc1e50e4e005c00187230e6617c45c9852505621caa00bc0110e4e1b4421880d70e46173c39540118006166429287f2800f156c001c0030032001c0108b4d0021000e02a87310e5a000c01e80170032001c2d6872b10fe17cc3a7873280071cb40498017007a006400387370e321ca4391800306021ccc249893b0eae23341f7822f0b1a0a0420b812d01a900f6396870d007a006439b8007004206e40638a6d0ed21b9c4b580670136282a033c019004206e404380ef173500f600c8017011a001c01e872301461cac49c893300ce21fa049c019000e1ca400187330dce24ea046c019000e1ca40468a1f0e6e001c00c80030ead00f601e873a807700ec1fd403d8032008426a80b880430084003809d004200f400380550e62005c04980af0142008401e800701261c3400c81c5101e1304268873702f215342af8a1f0e6e001c00c8055178a100c2df86bb109e1f7436283e0815f203c51a872b097a0a5a050c021007a024c00382eb000e17d400c87e717350276303814081270084396408d800e01c400c403d800e00443a440218032001c01086e7007900860038019002e0e540108933127200f4033c5b9039d00f643f803c8043008400b80b4807b024c003809d007a006403389390042181c00b83951266299433086a706da1ca40038019127218043db8385061a1ffc28580ed070d019e3958017072a00841318615013a006401e8619009a147c18180d716160ed403384150e5e1d6424889f0807b01543988021002e0e5401e80070032005c49c8933039e16e4038c72900df000c5cd403d8e56147c39180d700dd008639d8071011a001c04e8019062e0e5437380b9000e1cdc00c85f500aa1304268803d0a9e28944b585610426026c4408ab30042)) (q (ReplayFast.packedGroup 6 0x1d4c00080330e661cc422a886704ae255453387670f6900ce0028239000221d426a87fd0c1a00cc3c883230bb6177416483790afa228c24182a8806f096426a860f003a0d8c022851f17322772015c723002200ac012403390ea135430687fd0bb61ca400282390f220c8c2be857b032a0f841c886b70d9d00ae26a8a870259009639d8015002200941ca80270e1a1e4c399850f017900960088015004a1cc438684d50f7207da014c15f0e51009600884d5150e00fa00ac0150e750086002872301ba1ca200ac90f0bea004426a860880231cec0128011005200dc0158021002a0cbc0bd4015800a0ba410c81e50e52000411c85b10b76243c0fc8733006609a400a850714aa00e440140378042001417487a480571cc424f89d90e4e0332014c0250022127c014807b043217d4002807b04320cbc0f285b912520ea428382d70816175c0838439026606940bb854480531ca400280250022008412c80010b6200a410c81e5008a001c0f181f8805303740024021805200840f280050b721c643784029825a1c8a008c73b004a00a4008800505d201b401b401187de00c40f2870d0e6200dc00881490e5612f404b85fb0b2a22fc05e800511e224a446082330332010421280cb0c9a00ac3be40418a2a211c065877e806f001412c8729067203740bd4031803a126439384748053001401283950e4600a40188731006e0c5c05e85f50f4a24a4460880f05de0b740cc86b5098a135c14387b2806f0014012872300621cc401483ef0e520b940ff85f514fa16e43d288bf0ba20e2c1c682ef12f900c63938047021a035a014c0050e460e5401481430e5229f42dc838b071a073a012c025006e00c439d8115008217cc39985b70179010600284cd022a0fbc020872905d2010c538825704f1010626681dd0e460ccc307880f1366042408d4031804a00c4012807b045202f2018c12d008a147c20880a90102014401840378e6212744ec810e80571b0c0374029802e0c0409d832d04f609340308138804b0094020802b0e7500960128041006e014c39d83ef0e1a00a43914053817a0cb404f80610452041201bc0250082014c00287290e1a00dc391405380a6021c04680a680a7017439d400d801a02ac0a5800d0826005c02c8085001e1f1c029806b04f901660a58413002e091c211830700b201ae2578350804b010423087e50706031c20a806b0049017e16b83a880bb005c047404396ce0012020c7310082010c39d805f00b901c6373800480bf0014391805f05d201b63d280bc80bf001400e80c90fca13ac39580b30e661d3c05e404380820e540218027016604fc11e84eb02ee105455d8045800a1ca436b8722804f1d4c0134043808a010c013c0050e521c343918733004e08e400080f500ee2aac57385110592228a020c005021a010402f80d7027e011c3ae871f0b2a02f4242850f0b72202c2bd8af10f9a0654256405f821a017606b8047097a203c05e4047803a11f2022c0430ea50106020873a8087035c09f40418e1a00fc086801d072a1ca406b813f0ea61ccc57287630082182425e847c808300142ef85db0bba216c3b78379114500fe09d80ec804b0cc41a683cb0846051c205802502ca038a01ec383012e001a018c13d006100ee398870d09b61ee44238100805704c43954029899a20b446f8609087e0b2c08e80f680231f940f280c7070610541378075007e1f7c0bf82b90056051c071400590fe00f400280110047007c0114011802200a428d4035816e0392014c03d02820012011c6130c2a1394050400b9086045a002c183000a1cec0088b330e6100160028182800f147c4c282a50535001600280110a3500160148023002200f439887290e761cbc39185f5000e045400288bf05d2203c023892113261314189840f0daa1b4c04d86c90242094c28c807f07ca002a019c9711325001600887310bea0e5445f8005070a1ffc561809107120d04118805d0136103c3e7845307760a7a002c0050faa0d9435586a7006a00ec019864701f20c84023896e807717d445f83bb0f9e011c0978648806b0c3c1188ab512de0c7a002c5f50faa0d9435486a50d921b641f2800b00fe0014129809d081a0102019c30f0622191a005c3bb0075001e011873b0e4600a439780110e6217d4394803d0e1a010c0038bbd117e2374174880f105a24842628034800f1ca4391870d00221cc4021827f072a08d400580f5119221f409185190196001c321400b80da010c13f87d506ca1aa435386c907ca002c4b083bb088a093c322402980e200cc01e81e5019e008c00887310e761c8c014849f05d2203c25e85d30bb216c421c893b0812151439983dd0a0e27fa019c0230052045400887310e521cec39185f500661cac1c28ac3127608c43ff87b701221ccc45f80fb0682145404940338bea1c8c0088731072a0fbc19e893b0e6622fc3ea83650d521aac35786c907c627fc28a85190db62b644904029807a0e5406783ef00221cc4394873b0e1a17d40584023830601c401e802300521cec3958bbd03ca105a014c02301b61ca4386872b070a072c5cd4023807a008c01481e501b6004439d880f097a00cc06980d9001e02340574033866605f40a2871a805300f40118029067a079406d80110e621ca439d872f0e1a203c25e803308fe23240e584a50a0e) (q (ReplayFast.packedGroup 6 0x27643eb873b074a2cf40d58729024e04ac05e401d80160074015800d001e2764005802105da0d74006801700160e943d681a70007007c0014021802e13c4088401d801a003c4ec800b00331f5c39d841f0055003e0068017093606f400c800f00160bcc00b87270fae0e7c1d2818b11a612f439d841f09e60044306400f8016006412c8461001e0abc39d40198032003400b84f1093611e2007c00d000a005c3f6849b008e1e7c06185910226003a00cc0190056002a00cc00b001a005c39d80190ef62cf4395872703be261200bc021004e005c17487d30015005e013801700161cec012872f001a007424e80b90aed0086013800b037e2edc0068029004e002c0df872301d200843974027801a276400580270052098c023859a8057012c0064029802e1cea013c01702061cea00bc00d002e276426a81b30015005e00b800b05e619f4006849d021d005e30380170016003439180e90c521dec59e872b0376076c041829100d208f42288892802f000400680170e590066000800d002f013c3914015822a0032009c18b1359004600285db0bf615ec1c9400d80021e840088013001a008c39d40118016004423083f88027004400980190e19004e009873b00160044131870d17a61cac3f280ba80271c34008836b00150046006801500221cec00f80d080231c34002800b00220d8400a81b7074a210451b82bf15f22c345128afb024e1b5431f86f5005a06640c886550cb2004c05f8063009205ac07984bd0da21cca00ac0110016005c39d811f0e1a009c39780150e461e8c3a0804d04ba044200ac13b0029009e0058025837e00860158844802b007400a4017801620ec0084015802e0152008c0050016040c39d8011001a00c448784610e5e1ccc1ef85ef05aa00544ea8156802b1c9c06f40118e1a0004002800b020618c400680110e4625dc4ea834b069a0b4c2164011801a00fc3978073000a0054006c70d001a004400cc15300150046002800d0e1a002c0db868713fa057439d812706fe29f2006c0050b720034577800a801b00043d080050002003419d801100621cbc0128020801b001400081030e7617d400687271182002c5d480790e520534032400d800a040c39d85f50b721f74399800b17522d4a005c72d00030034005801902c20002001c49b00ad000600680190016001410c80030e5e1ca40148723047200042d8890f004e1cca014c33303d604a2013c00510b2178416881f88033006400580bc80330014001800d00160864397870d0e52243c39983df01ea0e842108a9c8017002c00c800504b2008419780030e5e00963ba87e28017001400c800d004a16e4418800b0e7500960028019000617d401289290a2a1464002872f0e1a0f7c50d89610bde2af4330843d0da5009600c82590e6617cc0104019801a006439181eb06661bcc0024019803200142dc80030e5e1c8c3868a9d01ea1ca41968774803300640068141004a1cea00cc00d00321ccc391802703d6105a013c005001a002c39d85f500060fac4948b330a0e1cc424785f3091a1e9c1a680e08033022439d8019004b00142fa87a5118224a440782dd05de0664255864f16d10066044873b0bea079400287230b720e544608929033204e4394838b039d003600680bd001a009c012800d004e065c001872f01ce001400c8728804f00140068003072a1cec39787290882009c08a8029008a1c8c19e8909143208e455a802f09aa14f40d68665114619e43c88ae706220c6c07f402f822a0e540ee8007097a14f404585368053000c3978441066600a4566888903ba017a014c02909aa14f40d384168053077420b4027800a000c3978729001a00663868015847e0402008c0710e4500360028003143e1cba001c0030282006405e800d003217cc0858723002a00442d64019801a000c00c8027005200960cb8045004a12dc30a402980060304013c027000a16e43e683ef0ea61cc4394847f092e133c31c896703360e2c32586c907c217bc2564027804e0082008c0050b720042013c0050666016c00b81dd0fea1af416b87a480330034001801d093a03f400c8197004b02843094019801a03a4010400d80060504386800d017a000c0068019004a00a439840258e1a003405e80250006003400c839508fe00743948027131204dc05f822d0f06011a012c00d020100660cb80c4801b003400285b90f9a1ccc2878801101626e457882c5032a17f4256400d88fe17cc0064011846e0ba42eb400d802200142dc80030e1a1cc4394802101aa269c00b872b0032003405080ad00ce02342cb802e8033005c05a80028023000c00880190be60092015c4bd0221009600285b90e1a1ccc39182370a1e049429d81b902a100660108011800600443a980a3002b0014399874f0e55004609b87850165000e39d8019004a00ac00a8161000a005410c81eb0022000c39884db150e1ca43918045000216c41a683af03f2068c2054003800a00540f5849f0022005c19980028057005424f8461043200ac0b1801500220bdc543402b81d21c8a001c05b05fe000c01a4019804a006401d8010804b203c00c801109b61cc200cc01501de004400c84bd09de10543898a8707061caa00cc019002b1cec0128011002a1e3c1b1835b0b5a1caa00ac011002a00941f7802b006e1ca400284d5072a) (ReplayFast.packedGroup 3 0x16001400180230001000e0018008800b006c00740018006001400a800b00121cec0008723159e004400388b7109a004c5b7400780060034005800903be2b3c39180070e6600f4001800f002a0014005801b0012275439589e1128609545128b1f129605641b989ed13fe2dac50782688023003c00087230e76002c00d87d7167a1e7457d873511a62c7c0d58010800f003c005801b121d00060018001001a1cec005800904b2013c00c813b0ef6077c39580070a3e025c07582e30269003e3988003801a005c00f800b003a003c4ec802106ba21340d380031756001200fc00d000a003c00e800b05e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479467 : (runProg 6 (evenMask 217) (s2479467,get4 s2479467 0) p2479467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  intro h26 h28 h44 h52 h54 h58 h60 h64 h90 h94 h95 h120 h123 h125 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u56 := (R (R (R Z4030 u26 26) u90 90) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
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
  have good : Claims4 f s2479467 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u65 Z843 65),Z1857,(R u57 Z3118 57)⟩,⟨(R u71 Z320 71),Z1021,Z2181,Z3446⟩,⟨(R Z519 u3 3),Z1219,Z2375,Z3824⟩,⟨(R Z703 u94 94),Z1564,(R u123 Z2625 123),(R Z703 u94 94)⟩⟩,⟨⟨(R u1 Z45 1),Z902,(R u37 Z1914 37),Z3231⟩,⟨(R u71 Z367 71),Z1076,(R Z2270 u124 124),Z3524⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2409,Z3979⟩,⟨(R u71 Z742 71),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2748 u113 113) u125 125),(R u71 Z742 71)⟩⟩,⟨⟨Z160,(R Z938 u3 3),(R u56 Z2028 56),Z3319⟩,⟨Z441,(R u7 Z1139 7),Z2332,Z3639⟩,⟨(R Z623 u5 5),Z1449,Z2467,Z4057⟩,⟨Z775,Z1732,Z2821,Z775⟩⟩,⟨⟨Z267,Z982,Z2117,Z3384⟩,⟨(R Z489 u90 90),(R u56 Z1189 56),Z2353,Z3691⟩,⟨Z665,Z1516,(R (R (R (R Z2563 u52 52) u54 54) u58 58) u178 178),Z4152⟩,⟨Z798,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u57 Z2926 57),Z798⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z865,Z1869,(R (R (R (R Z3179 u54 54) u58 58) u64 64) u190 190)⟩,⟨Z334,Z1041,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3488⟩,⟨Z526,(R Z1230 u120 120),Z2383,Z3868⟩,⟨(R u7 Z710 7),Z1569,Z2683,(R u7 Z710 7)⟩⟩,⟨⟨(R u65 Z68 65),(R Z911 u90 90),(R u101 Z1934 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z389 1),(R (R Z1101 u54 54) u150 150),Z2276,Z3601⟩,⟨Z577,(R u123 Z1387 123),Z2427,(R (R Z4017 u26 26) u90 90)⟩,⟨Z759,(R (R Z1653 u94 94) u95 95),Z2796,Z759⟩⟩,⟨⟨(R Z164 u3 3),Z945,(R Z2033 u39 39),Z3324⟩,⟨Z453,(R u7 Z1149 7),Z2339,Z3645⟩,⟨Z632,(R Z1473 u157 157),Z2485,Z4077⟩,⟨Z779,Z1750,Z2845,Z779⟩⟩,⟨⟨Z287,(R (R (R Z995 u28 28) u52 52) u148 148),Z2135,Z3390⟩,⟨Z493,(R u56 Z1195 56),Z2361,Z3742⟩,⟨(R Z675 u142 142),(R Z1523 u26 26),(R (R Z2589 u113 113) u122 122),(R Z675 u142 142)⟩,⟨Z802,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u123 (R u121 Z3036 121) 123),Z802⟩⟩⟩,⟨⟨⟨Z35,Z877,(R u101 Z1892 101),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u7 Z342 7),Z1051,Z2251,Z3496⟩,⟨(R Z541 u67 67),(R u57 Z1251 57),Z2389,(R (R Z3962 u26 26) u90 90)⟩,⟨(R u7 Z719 7),Z1577,(R (R Z2698 u120 120) u124 124),(R u7 Z719 7)⟩⟩,⟨⟨Z87,Z919,(R u101 Z1938 101),Z3300⟩,⟨(R u1 Z398 1),Z1112,(R u37 Z2291 37),Z3606⟩,⟨Z594,Z1428,Z2439,(R (R Z4025 u26 26) u90 90)⟩,⟨Z765,(R Z1657 u95 95),Z2806,Z765⟩⟩,⟨⟨Z182,Z961,(R (R Z2058 u103 103) u120 120),Z3351⟩,⟨(R Z465 u26 26),(R u71 Z1167 71),Z2343,Z3661⟩,⟨Z644,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u57 Z2497 57),Z4113⟩,⟨Z787,Z1754,(R (R (R u56 (R (R Z2880 u52 52) u54 54) 56) u64 64) u184 184),Z787⟩⟩,⟨⟨Z291,Z1002,(R (R Z2142 u58 58) u170 170),Z3417⟩,⟨Z499,Z1199,Z2367,Z3753⟩,⟨Z679,Z1555,(R Z2593 u122 122),Z679⟩,⟨(R u1 Z814 1),Z1819,(R u123 (R u121 Z3040 121) 123),(R u1 Z814 1)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z889 u26 26),(R u37 Z1906 37),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨(R u71 Z361 71),Z1060,Z2260,Z3506⟩,⟨Z548,Z1353,Z2401,Z3972⟩,⟨(R u7 Z725 7),Z1609,(R u37 Z2714 37),(R u7 Z725 7)⟩⟩,⟨⟨Z156,Z926,Z2011,(R (R Z3315 u120 120) u124 124)⟩,⟨(R u65 Z418 65),(R Z1128 u94 94),(R u101 Z2317 101),Z3613⟩,⟨Z598,(R (R Z1444 u90 90) u124 124),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z4029 u26 26) u90 90)⟩,⟨Z771,Z1726,(R u56 Z2811 56),Z771⟩⟩,⟨⟨Z186,Z970,(R u57 Z2074 57),Z3372⟩,⟨Z477,Z1183,Z2347,Z3668⟩,⟨Z653,Z1509,(R Z2511 u33 33),Z4139⟩,⟨Z794,(R Z1761 u97 97),(R (R (R u56 (R (R Z2885 u52 52) u54 54) 56) u64 64) u184 184),Z794⟩⟩,⟨⟨(R u7 Z304 7),Z1017,(R (R Z2166 u105 105) u122 122),Z3427⟩,⟨Z509,Z1203,Z2371,Z3769⟩,⟨Z687,Z1559,(R (R (R Z2615 u52 52) u59 59) u179 179),Z687⟩,⟨(R u1 Z827 1),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u57 Z3111 57),(R u1 Z827 1)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u65 Z849 65),Z1866,(R u57 Z3123 57)⟩,⟨(R u71 Z321 71),Z1022,Z2188,Z3469⟩,⟨Z522,Z1220,Z2376,Z3825⟩,⟨(R Z704 u94 94),Z1565,(R Z2643 u113 113),(R Z704 u94 94)⟩⟩,⟨⟨(R u65 Z63 65),Z903,(R (R Z1931 u54 54) u166 166),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z368 71),Z1087,(R Z2272 u124 124),Z3545⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2411,(R (R Z3981 u26 26) u90 90)⟩,⟨(R u71 Z746 71),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2784,(R u71 Z746 71)⟩⟩,⟨⟨Z161,(R Z940 u3 3),Z2029,Z3321⟩,⟨Z444,(R u7 Z1145 7),Z2333,Z3641⟩,⟨Z626,Z1450,Z2482,Z4060⟩,⟨Z776,(R Z1734 u33 33),Z2824,Z776⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z992 u28 28) u52 52) u148 148),Z2122,Z3385⟩,⟨(R Z490 u90 90),(R u56 Z1191 56),Z2356,Z3696⟩,⟨Z668,Z1520,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4157⟩,⟨Z799,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u57 Z2927 57),Z799⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z868,(R u37 Z1875 37),(R (R (R (R Z3180 u54 54) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z339 7),(R Z1044 u5 5),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3489⟩,⟨Z529,(R Z1234 u120 120),Z2385,Z3939⟩,⟨(R u7 Z713 7),Z1571,Z2689,(R u7 Z713 7)⟩⟩,⟨⟨(R u65 Z69 65),(R Z912 u90 90),(R u101 Z1935 101),(R (R Z3261 u95 95) u125 125)⟩,⟨(R u1 Z392 1),Z1103,(R u37 Z2278 37),Z3602⟩,⟨Z579,(R (R Z1388 u89 89) u95 95),(R Z2430 u103 103),(R (R Z4018 u26 26) u90 90)⟩,⟨Z761,(R (R Z1654 u94 94) u95 95),Z2797,Z761⟩⟩,⟨⟨Z178,Z947,Z2050,Z3325⟩,⟨Z455,(R u71 Z1158 71),Z2340,Z3647⟩,⟨Z635,(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),Z2487,Z4078⟩,⟨Z780,Z1751,(R (R Z2853 u103 103) u120 120),Z780⟩⟩,⟨⟨Z288,(R (R (R Z996 u28 28) u52 52) u148 148),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3412⟩,⟨Z494,Z1196,Z2362,Z3746⟩,⟨(R Z676 u142 142),(R Z1525 u26 26),(R Z2590 u113 113),(R Z676 u142 142)⟩,⟨Z803,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u123 (R u121 Z3037 121) 123),Z803⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z880,(R u101 Z1901 101),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨(R u7 Z343 7),Z1053,Z2253,Z3500⟩,⟨(R Z545 u67 67),(R u57 Z1253 57),Z2392,Z3963⟩,⟨(R u7 Z720 7),Z1579,(R (R Z2699 u120 120) u124 124),(R u7 Z720 7)⟩⟩,⟨⟨Z141,Z921,(R u101 Z1939 101),Z3306⟩,⟨(R u1 Z402 1),(R Z1124 u94 94),(R Z2299 u173 173),Z3608⟩,⟨Z595,Z1437,Z2444,(R (R Z4026 u26 26) u90 90)⟩,⟨Z768,(R Z1658 u94 94),(R u56 Z2807 56),Z768⟩⟩,⟨⟨Z183,(R Z964 u67 67),(R (R Z2060 u103 103) u120 120),Z3352⟩,⟨Z467,(R u71 Z1171 71),Z2344,Z3663⟩,⟨(R Z647 u69 69),Z1502,(R u57 Z2499 57),Z4132⟩,⟨Z788,Z1755,(R (R (R u56 (R (R Z2881 u52 52) u54 54) 56) u64 64) u184 184),Z788⟩⟩,⟨⟨Z292,Z1003,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3420⟩,⟨Z500,(R u56 Z1200 56),Z2368,Z3754⟩,⟨Z680,Z1556,Z2594,Z680⟩,⟨(R u1 Z817 1),Z1822,(R u123 (R u121 Z3041 121) 123),(R u1 Z817 1)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z891,(R u37 Z1907 37),Z3211⟩,⟨(R u71 Z362 71),Z1064,Z2262,Z3517⟩,⟨Z551,Z1355,(R Z2404 u39 39),Z3974⟩,⟨(R Z728 u143 143),Z1614,(R u37 Z2716 37),(R Z728 u143 143)⟩⟩,⟨⟨Z157,Z928,Z2022,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u65 Z424 65),Z1129,(R (R Z2325 u105 105) u125 125),Z3632⟩,⟨Z599,(R (R Z1446 u90 90) u124 124),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z4032 u26 26) u90 90)⟩,⟨Z772,Z1727,(R u56 Z2813 56),Z772⟩⟩,⟨⟨Z187,Z971,(R u57 Z2076 57),Z3373⟩,⟨Z479,Z1184,Z2348,Z3670⟩,⟨Z656,Z1510,Z2541,Z4141⟩,⟨Z795,(R Z1763 u97 97),(R u57 Z2923 57),Z795⟩⟩,⟨⟨(R u7 Z305 7),Z1018,(R (R Z2167 u105 105) u122 122),Z3430⟩,⟨Z512,Z1209,Z2372,Z3773⟩,⟨(R Z699 u94 94),Z1560,(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z699 u94 94)⟩,⟨(R u1 Z830 1),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u57 Z3112 57),(R u1 Z830 1)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z859 u89 89) u113 113),Z1867,(R u57 Z3124 57)⟩,⟨(R u71 Z330 71),Z1023,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3470⟩,⟨Z523,Z1222,Z2377,Z3854⟩,⟨Z705,Z1566,Z2676,Z705⟩⟩,⟨⟨(R u65 Z64 65),Z906,(R u101 Z1932 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z386,Z1088,(R Z2273 u124 124),Z3598⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2414,Z3997⟩,⟨(R Z754 u95 95),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2786,(R Z754 u95 95)⟩⟩,⟨⟨(R Z162 u3 3),(R Z943 u3 3),(R u56 Z2030 56),Z3322⟩,⟨Z447,(R u7 Z1146 7),Z2335,Z3642⟩,⟨Z628,(R Z1469 u157 157),Z2483,Z4071⟩,⟨Z777,(R Z1735 u33 33),(R Z2832 u39 39),Z777⟩⟩,⟨⟨Z284,(R (R Z993 u52 52) u148 148),Z2124,Z3386⟩,⟨(R Z491 u90 90),Z1193,Z2358,Z3701⟩,⟨Z671,(R Z1521 u26 26),(R (R (R (R Z2567 u52 52) u54 54) u58 58) u178 178),Z671⟩,⟨Z800,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u57 Z2928 57),Z800⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z871,(R u37 Z1885 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u7 Z340 7),(R Z1046 u5 5),(R Z2218 u105 105),Z3491⟩,⟨Z531,(R u57 Z1248 57),Z2386,(R (R Z3942 u26 26) u90 90)⟩,⟨(R u7 Z714 7),Z1572,(R (R Z2694 u120 120) u124 124),(R u7 Z714 7)⟩⟩,⟨⟨(R u65 Z70 65),(R Z916 u90 90),(R u101 Z1936 101),Z3293⟩,⟨(R u1 Z395 1),Z1105,(R u37 Z2284 37),Z3603⟩,⟨Z583,Z1425,Z2435,(R (R Z4019 u26 26) u90 90)⟩,⟨Z762,(R (R Z1655 u94 94) u95 95),Z2798,Z762⟩⟩,⟨⟨Z179,Z948,Z2052,Z3327⟩,⟨Z458,(R u71 Z1161 71),Z2341,Z3649⟩,⟨Z637,(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R u57 Z2490 57),Z4105⟩,⟨Z782,Z1752,(R (R Z2855 u103 103) u120 120),Z782⟩⟩,⟨⟨Z289,Z997,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3413⟩,⟨Z496,(R u56 Z1197 56),Z2365,Z3750⟩,⟨(R Z677 u142 142),(R Z1526 u26 26),(R (R Z2591 u113 113) u122 122),(R Z677 u142 142)⟩,⟨Z804,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u123 (R u121 Z3038 121) 123),Z804⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z883,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨(R u7 Z344 7),Z1054,Z2256,Z3501⟩,⟨Z546,(R u57 Z1254 57),Z2394,Z3968⟩,⟨(R u7 Z722 7),Z1606,Z2700,(R u7 Z722 7)⟩⟩,⟨⟨Z153,Z922,(R u101 Z1940 101),(R (R Z3311 u120 120) u124 124)⟩,⟨(R Z410 u137 137),(R Z1126 u94 94),(R u101 Z2304 101),Z3610⟩,⟨Z596,(R (R Z1442 u90 90) u124 124),Z2450,(R (R Z4027 u26 26) u90 90)⟩,⟨Z769,Z1712,(R u56 Z2808 56),Z769⟩⟩,⟨⟨Z184,(R Z966 u67 67),(R u57 Z2067 57),Z3353⟩,⟨Z470,(R Z1177 u95 95),Z2345,Z3665⟩,⟨(R Z651 u69 69),Z1503,(R u57 Z2503 57),Z4134⟩,⟨Z790,Z1758,(R (R u56 (R (R Z2882 u52 52) u54 54) 56) u184 184),Z790⟩⟩,⟨⟨Z293,Z1008,(R (R Z2164 u105 105) u122 122),Z3424⟩,⟨Z503,(R u56 Z1201 56),Z2369,Z3756⟩,⟨Z682,Z1557,Z2606,Z682⟩,⟨(R u1 Z821 1),Z1825,(R u57 Z3106 57),(R u1 Z821 1)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z894,(R u37 Z1910 37),Z3225⟩,⟨(R u71 Z364 71),Z1067,Z2264,Z3521⟩,⟨Z557,Z1358,(R Z2406 u39 39),Z3975⟩,⟨(R u71 Z733 71),Z1620,(R (R Z2722 u54 54) u181 181),(R u71 Z733 71)⟩⟩,⟨⟨Z158,Z932,(R u56 Z2023 56),Z3317⟩,⟨(R (R Z436 u89 89) u105 105),(R u7 Z1135 7),Z2329,Z3633⟩,⟨(R Z620 u5 5),Z1447,(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z4033 u26 26) u90 90)⟩,⟨Z773,Z1728,(R u56 Z2815 56),Z773⟩⟩,⟨⟨(R Z190 u67 67),Z973,(R u57 Z2080 57),Z3375⟩,⟨Z481,(R u56 Z1186 56),Z2349,Z3689⟩,⟨Z662,Z1514,Z2551,Z4145⟩,⟨Z796,Z1765,(R u57 Z2924 57),Z796⟩⟩,⟨⟨(R u7 Z314 7),Z1019,(R (R Z2168 u105 105) u122 122),Z3443⟩,⟨(R Z514 u3 3),Z1210,Z2373,Z3820⟩,⟨(R Z701 u94 94),Z1562,(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z701 u94 94)⟩,⟨(R Z833 u145 145),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u57 Z3116 57),(R Z833 u145 145)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z864,Z1868,Z3158⟩,⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1032,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3475⟩,⟨Z525,Z1225,Z2382,Z3866⟩,⟨(R u7 Z707 7),Z1568,Z2677,(R u7 Z707 7)⟩⟩,⟨⟨(R u65 Z65 65),Z909,(R u101 Z1933 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z387,(R (R Z1099 u54 54) u150 150),(R Z2274 u124 124),Z3599⟩,⟨Z573,(R (R Z1367 u59 59) u155 155),Z2418,(R (R Z3999 u26 26) u90 90)⟩,⟨Z758,Z1652,Z2788,Z758⟩⟩,⟨⟨(R Z163 u3 3),Z944,(R u56 Z2031 56),Z3323⟩,⟨Z451,(R u7 Z1148 7),Z2336,Z3644⟩,⟨Z631,(R Z1470 u157 157),Z2484,Z4072⟩,⟨Z778,Z1749,Z2843,Z778⟩⟩,⟨⟨Z285,(R (R (R Z994 u28 28) u52 52) u148 148),Z2126,Z3388⟩,⟨(R Z492 u90 90),Z1194,Z2359,Z3706⟩,⟨(R Z673 u142 142),(R Z1522 u26 26),(R (R Z2588 u113 113) u122 122),(R Z673 u142 142)⟩,⟨Z801,Z1799,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z801⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z876,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R (R Z3184 u54 54) u58 58) u64 64) u190 190)⟩,⟨(R u7 Z341 7),(R Z1047 u5 5),Z2250,Z3495⟩,⟨(R Z540 u67 67),(R u57 Z1250 57),Z2388,Z3959⟩,⟨(R u7 Z716 7),Z1574,(R (R Z2695 u120 120) u124 124),(R u7 Z716 7)⟩⟩,⟨⟨(R u65 Z71 65),Z917,(R u101 Z1937 101),Z3294⟩,⟨(R u1 Z396 1),Z1106,(R u37 Z2290 37),Z3604⟩,⟨Z593,Z1426,Z2437,(R (R Z4022 u26 26) u90 90)⟩,⟨Z764,(R (R Z1656 u94 94) u95 95),Z2799,Z764⟩⟩,⟨⟨Z181,Z952,Z2055,Z3328⟩,⟨(R Z461 u26 26),(R u71 Z1165 71),Z2342,Z3651⟩,⟨Z641,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u57 Z2493 57),Z4108⟩,⟨Z785,Z1753,(R u56 Z2869 56),Z785⟩⟩,⟨⟨Z290,Z999,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3415⟩,⟨Z497,(R u56 Z1198 56),Z2366,Z3752⟩,⟨(R Z678 u142 142),Z1554,(R (R Z2592 u113 113) u122 122),(R Z678 u142 142)⟩,⟨Z811,Z1818,(R u123 (R u121 Z3039 121) 123),Z811⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z885 u26 26),Z1905,(R (R Z3208 u94 94) u125 125)⟩,⟨(R Z360 u136 136),Z1058,Z2258,Z3505⟩,⟨Z547,Z1341,Z2398,Z3971⟩,⟨(R u7 Z723 7),Z1608,(R u37 Z2712 37),(R u7 Z723 7)⟩⟩,⟨⟨Z155,Z924,Z1957,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u65 Z415 65),(R Z1127 u94 94),(R u101 Z2311 101),Z3612⟩,⟨Z597,(R (R Z1443 u90 90) u124 124),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z4028 u26 26) u90 90)⟩,⟨Z770,Z1724,(R u56 Z2810 56),Z770⟩⟩,⟨⟨Z185,(R Z969 u67 67),(R u57 Z2070 57),Z3359⟩,⟨Z473,Z1182,Z2346,Z3666⟩,⟨Z652,Z1504,(R u57 Z2506 57),Z4138⟩,⟨Z791,(R Z1760 u97 97),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z791⟩⟩,⟨⟨(R Z296 u69 69),Z1011,(R Z2165 u105 105),Z3425⟩,⟨Z505,(R u56 Z1202 56),Z2370,Z3757⟩,⟨Z685,Z1558,Z2613,Z685⟩,⟨(R u1 Z823 1),Z1831,(R u57 Z3110 57),(R u1 Z823 1)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z897,(R u37 Z1912 37),Z3227⟩,⟨(R u71 Z366 71),(R Z1072 u69 69),Z2267,Z3522⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2408 u39 39),Z3978⟩,⟨(R u71 Z736 71),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u101 Z2742 101),(R u71 Z736 71)⟩⟩,⟨⟨Z159,Z935,(R u56 Z2025 56),Z3318⟩,⟨Z440,(R u7 Z1137 7),Z2330,Z3635⟩,⟨(R Z621 u5 5),Z1448,Z2465,Z4056⟩,⟨Z774,Z1729,Z2817,Z774⟩⟩,⟨⟨Z247,Z976,(R Z2086 u33 33),Z3382⟩,⟨Z484,Z1187,Z2351,Z3690⟩,⟨Z664,Z1515,(R (R (R (R Z2562 u52 52) u54 54) u58 58) u178 178),Z4146⟩,⟨Z797,Z1773,(R u57 Z2925 57),Z797⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1020,Z2170,Z3445⟩,⟨(R Z515 u3 3),Z1213,Z2374,Z3823⟩,⟨(R Z702 u94 94),Z1563,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z702 u94 94)⟩,⟨(R u65 Z840 65),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u57 Z3117 57),(R u65 Z840 65)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479467 ok2479467)
