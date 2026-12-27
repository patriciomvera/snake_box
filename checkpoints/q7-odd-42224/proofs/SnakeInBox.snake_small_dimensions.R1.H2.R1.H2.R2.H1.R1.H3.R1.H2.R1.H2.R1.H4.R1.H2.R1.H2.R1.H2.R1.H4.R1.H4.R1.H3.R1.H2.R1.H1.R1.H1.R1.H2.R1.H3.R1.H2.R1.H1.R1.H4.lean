import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2477828 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 11543740460) (lf 286725) (lf 286725)) (lf 6644097059) (lf 8486430125394151096454) (lf 1941613)) (node (node (lf 918828891648401540) (lf 1015887) (lf 918828891648401540) (lf 918828891648401540)) (lf 468396903785332744) (lf 132505178579145) (lf 811091)) (node (lf 30238247673875) (lf 35737416605713) (lf 123159866687688) (lf 3227943)) (node (lf 990878240020267148) (lf 1400987) (lf 486445941139456068) (lf 15436144742))) (node (node (node (lf 4630585349) (lf 13087801408) (lf 4630585349) (lf 4630585349)) (lf 55528088969221) (lf 8560262142083443769540) (lf 68726792233005)) (node (node (lf 2214731785) (lf 131956697071716) (lf 2214731785) (lf 2214731785)) (lf 11745468587) (lf 6241853461) (lf 1024092)) (node (lf 118209782145171) (lf 106114751766697) (lf 68725987057693) (lf 3211591)) (node (lf 10671579287) (lf 106115691372719) (lf 4353927054535982596134) (lf 125354526933016))) (node (node (node (lf 1237127) (lf 14362001475) (lf 1237127) (lf 1237127)) (lf 1368103) (lf 6241755205) (lf 69826438291503)) (node (lf 1204243) (lf 8707655931444491223180) (lf 122610110881943) (lf 3227907)) (node (lf 119307817394327) (lf 3691405347) (lf 105785658223678075989245982) (lf 3244381)) (node (lf 53328528777241) (lf 1153027620231119024) (lf 62129454243913) (lf 125354795368476))) (node (node (node (lf 110512261111941) (lf 123158724870216) (lf 110512261111941) (lf 110512261111941)) (lf 127005875314855) (lf 909391) (lf 508966138500743216)) (node (lf 1946361877) (lf 11745452199) (lf 48934106505241) (lf 3326223)) (node (lf 10671595675) (lf 855785096552431766) (lf 9445746397716005191888) (lf 3252619)) (node (lf 123708011454623) (lf 6778560517) (lf 128108608659657) (lf 126455112319016)))) (node (node (node (node (lf 1204357) (lf 13087719478) (lf 1204357) (lf 1204357)) (lf 11476983971) (lf 40136939708425) (lf 68726792478821)) (node (node (lf 1216014783430770704) (lf 123159664394326) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 92919941079177) (lf 123709085524113) (lf 1040503)) (node (lf 47832446984211) (lf 62126769446953) (lf 423388948615282714) (lf 3326251)) (node (lf 4228128799) (lf 35738356211743) (lf 130307497435301) (lf 85772107743256))) (node (node (node (lf 2508919334607006007301) (lf 117660629778496) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 88255274378863047984037892) (lf 8560262142083443769480) (lf 132507057823949)) (node (node (lf 5436088337) (lf 15436054630) (lf 5436088337) (lf 5436088337)) (lf 59926672416805) (lf 48384015106068) (lf 69826908110942)) (node (lf 1253401) (lf 132504104607917) (lf 68725718491165) (lf 3342663)) (node (lf 14966579351) (lf 1581121) (lf 128108608413863) (lf 10201579544))) (node (node (node (lf 22541666164741) (lf 15301640259) (lf 22541666164741) (lf 22541666164741)) (lf 56628003282983) (lf 15906513101) (lf 132507192058031)) (node (lf 3422740499) (lf 1433647) (lf 122060287959190) (lf 3293443)) (node (lf 119309428007061) (lf 409620) (lf 122609909481630) (lf 3318163)) (node (lf 35736342700049) (lf 1153027619828400288) (lf 57731273269289) (lf 10470015004))) (node (node (node (lf 110512261243017) (lf 13422788680) (lf 110512261243017) (lf 110512261243017)) (lf 127005875364007) (lf 1958095) (lf 132507057660081)) (node (lf 1946329093) (lf 16040452263) (lf 6510288921) (lf 3293463)) (node (lf 18143888236565) (lf 104465886920854) (lf 9445746397715736690848) (lf 10470088732)) (node (lf 106113677893777) (lf 125907571875973) (lf 128108608430249) (lf 100067101294636)))) (node (node (node (node (lf 1335431) (lf 117659958689846) (lf 1335431) (lf 1335431)) (lf 2751766563) (lf 3837283095438648967176) (lf 62129722662989)) (node (node (lf 1433759) (lf 14362312790) (lf 1433759) (lf 1433759)) (lf 97318121808009) (lf 8855446076609906966672) (lf 8523800679)) (node (lf 10256777044239291965458) (lf 91882494582086001678942224) (lf 8389369947) (lf 3211583)) (node (lf 4228112407) (lf 69823216672815) (lf 127558718357668) (lf 105563317338136))) (node (node (node (lf 13221568645) (lf 131954281152576) (lf 13221568645) (lf 13221568645)) (lf 95119098552453) (lf 12175328519692063703106) (lf 131957302001868)) (node (node (lf 11879456909) (lf 1032316) (lf 11879456909) (lf 11879456909)) (lf 130304007577771) (lf 52232641470487) (lf 141303419248833)) (node (lf 396334361072549908) (lf 132503030800529) (lf 14832730268) (lf 3260747)) (node (lf 18144022470681) (lf 35738289045536) (lf 127558852591782) (lf 105563585773596))) (node (node (node (lf 40134926016521) (lf 16107044931) (lf 40134926016521) (lf 40134926016521)) (lf 10846928735012546469922) (lf 15906611405) (lf 1974385)) (node (lf 84672462880915) (lf 3154468903) (lf 1777753) (lf 3178761)) (node (lf 7969714099905612644488) (lf 34638307680279) (lf 436900847076180048) (lf 3178861)) (node (lf 87045020344130017658339344) (lf 811075) (lf 7047258185) (lf 11274838056))) (node (node (node (lf 7379454317793297612932) (lf 15033172047) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 8486322024707295297670) (lf 62128917192781) (lf 9445818464107210014896)) (node (lf 86321931657363) (lf 26941189365801) (lf 6510288969) (lf 3178785)) (node (lf 88521223397525) (lf 106115288604825) (lf 6778806307) (lf 12886007872)) (node (lf 123705863905425) (lf 1026932878448541828) (lf 132506789159081) (lf 109962706092076)))) (node (node (node (node (lf 873787397950718084) (lf 131953610063926) (lf 873787397950718084) (lf 873787397950718084)) (lf 24741763391493) (lf 128106595147973) (lf 62129722466349)) (node (node (lf 1187857) (lf 131956428636256) (lf 1187857) (lf 1187857)) (lf 8560118005452542083208) (lf 6107619411) (lf 7986798647)) (node (lf 100615985504407) (lf 132503030849709) (lf 8389402717) (lf 3350935)) (node (lf 10805829787) (lf 11732696719070564040734) (lf 61029942616103) (lf 10201194520))) (node (node (node (lf 13221666949) (lf 13423370312) (lf 13221666949) (lf 13221666949)) (lf 1026915284316102818) (lf 1679437) (lf 69826572574823)) (node (lf 11879587985) (lf 130304007577741) (lf 4353854988144777773078) (lf 3162371)) (node (lf 101715094462613) (lf 8855301943827497287824) (lf 69825498701855) (lf 3244369)) (node (lf 53328528793625) (lf 141300197744801) (lf 7047274597) (lf 10469629980))) (node (node (node (lf 84122371432581) (lf 1032259) (lf 84122371432581) (lf 84122371432581)) (lf 100616656707747) (lf 1695823) (lf 62129722499121)) (node (lf 1946329107) (lf 7449600047) (lf 5973401625) (lf 3211535)) (node (lf 7969822190145161560200) (lf 531458844581576726) (lf 141302345490641) (lf 3244399)) (node (lf 106113677910173) (lf 6778593349) (lf 7584161833) (lf 13892911144))) (node (node (node (lf 95118293049477) (lf 15435874383) (lf 95118293049477) (lf 95118293049477)) (lf 26940786663433) (lf 101553310987325458780586000) (lf 9445818463007429755056)) (node (lf 85771907383428) (lf 62126769446959) (lf 123709622509769) (lf 3178789)) (node (lf 121506572230797) (lf 105565532782744) (lf 106993846205060452603936802) (lf 1695879)) (node (lf 1335331) (lf 12027736546106405347394) (lf 7449976939) (lf 123156845821996))))) (node (node (node (node (node (lf 548883) (lf 11543756844) (lf 548883) (lf 548883)) (lf 3615787041520735256611) (lf 8486466157489704943750) (lf 62129722712165)) (node (node (lf 918828892453707908) (lf 1695868) (lf 918828892453707908) (lf 918828892453707908)) (lf 468400752277372936) (lf 132506252353741) (lf 811059)) (node (lf 30238650343447) (lf 62126769446957) (lf 119311374549144) (lf 3260711)) (node (lf 990879889489035404) (lf 12752076954) (lf 486445941139456036) (lf 16107233392))) (node (node (node (lf 2483200005) (lf 109964048269376) (lf 2483200005) (lf 2483200005)) (lf 3020201989) (lf 7969930299079227113608) (lf 110016382146554406048989228)) (node (node (lf 3288473609) (lf 15301836900) (lf 3288473609) (lf 3288473609)) (lf 11611234467) (lf 6241689621) (lf 8389492828)) (node (lf 118209782210711) (lf 97318390276241) (lf 8389369933) (lf 3227975)) (node (lf 12819095707) (lf 106115691372703) (lf 4353900032388126785574) (lf 126454038577176))) (node (node (node (lf 1368199) (lf 14362894422) (lf 1368199) (lf 1368199)) (lf 30239321546787) (lf 7315497029) (lf 110620845065368920025317422)) (node (lf 1543675923) (lf 1062946280693907596) (lf 122609976533143) (lf 3252619)) (node (lf 119307280507017) (lf 3691405331) (lf 123710025162911) (lf 3211615)) (node (lf 35736342732817) (lf 1153027620231119008) (lf 62129454243881) (lf 126454307012636))) (node (node (node (lf 92919001391241) (lf 125357748158536) (lf 92919001391241) (lf 92919001391241)) (lf 100617059360931) (lf 1712335) (lf 141303419363561)) (node (lf 1677893637) (lf 12819226795) (lf 5973401625) (lf 3211543)) (node (lf 10537361555) (lf 104465954168998) (lf 8302034753247350751392) (lf 3187075)) (node (lf 88521223381137) (lf 97926681079912863791333380) (lf 128108608659625) (lf 131952670539816)))) (node (node (node (node (lf 1335429) (lf 109963377180726) (lf 1335429) (lf 1335429)) (lf 93469629776035) (lf 44535120453641) (lf 59930565189677)) (node (node (lf 1302673) (lf 125358687682646) (lf 1302673) (lf 1302673)) (lf 101716705222823) (lf 132505178546321) (lf 974951)) (node (lf 47832447049751) (lf 62125695639569) (lf 1810525) (lf 3178801)) (node (lf 6375612447) (lf 69823350956087) (lf 129757943210180) (lf 92369177608216))) (node (node (node (lf 9463472261) (lf 123158187999296) (lf 9463472261) (lf 9463472261)) (lf 95119098552483) (lf 8560262142083443753096) (lf 132507057823917)) (node (node (lf 5436219409) (lf 15436071014) (lf 5436219409) (lf 5436219409)) (lf 216197523944275980) (lf 50583441014804) (lf 69826908110910)) (node (lf 18143619768341) (lf 132503030833297) (lf 105181121531399715726917660) (lf 3162443)) (node (lf 14966841503) (lf 35738356162593) (lf 130857454854342) (lf 92369446043676))) (node (node (node (lf 40134925950981) (lf 15302418532) (lf 40134925950981) (lf 40134925950981)) (lf 56628540153895) (lf 14832738501) (lf 131957436235982)) (node (lf 10134659219) (lf 3288719399) (lf 118761685827734) (lf 3318163)) (node (lf 119309428072601) (lf 3355738132) (lf 1843297) (lf 3342687)) (node (lf 53328528744465) (lf 565315) (lf 7584161893) (lf 94569274638376))) (node (node (node (lf 6198790635083801870468) (lf 13422805064) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 6715398561535624495238) (lf 1712209) (lf 141303419314353)) (node (lf 1946329093) (lf 16040583343) (lf 729161) (lf 3326231)) (node (lf 51129505521685) (lf 106115288719529) (lf 9445746396616225063072) (lf 11275395112)) (node (lf 123705863938193) (lf 125907840311429) (lf 132506789388489) (lf 105564659515436)))) (node (node (node (node (lf 1335443) (lf 123157516910646) (lf 1335443) (lf 1335443)) (lf 3020202019) (lf 3837319124235667931144) (lf 62129722662957)) (node (node (lf 1695903) (lf 14362329174) (lf 1695903) (lf 1695903)) (lf 6789194545579406164104) (lf 712787) (lf 8523800663)) (node (lf 87421443301523) (lf 91882494649641645491191824) (lf 6241869853) (lf 3277119)) (node (lf 6375596055) (lf 69823216672799) (lf 129757741613220) (lf 10201096216))) (node (node (node (lf 10000375941) (lf 12885917760) (lf 10000375941) (lf 10000375941)) (lf 125905692598437) (lf 1695949) (lf 1957999)) (node (lf 14026940557) (lf 95119232770189) (lf 47834326425623) (lf 17248944352)) (node (lf 396330512580509704) (lf 132504104607889) (lf 1826911) (lf 3293515)) (node (lf 35736342749213) (lf 4362469408) (lf 130857387475110) (lf 10469531676))) (node (node (node (lf 40134926082057) (lf 16107724912) (lf 40134926082057) (lf 40134926082057)) (lf 10847144907794660253730) (lf 14832738445) (lf 62129856946281)) (node (lf 1220629) (lf 4228243499) (lf 6510288983) (lf 3211529)) (node (lf 7969822190145161576596) (lf 34638307581975) (lf 436900847076180000) (lf 3244397)) (node (lf 87046200935750735069642768) (lf 1614019) (lf 7047258153) (lf 13087604776))) (node (node (node (lf 1155085) (lf 15034081376) (lf 1155085) (lf 1155085)) (lf 1384489) (lf 62128917192777) (lf 8892402629997261095088)) (node (lf 86321931657349) (lf 35737416622125) (lf 53332287234073) (lf 3244321)) (node (lf 88521223397517) (lf 105565532897448) (lf 7181492323) (lf 1105987)) (node (lf 123708011454617) (lf 1630279) (lf 1080992019110461640) (lf 11543371820)))) (node (node (node (node (lf 1089541) (lf 12214829110) (lf 1089541) (lf 1089541)) (lf 55528357437477) (lf 128106595147913) (lf 68726792429645)) (node (node (lf 2214731789) (lf 15033401440) (lf 2214731789) (lf 2214731789)) (lf 8560118009301034123400) (lf 6241804357) (lf 7986667575)) (node (lf 118208171548823) (lf 106114751783081) (lf 6510321693) (lf 3178821)) (node (lf 10805829783) (lf 12953575607) (lf 61029808365639) (lf 13892780056))) (node (node (node (lf 13221798021) (lf 1695811) (lf 13221798021) (lf 13221798021)) (lf 1026913085091496068) (lf 5436448837) (lf 62129856897071)) (node (lf 14027071633) (lf 130303739076749) (lf 4353827965996922093590) (lf 3187075)) (node (lf 119307280507029) (lf 450611) (lf 69825364451415) (lf 3342673)) (node (lf 53330676293663) (lf 106115288670369) (lf 57731273498697) (lf 13892812828))) (node (node (node (lf 92918464454789) (lf 1597566) (lf 92918464454789) (lf 92918464454789)) (lf 127004935774371) (lf 663631) (lf 508967238281003088)) (node (lf 1946329107) (lf 11879702695) (lf 53332287348809) (lf 3244303)) (node (lf 1270031589472165906) (lf 531454995955236886) (lf 141302345474265) (lf 3260783)) (node (lf 123705863954589) (lf 4899512325) (lf 62129453998121) (lf 117659019165736))) (node (node (node (lf 112710479093893) (lf 15436734566) (lf 112710479093893) (lf 112710479093893)) (lf 26940786647049) (lf 101553901283135817486237712) (lf 974947)) (node (lf 85772108734596) (lf 35737416605737) (lf 123709622509721) (lf 3227941)) (node (lf 720662262378037388) (lf 12819194011) (lf 1876069) (lf 14362402902)) (node (lf 2617548835) (lf 12027736550504854511682) (lf 7315742819) (lf 125355869110316))))) (node (node (node (node (node (lf 1161964990027153412) (lf 105565330604086) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 11208532131) (lf 1646665) (lf 68727060930667)) (node (node (lf 253969) (lf 1032271) (lf 253969) (lf 253969)) (lf 468400752277356552) (lf 123709085556881) (lf 679987)) (node (lf 47830836387863) (lf 62125695672337) (lf 123159866572952) (lf 3309863)) (node (lf 1302559) (lf 1564735) (lf 468429893160960036) (lf 1106044))) (node (node (node (lf 4630683653) (lf 12885549120) (lf 4630683653) (lf 4630683653)) (lf 6778363941) (lf 8560226109437932765320) (lf 110016824881924623630434348)) (node (node (lf 5435957257) (lf 15301853284) (lf 5435957257) (lf 5435957257)) (lf 95669055742114) (lf 50583441129540) (lf 8389492828)) (node (lf 6715326495144419672198) (lf 132503030833321) (lf 6241755165) (lf 3260743)) (node (lf 14966579355) (lf 12819292335) (lf 4353927054535982366758) (lf 131951596797976))) (node (node (node (lf 1630343) (lf 15033172035) (lf 1630343) (lf 1630343)) (lf 56627600613411) (lf 7315628109) (lf 110621361578709332567638062)) (node (lf 1812111379) (lf 1062944631225090188) (lf 122060287959238) (lf 3260675)) (node (lf 101715094446217) (lf 3422855189) (lf 123160269340878) (lf 3244383)) (node (lf 53328528777233) (lf 1153027620231053472) (lf 7047274569) (lf 131951865233436))) (node (node (node (lf 110511187435657) (lf 126457259802696) (lf 110511187435657) (lf 110511187435657)) (lf 127005338427555) (lf 1695943) (lf 141303419347153)) (node (lf 1677893637) (lf 16040452267) (lf 6510288969) (lf 3227927)) (node (lf 86871888846994) (lf 104465954168982) (lf 9445746397716005191840) (lf 3219847)) (node (lf 106113677893785) (lf 125907840344261) (lf 132506789404873) (lf 11275305000)))) (node (node (node (node (lf 1597573) (lf 12214460470) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 44535120437257) (lf 68726792478765)) (node (node (lf 1433745) (lf 126458199326806) (lf 1433745) (lf 1433745)) (lf 97318121824393) (lf 132506252353681) (lf 974935)) (node (lf 10256632915856673923090) (lf 62126769446929) (lf 6510321755) (lf 3260721)) (node (lf 2080595991) (lf 69823350956079) (lf 129757943210148) (lf 94568200896536))) (node (node (node (lf 10000343173) (lf 125357211287616) (lf 10000343173) (lf 10000343173)) (lf 125905424130211) (lf 745549) (lf 132507057627309)) (node (node (lf 9731940489) (lf 16107143280) (lf 9731940489) (lf 9731940489)) (lf 486415151055273996) (lf 1761367) (lf 69826907979838)) (node (lf 13745439023113) (lf 106114751733905) (lf 123709890863261) (lf 3195211)) (node (lf 8191210140627843104918) (lf 4362584112) (lf 130857454854310) (lf 94568469331996))) (node (node (node (lf 22541666230281) (lf 15435874371) (lf 22541666230281) (lf 22541666230281)) (lf 56628540137507) (lf 15906480325) (lf 131957436039342)) (node (lf 10403094675) (lf 4228259887) (lf 999917878962077846) (lf 3326211)) (node (lf 119309428007049) (lf 294932) (lf 53332690051105) (lf 3228003)) (node (lf 53330676293657) (lf 581699) (lf 62129454227529) (lf 100066832859176))) (node (node (node (lf 7379382255801213173892) (lf 14362001487) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8486285992611741450374) (lf 53331750395977) (lf 132506789224625)) (node (lf 237589) (lf 8781505959783715651750) (lf 5973286937) (lf 3195163)) (node (lf 144131132739452940) (lf 106115288719513) (lf 6913040483) (lf 11543830572)) (node (lf 123708011454621) (lf 918844288368394372) (lf 132506789388457) (lf 11543273516)))) (node (node (node (node (lf 1597587) (lf 125356540198966) (lf 1597587) (lf 1597587)) (lf 6778298403) (lf 3837319128084159971336) (lf 68727060930637)) (node (node (lf 1695919) (lf 125359358771296) (lf 1695919) (lf 1695919)) (lf 8560118009301034123428) (lf 745555) (lf 8523800631)) (node (lf 100615582834835) (lf 97318524526761) (lf 68725718605853) (lf 3309887)) (node (lf 6375858207) (lf 11732417495893667069982) (lf 1062977070777794724) (lf 13087473688))) (node (node (node (lf 13221601413) (lf 12885934144) (lf 13221601413) (lf 13221601413)) (lf 125905424130181) (lf 1679555) (lf 62129856929895)) (node (lf 10805715081) (lf 130303739125901) (lf 52232641372183) (lf 17248944320)) (node (lf 396334361072549896) (lf 7084346957107568115856) (lf 69825498701915) (lf 3342667)) (node (lf 53328528793629) (lf 141300197744825) (lf 1908841) (lf 13087506460))) (node (node (node (lf 9740205143287027277828) (lf 1015875) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 10847144912193109418018) (lf 15906480269) (lf 62129856946257)) (node (lf 1677893651) (lf 4228243495) (lf 5973401673) (lf 3326217)) (node (lf 7969822186296669536392) (lf 279253416822489110) (lf 436900846807679008) (lf 3309933)) (node (lf 87046201075363972919820304) (lf 1630403) (lf 57731139051561) (lf 109962437656616))) (node (node (node (lf 86321394720901) (lf 15301640271) (lf 86321394720901) (lf 86321394720901)) (lf 26940786663461) (lf 62127843385361) (lf 9445818464107209818288)) (node (lf 85772108734610) (lf 35737416622121) (lf 6510288921) (lf 3277089)) (node (lf 121506840682651) (lf 105565532897432) (lf 6913024035) (lf 13422878792)) (node (lf 123708011454609) (lf 56630687899719) (lf 1080992019110461608) (lf 13892943916)))) (node (node (node (node (lf 1409359877) (lf 12214845494) (lf 1409359877) (lf 1409359877)) (lf 2751766533) (lf 128107668906181) (lf 68726792429613)) (node (node (lf 3288473613) (lf 15033417824) (lf 3288473613) (lf 3288473613)) (lf 8560118009301034107016) (lf 6241804309) (lf 8389492828)) (node (lf 118209782161559) (lf 132503030849705) (lf 68725987057741) (lf 3227973)) (node (lf 12819112095) (lf 12953575599) (lf 61029808365607) (lf 117657945423896))) (node (node (node (lf 7231862348606289805445) (lf 1597519) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1026915284114751620) (lf 6241787981) (lf 69826572574767)) (node (lf 14027202705) (lf 792728653582860428) (lf 4353854988144777674774) (lf 3195139)) (node (lf 88520954929289) (lf 417827) (lf 69825364418591) (lf 3178845)) (node (lf 18143888220177) (lf 141300197695665) (lf 57731273498665) (lf 117658213859356))) (node (node (node (lf 92919001325701) (lf 13893173320) (lf 92919001325701) (lf 92919001325701)) (lf 100617059377319) (lf 647239) (lf 508967238281003056)) (node (lf 172051) (lf 12819243183) (lf 6510288983) (lf 3260687)) (node (lf 1270064574955216914) (lf 531458844581478422) (lf 123709622460577) (lf 3285391)) (node (lf 106113677910169) (lf 55530236715013) (lf 7047028777) (lf 123156577386536))) (node (node (node (lf 112711552966797) (lf 16107044943) (lf 112711552966797) (lf 112711552966797)) (lf 216195324652584968) (lf 101553901350691461298487312) (lf 974931)) (node (lf 1237015) (lf 26941055115281) (lf 119311441666201) (lf 3326245)) (node (lf 990879889489084564) (lf 1564843) (lf 55531981545509) (lf 15033491552)) (node (lf 6644080675) (lf 127008023060679) (lf 7315742763) (lf 126455380754476))))) (node (node (node (node (node (lf 1106053) (lf 12214362166) (lf 1106053) (lf 1106053)) (lf 11476967587) (lf 44535120453701) (lf 62129722712109)) (node (node (lf 385041) (lf 1695870) (lf 385041) (lf 385041)) (lf 97318121824421) (lf 132506252353737) (lf 64877763379250)) (node (lf 47832447000599) (lf 35737416572945) (lf 6376104027) (lf 3326247)) (node (lf 2214846487) (lf 35738356211759) (lf 486445941139210276) (lf 1106046))) (node (node (node (lf 4630814725) (lf 13893107776) (lf 4630814725) (lf 4630814725)) (lf 6778298373) (lf 8560262138234951729288) (lf 110016824868412175078228012)) (node (node (lf 3288604689) (lf 131956831289446) (lf 3288604689) (lf 3288604689)) (lf 1417261) (lf 50583441129492) (lf 69826438225983)) (node (lf 7895918115861830975622) (lf 106114751766673) (lf 8389369885) (lf 3293511)) (node (lf 12819095703) (lf 12819292319) (lf 4353927053985891008550) (lf 10201563160))) (node (node (node (lf 1122313) (lf 15033983072) (lf 1122313) (lf 1122313)) (lf 30239724216359) (lf 14832771277) (lf 110621361574202983892762670)) (node (lf 5570207763) (lf 1062946280693858444) (lf 999917878962077846) (lf 3285391)) (node (lf 119307280490633) (lf 409636) (lf 123160269275294) (lf 3277151)) (node (lf 53330676293661) (lf 9445602264933327044768) (lf 7047274537) (lf 10469998620))) (node (node (node (lf 110512261177481) (lf 131954818023496) (lf 110512261177481) (lf 110512261177481)) (lf 127005875298467) (lf 1827023) (lf 141303419347121)) (node (lf 204821) (lf 12819226791) (lf 794713) (lf 3277079)) (node (lf 1286173) (lf 101167352037526) (lf 9445746397716005126304) (lf 10201653272)) (node (lf 123705863938201) (lf 112713432342661) (lf 132506789404841) (lf 11275321384)))) (node (node (node (node (lf 1204359) (lf 13893025846) (lf 1204359) (lf 1204359)) (lf 24741763391523) (lf 3837319128084159971396) (lf 68727060930661)) (node (node (lf 1695889) (lf 131955757547606) (lf 1695889) (lf 1695889)) (lf 101716168335497) (lf 8855378520966094717072) (lf 974903)) (node (lf 10256777031044749778962) (lf 91880723694654925561987088) (lf 68725987057755) (lf 3309873)) (node (lf 6375596059) (lf 69823350956063) (lf 1062977070777794724) (lf 100065759117336))) (node (node (node (lf 11074084997) (lf 126456722931776) (lf 11074084997) (lf 11074084997)) (lf 125905692565667) (lf 876635) (lf 130307497500845)) (node (node (lf 10805715085) (lf 16107159664) (lf 10805715085) (lf 10805715085)) (lf 97318390292621) (lf 52232775721031) (lf 69826371108926)) (node (lf 3246771085906328846344) (lf 132504104607913) (lf 15034196172) (lf 3244363)) (node (lf 1318945) (lf 4362584096) (lf 1071984270166769830) (lf 100066027552796))) (node (node (node (lf 40133852274697) (lf 15436636262) (lf 40133852274697) (lf 40133852274697)) (lf 56628540203047) (lf 13758931085) (lf 131407076245678)) (node (lf 10403111059) (lf 7449485359) (lf 122060220711062) (lf 3350935)) (node (lf 6789122479188201341064) (lf 1499191) (lf 53332689952801) (lf 3342691)) (node (lf 53330676293649) (lf 680003) (lf 62129454227497) (lf 105564391079976))) (node (node (node (lf 7379454313395251101828) (lf 14362992726) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8486322024707362447494) (lf 62127843418185) (lf 9445818464107210014928)) (node (lf 172037) (lf 1450033) (lf 729113) (lf 3244315)) (node (lf 3394345040695296950284) (lf 101717107875993) (lf 7181475939) (lf 12214919222)) (node (lf 106113677861009) (lf 1026930679425286276) (lf 128108474212521) (lf 13087637548)))) (node (node (node (node (lf 1597603) (lf 126456051843126) (lf 1597603) (lf 1597603)) (lf 3020234789) (lf 3837319128084159954952) (lf 68727060930605)) (node (node (lf 927837191354318982) (lf 126458870415456) (lf 927837191354318982) (lf 927837191354318982)) (lf 8560081976655523119240) (lf 679955) (lf 7986798679)) (node (lf 118207768879251) (lf 106114751783085) (lf 6510321741) (lf 3326271)) (node (lf 3468267126628559306774) (lf 11732696719620923834398) (lf 1892455) (lf 109961363914776))) (node (node (node (lf 11074183301) (lf 13422362691) (lf 11074183301) (lf 11074183301)) (lf 125905692565637) (lf 13826097346) (lf 69826572574827)) (node (lf 11879456905) (lf 97318390243469) (lf 4353854988144777773126) (lf 17248813248)) (node (lf 396334361072533512) (lf 8855234388183685070992) (lf 69825498701911) (lf 3178833)) (node (lf 35736342749209) (lf 141300197744817) (lf 62129454243941) (lf 109961632350236))) (node (node (node (lf 9740205152083120300036) (lf 1597564) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 96218610196643) (lf 8707854109071898083468) (lf 62129856946225)) (node (lf 1677893651) (lf 7449468967) (lf 729175) (lf 3162383)) (node (lf 7969822190145161576584) (lf 531458844581576742) (lf 436899747296051232) (lf 3211631)) (node (lf 88521357631641) (lf 1613893) (lf 7584161865) (lf 11274936360))) (node (node (node (lf 95118293082253) (lf 15302516836) (lf 95118293082253) (lf 95118293082253)) (lf 22542605918217) (lf 62128917192721) (lf 9445818464106941382832)) (node (lf 83572884127876) (lf 62125695688745) (lf 5973286937) (lf 3326241)) (node (lf 86322065875085) (lf 101717040758936) (lf 7181459491) (lf 1105999)) (node (lf 8264866511433774596240) (lf 12027664488512367419458) (lf 1080992018976014504) (lf 117659287601196)))) (node (node (node (node (lf 2483101701) (lf 12885450816) (lf 2483101701) (lf 2483101701)) (lf 6778331173) (lf 128107668971721) (lf 59930162339885)) (node (node (lf 5435957261) (lf 126459138850916) (lf 5435957261) (lf 5435957261)) (lf 1342130966160039970) (lf 5570600981) (lf 1024108)) (node (lf 100615985488019) (lf 132504104607919) (lf 53332555702301) (lf 3342661)) (node (lf 14966595743) (lf 12953575583) (lf 4353927054535982596166) (lf 123155503644696))) (node (node (node (lf 1122439) (lf 1695939) (lf 1122439) (lf 1122439)) (lf 1026915284316102788) (lf 7315529805) (lf 69826438324327)) (node (lf 7674638256168252833928) (lf 1062946280693907620) (lf 4353854987594686316566) (lf 3219847)) (node (lf 101715631349911) (lf 417811) (lf 105784551419033653416149022) (lf 3195229)) (node (lf 35736342732825) (lf 869299194036617376) (lf 7584161895) (lf 123155772080156))) (node (node (node (lf 110511187370117) (lf 117661166649416) (lf 110511187370117) (lf 110511187370117)) (lf 127005338443943) (lf 778319) (lf 508967238012370992)) (node (lf 1946361877) (lf 16040468655) (lf 5973401673) (lf 3293455)) (node (lf 87421711769747) (lf 105015642742935) (lf 141302345441441) (lf 3309935)) (node (lf 123705863954585) (lf 6778626117) (lf 132506789404901) (lf 125355600674856))) (node (node (node (lf 918820095555379332) (lf 16107823216) (lf 918820095555379332) (lf 918820095555379332)) (lf 468400752277372964) (lf 123709085556937) (lf 974899)) (node (lf 17044108140563) (lf 62125695672361) (lf 123709622395033) (lf 3211559)) (node (lf 990879889489084556) (lf 1564827) (lf 59930162274341) (lf 15301927012)) (node (lf 2886000675) (lf 7896134315035445444742) (lf 7449960547) (lf 131952938975276))))))
set_option maxRecDepth 524288 in
private def p2477828 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e7a544c21f0ff52a1e228852e950b0cec4704a8389ce135c4444a8192ba0b0a52ac4330a5d266652a899887e30f4c1f84a7f870a0f124acc041007e1da44ac876694fb135c50e4a7b843e25ea298c1670a6129e607688d294ef0dc41e44a758676236a539c49309ae1292538c82d14df183c352449f8d02127c2c24a6d8c02142c3524a6b8c0216522c7c2330b1d29a61cd83be928b0d941b181191289299e12e83629333266433c4a65806e03e2531c261133e1e824dec6891379298607e84b894bf112c223842092070ff42d584cd0c66240a52ec3a30742025a52dc3d7084129661c288e094af089410b87de91f323e42ee85c50fc129561e983d5084123e647c87d494a7085c50346e9865a1ba2528c11d02ad293e4c0814e949b018c05f4a4b88d2118c33b4a49892612ea523c4730cc129162f5858a9487177c2d64a41865a0f2251fc67f069128f634283489477039c4fe4a3986761a842508348946f13ac4e54a35845628ce15182bc94630a8c1054a2f841a08ac11888d10032034c0b1817c945b0cc4515c067053528a61af829a944f01dc0f18182944b1d8c35c80048e3b1d8438e4a2380d20a6a510c5190d39287e080813292430dac4904a1d81da27f64fe8348943714843504a198e6a10c250bc24106d1285619d835a92470d9c1b282e71245284e0738136942303cc0788018941f124c26a83d9095128360348426941714642534a0987fa16aa503c33b068d2816081810111a9280e10f88d0940311cc20b49ff869627f634284a68b9b183c2e649fb84820a0a4fcc1070d360d624fbc39f13eb05841c149f387ea168a4f8c327062e025a385c4b508290c3e187870b011127be319867489e713cc4ed46d98db202224f6c56d0b3d27ae17d83b293d301f416249e7823a05524f2c0890e6e1d8c36b49e384c20d8a4f0c493094d277e1c283c293bb113c2c949c181c227024edc4730aad2766090836693af1a3c40e49d58e5e10c20dfc1bf075d274e08e84ca8b9b0f642e6858693a3011c14249cf89d2073409849cd81da146c4e449cb8b0a1a0425449c989ca271e1ec84aa938b04741b249c3870a0d8a4e0c1c1137d13b627689bf80a604da4dec68b115526ee2f7858c937304741b78364936f178c2c649b580fa060a4d9c0e7095126c646187c8935f039c1a549ad835e0eca4d5c13d0525254627f8950935309641b1473184320a12363c4310d8e1cc24d3c07d058d269602984f70265268e1f4859091f7077c47d49a1823a0d9a4cfc3fd0bc216c2470c69911c126762de824b04fd266e1c181a102c908fe073834c847308e4005823e9333114421b439981120e644cbc6dd0eba1c4a4cac60f0d3d264e05c8096932308dc1178018931f046404b498d8d6207cc2b5498b86760d624c4c33b11d1261e1c586ac930b142c35049838f761ed421b431d863a025a4c0c0d311a51cae199831f012d0b7e05c82df012d1aee35d872b086125fe343849b0b0125f608e893892f715b42c149798eca1af24bbc4030bd20ffa4bac3d30b2525ce05180a1076106960d2854692e3124c25c496f88260294207496d869225ae34284a880570a5414b836f005602b403649698cfe1ab24b3c1e503ce20aa4acc4ff12b12576150895c92cb0b9c14d49638c72196a4b0c72d086124ee41f893a92bf05840d6495782c205dc4ab809692bb058404b495b8a3212aa4acc1e702a124ee48e85ef1275255e18a82bc8d9f10c4367873492530e7449449558a6e1ab24a9c315012d0ab612e83a506c10a7e15582ad0bfa0a7a4a8c47f0ad5253e24384ff0ad525362f8894b8536081414e49498a32155a4a3c39b06c9251612e809692870c94119829c928308b414c493f91a21f3249ec261053124c626884ff09fa24c2392c6e70eba1c9249dc43308c611941f8842292730ff426549378c3a1a7a12bc257052d24d612c8366926700641e983d5084d24c648d8888925f1a3c496c33b06ad24ae468881292530e7c04b492184ba2482493c25906c1249616e8923833a025a490c3a106c1247e18d825d05352476231846508511ba618d8096847b0a7414d820504791b2e36586e89237124c25446ed8eca1bb248cc5cb0b09245e48b8321064a20c248bc7eb065e1ffa48ac2330bde0a5a489c51b09ce12aa488c4870851243e2b685b90b09243624984d709511c0e3ae87029217022421886d90eca1cb2484c38b0759241e2f185ac824b06840678124920b14dc2a949038a661aa2480c24b0b4123fe271885e91fb149c35048fb83e2025a47cc5c710c923de04480570dae1d8c36848f58d321684341835a91e701dc16348f18e5223be04486cf0dc123b6106834691d7085c1a348e9844a0d1a473c20904e1239630086a291c7146435048e184960d5a46fc3d7095122de34c88b691bb0cc4031829a91b7087c1a348d9839a0eba46bc48d0acd086e10d858291ab001404486bd0eca1b62361c0050d861b02469c33b0691234619d834a919f001421888cd8d821d8439748cb81a60d22464c6010d3d231e17783ac918b001436786cc918703b41a448c1814e22fe04483110e171b5c3b1870a917b0dec16148bb83d6076c04b48b98bce098414d46bf8db21b6c35f86c30d7a1b940028243021922de12585a10d060d5a45ac24f0c76168228fc4710a3e155a459c3030759) (q (ReplayFast.packedGroup 6 0x209c1d28097117602bc4158519151e2b3a565c42d0ee2209c410898511fa2a9c3d84aab82420d92553c6b715d2284235bcae715d21ada538c07715de28460c1817f006e058c07b46b9800a08a435c87630df110b6216837d0ee2209c410896703c6075c28c8097054210dc03e8aaa885b10b41be454189ce20ac3b88827074a0e9c35a8aeb012d10b62168771104e20844c2854110562a04574817f02c210dc22486b515f525762e589578b061c2e341834a8a8310b44188771104e20844c2851915021c2c538442d8ee2209c410898515f20df647e87b0856320141588a790f610ac6402842d0f22039c4138821130a0df44ae8ae912ae02e40d78821104e1dc457480e709de1a3c509813111a208342a0883105620b1415088bb067220ac28c8557095611cc1eb8a6f10462a9c41642b181721dc4413882105620e0c0cc80970e160c54416821f0f9d15060818107003e06bc073833b0ee2209c412881f064a0c643e788bb009a084413b882b140a0d5c28c8553072215024abc771104e20840c1817f02c2058c07b8037007223444ab82c50542025c21b80bd08ad255e3b8882710420ac4385882d043e1f3c191895692ff209c3b8832b1062209440f85190d3a18043028615058a2b0415087cf0646025a4aec79101ce1dc44138821130a23441068ae70c022ba415e86b7054222ec510882a8d6f25740c1817f02c603dc21b802d089202fa1bec79101ce1dc44138821130a0df416e86b7012e01dc05c8323030605fc3e7837b02c603dc468803712fd0df63c8838501ce0cec3478825103e27e41ab835911a2040c080820d106a1aac356837d0a321cb21bec69d0c020df415f472d85ae07ec28885230a7e1d143a187610eca1b04380872d000a10c410e863f04a510b6402842d1042209c5748acb142128ce30082c49423209c3b88a33104228441958985030605fc06983810d6a10dc57e88e310552bf641388d1041a0b142248afb8ad6159c27d854886570cac18c809695f32bd45404af781fa09041ad4aeb89a213ac2b58489104528ce5198acb91c6259a540cacb15d22a040bf4acb80ee289c16180f101e62b2a519c33b0ee2209c410898514662bdc1068aeb069528ce3b88821130a28ca57bcae912bb05fc4ae82bc946701dc51380d301e203cc4688019041a28ca57ac62d086d2bae0698aea95cf269c21b442d885a20144c282dd0ee2209c41086b7012e01dc05c8323144e05fc3e780d306f62344106897f843e0b14416870b8c5e10da35bc19d03462ba40bf414780ee289c246856b028e02fa216c8050e1610b40f386b6885b25fc402870b0d6e0e14402868f130a20d435a842d09d6208c579875b8a661ab2216c6b50ca220d42a5812906761a3c412881f130a0d5c1ac86ad0d561a7407e853303260b5c2fc8af315ce1f3c47082430c861d643ad87610eba1b043728747148614fc087842d01ba2b02521c9e1021203bc002497f900a14644b3882b0a461444385838506761a3c412881f130a0d5c1ac824101fa20d435a86ad0d561944299863305ae2bcc4118ae70f9e23842ee882f0eae17e42ff897f148620b23abc4310c861cb43b2875695e713fc243856295cf2b9c27d84c895cf18cc1208771104e208441483ff09261a1c2ce882f0bce16ba385c6a1070a1a3c4c285191056259c38584d115ca1592385c51912ce20ac57387cf070a0cec347898506ae0d6441a86ad0a6615942b384ff09f611ac41188290bba12d4385840f04ee128c4684af180ee289c5778a8d81a62a32577c17f15db0dec15e4ae795ce1a82386c16301a11bd6386875d0de92b9e4c2851915ce259c41583850d1e209c4108aed15cb14cc5724aed8aca0524575c18315d301f421b4ae792ce20ac3b888271042261457384d109d6135c2b2856b104620a40d5848900d2025c0ab815905ce045c079829304560062573c96710560e1419d868f0ee220841ab8359145e09041498295008e01a42da88230e162b9635688348e1714cc2b2856709f611ac38588288a0b141420086a90a661312571c4d709de1e72570c12306c92b7e1b6836488a7114422982c2959f13bc5674add823a131a4e8c9d102b12b6e020804306c11b3e22c883b10fe1e6c3ec84ef0d9d2b6630a8ac092eb087c4ba884a95af26444164ad580d20562569c0e706912b460738130959f039c4ff4acd843e2282565c2a300312b263158594958f12543434ac58d620f141c289290d5612344f749b1867626c2561c37707912b064ff84a7043a084424b8495119d2afe29e853b12151afe35f8088957b127c2524abb889614ba378c6f1011115064ff84a7043a084424b8495000a150436687190e952ae62a88407096d2ade27584e710c12ad635586330b652ace0028579092e1a1a0e8c08903a21bc636b87630de12ac6315858e955f1aac3198670955b13bc3c7833b15591b3e07389ff094e08741088497092a001434e86cd0c0a18543674aad89de230c3c44aab91ca0b0a554c0e70f512a9e2f78594954b046c2a184c69547092c31c85a4954309041ab44cd87fa133254fc0fd02a52a7607384a6953703f454cc04702a128460b0838305460abc508817a952f0bdc1858397132f265c0444a958eba1b72549c4b50b452a4610689fe951f083447282c6951b083446849d78d12275a545c4e709de) (ReplayFast.packedGroup 6 0x150624981070971051e058893f005202c40a38541147223f43d7457987fa28322a0c541024a1ebc2bc87c50d6e1eac46986a101ba03bc19d87b90f660d1c34f82110c0a0014466857c8d6f0cec1b883bf070a24a41ab835900c6090407e8293151a053a2bcc33b0e6a04943dc87b302521adc3d586c101de037435f857907891b3e54a80888d9b00144bc86e28d7f0e14494835706b2026412386be8d8304943dc87b311a2083410f87c10c562b143df85191442282c255868107ae110c2ca8ac10b6a177c2fc89010f851ade1b883c90af31ac447187be8a8319fc34788c30f5d051e01489b1103904962938a1c805300a40a3879b01ce13bc41d8459024a0d3c058898507360f141df836b0fb2221c344854110e61ac443f86cf0bb215e428286050d6d15062a082b08d7b17642bc85050c0a2b6435bc57d06920d3439785cd867e0cf410e86c28a0b1aac32e82f70a0915e607386370c7a18e42bc87610e5e15f4255869d08862b022bec51112fd15e607386c10e0215e4342833f067a26cc00282550092009c14045798e9a1b041a5821d0422087c55945058d5219740ca830b085b265c1ca42bb81ce28fa15acac10b2a17e42f585df0a09094e01b80f6828f04941a78029016226141cd8aa7078a0efc00a800d107a1e541b580f709de039c3e9818302fa01dc0b0809707020b2442d8689028e1ac442985d904a61aac3548195072a1c4c3ae86dd011201341858a130152197a129c6330c720bb4134884e828f211c35982b1057610b2092c029016226140a3846708c6116441d880f0f361a3c19d84ef01ce23442a088730ace1ac44438735024a0ddc36783bf070a27e41ab83590d5a1aac080872c824b051c407868f067600a43cd84ef01622614073883b08b223442a0887308ce118c2b388870e6a1ac443f8563041a119441f827304a60e141c8857900f2049415a82a30032058c0be80cb099e21bc2818493121a26ec343857d10ed049641f879b101e1194233838302c6049400c84cf041621bc120810706b515e6139887f08b210cc153817f03060b1c0b186010c6203dc01680390b9a15e431c887b0bc616422e6c46508c616d42eb842510b915061068465107e119c5058493144221bc30082bf058e0a8c03c801902c605f406584ce84a7039c19d835706b21aac35689f903f6040416b863904a61cb437f84ab0eca009c1bec6bd0009051e1be8029016226140a383c5077e1ac41bb89d70a82202435b8a11046208ac159801902c60e0a2a0c33b04e626140588029028e0a9c2a083d3086a0054006883d0f2a216c42980f701ce1cd40c1817d11a201dc0b0820d012e0b2415082bf0c0218c42e685790b6a16422e6c6330c720bb412f884e8af3197432d80ab061d0df601480b1130a051c1df837d0af20dda1bec8090f1e204c35b80e706f915e62a08015001a211c3ca80f70a32060c0be8acf00ee0584106809705420afc2bbc6011441150651786b68577180457a8a21108d051e5388928805302c44c28147005224fc40740738ac621ca014c33b0d1e20ec22c883f08c6119c4ae85670ac61ac426884ff09f6221c43f885d10de124c39a868712ea1f642bc838507220efc0a4818302fa01cc03c816300320a8c01482bb057e08344c885cd10ed0aee2eb868f0c020aec34e820b0a22148c120854106b611d40848577011100a6077821d00960f6c01445798fb2124c19d868f0d0e21fc41d846508b211a41ab835911c21ab43558241048621ec29d86370b5e17dc2bd85790e9e1d3438c87610d9a1cbc521897f8a4610c24bac68f08ce118c4ae856309a2159c358887f09fe21742eb888709f621bc19d883f06e228bc1df838506ae0d6435686ab048212d431c8295052621ec2f1804710ee0f64209495d91c621ca4a8c5b310f5051e0588147127f0db453446e18c721aaa0a3c0b1130a051c1df83710dc124ae1258280917b0f44343473587260d640c986ac8dc3232454088090fa610b450346658ba6176445045778dc21b6c38c87610e6a1b0421885770009150632d86610c6e0c2c485442d841a25d21bec20d05610a2e1ec8586828f2614058892900ee289c577817f01a603c410688bd0c020a2c158837d085a1ac40a3442d80ee2bbc216807715de0834578834b1012206434189910bb2160c40a442d841a24fa1bec20d12550ac628c84e713fd0a2e1b88a4d04660f2433284490c6102c61be80b1085a0ac43b8882712a2249405c85410336248c1b4828b06f1249605c892492a310b405880b905621dc441381d7012e0e9405ec2db06c604fc1b440b186fa208415880b1104e26143b8842d15d205fc0b0832b05ba238c41585410d6a02f22a0c097062a0b6c260c37906c502f619180bd06f2159c2b5854909820d9216ec8270ee210b44c2882115d205fc0b0832b106210dc0b182ef07021ad4471882b12a2208c2eb8afb08d6112433089e90c1e2b5a058c37d085a0b741c282b10ee2209c4c283a7106a0cac04b86890a821ad405880bd0306034c35685330ace20ac28c8a9112fd10b6547842d0f2223f43d88acb01ce1dc4413882115ce146441588bb05420e0c21b817302c60af41618991041a1804316882d12ba20c2575c6830b052b9e216879111fa1ec44138821159e08344728ae6951f2b2c0ce842d0f2223f43d882b10ee2))) (q (q (ReplayFast.packedGroup 6 0x15425b1c12d05012d861e783cb09492d7e2f0858c96bb2c4448547f38fe61fb448548df81a6237a5adc8751092242a027c04f026d1cc60248730841f083c121827e92ef0d5c4bb835896b307243644b5780f200f25aac28503f60a0a5a9c2fb10012d460e08130969f09541414b4d80fa115a5a5c6110c0615fc50c88c5092e035c25449e58cba198416b89e508f12d264418017001a00543ca4b4781be0d225a2c3d70b252d0e02681bd026d2d0643f8017001a005400c4b3f8d1a25c259ec2ef07892cee0e683b296730e4c1c886d892af087c4ab4b3790a6275259ac19102612cb619e833f043a2cb2599c0e7043e0d32598c27f165f0e1450b4b2d8d862ab2595c1c50aad2ca6106827e947f198451f84770db12c9e18483ac964b09fc00f82829647014c1404b218a1a154a58fc45b08c2197a21ec43d087612aa58ec45b08be155258dc44309552c66253844109511cf658486d70d9e1cf43a3853f0926243425384410a552c5e0138b1586fa1bfa589cb090a7d2c461e783cb09512c3e177827e961b1d0c29f4b0b836e064c0984b09892a141c25341118a6e0442284c4950a1a14d42844b078926125c366c6cd02212c1636b86d90e360df424b84a7095211041f14b038312062c3564b018de2075257fc46108be1aa245ec3cf117928fe330865d08e228fa57ec7d9001a005c00a873e95f711ec2aa47018e02095257cc53315eb18e434886a895e306840bf4aef819a03da574c6030ade160a573c4950a1a129a1dac367076a0da256cc6370c061972522c3e514892b5e1f285e10b152b2e0dc8130958b0f241e183a313e126c641389b09513085c5444ac187e618cc2d54ab9842e0d32559c53902212ab61c6838f0d912a9e07e8132952f203c00b800d002a1db254ac4e901c2146c2534a9185ce09b2547c5ab0b622a36174854895030374538c0ef119d292e1ec85849487143428b8a18947f18dc36f49558d26255251cc6910dc128be364872307f128b62b685a294271754508c3d91395283629a8539121527d602681cb026d276e02985db0509264600689909383125c25349b1802e00540068768933314cc2b2499788e2242a4c8c015002e1cca4bfc2fb075925ee29984c892ef091c4bb49798e8e14fa4bbc243140925d6121820f050111362c8858d089a0fb24b0c08b066d251603b82bc9287211443888d4927f0be4302890a851f09041ad80fd02a20a3c0a9491f8d5a0ebc1d686a10316141c29f80a711de1d2a481c2a30456096410548ff87360db41df89f102320d92473c32106e20efa466c87309ea1e6a45ac87309ba21ba42dc85b11fe1e5a42dc4df09ee1e7242bc065091602fa429c33d067e1b0a427c161074e0e0a425c317064e210a423c7df0c1e1f8a421c92913ea025a41fc7ab043e1f0241ec2a1054610dc04b4839806a01fa410ca250d861be44ea861b0451202616182bd0c56005c006823a8fdf209c0068827054600543b447d389e2276a2a0c69b0a8100663c180188f6b1df441047958f0a20223bdc7670f291db63b787ee8ed31dc43e947658ef61ed23b1c7810ec91d863b487628ebb1dfc3b047498f0e1d7239fc76b0e911cce3b6873e8e331dd439946bd88ca1af21eac04507a91936021864c8803119420043ff88ca0ffa0d2c465034910de3bc871887f711741fd43f988ba0fe21fbc45d07ed0fee1e683fa87f30f341fc43f7879a0fda00bc017086d00360068436802b005421b401990a60062410c8470031202642b80188f2b1e5400c47ef901200623e9c82100311ed642180188ecb213c00c47638f6a00623b0c84b00311d7642d80188e931f4c00c473f8fde0062399c83900311c6641f801887ab0f5400c4435886a00621e9c3d300311c5e38c87168e131c6438447078e321c1a37ec7190df91bde38c86f68dd71c6437546d58e321b52218c749086102263a48088800b1d2400247278e921c9a362c75d0d891c063b087008df71d8437d46e58ec21b92391c7610e451b7e3b2896086fb1d941be46db8eca1cfa36bc7630dad10c6399843081131b7c04446d78dae0222364c6db0111001636480048d8b1b1400244db89b62ae23dcc5e112051d5e1848a968e9f0dbc4a2474d9496266239ac4610ead1cbe27289c08e5b135c4f0454189b21502389c4ef14251b7634c88b48d8317c4516458f8bc6163a35fc5b912f51af61ea89768d6f17b44a1464f86d6247a322c4610c8911ee22d847a87c70f2c1f1464388c2190a323c4610c8d14fe22f853e88f3116c23c447d88b611f216fc46905bd0fb61e983ec80df00fc037406b807e01aa036c03f00d9123e231848e8923118c24841278082049a326c2e111cd09be021826e84db010c136426b808609aa138c04304e1151e233854687df0f4c1f7464b88d2192a2a4c4690c99151623385488807119c2a2440187aa100a1ffc3d507fd0ad6234864e834b0f542004071807e01c20a3c467034901ce233846300e502c62b685a0805300a405888fd0f7502c60148147016213bc47e8788816323f435b80b107360efc1b583c5028e00a43d587c90d121e2407387b90f660d3c15a86bd0f890ad63c480e70f721ecc3da86b10f7e146450582b1144212ac249820d043e180422183d70f7a0ad43e046b7828e00a45568029024a1ebc0928029028e1e242bec33b15a5) (ReplayFast.packedGroup 6 0x8941a64ca18ede203c650872b194e24a41e24ca7903632963588ca391c6204a650cc9902c205f264fc6ad05b21aa264ec04d0269326e044875e9933261440d4c9785420af264ac8a507162052649c51d0d49324610e82110d85323e3148b488de31bc40e94c8d92d22382518c22b1461322e19d869904960d6a644c62d169119f61e7867c97470f345d14c19864a3062583c3cf160d321e23284690b5d141657f850497ab0c345ea4b0596222c124f2cb1f13c91cf622f873c8cfb1a0433e4bd388c22f4a4cbc45b132d2afe22f8abe990b1a4c3544a0d88be28325dcc6971771316e11a8c5a9747117c5d14c5986d6316253dc5c314f5248e632892292fb13f44be49938bc6264a036c36b00d9307e3168c1e806300c448e40618bde018262fc5ef18bd29163148a44967f135c59f49918fea26421f8c04307e120e622788388d7b011435e4401808a10020d2c0450349320e0c1817d00f2058c3a44c7d910e003463e4b9f89fe2e7a640c20904d9292e2e1830904fd16ee2b685bb149531fe1fa886a8097014402588d487bb0f74113858498fb221c00b80150e9117062e083f517732ee425d4c5b8bde0fa40308c5b0b2931ee1308b4a98f30e6c1b14ba38a6e14d45d14c778bde162a5a5c5e30b61193e10a8b4a80db193c12e831b00da00bc14a43ff808a0ffa036c08d00da193a570ca5d15c2025a63ac25d074a0d8a639cc4b06c931c61e083c30636306a637c639173128b62dd8a2c98db048426749f38b7615b44f94c6b98922fd20d3c367034e0d8a634c0fd1491319e30982250b6d3196020804306cd016e191805b18c708c414e406180c20fa42124c4b819e312a62cc39b06c6097412c8c5906420cb4152884298c31a441c686410d55317e0308c5d846a0a7262dc4490921316660d83be98af0efc1768c1a98ab0e6c1e04c538c1e16da628c5390d5916de2b685b70b0500c6219846308ca00c42104c4f80d20a72626c0670539312e0d08126970f099c1b3406f80de055a2d4c153005a055a1f8c5a9034900c601883f08e17149c4f0423b970e1e7c3ee88950baa1c2a004c009002608ea05bc295016e0a624c9c235045a0f542d849878d12261a173c19913250b8e17182e70415277622a89dc84ef09dc1ad4c498c121a7a623c61d044a2f92622c2250b962f92621c4a90d0216025a5c57f169612542544c4190a60d1a61fc24105252dde2b78b76987b18e42d04c3b8a2a1a825f1c34d068e0364074833d0d421b0c34f85150a522f8a51bc3d9146d30e6273851b143924f61b7893c986f0dbc08c8156986b05640cd815498670f64275896c9863214c6144c2f859e0b2c2d04c2d84c20dbc1b14411882e104426f83fa98571a0c46d4c23842a089c4298c22985303641a44c27868e1a0c2c24c25842a1b0a611c34901b20df2610c0ed141d306e0f48c1a983f0c944d34c1d8226053a60dc1d9012d306631582330b1e0b1c60bc035089e0fb260ac0a3014a1982609c1e514ed304605280a10aa92d1e19d8b46981f1a0c2d04c0d83f60d1a605c60d0d3d302610a8346927f0c3430a893e980f091c12188d484ef09dc0994c0581ce2e2a601c4e90a32154a600c68509752ffe0998bfd81ae03941be4b7396e604d25fdc24b17f30e2c34a892c97e70cec5f983ac97ef143c3504bf58d421a7c222850f13a92fce1ab8275068d2fc61c281af077d2fbe0e7890a97db0c1c5f5c1cf07652fa606f834c97cf1b64364837d10a603541a44be595d60d1a53dc60f14f52f8e30489d48e170f6438545a78482169a5f0c21f0b0d173e2e7821f04fd2f7e106834c97bb034c1a64bdb8a761a4c31c86a897b30e341c7890a97af181434f4bd5927e1a7a5e9c63d0c6e242a5e8c34d0b9a0d225e7c02d006e0a624b1c4730b82258a5e6c2410b492f2e0288475178d2f26061810c978f17041fa841493db16dc348863913d92f161338368978711cc2aa4bc1842e0a125dfc3f50b492ede5db858a977b124c25b4bbb819204325dcc6810b3d265e23b89969503143428b8a80976f00ec1f64bb587ea167a5d9c3e31763231438f40fb88e6176c32f40f581ea002407d4a4183d22902385c0e70e152ebe3538554975b0e240ddc1bb075d1b161ad83570d8a0644373810e8cfb19f424984970b462eae1be872107ed1206240845686630b841984ba9804e26ca5d3c22706952e9634a8ba486630824152431d86620c725d2c33b07160d62385c21f0e162e825d1c3f70e4627525d0c21f0b0923c62d0859f049223c41fb4b9f890e10aa4c7c36d14ba0d8c1b28269131d086e305821a973b0d041a1837c97370ca41e24b998d2614dc3544ac18d2612dc56086a8972f0ba41354b958b021a042524b938a221a825c8c6170d3d246e26c891a93c313644f04b8f89d211dc0e58948971b17fc3434b8b89d2282a20fc567083e15925c4c853155a0eb25c3c86107fa2222479c32711e52e1624b84a8843715bc10d4b83830e064c2a94b818e3e0f8a323c6470cbd2dfe167873496fb219c447899f114d2dee4d2818709d92de613f824106c52dde4ea85710d852dd6194802896e70d4c1414b7185ea0e341d64b6f80f2060a5b6c2670b591c3e1f0822113950c4e38783128eab188c218875496d7029c09b4b69860e07241d941fd83fa1a1a5b3c5230c2a1a725b2c45b08be)) (q (ReplayFast.packedGroup 6 0x131423486b10cea13043cd88830b6a0ca43fa82ef0d3e187443b85eb10ba014c5e044c190fe118c23384c10d6207cc2b3850b0d42220a260c87f116a220c26088c710dd1306443887306da2554350838509820f0a45ac84f10e60db433588871106231c4378955070a22d426083be918f0db408e8946916b14dc4aa8bf10aa5213e232846709a2213a450c39b0785213e56e88b4908f087c140484381860d6a380c689110d1996034891c8bef0c0448545778bce321a290c69f110504061a1810106b500c626884eb00622172262c8c91105130621981f303ca21cc290898285cf29044948c70834f069c63a8096827304e40a242658cca1f8a0a2c43b054609940088caf002e213c1ae864b028a13046568953098a261417344c5854632bc21d820d14650b9e17784c5196502f605e82e6898b29ec1d981af197d1306657843b05462324161435d865618b4161435581de214a0a2c39b0289099600b843b00220a8c6578cad04ca212c16182bd08a618b4106864b028a24a40f4818301a6234440c8355102905161518caf0022212c15e8205002e0b0c22484530016004c62b82ed1086306c05f8183028a03da132c01700220a8c657835d0982099449284c50456254c16281610e0113162608caf002e0d743e7826505de32ea132c2a3146a0b0c316826489830d7400b8011054632bc656838302c2254c3e787cd0fce0e2c26082c3057a18b465c44c1865632c21aec2a300220d7426084c5070605841958bfa8983005c21d82a3195e32b416182bd0c5a083426044c586ba09cc00b82a3195e32b417784c5058a18b445088a710322b344ce44c585de0e141518caf195a08341d6882d105e2674402435d854632bc656835d043e2514452435d887632bc1518cad0ca213021aacc53102d09961c28cb084770d7433f8354827f1bcc0e94139824e08ec1518caf195a04fc132820d043e20b464a813884cb0a8c6578cad0876049c13284c1940e20644ca881484cb28c465782a300222024195801702c218b41c182c5124a08345ee817a827f08ec5188127054632bc656843b0f9e1f3409f880905de24243f3413f9462211a09cc8c70579049e518843b00220a8c6578cad109e049c65e82a3109e0044093832b05de32bc65682670416083411d843b0272228441688a50bb21a7c3028615164e0ecc5b882850d420e3c050851116b504e6151884f0022049c1958267041632bc656820d08761994615834d0b0a128c35041278546099c11d8a31195e32b4404812702720ffc2fb8b6d0a920bac5e28363023a0de209cc127054632bc1338a31101232b42fb85b0824f0a8c1338a31195e202411d812707fa16cc2a482eb12fa1302093c13904ca0a8c4278caf0022002c0098127074a0dfc04b818103c603da093c26700262f141b1813f024d0996151826482730a8c09c826588a6005a09cc00b195e004c0bf818301ee0dfc1338bc502720d8a11dc2a3002210ec425823b07520044014423b80220a8c4258a31195e32b4161860104ca27dc21d81af03da079460d8547073a0e0c11d8c4b06d225ca11dc4ad0aee1e7c11d80e7099e131407e84d1026115de2bb82c292e7288444a87dd10261e7c0738a028e0311440bf45cf8926041c25d45b78d0619ec1ab454f96c203741be443b8876153c64488ac8a9f10ec00882a3195e32b416282c304561f94456832b02c2213c1c18cc1124a034c0bd443b854632bc65681f90b9e153c51a82c3057a18041068881114622c43f285cb0d120c24142827f0b6e2f84330865d0876029431e838b0e022ab22a7c8b10b9e32bc17789e5045608142a78973070a0e2c00b881b06c60da41bc80fd0272047409f8183112214b459f8537113525ce65b85d905de279410685cf050a2c7c13f868903f20ec44b98cc30c7a18e442a8cc504aa23444c580ef01ba061c6034cc58e0a2c0c0444cc38d121aaa65bc2ef13ca08ac3f249e58b9e0a8c6578cad058a180445188b10d1227943f289531462058445483830c720e1435549e58d12172c42a88810cc2197431e86391152082c120826705062c9440d80a507160d5c1ae83b1173a061c36c45cf9066153e00882a3195e32b44258a3511461f942e98c2b196d10ee35683090762173c142866101522c0c206843b0a9e2792660c8a31406206a65fcbdd030528c612d8a30997b0cac423c8470d3d32ee1c283ac997308346594953802228d41918952946728cc34f4cb785860af4300820d0b052b3656687e294f729ec4184cb5964e20d2659c7df0fca1f8c62987e094f729ec4174bfb915e2fec4184a7b94f620b25fdc8a717f62062658c7e30fce28e43f04cad845e32b41624caf80fa005a404c2c30c5a2022656c62f002d251640a889f17f620b2132c205041209944a288429957172412583f50d36137c47085a30b4a1a0435384b699530ecc1d7834d068e0c1c5568ca581d2214a327c0e7174e193c1a54ca381ae270232ac5350d5219542a84c99873a0e0a46bc8e31035020604081ed1946206a040c3a901020ca440d876f0051020640e881b0102326465189d706661ac446b83c50a6632861c286ac88ab088c42942a58ba20f642758c42810332843f48c990ede203c494881b195220540408ca507890206395831f02c2210c0bf80330102113c22a82a5040e164a654c0d3194f) (ReplayFast.packedGroup 6 0x21bc10485b310f618e457a84b50b49023e4418433011e23f44c1408f886e209c1cd80c102f21de4049808f070609bc3fa883d00f214840f683948a4305e4441898502fd0e5621b882704de1fd43bc808f012603041cd8179070620f403c839514aa06021cac5e710e61de40478093018210dc413839b02f20e0c13787f5107a220c01880f30f3614645b38ca3072910de01883090752220c328883b08b2118c23388870d6a1a7c30a8605075a0ecc5b886a1071e06bc285856710e6143c5f7439581ce13bc01888831076116434e8acf094e1814648849513a9030644180310a4218543508437018220ec6488394886f00c44418bd71076116428889d4872b05e44418031072a1a84290861517ae20ec232845908ce0d1c1a686850676034c40780d118da03f408a886f0f36138c07184b910a6141c4ea442f8c2a14a4352439588ca119c347880f0d1a27da0bcc1790866260c47e888282f3058c217826f02f21fd2137c8830062185c2904179910e05e40f283a911061de413782ef005109be441817903ca0e54407833b0062058c2ec826f0d3a198428585770e0200c42ec883b08ca116423381f912a20d6c592828306ae03f405284cf0cd509be1ca880f06761c04441803102c605e42ec827310761de42328459012a024c04784670c02183c43b86430ab620f421b81f904162544137835b164a0a0c1ab8b5f01fa217426780510cd721bc59c863182120df22adc1e5110601e4079898503050e560b1842f07360e52217c883006209cc3288779012a024c04783390d3e1804307861710ee1fd4321842e872b221c441834f0e0200c40b181790bb209cc328883b08b2025404783a903ca0db41e183bf0d660bbc19b854b06ca0474437855b10f618e451c8af50a0a197c0ca853b0c2a181421886bb0e2a1cdc1ca808705aa2efc23c455b806217641b1824104ce0a0c21b804700f203cc0ac855b030505e6441869f11061e6c0bc80310c2e1fd430788770866083432181630cd5164e0738a3d136505e6018888302f22e443fa417991061e6c1c0817905de232415f4179910600c42ec8381011e18c416285210c1e21dc2c68593006a20e40b1817902e610dc0fc820b04820a0c592805310ba2d7c20e887b00e619f4602463180621764443865108ca10cc30086310cba18e443d899d151e09042f08973050521fe1b681e5077d213e29b89708ccb32941a645cd81ba0d222bbc437098b01e4079818284d715c41014209841209aa025c0fd097900c6018879b110611a423184c510fe012c339857710e619943fa85cd104e0cbc45a87d88ccb21cc3cd82ef06522cec41345cd85de2cea2bbc0310f36220c2348463098a21fc025866f0ce60bbc41d84590d62209c44385770fea1a841d981c9036e0eb434f8c0b071a1884288890a8aef131443f846308d2012c33983250fb2220c33788870d62209c380854b00621e6c177883b08b21a841d98b71075a1a7c5b4844516062ab447786d90e96144436f85fb0bf21aa429f84930d0e0cd62e6823e8063220c2348463098a21fc025866f0ce625143588701104e221c018866509f613fc437885d0aee11a423184c510fe19bc35888270fb200c40478673012a0cd415385dd110e1c041778465109e16ac43d484f8d42144424983f5096e20ec22c86a10d3e0eb429186a70b3e17ec2b687548aef21742348463098a21fc33982ef064a1fd441d84590d420ecc291851116060eb44848c0b071a203c48580a1015215dc43d83f50b8a10522bbc2610aed1996441882705de118c23386a10766142c0d78562806311a423184c510fe19bc358867308ca0254047846709a200c427584d710ba21bc33284c7022e0cd4321858c8eb304541b3404b8096220a335cbe91305190e11b822f086d10be15f82c700f220f2063caad06022faa025c0c7085e012c3fa45e7909e2332025c5b510fe20ec22c8937110e21dc2f685eb0fb221745b8821711d60bec19e833f075a0a141c7804a885f031c43f86a112ba1c0421785e70c4703bc1a645e7844e087443b85ed0fb110be443869f088a2474407887f0a16179c2a582a70b6a131441d877908ca024c0478467086619ac1a4834d0d060cf419f8853041a00143a987590e0a27942178c3b0a0e188c4c18c9f0d52087c32187d904a20afc16385f10b4601e442e83f5107a27de636886e93cb1d1441d845913c919ae34f84450a160a9c43f883b08b2118c233843301da0374073851113061e6c0f3856309f621bc33589d50eaa214c60486c293cb27542fc866b0d561aa41c7853e923b20ec22c88870716242435686ab0d3e1a841d785f9059e11142838b03014e242a335c5b50bf617e430488770bd6177c42e8bb510f5179e231846705de19ac1d981af0acd1306125823a818f16d4262887f08c611a441384c10fb217b42f385f1065e21dc43d885d0cea1ac443988830ada031c1ee883b08b231ac4298348818f1a84287856d0d1620ec22c8c4707ba31ac624869f10a60d1c3438215018e2082260c827098a21fc23184690982203c48e88730d6219d41948a530fe9254623284690482092c4a8499d88ca11a42d9497380a62172259c4b30b45254e10b827e916b085c45a80e30699130641384c1128b21cc48ec8e3110522d641d84590d4223ac605850f0a3a2cda260c87f08c6)))) (q (q (ReplayFast.packedGroup 6 0x21144388129035e2c0c378809911361a8428585230a2228f43fc886f00fa060c0bf814914a928f610b88eb18160d34519c33d067e29c24a2c0ef0d851c960b384d10fba21c41a78129095a047427e88610e4a0ecc4f583af0ff20e1409c89e506ca052451e8a330d4225143da47258bba2dc458186f1060e01440548b550506105412a83fb0e4e1c1202cc4d100b213f42028597069e04a44ae81bb11c6224429b8a5d167e0fe439280c883770e3c0dd40c997920434064834894bb14dc5de4a2f88ba28ba02cc059142730e4332c8e30f8d14be332834680b32574280811d00b205245c3807b91c6290202cc05902960534280811d00f604e45e2838511c60eb45a987e480f728cc280811d13ee238c42a88810f0a1e54297809702c22d2403d817a8a5f006c04c8075030614bc2258447007a02fc10682ef17120d1a4ebc241161d15be10f83d90b0a2724509856f0ae22a024e4c3d9157a272202cc501023a31944eb836706ca053c1348267074e28cc04b805914af238c3ca4735993e1cd43544a5582c2319404b837f04d20d8a51ec13914820bbc1848a3d1159275e0a089d6948303c40798794947b04e4519879500f205ec1c087f4946b03c407987649467045438649f784d227c61d2836893cb052c4ebc1e30bcd273e09080d1028e31b2234c12108d203424dec02f0076109215dc2bb1379267611287f89253003400b8928931f03cc02c82e783c6054215dc68905761ea4346889313ae0474173897386da251a41dc98511610b9e344868d11260aec3d489d70cfe0b9c3f3467f823a2322173c68905ce20ec45242e78d1219fc45785df05ce22c233fc67f070a1a2415d87a90d1a224c4eb811d12e623243f349738d1232d233fc68905761ea4346889313ae047442e867f0fcd257647188b090bb0dbc13083608cff1a2444288590cfe22c442e834901ba324447d495187da01f42258182928b142c5b7494183de077404b493b81e62d5a47dc6a10a2223ea494c0150ef524960a981590236018c04b4923870e0be41d6491d83c6025a484c00d002a005c3ae48ff863a22e247dcbd716ce2752476c2591281235611a807500792336032809691930dbc1308366917701742d481550cd600dc14945598ce2156433948b5875a2cbc13e48878bf22dfa441c0f10ed11af62d986bd0b5921ee47682928f770dac3dd804318f10b9e33f834705ce1a7a43bc25d012d21ce41c836890df005400680170f691cbe397886890bb19fc1a3484b802a005c0068762907b17742ec8866907719fc46d4135832204d241cc385075d0b9e10682e6904f0904407c38506c1202652b8a890f950b9e300858c806300c417341a78062069a09cc031027105160188144817b00c405e435d80620d72093c031024d1ba601886e88feb00c440447d9806232b221dc03108751eee0188c588f3700c457047798062306a3a7c031131d0c76018831c8e5700c4562400d8062003200ac03100291c5601889f08e1700c442540178062005a380c03111fd19f60188a5c8cd700c4492464380621d3a195c0310655179e01889228aef00c4395455f806223ea2adc0311251025e0188096898f00c445d4469828e1322229c07d057a114c01b818288cf18bc11b83eb0b29119607389ce88c700c437483b702460d8222cc0fd128d10ce05a806a872b0114499420987b226ca097c30d07610306052865e811f0c341d940318062220a039c4771655018612080fd06c100c644380310182209c32884330d6601840f9855a80c310cc01886510d6601cc2af806110de124c104808f08b217bc3cd84ef0182209c2328463072a039c4d983d7084a011c09980fd020e203c1cd8361051a0efa039c209011e11642f7846508c610841eb806110de124c3cd84ef13650186232808f0412118c22c80610f3613bc018865108661acc060882708ce13e4263893b01fa011c03981af03da04bc07087ba88b30824018865108661acc2a5883b08b221745b385770abe140c25686430a2211a443d8a3915ea065429f874317ae1b7a234c08f08ca11a42f3455b80620304413808f0ef2156c34f464380620304413808f0ef21a742adc6170ab515de018879b0ca210cc35980c1104e01cc0f687bb01c2149c2bb89e110dd15de0398209011e11942338469098e03f42bb887b0bcf178c2d540738062194421986b30a9626140394577806218e4344879b09de175c32884330d66030441381af03da1eec07085270956129c09786810812167a104c2090061156e3fa8521864200a221bc0e70e1510ce1ca86890182209c047803108661a0c19d880f07360d8c120826110f616fc61e4433930a230c3dd843315a61e6a219c0c1104e118c23381e50ace25721cac0c1104e023c1b8836b0f3615f4407426f86d60d82047c08f0fb105e61fa84b68183221c0bc838b071e0e34407826f10f61a7c44380310c2a181406080311076116457a83b30d42141c49f40c1875220ec22c81af018221cc0e78bf7121505e64438031011e1f6451c887b04de203c34a869f125a183c120817910ed09be018808f0fb211941308b4b0413265443b41798bc6321a060c0310ca2118c23386b5130a159a04ac1fb11a9024e30a8c92811f023c407833b00621a3c0bc85d904e6119404a846708d225441ad892d110e03f41c284cf0706) (q (ReplayFast.packedGroup 6 0x5b44d6815082db011c50b8282818f0e3c18389cf1559006e00d8bf0813b14d4590401b9426016404e84190036031c2cb811d008e238c04883a706d20904136843b10021f9417d821704f9031e02c859700b6006c234841a803705b402c859700b611a408e815103ae078c2658045012e006c499826305c60da200dc4cb008a025c20e836904820b6c17088e3035e140400d80790579006e00d8809018e1f7c2dc89ed0471031e2e389eb1496031c3fd450187d216542158449169110760d7883882db01642cb805b08d204740b6805f0836274c1ea8205074e0da220dc05f023a016426588cd07aa098c4f8416d8b2e016c234811d02a206bc0eb81e30996011404b816d007610ac235897b0aa910661f989d2813b01642cb805b013a106c4e9409d80b2165c02d8469023a05440d781d703c6132c0228097013a05b61ea826310e50276265841907e606bc2da8597003602742bd85f50ca205b401e8079101208e647180c713d61f920b6c6510af6006c1068239054e031e2b688e30d7e167c4878b1d0c7e0f2c1ef86250ea61d444298ac70d750276265841907e6027401e8079018e1f7c4f587fa818f16d42f580c70c7216941208a39070a0da204ec09d0287238c451409d841a16d42f58237013a031e3f189eb0ffd027631c859f0d060d1a02dc1a513a5016604e889d09a201640638143112610044558493187214043e4805b01a6282c458413b84560a4c18a8323012d016e41a8069027604541b7805b0e9226a41c28903100622cc1d688af05de253202dc11900d21e1c1b788d5114a05b420e88af18ce200c02d8231012e097414c441d823201a41b7831d05360a741af89bd0916190a0b6c5f1083a22bc633880304622d5a09dc36f161e053c0d781d70275050e27e8b2a827720e443b409d923a20ac422887100b2225c063836f0e3e03f408e8115023204ec0a18401111221ec2498b3f0a7614f461487bf01da29541a4834d12620cf40138c610d86250c3778a7b02ba0ecc04e816c98530dbc5e4877d0b6a16e444a88ed11aa1ed25e4c167105621c41b7834f02522f243da89030ff2306c1c289a898370ebc1d680a705e61bc25e4c1670efa2114139801b17920e3435388d5112a15b434385a1067a0cfc60248d587d2235462d831d18bd2f2643883af075a0bbc0538c5f0de222542b68c2e90f72224268877d10c217141fa84bb17721a1434086390b462264120831d10f51c7e268884510e2225c139834f1792222460d80d30a0210144988493094e2c641568bfb0f7e29542898349069a1a0c19e802718c21b0c462837d13aa1c7c37f863f07c609442dc85a097f703cc5fd42ad86de0ab43be8259124e240c1c283a70ff2025c45986c11131306e44484d10efa2114438836f0a0201a40a78493035e0ab45fb87bf01da28741d783b312620d241a68b190a260e1417780270d06214c1068361053a275412085b50c7e16825fbcb0f17ed30261c286a7179a0d82602c37d0dfe09425e4c4fd034a2f244dc4bfb81e21ed25f5c1af17d5209e25b86810d5a209c2d14bf783ae025a5f5c3af070a26e2587c06303c6053a48ecbeb09fa284c5f88537161e24725f8c8e3112124760638bf100d20dbc1568bf700f6053c0eb891c97ef32844934bf191c61e125f7cc75012d21de56d887706c12fae06380590a022cae08e81a506de0d9426783a70a8d2a46315832b058d2a3e1b38a9106c9052647188a8828f0b8464040c7957a0164063889d112e21c442287dd11363184547889d0d42142c3ee88970252051c44488710b8e13440b38c610d3e1a842228845069e124c2888501029214f44f286a716560c1c1d980a1015221bc142865f043e22645228894965731844f285c7155a242c378857307661a1c2d0885304ea188a4f2c3ad075e0c1c37841498d42144435686a912e20e3c5954147912e22746308871095a047427e891f13ca06941c283650292133c0a3817c818f284c0638bdd91c61f924e7c6e50191031e02c89cf018d2cc61e683cf108214dc25b4b2b8c7e2c7e36f86e30191031e4ae84d1069e04a447188a911222204427853701fa031c4aa8801165605142858a41169227944da4a8798162fbc4f549cf92ba238c02c84fd11f22cc42688855110213f4434856f1146069408e814513ca29044e7879500f208dc0c18bc9001a0da45438b1f13d12f261c286ad0a66133a598c11d11c6200417d897f042e2cc25e2c51b14f92e265cc859b0d0d2dfe0eb817a96db2b843fb4b6594aa29c4540cb7115012d6e17d897f042e27ac5b8838f16a70a1459dc0a10de12cbe61c87bc818f06ec06486e70dca031c0dd86af075e19040e786ce919b00fc4664b2b96ca0e3c29b872d167e154c5e481cf0dca2ab258fc2e104d91af617586bc95c314dc59f484f909e224233fc3af038e199202ccae1105620d402c867f105214dc1b7826106ce2c3e07e8b3e95c30164562867f0a01270e13089c312a92b161b7826100d217a414d82ef13860eb202cc059157b20ac392c8e31065016602c8724951f1efc52a8a71150329ec1d983af060e2ab253dc1b303861b22538cc910a5d295619f8c288e4b227426887250f7e2874293889a8e4b13443ee8b7110e2165c1a781290e4a1404444840514aa0ecc1d78307071e2ab451786e50192292252ac16716e2) (ReplayFast.packedGroup 6 0x1a1419e833f0a22148c1a689b30d3e009c2bf8853144a275437c8c0b0bf208a43558b691559021610488e301ce13a442a80850a2e27f2104c8e30f4d073600f80e7043e01340298211160904461308906810b073438988d915a608fc23283b3071609ec0428685067a0cfc4d9802106fa2894371871b07c61034204855514ba2aca042c685067a0cfc10489b307c20df436986e300ae02140888c108b3b0f3c1e589b30f250256011898b0186025203dc5fb0d3d0016002807a8a4b14945244095875a0ebc49680a705960252292c72107f112c61c58525131612c4356452586760e2c3438bf90b3a1aaa1d8c4a10d41075e58186f082970e2c19d81d6807b06cc0a54005800a00f4409833b10560e2c438812903af262c5fc83ad075e0d2416580a7030e03b437841bb930220120a5c6d90d92308c297403d8a4a0014392814b09ce235c37288d703760e2c33f88e3174a1e1438f80fd00ba03cc03c8231131e075c01e414b829629e446b414b8e4a235c268866503761b9438f800700ba03cc03c823102960ec2372c6e517e10ec633281bb07621c7a0ddc38b11c6215444081bb10011c7e213813914ad0ec6118803c83af06bc0eb83b1012e0bbc64b46ef81ba2e12357c46108be1aba2fac23104561db20a5c14102962fdc2a6c315192d06ee0dd83ad075e0bcc18086c90db217d42a686ac8beb27f4077854f05c7214c109834683c70e2c2e382e303c514962fa85248dcb14dc4c345af87d216522b7cbd30d55071606e89c082df13942b7415d8542025a04fc51b01da16bc25386ef0d92125c0e2815d0aae027c0b740b1849602c22fac5f50e491af616786aa84730fcc2d14221844208e2312cb2500a913361fe84cd01fa18922fac5f517b9189611d8241156917d628085f48037017c00d45f5800a235a213c0f1084d173618381c3076116be07689ff094e125c64845259056001440987dd0a030e2c5f944c181e603c439f446981e6220a22ec0ef19223102213c1170e1910765b38bd2883716c42d58205172d0f5605486f085c7092c2e38c8d098216dc54941e38716092c4708c8d098222dc1a083430326190408786e30dce078c1be416d814e05b2156c35706b2042460342638c6609042d7423987c2161201ec07903062aec01e41e38d9e0c1c59241cf844a309a09fc5bb11490016002807b92ba227202cc33f0b99006e1f482371275001600d805900f600143be83d5039e2224130882b027e1efc562886107fe2d2c6108894827f09843be836f03c604fc08c8bfb11fe26a409d8899070a22cc3fc41cf84c21df41b7805d00c60d9c08a81190f6a025c35e89a8827f1df41b78c35039d001603d882b0036016409f87bf000a0dbc5418ab7023a01a45f58156800b225c415884510e2006c139834f14aa03b450e8349069a149428986830d0a0cf463084a9004e2894462800510a61be450c870514f618fc12883b3075e168455685b9060208a209fc01b00b20b8c541805900360b8c200807b1112225c415877d09260ab429e813f04c608e444a426380d2078c08c877d06de16e413180d317f60d3412c813b1339098e03481e302320dbc1318bc8827f016400d807b10560ab429e849302ce0dbc1a7812910c217141fa84bb01fa30240f18047082a0ebc06480a90dca04fa0f1c77d06de05540ab8bfb03c6075c49383a5012d0ab61b7812712e2218407e806902aa0ab45fd407b8e4a006c1b7805900f631941ea836f13862fc203dca1308362a0c20d801b00b201ea0e7c15903c62fba03dcbf10a6e0dbc0a48b31024e1074034807b01fa213c25e845d039d01ee1b7893500f51076471886880f701ec0aa441b803601641718a12883309842f1899312790f56130836f023a274c4ec885d126a22ec1ea439581e21d72171c36f016a03c417142e780d20dbc2f788ed0852109c1f48933022a055c05d85e685c70dbc08e80b513a624d407983d484730dbc03482630bde23b4499823901e6100461a88d484c704540788154847302d44e980f301e20e52093c5c507ea012a05ec2330bda1adc60f8ac900ba0fb2025c04b104d006e00d87dd1136211443886a111fa144429187bf147a1fe409c8bfb0179031e4c7809680b73044141401b8e4a2f7400d80c70cca034c471807b087608e200dcbdd1872006c26e8537069e04a452e897108ba06ec5b880c90dce2fb4367401b8cca006c5f88059023a11a402d826311c6049a0a2cc2b0b09049e4fb87851002049c3ca8079131e025c0b08b7e80b7047442688791152016c34f86a103762dc43fe850f088a2a1a00dc01b10560b8c3ee85c7108a21c42cb812916ca1efc5ad8bfb028a1fe2171c7dd0b8e2114438812916ca1efc5ad87f9113602f63be869f0d421804285886f00fa06040c1838106fe02f416142bd94aa29c205ac11d02aa054c05a85e6839f14dc26e86a10a3a143c63086a9037618fc48581cf076605b60558554818f071c1d783b3060e286c440885519522ab410e8c3114e1016e0a2805b018e05b41b440c7818e0114265426385f6085c4f588b5035e2a6200dcbdd18721994471801b0b2e034c520814504732ae4400401b8e4a139c00d416d84da02442a384c8818f0e9c1d28097119a0b9a00dc01b0a6e124c530801b11c61f94094834f14ba117429b8b3f00b225542e38385018e))) (q (q (ReplayFast.packedGroup 6 0xfd425f86a70b3d07fe15d82d103fe095437f837d067e1a1a413c52d0019012e15d804a8ea717142dc88628e7b224408e87a68e4f09841b4470587960f4448c88488dc31a54355403d8d1200f2349c6890d250f561ea8660831f18f4355418d831e06344b483588d27194401e45f7875e0eb405389868bab0bcc2fb454f81de153a297c4e513910a2e2e8828a81631a64058450189a614ba266c5e90a010ab634d82ac88b71a54266416f8baa05ba047c3cb011d0f5622d83d489631a4c258467f87a22dda329c0071175069e63281a688c70ef423145c18d2e17022dec139190515e60038752816316f4058452f8d26297209dc0110275140627e857889ab0aec50a44bf8d2e1352208c69713e50f3e15d898a861b152c54542f9898a1db20e1c33f069106fe2ec8282825f010409180968193070c1d9408f8a5e24741a4403d810a152c06488ad000613bc073803d025e06fc3568b0b097d00f64408855071a0e3c07384ef069208fc342808f004e12a2001c0c9115a000c1e7888110aa00f440d818b974a0ebc4698903140d00f644083cf0dc222a43d38855010a152c1b78261075a0ebc562830d05f206bc43484eb082222441ff8c7b114600f4378818b030e25c2208c4fb023a27645c385a90f290f3e3d3888110aa09cc1c2838b103626e41b7889113c622a42df863909260e3c1c6838b010a152c35484af01de037407683cf061a2ab442986c30aea1a1a1e7c3cf076503260018273019221f4428869f0d42148c20880e709de0d24342833d067e0d344d9857f004e1b9435c44118192214443e800304e6044406488fd0f8a02143d281e70d421444291850b0d3e214443e800307521ad41c2838b071e104440c888f06de135c4f188a708761aa4299856509fe219c030c84f00c2209a21dc4d70d4e17e458f897088230e141c589b91031044635580850a9604441d682cf123d044635085110a461ab435583ad075e14f416785f71181032628080c90252039c27783490d421a142918aff047e16742548bd7004e19fa064c38f071a0e2c00180c90d3e2e4420886010c1e1fa440b8c95046626da064c38d071e0e1420886a10a221a7c3078bd716ce0e2c042854b08762bfc2608a190dbe044437587210e86175c32980c907f21aa4524853e89831e4c616884c82230e1434f860f071a0e3c208843b15fe1a842888bd716ce0e2c50c8bd517b21bac1d980a90192197c31986a712e213043d181110f411b2e3c689b90fed1046350851116ce18e42df885d15fe2f54208408f867a023a257c49306920d34341833d067e167c2d084af04a22c5c254412f839204ba280c6ab12761a7a21dc4d7087613061b789b906c60984446443b89d61e8c5718a630f2d000e001843b115912fe35586ad0c7a1cf221dc7e50bb202145938267910221545b28911018f1f1c440854b0f4e2d6c00cc1e7100210ec52089ac8007000c3f1887d10a2031c436801884cb152c47f40c78006214443e87e3122200661d486b5000621f442887e30a0220645b287c5010a152c3d281e7097e16d413285c7107a177445384ff0032124c26b86a10a162664560401989fe229c4478b7d084e0ff408e804304ce09a400c8aa5018d12fe3d287c510fa2d6c35087ff0a1604e449e80f301e20062001c003164e1f443eb86a116ce14441d683af16062f52001c0030fa21f5c25f80e709de0d2435086850a46235c5d4823e897f000c3eb87d1071e12fc34f8b93127d12fe001878b0d3e185c3e583b311fa1a840d787ab0a1604e457e807d0982060a208c0850a9618e42df83b311fa0f3e1ea865e80070e3c1c6800301ce1a7c2778aff0c0a18543508b690a222d72001c309071e0e341c580850a96176434f8aff0c0a18541d988fd0d422cec28883d50cbe18e435389430dfe1c1436f86cb0e4e0f341e7800307961e4c403884d021a104425f883712fa21024d6cb490a5a26d249ec139127923fe47f86ac9353148c4cec61b0d39023e4298be7129a023a01ec3ad075e0c3417c803c90db0ebc5b883351299117e436846108be32124c7c16302fd261e0c586f0929b06dc5ac494396aa2d3a49ec17d0306058c03c80189277195c1d6493187060a84496c4c702fd243e0b1890f02f9249e0298282866b0cd4569491d804e214a488cb6915a62cb411f490f8a5a0052481c187012923fe5b883af0316279246bcbd70cfd2356436884116ca1ef409c8a34916b128c1a648b38be20c74444825d052922262f8831d189a025a441c40110c121ee2378abe90e7018c0ac470382ae09742af404b8ada0fd4249834f0d0e012c5168c61067a1b9c38182508097124c1a7804b0d0e292429e8bba90c317c4488485d879a0f442cf44d5892613540bc484f824e17141fa88398d4e2ee2413c1270b8a0fd435385a48efb0b3c45f4085875202123aec02709551b4e07286d28ea708dc54847418c5619e239dc0530bba0a1238fc5eb0ce5008648981370042015a2abca5b094902160428abc89d30b542d0447b8a3627fa206c23f0f21015e27484ab0aae04dc052843d081a11ec02b86d58daa1cea38dc3e110a517de60585f68dcb302c33f46d3809204da33fc6a10692144459b445595a6115411f45558d861d04295446587be12aa104c51708e2155a042c005010a1e7c43888451136039c54583490d42) (ReplayFast.packedGroup 6 0x75c53d80ed011e25b20ebc689075e22042a581d683c701843448aff0302152c088c68911fa0442022c36f0bda13fc2d3806910c221f44768045063a24cc14d81150e05074e3448afe80c3060403a868900060e2c03081d3070a00642f6869303c608843f4862b04660c94564823d11fa1ebc60f82c700f20fb211ec2330c5626ea110c385137220f411084d709d6217a110c38506de278c2bd86890d421444291869f047a0884365423d86de2b6c35b80630c8508863f687f10ffa1d542fd82d080c30e14344881b06de26e441e89e3112221a445484d700c1074e1c583850d12000c03a81d303c720344dc845e83a723f41c5838500ea00640c081d309ae13ac0f187af13721ef20f1c1e3101626e442f41e38bda169c0348b9f07ca20f44088427002e1db20e9c38d071e0e2c1c2868900020f44403836f137220f4260884105a220da03ac7990f2606042a587a7044201d4133416b81d6052e077810d84460d3203ac1810d261e943c987990f4e0e3c1c6801904421e241c280750f1a000635085110a46175402c869f18160ecc306890b13aa1c2404d80eb0002088c14f40eb85c61b0a03ac767027224a4296826300fa0fac086843480971a7c350862109420d3411186e480771a240e940198076060403a8019009629e440a401981d600ec02580190302152c0a586890d26074a0a5c0eb007606042a586af0d1204461d78b03183503ae53c80ea80eb152c34486af0d5a1aac03a83ac81d700ec02580191036201c40686930d12044200cc14b0302006434488fd0d5e215440d81e311521734001854b16e20ebc0b581af036621a436c84ff090e1d6c42a86af08b6158c448850b0e5a03ac5ce82ac82d71a241d686af11fa215440d81e302d5052e0c0878f0f321a242a5814a828b174c1ec8144839f03b41a6416b85ea0f6427585cd0ba61a4c1d78a8103661c8c0b583fb081e104c23e827b087e0a2a0b5c3d9141e05ac539404b807606042a583e70096212443a8267114501d616785f680970f9c1ca803b0302152c00c83110f8e1f941d682ef009616e42e888a9158a21a2025c7e506de079c3c286890006012c1d283a7012e12340318a4d00ee01d4400823d0be2073a025c7e506de1a2400189b9107a278c44888691152135c02543118d121a4c49b81d38d560eb41d782cf014e2c0c18886f503a500664bf83ef00321f1a1f7c5d3095e1a821f3c39503020f9c47e88a287cf1a2400180ed186623f443487851102215427f8b650fca20f42f8855e872b00ec0c0854b0f261e643d3822104cf1a2434988ff0221088647e87a68077060401d850b07160884350881a8443060401d850b04421a8445142218d12000c110818100760e14133883d130a17d2133c221030200ec285838512321a84434826707b21f9453989b9112108860c0803b0f4e23f43c4852d12510606344808480770e2c1c28689007606043d0884910ea228c40a8003107a1f7c5b287c103ce08843fd8139121201f4131818307ce0e52110c7df10ea212435085110a4628f20c0c03b03020e2c34480030442206c49b87e911fa1ebc0f38139152e01f4131818307ce03c43b642218d12000c1c2822107de20f42fac7e50ba6099a1f7c385107a23f41f785b90ba61f843e587ab03ce2bcc57e807d12fa05fc0b0854487df23f41c2883d0a961a2434f861b0c122bfc350851107de12bc3b587ab03ce04e457e807d04c6060c1f380f1086912be10f88b502890fbe3f6838d071e1fcc3e58809060e21b2110c6890006152c1c2893711022154112883d0fca0bec2e9886c83031a2400187a7070a24dc3c688fd0f1224a409c807d04c60f9c3bd800f021b058c498403b871e0e2c344803b0f42218c451800311fa1f040c0810d0ff506060f3890900fa098c0c180f307dd043634484eb00b21a8429185110d3e205443a88490f420e143068a3d0dd61f7c086836f1372278c445884f113d00ee1c58689122200ec3c7880b101a206c3f485d109d60f6400188fd0d421bbc5c987af0a46051425787cd10222a5c21385f5183d00ee488803b070a24640c0886904ce1f94275836f1372278c448804b11510606344838512321a4c1c6838f0716312434f86a115fe26a428880590302124c26b8221095e20dc36f87210dc60fe408684ba895f124c1ec8a0f01de19fc34383450b090886344849300b22bfc2b682550d0e20dc19e8a190876231435480ef044212ba0c0c68915fe24642a5818107ba0f4426087d107962e821eecaff0dbe2c3439a4145843e05120c0c9190b2e06940c0885f09f6274a0c0c56d0b760f7410f821510421f444dc884080771a2400189110f4e1e3447e869f0f121804494807d04c60fbc01d8039030227a2488c38b070a24440e785d11232202a0e7c93710d20f640e749198b72174c2e88865185a1f52488c9370f4d240e2918754910f034c5e847378d3e1a842228507110d06061c081808c1b18843068a1888fb1b5c39b847c918317e445dc5730b3d220e0838c0113f1126624c84b88dc3141c24c84b684c7120c3168b4c8477041c3708263047521f60ef8c368abf0dbc1d383a5063a157c04b80631452055a436c38d071e2d945a983b2907b13fc1b780691372278c44145a78bd6017c1f48b9e897f04644af42d1870a0fd452484bf01fa1a9c2d3836084ab)) (q (ReplayFast.packedGroup 6 0xe2c0c5438f8d3e1a8422288c10ea90e3631a88ba836730ec1d683af03662f521aac779054232621a2c83909790c6625c84b7021628ba09dc25902750c462f6874086030f6427285d11396037407781110a5d0be62f6829c85e708141b142e383260f3a168c1f1128200120c4c68d07ea17142d14135831204d2167c4611936191215bc38705e60eb2156c6290cf10aae1168294853f03f41e7428b844e3092088c5170a1a128c088427d91a6206213cc69b110509d65c9856d0ae61a84481869e84cf039c61941d78afa1eba042c08503ae22c2132c57d1039098e2df85a084ab0de41b2423d91a6206a110c57d1035080e24a84a684031f1c296889a83ff145c23241d7810a238c44e80e710b2221427786a10a16148c29387c9047e25b401383d711ae1b94457880304c631f20e9c189166907265c988ce81372e7404d868680cf0c7403341b78d1a2ef20aec5230c421a9204dc67b04020d6a042c68909de2bfc3498085075a0ebc05381b70392057407382f505e6026a0e4c68909de02141d781b7075a029c57f86a10d3e1aac2888523059e17e40eb4085871e0e34042815d8d1213bc57f885501ce08fc569896d067a009c0ae8be7129a0ecc0518712810b0e341c7868909de2bfc35085110a46021460581d30392075e0738b5c83a71a7c1d980c7855208fa042c68909de1a7c35085230a220e341c78aff010a152c06381c901ce2c445ae894d0d9e17ec2fc87470d522c4c249891b0d0e057648e823e818f1a2457f80e7018d044633f8584818f13bc35085230d3e0ecc09b80a3071a0e3c34988bf155a1b4c276827b04f21c745c98b5d189217ec2fe8b0507c625ac10140bd842e08fa04dc6890d56026c356406780ce02fa04dcb0b0ef9023e03c82c480c3121c38f404b856e0c644964045948a2d2201dcbb70b19000e10681ce800300ec000888110aa1f945b280010006200401d87e5030201d43e381e70f0a006409c80c7169229042da8467121e10d2001c03b00021f9442a888116ca00ec00087e505f6215444081810a960ecc5b883ad07160e3c59d86f10136085c47580c704fa0aac1a686830d0a171c07781fe800323f4025808f0002011403a81810006135c27587f10f6e217c09c84270222209c38c40038716012c00080450d12000c03a801903021a8428585110a461a7c03080bd0fd21ebc408813903ce109c17c40bd870a1a2434980bd09f604741b4815d07e2274a0aec11d06d2010c27d857b0992180457f85330a861aa431985f90ab21d5419587ec817b1fdc3de80bd11aa079c5b741118fe21edc42f813903ce109c262871880c30e2c088880b0d12124c3498aff003215ec08888370eaa17ec343833d07160e3c21d86a90a66060403a87b703ce1fc43ba860100b20e142a580610b6a177c43285a1097e0cac0ae830704ea2ab44a2834c82bb0e341c783b310da1bc4106809902ba0afa088c68915fe0e341c786930302152c2ee8111079a0f2c207896f08f904462ee86890926016457f8693003215ec0c0854b0eaa17ec3438255067a04441838aad128a2f42088c059071a0e3c1c583b310da2cec10e8b1512850186300868915fe0e3c1c5838500ea00640c087f1106e1dd43db843b03ce1aa429984bf00c2026451388871559018609c8097054216342c58383046e058c1e9404b800200ec344800300ea00640c0876b0f561f2c0f386a10a1604e457e8263089e0fac1e980f10305000647e81810a96012c0c0803b008a00042a58061042e0e341c782fb0d121a4c35083b30a22148c57f8c0b16760a142ee85c7106e0f72030c217071a0e3c17d84ad08be1a841d985110a462cec1428a3d0bba20da000c54b0fae1f44088838f071a0002022c1810d1201d4001804500c1023e0e9868904ca0602030c6890d42142c35683af0a6606bc579404591fa0e2c1c2804500ea060400c8689000600ec04784d700c2169c34f86a10a22148c0eb41e382721d8a047c38b070a011403a818100321a2400185a700761a8428585110a461a7c047806103af0e2c1c284ff0d2602f40eb87e90f5e04e4213876c83af1a2457f857b023a1ee41b4824103ae1d541e683d1109a171c2d141d78bf225ec35440bd8fee1ef446a81e70272243c3b2406180c21f32047c689071e0e2c01d800300ea060405e81d7079a1ecc5de81e7011d075e249868915fe0e3c1c580750d2600642bd81810eaa10ec2fd86a90d0e14cc57981af07660c1c556835517a102f63448aff0fa21eac21d81e70d52023e2998af2808b06042a5804500971a2457f8110808b074c47e80450716023c403804a811f011426b83850d12000c00c803b00ea0604030821707620d32030c5a70bd61eac3ed811d084e0da439f82050b1a18a457e40458d122bfc350850b11fa0e341c7803b000600043448aff071a0e3c03a80190302152c1e687b3117a1f4458881e7068a0bec4f58af3167614cc13e8285177a1aa412085991082267c426403b8d12000c03a801903020184047803b10020114344886909d617b41198ac907ae2154440818b12da206c076836f017a1f1a022c32500d2011448a881b04822fe201dc08f00c209cc0c0854b0d2623f401d408f83c6023c40d868903c6215444080610315023e0f1888100c21a24001807500320604022886909d60eb41d7830105e6) (ReplayFast.packedGroup 6 0x1c39546cf800e1c521e9c00707a51b2e00389328d5f001c3854435800e10d233ec0070e0100a600380288cd7001c33e4643800e19aa2bbc0070c850cae003832a85bf001c16f455b800e15da015c00700550e06003855a812f001c04b4175800e05840ba87150702114a040c8050f5e020440c46a58a722c0c2a946a381be2d4233dc6390b8203f44078a388b2f149c35142c98b2e0b2207ac9b701e912ee25d80f4847708ec07a46578e4e03d2326c9e301e9192e63d80f48c93165c5474419883203d220dc41b01e919164fb80f48c77241c07a44cd899a03d2314c8c901e9051e2cb81468c4328c407a460d969603d22fec99301e917de60c80f48beb282407a45f3958203d22f4c74f01e9179656b80f48bc72d7c07a45e18b2e23e22c7c58f01e9177e4cf80f48bab24e407a426984d203d212fc25f01e9096e12d80f487fb0ff407a45cd8c9203d2130c26101e916ce2f180f48b6317a407a45af8bc203d22d6c5e501e916ae2cb864c84db165c13642718b2e09c22d4c5b301e916662d680f4880316c407a42b58b5603d2101c5970c9506962cb84008317165c15a40438b2e17ca01fc5970349004645c80f4801f177c07a400780861a3c3b987770022001c007803f03161d22020c511040500fe3b880430676166401f87730022001c020800f06920d1c069820d01da1d840f6857d00b21d9c4ac814f06e21dac53a88eb19221dfc39989510b521ac45cd8ac9070a177c54280f48b531dcc3bb878311f61e120c3c187075d16663c28011000e003c47187b4890b09fc051828085d7014c49541e381c62e9a0d4c0e713c105260818aca80871dbc02080430f0e0044007800706d20e6c3b48001810a000207ac8a90292225c07a8599105e07cc3c089850352229c5c887fd0e02078c40b8a790f8506a62cc8985090a052444b80f5105e07cc3c0898d0d6212342ad8b750ffa06a41e3836d06e20bac40b41a98292225c24280f50b3220bc0f986b10aca2634246894f0f020cbc2bb85a903520cec037836d102d16a62cc882f065e23ac3f04485890a22a22d3c36d1141121626880f50292225c27284fb111a21e442689850b261f0c23281e30ff9119602c846483c7052444b80f50b3220bc0f981e3090a060a250c4a10691166607a8129000222aa2c9c52714f9023e61d8bd7011d0bae52987e085930bac15a40f591521e8c042882f09de039c1648149112e1e042af87c303da164c3fe80f5077a00a22c9c7a3010a20bc164857d047e205c10b836b0fc103d63d18085105e052444b80e709de22a42af87c303da26143c0848501e90b263d18085105e13bc0738149112e1e0445489850abe1f0c0f682c9114e2e443fe8029090a1c540b081cc8abf149c4fe42c98292225c35887810591156610b8be8811f10bc04740f5830603d40e6441581421052297c51914dd08c6118854c85171b24145890a828325040a0892089cb03bc4b68027069906860be83bf03421ba2265c06906e20a72145c28b15d1132614589d4836b146c0da44c78a961aca0bbc4fd14a103d607a8171019a05840bb80f70e2a00dc57683c482e305c41aa44c587920f0c193855a83c703c407981e2859313040f487790ab60b22260c3c307920ccc2ad44bf87360f1a25ec39b10fd12be02e8c5c85570964155448580fa212a227c77906aa0a840b982c2821b038c086441f8a1e1a7219cc2ff0e61063e1c8818e85bb06f464e41b1820606c409842c9863e0f020dac1b50aa50b161e483c307461ba20e6c35502fd023e15e89d480c317ec343404b957a0b74416883304e6261403080e70096208c27681af011e02f43f5408f8ee204e40e682c90ed201e411b817f02c20fac548808f058a0b1c22b82a1090a0ce2164c16302fe01f400a41cd897a04e401c83ed0ed2113c4c7404b90660b74416804b17221fac09c81cd07ca0fa400a8768839b20cc16e882d00962e443f584af05ba20b42f0882f1066012c328806101ce13bc4c28771104a20d435a8a3915ea0654299841f035e131c38982c9009a0734468842c895f04e44c283eb0b2a08dc3b4801508fe2d32025c06110660b7441684ef106217ac02583d70b25012e0258ac9095d1036108833d068d035606a81c280c320cc4c2854b0f22259c0308217081a1faa0e4c059039111a626b81b680c3152c4b38833130a0184206c13908d212f216ec21f081a20cc15d89370fd60b740f38004897b04e40c1817d00f2058c3b444bb80d217a414c408f827200543f7808f0ed112be3f58825103e0164030822308c901863f58825103e0182250c05901de1196075815d981605745c989d48097209440f820d08ca012c3f58061868e302c1a6815d172628ca025c9850ee208bc11b876902c601840258823005206bc0f3879108fb014c3894465839e1ec2030c62b130a058c025802900c2131c17282eb070511862f785ae88bf0bdc18586ce822f045c26541b387920f040f7855a80df16a4037410f86b60d5c0c8810e8193248c21780c9071206ca064cbd7187610bc4858bd50191116e1a4833b0fd110ee341834887f718ec12485a480a301441f8c30b05050fae31789b087cf0834112891705390f760838493097615041ad89f90486092c1238195145e0fe40268bff0e410ec62e48926872b1a2435686ab075a1a7c32b87368317))))) (q (q (q (ReplayFast.packedGroup 6 0x1b941cf86cf0fbe0dec0b1874908a631f23efc835039b20ec0e647dd8d3e1f5e2fd85f9059d1bae3358a670dd51576358855c8f870b6c13846318be2121c21542d182ee04740b5c2d10bcd00960138025069905760ae805902d5109e213874889cb02143d488591162016427286a10a16149c3e481e70c62034c3df80eb02b91efe2de88028c63139404287a910b20d24429815d100604e42de841981e603c43a443ad975a2fb436482f5070e0eb217dc629022a1062167c5c5176907ae0f58096841f0bec2e3824b076625fc15b8283164a083c605838901420b3c36c863111e91ee60f0854300091ed626f8537024d1e8e33581f505891e8619586748f3f07840fa8096885308945f442fd890e10a2178c48d00090866125805305d60ec44ba821905e20bf43a0472d83da0f122aec48d0aba1cb2366c5f10d99131626283c103ea0e023cdc4450bf21d523ccc11d06da07cc0ab80650cd627122e6c6b103ea07842e644c981421dd222ac4c908a90c8e2648322811f1324047409589920252250c4c909411cd626487348cff132433f40c989920322145c4c90515072626481c888bf132422f415d899205721c7c4c9071d09d626482748223132408847878992233a216c4c90859074626481d0813f132404f464f8992193a187c4c9061d1e162648be28f071324521478189922f523bfc4c917e91df62648be68ef313244784777899228fa3bac4c916011dce26489768ee31324582476f89922ce23b6c4c912151d5626487548ed713245ae4431899210c235dc4c90d751b1e26486c68dbf132436f4767899228623adc4c911dd1b6626486d88113132404446d789921b5a3abc4c913a91b2626486c88e9f13243ab4741899228121ccc4c9073109b626488f6840b0814136472b87ca31da31dc2610c750246048896083bb0774395471f8912108a384c04d026604dc07e80a706cf27ec1b346f989921d143a187230dbe0fdc1c6442187fa13e421045618aca02ec2b046cd890e19e20cfc5610ad6067c0fa85cd812e156c2e686768d2b13fc0f9856a862b1a5418a467b8c1e165a093c691024d176e348867a86331a6c18c40078752001a180c4c9060114861d4852082df13240b742eb8b920baa0c7c695031d063634a818c83370dc40cd41dd86da07720bcc69702f10fee2e183fa80a3176c02840678116019a22ec5f108b91ace1b8874e822f13f408b456983de1c22162c36b05890b4604682d08a9717b455844918a9612422a3c54b0a8d100e2a58402800b15a400245638ac600122b3c567000915962b280048ac31584002456b8ad600120f8c1f1000907d60fa800483b7076c00241df83be00120f0c1e1000907ce0f9800489f713ec00244f989f2001227fc4ff000915762ae8004891b1234002448989120012243c4870009150e2a180048907120c002452d8a5a001223fc47f0009079e0f3800483d707ac00246b18d6200120f6c1ed00091a4e1fe8400845308a437c80dd144913864698347004608a2264c2bb15fe221222ec32f0e61115606a84f505761a8c06f81c1069204dc1a688d3067a007c22a86cd0a6e25546088c9f085911560e98c50864713243aa43158d561aa41c88abe846313845e3418188ba2f42057c1d90dca1b3c64b4005913a001444c86931056226c22a86b303021d6c3df89850d5e02bc0f28028815f02bc3ee80051132176422a879f06ee039c1cd83c5089e21bc300862f12ae22520c0c89b000a226435984550d2620ac3858a8b0e8213140ec86e50d9e0e741e04005857608c43ad87bf08aa226c44e80050302079400342318f3e021422a875b10560ca43df889b0ed6001a0fbc323062a025a0cdc6f504ba26ac49040af8ece20ac118876d0e3e0e6c1b580af033615dc0fb419b83360d92057c767105608c43df81ef015e1e7c06f889b08aa1d9c41583210d3e18045ef82c68e3f204c118871e8edb226c3b3876c84631d9c415876f08aa04e4372835502c605cc11887b48edf226c3b6c4550a4220aa3b5c455089e18b4437476785760ea404280050f3d025619d82bb140e0d2404a83588ec717c462747618bde268a3a7c1ef10e511960f785e888ab1fe4232874f08a91d6e47e889a8e9f204c15d800512e6046408e889b172222642ad84bd15061d0609287be88ab1e7c44d87f910e2211422a815c8d8309841b586c10cd61932232c7f9113621c44228a0704461192398c37114451abe35786cf055e05840e641dd8e6207742ad411787fa045a39fc66b0aed1cde37a81568e6b04dc09981bd1409184e3098c44802309840088367008e2a9a398c72b07820e8437a472d8cd60f1a395c36d07860f24199866a8e4f0bfc4a9471f94f21efa38ec371076e1ba4377c11906c119ee31c85bf07ea2f3433d41878232025a04ac187012919fe37780ef0cfd1c561e182db033602e404b470b898a06cc0ee86ce8e130cb45264007800e2dd2162c0070589050600381408343001c0d04171800e05c2262c0070989130600384c0889f001c22741cd800e0732168c00705a10d5600383548367001c0d94521800e1482033c00700cd1c0e00388888e03001c45942e7800e0b9a37ac00712811bc6003892486bb001c1ae4031800e00c2231c00708c51ba600386e88dd7001c3cd46e5800e1de22f4c0070bd10c76003831c8da7) (q (ReplayFast.packedGroup 6 0x97413080d1012d02ee05c8189023a0dbc27d89a104ba098405d85e7012e0a34068c1ab007e2b7205dc06303e2055a05cc9b9031102d60c4811d0c5226e41c2804303120dbc08e893501a21da405a82bb007e2b9426740b5816a00e401b805d023a010c1b7817709fa02ec4168c5f0bde118432180b9085621dc33484490922077a05dc36f00ba05dc05a8039099a13f401b82bb023a15b44e2805d06de194c321819d0482097414e80970b6a02ec11c842281a3062415d836f01a201a416840d1808606241b789d904c200fc4e9872509f502d61b7811d126a010c0b5876913b22aac05a826109fa00fc068416b823a0dbc02e814f057605aa068c36f016a13ec08e80d118da068c2a34189808620a40008892830f062420885750d71050602e8c62827f171443580430002208a09ec36f04b20aac18e8119074e0d82021c1710336010c034813f045a1d4c1b78171008601a414980fd023a066c148813d00c619ac1e3813f045608b414483cf012e081c1768633041a050420385bb1115050626b8bb907ea0e5209fc19b00860a4c08e811501fa00bc03481710d161d9438c83f509be2922021c36f07e226840cd814106be03f408a8489008604fc01b876515c21d2209fc1410d661cfa021c14102e20fc41b783cf0dd20a6c0cd8207008617c409f81870742080c176413f87e20dbc1e786e9033605042044043833608b4103848909ce05041af80fd07e20dbc1e786e9053616d40b8868b041a010c09f866307720564069849914922b8463f44999116284442f43b98dea0ee4176413f87e20dbc1e786e9033608b40b8848902820d7c08a80fd041a12640ac81e5165e12cc3da813e89672b84435449998262992244c36f07e20f3c374819b028207cc0ac840986be045425e8a64828305041f8836f079e1ba453443f187360dbc0cd825d0dea0a1c1df43958fe2218c435893707290f3e1d186ee86bf0dbc49087368527066c1b7828900c619ac1b0428d80d213fc0ab419b851a0b141f8819a851b0a4c12e835f0526097437a836f079e055c14680630cd60efa203c36f00d2018c375885e86bf1bd41b7811906be1ba41df41878dea0dbc359818702a50a4e1b7871d0526018c335819b077d0e5643484df0f6a1ac41ca43ff80c630fa1e7c3cf065a0edc2bb43cf82820dbc5344395915a22c443485db11210dee1a68c0b04461e1a1adc1f103be025a1abc1a505f50d4601e88ae862b09d4343427783e21224002421384b61a4a0c2c0fd09a901460288789020e0f3c1c983910676138c083868f092626cc0738a4911a204cc098802704ee1024050826c812b13fc56a40518f66016c02887ab0f8e061404a87b0830b07cc350869f088a061429087ac830b0cec1a4834700461ecc1098c0b039101463e3849300a20cec3d9805b0d1e1aac25086870d520e2c3d685330f6226140f9800700521f141778b670bb2197c32e846b0bf6158c18a84ff08ea1eda028c33b0d1e01442e3824b11c21a9c1ad86810b36135c25b405180a229d43e040518f661f1c02887b107160e52028c05b0c661f1c3d984d7067612843d6835109261a3c1d481f30d6200a43e282ef0d9e063c2ec818500a216bc2cc85f304821a9c1ab435180b61f1c3d984d7067612843d6849306a21f1401e85d90f6226140f9802905de1b3c0c2818f00a213fc2d785650a6617ca028c7b3095a0ffc3db85a904821354028827f02120d7664886c886a3003c315866f090e120c01d43198f8a1abc3ff41b782da07442a9405b880e0cec34784dd12aa0e441c9838b0a6e0d444198bc5167e1f1c1a981e506f60c6426e8493093214dc0db88bd070a145c286835d0eda12cc45684530fca177402d44b38ca2014426387e506e20f0a24ccb8d17310d761ae8b9886f7101c4aa838b06a220cc5e287c703ca0e14637837b115a1f94229c37108d90d76343835d09650d461a88a1b0d1e14dc354833b117a14642294407897214dc24c840706a112e629b85410f4d012e02587b0896717fc1fc87230ead101e26e81b714e6101c2a844998a8214643d3446d865e0efa229c95507220e4c1c5853709ba1a3c34e855302da15442fc81d108da041c24c876c87e30c6c37a435192aa0e441c9853709ba1a3c249851906a214045c484dd036e05b4517437b92aa14dc26e868f06f50c660b68493094a136c18c43ed846a1d820b6c16d0aa50dee12585c706ba0d6c1a8c68506a212e21adc37b06b50d7629b868106ba12da1bdc4b30d0d0d762cd8b9882db02a42a8405b8a6e05b402d43558d6207cc1e3416d8a6e05b204ac38b01290ace1b5832f05661ac41e042b38d621e8a0e6c131099204ca0bac6c712f105c61b5826118f102ce24183ec815f087407188d0815b02cc0568424805b05d435780af02e231f409c807d02fe058c0b08749006e114c01682c70542112405f8096815f05d409c85bd06aa07b40cc86e502e6058c15080af0e9231f41ae8237115e229429788b082eb05d42288c7c82eb05d41d481cd11e60e041f88383055e1f7a0e6c3a906f605d41c182b3039905d663e813902c605d43a443f1934e31f2026c04d07e11fce19d884715360d6a3f7c48703ce13fc2b543238b2e1f8442c860f0c12186c19188590f090c8e61d8a5506451f8611281ce873f02143d4437b827220d41c08077073a) (ReplayFast.packedGroup 6 0x21441980390d621a042ba8573020222dc47a85a5070a040c09682ef059a0f543e381ed07e30ddc1e343d581c22d0c2538b190a261daa184c7210e520df43ad801d13e906fe184824b037e21740268b25053904b61d88b25175504ae096812b003a2dcc166874087830bbc1d843b98f4e1e4c1dc833b007223ac13a43b98676092c2e38349007200745eb85750d42148c0e443af819e1b121d0c0ef0e1d0e6633583c0872b01d43c8419b833619321c3c4870b5a17321b2c62b005d08ce2f7823309950d8e57a85c30c7211cc23b84710a6e14e43bc8573141a2e8c1fd4197930a28843578601089e00a20c6c53907262e0c0c68b03032d0d860838bfd0a490d7e08384d902650cde2438694845f08bc0174333810a1e72198c233005d0ca64a58270840308045a443038c2e197217ec0a908290ade15b86170606175c06483b3148e0f52179c50f0caa107a176cca30c7209dc1c6859f14721694340857505aa1a9425384a5132e039432d84430f0d05b664f816d0db109162ba824518790b86564802e85b71b4c017429f8a6611ac2b3429d84961a6448088f50aea1d0214cc329005d0a3639186c8850f121c2d6842084ef14d435442538a1a1292127c4a5092e12543c3423985b213a2101c4e70a320ac4106869d0406256a0f5c1db03d502ce24380b2846b186432d422b89ee193c0fe420795ce1e1a0fec0e7054906160c285d483731a3c10340ff83720e4c07f41ef89fe07cc0ac403786fa00da0f0c75b0f0507160e2837d0a9e1d7446841bf8dba093c1c385b6834f0e241ac41538c4a06fa07fc103031a14e40cb4019810a0062017c02f100103de14f815280f70a7c0a7403383de0ccc05f402f80f600bc3f4868f00660cec1a380f70d4101ee03d85230d4101ee01980dd0fda03bc361802f0fd21a3c19d86a1093a1444343807b0ead03de24e81fc803b00740118280819f0d0c42140ab8cba02ac32d40cd8bde01a41468af7053102462ad8a7e811b041c26a40398d1e171c48040378ede1dca019c45b005f1fb40d380cf005e0dac1b687cb0f1a039c0198801008200dc3008335011a1d5c30287ff0d620ac44ad820d10120f5c01c85b50b2902362918b1a80731fb4067802f034e0dac3e5836d0f1a200401b83350c0200cc15d80e70c0a17ec2fc87ff0d6227d44ad851910060f5c35286ab0b2a1b24274800e806f1a7c4004033805e069c1b6878d01ce0dac3e5803315120d32019c0cf005e069c11c836d0f1a039c1b587cb1002157c3d6839b100626440198a2103da1cb417780370e761fc423f8a450ace15ac04884f90a8900de17780cf005e069c1b6878d006610e415d80e70abe1eb4020823906d61f2c3f6820d043a08444ee818302fe03340b080f70ab600e43ff85910bb2197414e85af0cc218dc31e87f108ea1e1c3b580ff134900ce0738601069208fc342820d168a26ca017c1a7073600bc3f881a7011a1e3402187cb0bba00dc0f980cf0066083408fc3bf05de2de2046c129006e00bc3f880cf006608340d381890ffe0784400822b077e0bbc4ed87cb050e1ba41b08463023e094c046422b806e033c019820d034e07b43d68527159d07860c487ff07860f040f082ef0dd2276c3e54037900600dc11582fd0f1908ae0d38c790482033c01982ed05e600dc07e802f0fe2083457087f715561ccc03287cb04c208d42dd87fa80cb17745914037928e069a017c1a700ca0bb401787f704561e344018537167e03f456f402f85da033c0198aab05e61ccc01b802f04ee13f44f3406580ca09de3c6822b819e00cc106823e83131ac41e1835f0781023640087f70f1a069c21b87ad03da08e4639817c80cb033c019820d034e1fb402184ff0f3207cc3e587f70d1a068435888010ffe200c2ec822b077e0bbc0488065066e0b6c1b0811513a2033c019803705e61cca032c49309fe0234032818911be0562115c3850cd61ab435580990a7614f420e41a183e613fc3cc83c3074619ac2a28276819f069c26884ef09ce08aa019c1a7073600cc1b183650662033c1c1403386c60d94198899b06c6069c1b2839505c20efc11c824100660e643e54033877e010c0d086e901ee00cc578439985de0e642ee85d90ba6171c3f887ff0ff6199c2f14399834e1fb4592827f0422200447186b10ffe2d9c34f860503910b860d380fd035e0e64170899b03ca2b443c643998dea1b943cf878d0d461eb21cac71507810d7e0f0855a85fb03f408e8b6c85db0e6c0d3419b84c216c40cd42d18d621b32155c443087e105a14ec1a707520d3c51c863915ea0654282865d0cb60b34055c0ab061d0a4e15d85048523167c2d182d704a10a2606a8c05067a30320d3c80300021faa05bc36f0b6609843ac81a70bfa02da12cc2cd00a60c1c09a8398842716c41094239930a200204ec535013a327c0b686a503a108ae26b84eb0f1a1fdc3cc87f0840f170c551420387ae29aa0e3c1c70fa506ae24984d30a6e17ca0d1c6b10f3e0f1a033c48b00cd0676164867683370dac1d1866b0dd228aa05cc5f10171062604b88cd03e21c7c0ab817787e631a20b5c7070ecd02e603484ff05f902d61b78189016a13f405c803f04c2268205cc0b90312047426781ab0a8e02ea068c0010f9102d606880b9035e0e141d780b481a302e40c4811d06de055c03480631342))) (q (q (ReplayFast.packedGroup 6 0x1eac12c8299000e06bc09889bf01fa1edc1b4814713060e0c11d8a45033209ec0048164809b1f1c3e487ab04b21a2c3d780c300a200741258a850f8a1a9c00381af009a1e241bb8c03031101363d9812900990996340823884b30e141cd8a850f5d038e23282c080db2574458806d114a038c3f385d3010a20d410f8be5069a187406f835e81c7038c0cec0851069038e132832f0d62038c0d7836b097d04de1cd82d680db22c447e8085106a1ac407181af0f9201b443584870bd6039c2be881d026e0ab43f34137865e1b041b5819c80db1f24042883502521014073806c80230cbc1b5801080db234c156881d0fce0e6c03640e3826e22c4328801f026e13bc32888b110b2038c41a83b311b20bd418383350d421b2439c83ad0a3a065412c8afa81c7035450d87c910b20ab4071802d01d7302c075877e855b0ab41a6413789de02140738835026e1f9c458855f047e1f24156c217005904de09b8085106a0cbc073835c826f021441a832f01ce04dc2f68085106a0cbc358886b090e0b4433b860111620ab4164872d0b2e1f22156c86b010a20d436082648347120c156406d865e17b41b5806d034504de27788d3069a207410689bf026e1f9c023836b05f10dee084827a86bf00b43e4435d8d622294469834d194e207410f832d06d61f9a0fac3a9067602020d3c38103ea1302085c10b034d02d605a881086a302143d343438b922ed2194c0850f2d0a6e194829a833b06741e3401780621f8a006c0170019036e24b80db094d093e40280850f1d005657485871396161430881110ae2093a006c015001a02143bd405589b214ec2f9402f80aa00ba095c12b005d08ce119802e832f065c0174141828200ba016c02d005d0d063d0802e865b1314017432b8e1600ba0fbc1f7005d0c9e2c7802e864b18840174007800e00ba190c5f7005d0c5e1f5802e827704ec0174311862200ba18ac54d005d0c4e2a5802e861315e4017401b803600ba09cc139005d0bae233802e85c71fd401742d98fb200ba16bcb9b005d0b1e473802e85871b3c01742c18cfa00ba014c029005d0afe195802e85731adc01742b1922a00ba03bc077005d0abe15c802e854f0abc01742a3862e00ba041c2a7010501e603c802e85430a8c017429d864200ba146c2c1005d0a06161802e80fb01f4017427d8c5e00ba13dc2bf005d09e6163802e847718b40174237846e00ba10cc325005d083e193802e81af035c50f4049820e0f74524834106860fe41b0872106be01241be416d82da1e920e8c27907e608ea0dfc32d070100c6456803111fa1f120dcc33d06f505b606f827c82b70f843c3403182d222b40ad88510062131c0f680578a420574017401f81ce0ac428c8713003e015a0adc16902b61e94073836b04f905a61a8883082b7056c456407b870a01ec031838082b70d44418804310320cec0f2885102a71284096c521005d043e0028565088e123a084c2a1005d040e16b82d9125d04060ca82e2819f02d446387da8197201405a87ce818b14d434485090d4a05b457385530dda05a4062815a818718e400e40b18d761d4431340918d6214cc2a180910d5902860e880a1014e0a0a02ac6cf0789013619d812d04220d1a00ec04d003a12b4094824b0b8e1a3c42e81be8073055c0658158803b00740588891116206e464584b515e900760588089009a04a412585c70d1e040401c85a511ea1a0c0c880cf0212117c373801d07ea043c0618102803b040412585c70d1e23d40c880c10b4a0134094808902120bdc36b86d104f6015400e88d08213030432e865f0c2a102c23c86d502a5030618580c08207102c32f827b11a1033e02685c7049604a405881010d1e23d40c880390d060a0c22f86e7019e1a3c2e3824b01620a0c17b810111ea064418586c9050221740848c90816302c40818841009a04a4125868f037f00e42ba812d86760d1c469821d075d040e081868f067621442498a53062904ae3178b408207040c044824b0b8e1a3c3588c8b0072169425a86a9025620d2081ca53005e1a3c2e38a85070a00e419d824b177e022402688c30256040c0f98b9a82570f44258820f04e9040e4c287b10fde208a058c1a50112013412585c70d1e224445680b1114604ac081883282571ac426b8493177e21a427f8487066e17ac2858556820704041c588b08203171c45b40cf821e030c4694089807215cc2ba86830496171c347885d009a04a44698347019e0074648837d0efe1a3c46980cf0dc6043c02d88b0809b092c2e388f507721a3c42e812b009a13d42d28101020600e42ba88b7025a0b3418483f705d6014c04481bf1402009c14e412b8496171c08388f4809b0ee41ae804d0496171c347810111ea217401c85a5116e15d404484f707ee1c84057837c8113171c125812d059a040c04483f70e421ca41be875b009200745b54089859a040c12585c7043206fc0958089075626fa0dfc0a701ce26fa044c0890625013612585c70d1e06fc47a885d007222dc026828d020615d42b984f700a60ec4175812b026e0bdc3ba829d004e105c23786590eda145434e435d87aa21542e383b904960134347828d020223d41d882eb02060bdc1ae428d8b8e092c026868f0202217401c85a511ea15d409683f702060bdc14643d58b8e092c1dc84ef04e61a3c1a78855115a) (ReplayFast.packedGroup 6 0xc4634486a8860f0e4435e42f9810a115213ac3d104e90bd634687d6859f1a5c16742638d16098a176c697068503462eb80d0848b1a441224253892a094a0d0c36d0341071e28d81c685cf0a6418c419b86d6066a09ec5ed02790b4619782d0859713fc3cc42c984320c42095c36502550ade1b683ce83d700c456640e983d6002206cc0e901b21e1a158cae70696272c38d8756855b15d413142a98b560a32147c33b05762604147429385520d1a148c32f0d6207ea0cbc3a91436065a062c50d0189065e0cb80088307060c0044287991e22b212bc83104ae0a1c1f289b084af20c441981491052077c2c983650012095c4d8426d805223f418c42599122016c40d425787ca01f42404255906e057211dc36b0dd508ce1a888328457204421b878e84532bac4d742138cae0952104c35b09f61bc2101c019105907ee0f98a7683f30ca441141ed866620a20f3c0010035078e3c9815c83bf207c0ae418d86e20c6c1df41538cbe0c0c0ef4089831a02240a986a71509077e239886883af22f40ae41cb8fa212820dbc81f02ba20ca0cec84902b9061e4c288ac82d72f043f24153993e06da0a4c985106504ee30b8a208273012c3e741138ab60d52085c4cd102103de021881a81770aec0808b03178502a60f3800880db31bc44840258362062439a8c1504d9006e012833b00360d22016c14906760d2c0f1822b0c9e08540c4802d0e8209b4099402d83963054389401b80362aa2011c211048623445b184d4803722c400d87e7004a29d44528a5311c629e400481e700da080c41a401b8046194400d86b5027622c4012833b10b2054a011c025005a009445888d301a60cec4ae801b04e6005c35888350046229415d885903ce1394104815d09a221ac10c828f00d20ac2011c8b112ba0c8c00481e701ed006e45882730176005c00d89951149006e45880bb0af602a400d805d004a0cec1a483470046034c139885902ba03b406e80090d7207e40fd874909aa03f438640a984e6005c09d857b11622574012833b0576216427f84fb069221ac44985d702a6057407780dd140e20d435c810b17ae2e4c5b3892303f610c43c0876d030e1d7c1d980a90c8d006e13980bb002e04ec2bd88b10252009419d82bb10b2006c1a480d302b205441a3837101fa008c41a835909aa0e240fd82b70451006e05d895d004a0cec435801b106a0dc446581ee8037006c43540c987d2133200dc273002e04ec458802506760aec42c80c9069200240ae80d3051e006c158813902a207dc0898748827722c44ae802510b2079c0f98009019220d205dc8b112ba02ec0f381f303be0d6c0048835063a0c8c452813b042504fe1168256827717b403484ff090e18c436686770b120ba414b40bb92ba02ec03484ff090e18c42b5844b18f902ee458895d004a0cec42c80bb09a213940a98834817721ac45880bb041220d207bc02511a6034c191898903da002205dc371065e0f1c1c2802511a6034c07b404989fa012203dc07b077d00b653c8008804b2574458802511fa0022012c02d0f52067401287e70f762072016c8b1004a1f9c40e885906de02ec27f8069005a2294191800903ce025461b841902ba04ea016c0250fce02ec016881c8177075c40e80250fce02ec45882bb10b221ac26f83490d421a0c19e869f088a30cc45280b7027e0fd43ee82910dc205aa0f6c9850f7d075e40e80250fce010c41a88b10426034c40e80250fce0dbc04a81e701da0022016c0bb095a13fc034835705cd0096016839f03da075c0168859116208cc452821f1856174c6138c49068e160c012833d0c360722119c0091162080e101821390d6082647184eb09c9080e458801b11c6139426b8139084e224a0f6c85902ba22c2016c1d7106a22c4004802d0f520794036c85902ba014400388ae805b002403688af172200b20ebc8fd1161073e10f81ce834f139c0768ae6833307b400441898206197416582cd125d0606358879f05ad05961c28a38821b1ac40d3818881d7035408680ea822f1d6c3a540d188e613c420b4057853a08ca024c5b100d2084c08b86ca80131f1c02486510f661f2401e87b10cca034400480570f11002606880490f92194401e87b10012039c0b888d30f5d03463e380490f6601443d54059877a01ba028c05917262d9c5eb81810ead012602880490f561f1c3d980d10f12199402bc1f300ad007e00f81af005103460eb80490f5600240b840498f8a03442da85d30bba1f04024878902ca06640284165842e0592024c7b705761f1c00487b3010a13bc07387b1130a080c3588387090e15ac27c87bd00921ebc1cd815d05ad03463e2800901a2003c0b2820d042e0d942c641998f8e0ea414c88e303e600a20b2c34702ca08fc3c4416586761ebc3e387b311c60574028812d83e60b02068c2730f8220fc1a68c2709461a843e340098012014606887b0809b1ac419b40098f8e1ecc0ae800904e61f1c34587b3025a06bc026878909de1f24028879f0a32007c2a984f3144216fc10482ed0c0a2e8a028c0090f8e04b4026878901ce06bc277813101fa24840eb404d8cca07ca004c7c70f9201340048789118e0b040f987bd035e14642738904801301341a787c70f921eac2e383a90f6613bc073804100121f1431c82930c0a2d9c19a87568013039c277804d0f8e)) (q (ReplayFast.packedGroup 6 0x146026814510d100de01782250ba6086c02888550f4e13d407381ff0561008e344833b004602bc01b4051803600bc2e98019044a01440f28a5301020db41cd811e80b7006c02d889101a621540948689005e174c00c84e706020e8406e849f022221a404e84a509fa0f7c14787f280a3006c00c8050856f0db40f2839b077e0bbc2ad827f04820ada152c2a5003600641bf83c9010205c43f242a5802e006c00c802f054a20cc3f2898905660202152c02f054a16e411284e70d7e187c305859d0f4e0ac607382b082ab006c017830102aa21a2152c02f07920a941e7c0430fc90f261ae801a878f1b7c3b743bd87360bbc1d6417382e60e0a06cc37101b10ee613c83b780fa2d221a8c29d06a107be0ec81ee840f146c07080db040d0a960fa88e88537259414d425389ce0f641298b950a2e0a92109c0fd042500b607384e70b9600b21d9c4e701da11ea09cca1b02710ec603b8856875f079c61c8138866f0cdc5778182875b06641e243ab926e00ba1ccc29915850bc61b6825a83e307c4178437f931200ba0e1c67b005d03663e8837f0f0a08541138c3b18921e1c06c81c2871729d4017437f8a5226720e7c1cf005d02163e780850f150d0e599802e8647265401742a589d60f642e883430549080e1b5839b060631d43cf419d930a01320a1c36d06a900be45188fd005d04962758124805f228c0ce8143040600ba181c29d06d60efa017c82d033200bc451898500520b0c1db8161054d00be01782038752080c00d402f905a0664484807d064605fc1bf8161005d06d627a80e7135e2b3c0b3833d067e145c5d9407b86e207940be81610dd201ea080c09f020206d217dc7710e82269216dc56714da19d2147c2430f0d097e0e68b030261058e2df8639060500260b1800884b70b6c0ec81e905860e620f7c1e9012d046608c8328800b07cc3588004838f021441440d180a603420c2c8eb0fc903ce03c80f3030505de02187e506da032417f821704fe090463c414f90d213c40ab814f038e20ca0abca791035053e021836b0f4e1164351408d80162f3c3e184ae80931f9443488a30bde012434988910d1a023403482fb1036135c0a784ff14f2234c054860d01a60fcc6348150829f17bc0f7408d8fca21a42f78693075a2242024c7e510d20904130881b00922244046814f04c2206c12f824100d2135407e815706b60a3a0abc1e7178a20cc0f2837102ad053e130881b04b6097c120817700d213fc0f38833178a0dc437a84d501fa0eac0a7417784c2206c120808d811a1e9a024c8a300920e2411940c98b7e17642eb87e510d20e2c06487a7075e0904130881b011a224427c81848193175c43485cb114617643f285bf0092224426b806905f6206c347838b09fe0cec1a480d301da02a4147815102ee1832024c0c900910ebe2df85b50bae21a434988910bb21f941d6c7a7010a20cc0cd881b09c61a342e783f308010e2e2eb88690bb21f942e588a30b7e16d41c58693112207bc3d3868d09ba0214419819b1036041c30683f3149107be349889100d20bec40d81e703de20cc1b886f50e622f1425d86e90bfa03c460e438b8bae21a42ec87e50b7e090412f826110360e2c03481e710660dc437a84d501fa293a1d5c0f301e21e521c5c7a707160e9e0428832871716fc2ec87e507131e9c1be8ad283df097c349889100b6006a0aac04310362344069833b06e201a40f7805b112213f40aa80fd11d21354120832b08ba131a1c3c8a3003220cc1c38389068e08fc19d80f70f4d0e264198855044a089c10a829d07120cec19f881b118a010c1b58c7918aa0e6c12e87290f4e0efc3cf82f907150e264198225041a21a41c48348873f01dc1c0438b844a0a7410688690576131c2f8829504820e2c0ec83bf070a0e8c497881a8717090443487030e02097c40d856d0b46016c1fb438981a60a7456980ed0f4e07941a883710ec6131c04a438791460064419826707b230cc3d38c2701a603b40218371044a079440d829d00f50df619d81711035044e1cd811286c71f84100436194a6206a1afc36d056e044a1aec0191065035606a87ce8107020c1c0848d0ad101d6042807486b311444c28b4886af13bc2758796803b1f9400e881a801b00344d8435186e207941e4420b8542082a1a1c67f0b010cde03b817e82cf25ac1a540d580a21e4406a8b33105903561398051068615ec19b83790f22207c0738167081a15f45e880d5100a1bcc2768b7b0e120754092883281ab0354073823f15a6087434288c509522c645c0434389de1e42028c83311c620cc02883ef1059014602888331062006c47e80a90576207c2bd814902ba00a434f82bf0d422e4c3cd86ab02c20e14153c17f054e0e0a19bc8331436012a028c81f00a220ca0acc1630ed103be1a6834701de0cf43c3405f80be03cc0ac433381e603c43b44329874e05840d6417b8aca15840ed809682cf17642ee88230b8e095a012c0df004903e60b380f88107059c041407f82ce01fa004c17b001105fe0bf800882fb05f400441db83b60022191c52d001107660ec800880ef01dc004407980f20022079c0f3001107a60f4800883cb079400440f181e2002203ec07d001105860b0800882bf057c004417382e600220b1c16300110c7634d836086370cec27043198d220d8a093c4df024d) (ReplayFast.packedGroup 6 0x6a6039821f04d605140d4411f823e0a9e60b8278854b286c3d3872f0fc9081e0ff83fd0836081a07ac26b01e90a2e06d8b48850f0f2c1e6883709de1774029841280b7016c018428194a61f92046c69f0c2e294c00b404988020ad41348548800b0234002402d805a01220dac02d036909f601682fa84af095c002426d850e00120d1c1a3000904fe09f8004846f08dc002426b8662001202bc0570009099e1938004825704ac00240b1805a02c212fc2d9000908be1178004827b04f400240b7816e0012066c0cd0009097631d800484a700b43cd424787da0012116c4af000908a6016831a844f1cac002421f8b66001210ac64b000903d607a8004840f178c00241ff8b5e00120fec5df0009003e007800483f70c8400241eb8bca00120f4c31700090766016838e839f0b2400241c98626001201dc03b00090116022800483830c2400241a9889a00120b9c2eb000905be6478004829b00b43aa411f85c20012088c2b90009042e116800481df17ac00240e187d2001206ec02d07c5036e13e8004819f162c00240cb8b1a001204bc595000901ce1b2800480b717b4002403787ca0012017c5ef000900b62bd80048033286c08f401586d60e6c0888302802307640f482c30702025c0848173050100160a6801b003220cc0a68855000a053400a8011039e00140a68015002200b41a187a6805b00dc00a814d115a0a64016802f000a00440f2836d077e19ac03b885702de21a2016c005029a005400881cf002a006c00c8081000a00bc0a6801514ea004200ac01b000a139c02d814d025216741ae802d069e016c00d8689005e001427385cb0032031400a851b0382038454a891300e6147c34283e10d4a2f4c355842d05aa0b341698ad90cba081c2bf826a802b00dc01680150ca2053400284c70fca0dac12d402d805a016c094800509ce1672016c005005e005402d814d005a206a02dc01b0d1200bc00284e70b96016c28d807316c2036c00c81a701da2f140ff84a70d021a940e780dd069e2f4c14586ab0472033c0658394819f033c0b8878a81bb00bc2e5805b039e001400d868909ce146c07686a509560f5c253868103fe2f144e681a700e62d8406d8bd305161aac11c83910f1e042c405405b8036053400c8833029a1e9c01b805b03ca0b0200ac02f000a139c2e5821f0742005419f80dd0695005600284e7003600bc2e58705018a2ba400a83df01dd016e0a687a71036053432880050036131c01b801910660d443f281e5005e172c10f8a0315d2016a04cc0990add061e3b78247125d0536471800480cf0b9c014402585761a1c19e833f0f0e18dc2824005804a00bc03381fb004a006c017806713520064002881f0c12087c31188db067a0722012c3c9000b00940cc801b003200dc0d481fd03d60014019c18704d9001600d8025033200dc34486b1021a0b5c0aa8385091a01dc01986ad029a14cc00241eb83fa019c0d48273042a07ac11f87a4842b00940cc80370d6204dc00d802503321a2401b82990d620fc40aa8385091a1aac35686330a660b6a0fec1a9005e019c30781fb8d3a174c5f084a312ad06a6012819900ce00dc1a187a705820e2c40d413189de1a2412f4067803606a400c80670f9e009401b802f03f6005c48b8029035e02a4074839509de039c13388230be21c4c098804701fa07f412e89f083fb093c1ba83e711a107ee19181a980ce0f2207bc33300f1019e0338025033200dc07b8007002d03de00d8067004a066401b8019005e183c34e850b01b300a410782c302c20e041534067804a066401b802f0452005c14c86b10fca07ec3d384ef01ce0364285821503fa03dc434807700cd036607381a901b2224443484f9090e17c43a6856a842b2154300844505a221a42e883d9146e12a410a8227092a125c2aa42298fca006c01785cb070d088611087a681b313bc4e3402591fa03643d38343004a005c3f2825301b2056e3d3802785660882012c0d90f4e00bc07084ef1622172c152840504a600dc3f2815b0452080c6218027042a009440d42a581b21e9c017826710d1036647e80d8838718cc1a040d981b200bc12981f3006e03b450182c1103503661528253005e00dc06c81c3002e1ac419542a5854a094a158c371053a0b1c1c2838107fe24ba152c3cf02ad0a3e53c85930195094e00d8019043723f4419415b8c22180c3278685067a0cfc54e89b30a26056a0bec33d067e28e416a8c0482b3207c5e9850482ab0e0416b40f787020b9c1e24079830605f403c81588043042432283a518960e0a008c7e502aa006c00c84e7002e00bc07b88330f4e039c0108081002216e41c340f781ee20ca0aac0370036006448b8017005e055412986010436099c3d34253805e1744129421b805e0c0410689cd006e20cc1b881e5077e0e7c13c415582aa0cec56987a682ab006c00c83c906e200bc43480690be20f9c0aa418b85ca062a0e8c4ef03a1042e08587cc806f00bc3098036828b17d45468692804303840e0851b09ce0082028c0fd15c21cf201bc02f126e014401b802f08521e9a028c02f126e051400d8019106600dc10d88ad005e0d8c02887e4844b0d843f2421b8086055a0a2cc39006d047e42a82f90f4d044663a81ee806f0eac0178037044a027611f87a6806f006c00c82a5006e20cc456802f06c6)))) (q (q (ReplayFast.packedGroup 6 0x46a012c0090186026200ac0090022101400a88550f4e009c3f285c700ae22b4032821709de039c4d78685067a0cfc0b3833916320092032c015006f00441db828b04022d2423f803708ad015e01387e5008a085c04e402780121e9c3458199004e22b42df857d1036006c1b586390d560e141df82ef0cba18041138b48802b004400a811b042e08fc0f140158022005408d802105660192022c0ef00f5005608d8b91002e194404d4011801200440f28057002a011402187e50b8e085c15b84c70b4d011602b801510360a040088057002a0dc4022801b001222b400881e5098e277c51c404583ca011202bc0090022139c09483a900ae02dc04588550fca206c00e85c704962a1464581030322028406488ad018618d41cb874f0e221c5c0808783038903263198073053203bc339846b175e006a05bc01105e2131c1b681e505320efc1d8866a81170794087405586da0794463839b08060efc08c855a808b0024077837100d2114c197829a804b2ec406e40118022101402a808711c621543d387e5004a011445640258012171c012408787360dac63a81ef058a11b426340558022088400ac4e7010d0046004808b073600540cb885505161f9400885c71162011402a88ac8117022c42a87a7103602bc3f2803b003502be0288b48811714641d480d911ca004202ac4c70c720c6459e865e80a309ac01780db015d0026004801a80431f440ae40098012008405b80fb00360084004805100aa17a404580c9115a05dc07140c986da044a02ac0e300aa0122032cb91002d015635881dc80a30084004836d0252238c028894680932e44015c85102b9009619c82170369008600d8075004a086c0128049001200840b888fd10aa1e9c43487e506ae03b42ee8053073615645a18b7b026603f432283690302090445680650506087410882f70ef900860128049001223f43d384ef01da066c3f2885503fe01d4344834f0ab22d0c03d88ad0192008412082690a9217d415a889107e6124c02a890d08d214f458c83d717a61aac282842d0c020bdc5948096804307fc0fe859900421522012c04900ea0024012883302920e5440f80e702ba033c411802b0f9e0de42ee805302be269401480fd05de0d9a015c26104ba087c072826b03b603a416f802b0629033e0048075072a039c34484ef0082207c1a780cf0f9e0de412b85d916ce1c2408f81d302b204c619a86050ead047e277868900821aac356863d083a064c09840cf80120e5434484ef04c2097410a81fd0c660fcc0e386ab14920e14109402580920024012839b02e20d5c06787a710d21f9407385dd00a6055c09940cf833201d40b080d8804b01240048173023e066c3f282170f4e039c277885503fe01d41a78acf02ce0d2c1eb844109361a0c067860102de09b40a280c911220ce402a8024819f07fc067417383fe066403a898501b22e440b084d109de1e943588487033d05862ce815c80930024007804902c205c41524161801e0124004839b02e2238c3d388690fca039c2ee8053134a055e07e836904820194141820d042e0bbc14583b88093012400440e181c208dc04b404983fe238c0d5889107fa0114024411f851607ac5a440f9807203e2004c00911fa055a030c0610161020e039811e805b0dc4358832f03460d5411680828013006c016800901f5057e0d780a908fa0e52004c02d00120894095c0d7067623ac0e54009801206641d4812b01b2206a095c009023606642be87a7040203c208dc199021f0ea406c41018486084413f405989f6150c08d8059021d03fe358839881f7000406a409b83ea026a078c3b701e6060c07887950542097a06cc98501b101ee3588487053201cc33c403d900a207c07f402d803600b4004807b01f602a401e8001100a207c41980ff8676128201ec1fb007a20cc0a480e481f701ec07ac3950afa093a072c02903ee05840bf8c17055e099a03dc009005a039407a829100622e4440d837d1196080403d40f7873a063207ac009005a039415d8389172207d40eb40e583320ea414e82a700520a2a06bc80702b900b6016801a81372b4c3c984a0805b002401680011066052415d809b0152077c19280f68137101410f8075072a093c119881f0676128404d8829048e06a407a402d81ae180420282730d3e00b204dc4d70926041c2a081d1149214f41c883f9039a1c84072809b0639035e004840501ae09cc1688031172200b206bc199075209cc14e8029005903160af81ac815f00dc04b409987522614173802902560042004c0090035021e28c8b6102b900ee273833b0d12039c07f80af11a227d4108827d07221dca004c009001f079c3924009801e0024471881b18720cec0f28185043e0dc401184c7036606fc1e1402386e2114c1c28381125e090446e400f91c60882004c0d704b2008c10382a7032e215440d87e509ce00241d9851b034e084408081c5010e061a004c869054e1f942ee84e710aa1a240f28009098e22b406280bb031e2d2421c800f167a03ec3bb85f90161003e1c28099070100260078299007605cc08f807d041a08bc468843501a60022011c02301af1804510828a80470c3410382a7032e1e9c42a881b10d21f9407380530bba27d406b8022854f09ac14e82a704cd081e07a820684b3238c12c403b801e00ea0a2c1ff0289) (q (ReplayFast.packedGroup 6 0xbc004800510d2206c1b585da805f002400281070b8221a2008c02117220042010c0110016005c0108009002a0014256885b0d160acc01787a710d2206c08385c507ea0cec1a289f8805f035c013c0090d160cec0eb40118012001400584ad10b61a2c1d480110c7216fc42e80270fca1f543c586ab07ea2f6c2e082cf071a169408381050aea0b5412880ab0dfe185436f40278012001400584ad10b6004434585bf0c72009c3d3886907ea170451c85a501fa041c1c2824104de206a013c00900160044002868b002a16fc31c885d15ea14ec0138bd7085e1d5c37d8023040600243c7880b01be10ec167402380121a2c114824d055900460048015000a002c256885b002e008c01880110faa1f44350869f05ea1454294814c802300541598a790455002e00a800b0ca200440f9802f0fb602d4023808d112100be0178b9103e61f9402183711036234c07b80d30411011e13582b0805f00240f98047005e1f92023c65103e600141d4803b0052083c02c82c280770024017c165058d0046004800b0b7e18e43458015005e00445c887a701be0d2446986831472098c11c885d069a088c1444011800a00242df863906ae2e443d380e7002228ec1888a390a0e065429f852b0db61d0a017c02f007623f43f2403b805e0054005800501da0d5c47e88690f4e080c40d81b10076002431c831114722c4c1c88116807706f4027402f802a002c1d48199005e03643f2402f8012066401387a701ce28e41c283030479009e14e801983320ea4014400b802a005c358800b003200bc013402d80b600b2017c4fb03e6005c358800505221f944c2812b0ad60db408e848d00dd009e42088910fb6016c197803a8033002c00b802f00321f943e8878b0d42037c28a8529004d006600a82b311fa0062017c00b002a005c017802180421f92017c005005e13ac197805b0d62167401d87a70566022a01dc0090d161a8434f8c0b088a1804338863306221aac283819502e900be12a88688017005400b83a90532002c0f9802f00522242017c00903e6005c358868b09f6055404881f0801700141ab80090046005c00a8005005e217c00587da8063002400b800510d21f94005c5c5001500be0048023002a005c01785c5001604943f2400b80120a6403986b100b607240e7826b0ce2068c1eb846b091a105c0238111052e0dac2d582e904e20a34005807e805f1ac400287970faa037c0e788d3091a08ec4054023802e0a6400a86b1033200dc1d6839b01fd00663d38b471035005600d80090d22001400a80190c7216fc42e8023027621a40bb80491035008e00480190c7219442638015004601b401788c7003900be002802f06a1008e00a83a91436079406c4019802a006447188ad004630e402a402380121a4400288e310d2171445688550252139c1d4881b18720794011801d0fca190431f821704962a14044848507260782011c05b004500660048015000a00641b688e310d21ed446388908033002427380190062215440d801d0fca2a1432083930076069c04f403b8012206c094869107520794044850b01e100c61d48a1b130a07940334019801200141b8803100b60cbc13581c900e60a5460b82a8802b002400280190c7216fc00a805f0276054c4b180c70f4d005600480150032194426384e70d2218e42df885d04ee0d3c01d808308e6258c0cb865f0f4e1f9418582f701ce014c068824516f6269436482ab07b62c1c4298060807700141b5802f04b5006600a803b11c61e9c0268019010d00ee00a8005006e0a9404181970f4e22b43f280e709da26940d780fd00120a641cd83b7078a0b8c0a383b4802b00242738005075200ec31c85bf002a020c239865f012a026c06180988137065c40d409980121a4405d8307061d025627380a70146252438987a68077139c2ce803b02ba30e43d3808b83ea2b4a01dc037032e206c273859d0f4e00ec3f24037800a00c41978036810700140cb886880f700240bc868105d9019611780ca80bf21a43cb883701d5012600486910c7209dc23989630cbe18643038305078e28e201bc26b0062016c041402f9436053a00ac0090b7e18e45c8815310d2206c4b1833b0525004621e8234800b006c004802f006e005400880ed009222b431c80050fca007455c812c800b010c0024049801200bc01b80150092069407786b1090e13e43dc855b02de19e2017c01b0012004401b87a701be1a2c42a8015080a0ea4277802f115a18e42df805f0fca15640618b43169210e451c8af50a0a01940e9853b016210b42fd823880cb00242df84ef0d1628e457a81d316121be4589405f8012004401b85bf0c721a2c42a8273015e052c53c8ad302fa303a022c189015500be01b87a7002a0114017804d817a1f92017c01502b50016004801503e613fc008802f06e201a404a800501f1012600a84ff002201340778a5f0a6100e63cf83bb06f500de47e8010804f29540dc8348802b30e4008c01b0012004400a8027006e215401c87e50b8e012445682ff018618e440d82cb11221c9c0b5865d0492030430c8607157e2bd2024c0090022005402684870d6203bc1ac866f0c66068400e40398012009c3458011002a13fc0cc8043005e0dc4034881b00be00e419d86cb02160332013c011002a009c0ce804880af0bfc0b140278022) (ReplayFast.packedGroup 5 0x864014827b021203a2003c0050006194447e8011002a012c0034015800604e2008c003103e03aa005c00301e9001e10c801e800b0e9c001c01b001200541d480070b8e000c002800b0c72030c00882ff042e1c9c142865f0492029451c842d032a2bd2008c009001618e4139812d0039002e00588ad0012085c2e38a5310360e6c0a189d706bd002e45682990d6207cc005812d1035002e0048a7f150900160048003000e005400280570012001431c85c70d16217404781f3021d00160028217068e00ac47e86b103ba07d2002c0090b8e1a2c002800b0d3e30ec350801110ce214415e825303b21d1435586a907ea065429f40118d3e18040f9800905321ac434582d702aa0e1424689ef0d55002e00481f30d160ea4019800907521ac414c800b075a07d452c80808007001c00a80030022002400287a709de171c345803f10d20064448801701be269407e8af9099d006600480530c7221741fa823100f62f2c1c683fb10f5005e00483a90f4e0014434805309de171c31c868b0d562bd409a80e70e262c4c3a3874b08be1bdc32f847503a9004600a87a700221564004801500221e9c002886900a609cc2e388ad0d6204340b583bd06ed0046002886904e622b43588299002206641d680ff074619ac2468077017e070403840118f4e1ac413980df09da06bc09b80fe8007001c002801100062e44047801680070014003801102ba00240028003095a216c00380110b8e1a2c00b869f0d4230ec222814d03b2094c17a85fb0d561aa43cb8239057a14f425a82dd0d91005e00a811a80171ac414c80170759000e0028007002200540018b91011e046a001c005000e00440ae800b002a000c44788fd03320064151820f058604bc2a18328802f01cc3588385074619ac355848d0385000e14c80730d620e6c19682d7075a000c01c4011850e1e4a005c00704e600541bb800b02da009440c400b8d620a64196400780121a2c00a80050016004400b86390b7e001c010801709ae002402185bf0d160014004863910d2206c1fa85c114720d4c2d24007802a002c00880171722001a00bc009000e1a2c00b80270fca016c197804306e200b41aa881b03ea0e141a3820d15420a52013c009002e1ac400381f3000a00bc2f087d509be0fd4350850b0d3e180401387cd06da049c29985650ace11ac246855d081e19ac18f866d07ae0d7c1028096805f1ac402d832f06e20d541c280090d161a7c3008aae800f07cc00380090b7e18e43458005007600863ea84df07ea28e42e085a506a61f341b685da800f00dc3f2801703e6001a008c00b004200443f28009000a12b442d86390f4e))) (q (q (ReplayFast.packedGroup 4 0x3bc0704011800a000c0068149100a29e40548078801f0014001800909f613fc3e78805104620a419d8caa801b000c1d7400b80120014001816900e6016c13582190392002c00683d3016619cc00d800f00d213fc05c813f034a0d6c0a884c3000205242b1400f8012305c0c5828c801b0014004826b00ba00d415482968017000c007400780061c92002c01b0006001c1ca88fd0009001e001800b000e0e54001816917220012005c0030012001c1198169072a13bc5b385bf0c7201d440f869101ce01040058085018604c4282400b8012000c1358273072a001c0b4863900ea261435a83110a66002c2be824f03d20034028807d062a09e4074817b03ee140c09183288017002427780e70d2218e435581d30b7e2e3c0058b8b04ca10b2005c00909ea024c34886390b7e2174188853905e6011430287670dfa008a003c00300120e5403a84ef103e039c0038833029223f40ae8011010a171c00581ed034a24341eb801503f213b41fa82fd002d0056039848701de0384212806b086602b419b400b8012000c03a8395000e20cc47e881f02ba039c2778011010a171c1bc800b0e12005c00a81f8802f000c004881f02ba23f407384ed16f6057c3ba802904920f0200ac003001201cc07780e100ca1da409086488023000c039883304d6) (ReplayFast.packedGroup 3 0x20cc0008169000e005c08a800b0029005e0018169007a000c0028273043200a414780a8802b00141b78219022200a403185e68003079c00180011066005c3e7800b0012171c002800311fa005419940178006001400b8833000205a409e88fd0665005e000800f800606ea000c1e7000606dc000400b8006077a000c1e7000600240b48001001600340a488330f9e171c0078769002b0024001822f103e1a2c350869f0a2209d412985a10482082a007c005000600544118125015203ca005c00500b608640e4836f027a05041e940018016006c00680010006002400283730f9e20140078a79191602a454f401580e6)) (q (ReplayFast.packedGroup 2 0x6c0018007000220cc0a482730ca21ad40018005001218e42df828f015200a41778af5053e197a000c1e7000600044198015001a003c0058005022a006c0048003000a207c0b4868b0d3e1a8447e8b930152094c01486ab0d520afc1c285330189003e0018833001600540008013001e004200ac003000a) (ReplayFast.packedGroup 0 0xf3800301aa000c40f883302ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477828 : (runProg 6 (evenMask 217) (s2477828,get4 s2477828 0) p2477828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h26 h28 h30 h42 h58 h60 h64 h90 h93 h94 h106 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u93 Z3138 93) 121) 125)
  have u127 := (R u125 (R u121 (R u93 Z3144 93) 121) 125)
  have u117 := (R u125 (R u121 (R u93 Z3149 93) 121) 125)
  have u109 := (R u125 (R u121 (R u93 Z3150 93) 121) 125)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2477828 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4015 u126 126),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z827 1),Z1814,Z2753⟩,⟨⟨(R Z296 u69 69),(R Z4128 u126 126),(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z994 u28 28) u148 148),Z2049,(R u57 Z2926 57)⟩,⟨Z496,Z1196,(R (R Z2270 u106 106) u124 124),Z3501⟩,⟨(R Z703 u94 94),(R u125 (R u93 Z1493 93) 125),(R (R Z2562 u58 58) u178 178),Z3930⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4066,(R u1 Z39 1),(R u1 Z39 1)⟩,Z880,Z1865,Z2773⟩,⟨⟨(R u7 Z339 7),Z4154,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u93 Z1051 93),(R u42 Z2130 42),(R (R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64) u190 190)⟩,⟨Z535,Z1219,Z2345,Z3644⟩,⟨(R u71 Z742 71),Z1584,(R Z2616 u179 179),Z3954⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4087,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z917,(R u37 Z1910 37),Z2824⟩,⟨Z387,Z1125,Z2203,Z3321⟩,⟨Z579,(R u57 Z1250 57),Z2408,Z3745⟩,⟨Z771,(R Z1654 u94 94),Z2653,Z3974⟩⟩,⟨⟨⟨Z183,Z4107,Z183,Z183⟩,Z952,(R u37 (R u7 Z1974 7) 37),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u42 Z453 42),(R u71 Z1167 71),Z2232,Z3390⟩,⟨(R u93 Z628 93),(R Z1388 u89 89),Z2482,Z3854⟩,⟨Z794,(R u42 Z1732 42),Z2676,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4037,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z849 65),Z1822,Z2758⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4140,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z999,Z2055,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z509,Z1200,(R (R Z2299 u61 61) u173 173),Z3525⟩,⟨(R u7 Z713 7),Z1559,Z2586,Z3939⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4071,(R Z61 u130 130),(R Z61 u130 130)⟩,Z887,Z1869,Z2791⟩,⟨⟨(R u7 Z343 7),(R Z4160 u126 126),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1089,(R (R (R u42 Z2141 42) u58 58) u170 170),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨Z546,Z1223,Z2349,Z3651⟩,⟨(R u71 Z749 71),Z1606,Z2630,(R Z3959 u127 127)⟩⟩,⟨⟨⟨Z155,Z4091,Z155,Z155⟩,Z924,(R u101 Z1934 101),Z2839⟩,⟨(R u1 Z401 1),Z1129,(R (R Z2219 u105 105) u123 123),Z3325⟩,⟨Z588,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R Z2434 u109 109) u127 127),Z3756⟩,⟨Z775,(R Z1658 u94 94),Z2657,(R Z3979 u127 127)⟩⟩,⟨⟨⟨Z187,(R Z4112 u126 126),Z187,Z187⟩,Z961,(R u101 (R u71 Z2000 71) 101),Z2901⟩,⟨(R u26 Z457 26),(R u71 Z1174 71),(R u42 Z2236 42),Z3428⟩,⟨Z653,(R (R Z1393 u89 89) u123 123),Z2486,Z3898⟩,⟨Z798,Z1754,Z2683,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4042,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u26 Z866 26),(R Z1841 u164 164),Z2765⟩,⟨⟨(R u71 Z330 71),(R Z4145 u126 126),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1008,Z2061,(R u57 Z3010 57)⟩,⟨(R Z519 u3 3),Z1205,(R u42 Z2335 42),Z3608⟩,⟨(R u7 Z722 7),Z1571,(R (R Z2591 u113 113) u122 122),Z3945⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4075,(R u65 Z65 65),(R u65 Z65 65)⟩,Z902,(R u37 (R Z1888 u5 5) 37),(R (R Z2800 u117 117) u126 126)⟩,⟨⟨(R u71 Z363 71),(R (R Z4167 u126 126) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1106,Z2183,Z3310⟩,⟨(R (R Z569 u28 28) u140 140),Z1227,(R (R (R Z2380 u106 106) u109 109) u126 126),Z3666⟩,⟨Z759,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2644 u113 113) u123 123),Z3965⟩⟩,⟨⟨⟨Z160,Z4095,Z160,Z160⟩,(R Z938 u3 3),(R u101 Z1939 101),Z2859⟩,⟨(R (R Z436 u89 89) u105 105),(R u7 Z1141 7),Z2223,Z3351⟩,⟨Z594,Z1353,(R (R Z2456 u64 64) u176 176),Z3810⟩,⟨Z779,(R u37 (R u1 Z1678 1) 37),(R u60 Z2661 60),Z3985⟩⟩,⟨⟨⟨Z191,Z4118,Z191,Z191⟩,Z969,Z2025,Z2907⟩,⟨Z467,Z1183,(R u60 Z2240 60),Z3469⟩,⟨Z679,Z1437,(R u57 Z2497 57),Z3910⟩,⟨Z802,(R Z1763 u106 106),Z2692,Z4005⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4046,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z876,Z1847,Z2769⟩,⟨⟨Z334,Z4149,Z334,Z334⟩,Z1020,(R u57 Z2076 57),(R u57 Z3014 57)⟩,⟨Z525,Z1212,(R u42 Z2341 42),Z3613⟩,⟨(R u71 Z733 71),(R Z1579 u29 29),Z2601,Z3949⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4080,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z912 u90 90),Z1905,Z2811⟩,⟨(R u71 Z368 71),Z1118,(R Z2193 u171 171),Z3317⟩,⟨Z575,Z1233,Z2392,Z3691⟩,⟨Z765,Z1642,(R u60 Z2649 60),Z3969⟩⟩,⟨⟨⟨Z178,(R Z4101 u127 127),Z178,Z178⟩,Z945,Z1958,Z2875⟩,⟨(R u26 Z446 26),(R u7 Z1149 7),(R u42 Z2227 42),Z3384⟩,⟨Z598,(R (R Z1364 u28 28) u155 155),Z2469,Z3821⟩,⟨Z787,(R u42 Z1726 42),(R u60 Z2665 60),Z3989⟩⟩,⟨⟨⟨Z290,Z4122,Z290,Z290⟩,Z976,Z2033,Z2911⟩,⟨(R (R Z491 u90 90) u106 106),Z1191,Z2254,Z3488⟩,⟨Z687,(R (R Z1446 u90 90) u124 124),Z2511,Z3920⟩,⟨Z811,(R Z1788 u3 3),(R u37 Z2703 37),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4016 u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z833 u145 145),Z1817,Z2754⟩,⟨⟨(R Z298 u69 69),(R Z4129 u126 126),(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z995 u28 28) u148 148),Z2051,(R u57 Z2927 57)⟩,⟨Z499,Z1197,(R (R Z2273 u106 106) u124 124),Z3503⟩,⟨(R Z704 u94 94),(R (R u93 (R Z1494 u89 89) 93) u94 94),(R (R Z2563 u58 58) u178 178),Z3932⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4067,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u26 Z881 26),Z1866,Z2776⟩,⟨⟨(R u7 Z340 7),(R Z4156 u126 126),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u93 Z1054 93),(R u42 Z2135 42),(R (R (R (R Z3183 u30 30) u58 58) u61 61) u190 190)⟩,⟨Z538,Z1220,(R u42 Z2346 42),Z3645⟩,⟨(R u71 Z745 71),Z1585,(R Z2618 u179 179),Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4088,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z919,(R u37 Z1911 37),Z2829⟩,⟨(R u1 Z389 1),(R Z1126 u94 94),Z2214,Z3322⟩,⟨Z581,(R u57 Z1251 57),Z2415,Z3752⟩,⟨Z772,(R Z1655 u94 94),Z2654,Z3975⟩⟩,⟨⟨⟨Z184,Z4108,Z184,Z184⟩,Z954,(R u101 (R u71 Z1988 71) 101),Z2890⟩,⟨(R u26 Z454 26),(R u71 Z1169 71),(R u60 Z2233 60),Z3424⟩,⟨(R u93 Z631 93),(R (R Z1389 u89 89) u123 123),Z2483,Z3866⟩,⟨Z795,Z1735,Z2677,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4038,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z859 u89 89) u113 113),Z1825,Z2760⟩,⟨⟨(R u71 Z320 71),Z4141,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1001,Z2056,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z512,Z1201,Z2329,Z3545⟩,⟨(R u7 Z714 7),Z1560,(R (R Z2588 u113 113) u122 122),Z3940⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4072,(R u65 Z62 65),(R u65 Z62 65)⟩,Z891,Z1870,Z2792⟩,⟨⟨(R u7 Z344 7),(R Z4161 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1097 u30 30) u150 150),(R (R (R u42 Z2143 42) u58 58) u170 170),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨Z547,Z1224,Z2353,Z3661⟩,⟨(R u71 Z751 71),Z1614,(R (R Z2641 u113 113) u123 123),Z3960⟩⟩,⟨⟨⟨Z157,Z4092,Z157,Z157⟩,Z926,(R u101 Z1936 101),(R (R Z2853 u117 117) u127 127)⟩,⟨(R u65 Z415 65),(R u7 Z1135 7),(R (R Z2220 u105 105) u123 123),Z3326⟩,⟨Z591,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2435,Z3757⟩,⟨Z776,(R u37 (R u1 Z1666 1) 37),(R u60 Z2658 60),Z3980⟩⟩,⟨⟨⟨Z188,(R Z4113 u127 127),Z188,Z188⟩,Z964,Z2011,Z2903⟩,⟨(R u42 Z458 42),(R u71 Z1175 71),(R u60 (R u42 Z2237 42) 60),Z3430⟩,⟨Z665,Z1425,Z2487,Z3900⟩,⟨Z799,Z1757,Z2685,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4043,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u26 Z869 26),(R Z1842 u164 164),Z2766⟩,⟨⟨(R u71 Z331 71),(R Z4146 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1017,(R u57 (R u42 Z2067 42) 57),(R u57 Z3011 57)⟩,⟨Z520,Z1206,(R u42 Z2336 42),Z3610⟩,⟨(R u7 Z723 7),Z1572,(R (R Z2592 u113 113) u122 122),Z3946⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4077 u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,Z903,(R u101 Z1889 101),Z2806⟩,⟨(R u71 Z364 71),Z1108,Z2185,(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,⟨(R (R Z570 u28 28) u140 140),Z1228,Z2382,Z3668⟩,⟨Z761,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2646 u113 113) u123 123),Z3966⟩⟩,⟨⟨⟨Z161,Z4096,Z161,Z161⟩,(R Z940 u3 3),(R u101 Z1940 101),Z2860⟩,⟨Z440,(R u7 Z1143 7),(R u42 Z2224 42),Z3352⟩,⟨Z595,Z1358,(R (R Z2458 u64 64) u176 176),Z3813⟩,⟨Z780,(R u101 (R u65 Z1692 65) 101),(R u60 Z2662 60),Z3986⟩⟩,⟨⟨⟨Z247,Z4119,Z247,Z247⟩,Z970,Z2028,Z2908⟩,⟨Z477,Z1184,Z2241,Z3471⟩,⟨Z680,(R (R Z1442 u90 90) u124 124),(R u57 Z2499 57),Z3913⟩,⟨Z803,Z1765,(R Z2694 u124 124),Z4006⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4048 u126 126),Z35,Z35⟩,Z877,Z1854,Z2770⟩,⟨⟨(R u7 Z336 7),(R Z4151 u126 126),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1021,(R u42 Z2122 42),(R u57 Z3015 57)⟩,⟨Z526,Z1213,(R u42 Z2342 42),Z3632⟩,⟨(R u71 Z736 71),(R u93 Z1580 93),Z2606,Z3950⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4082,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z914 u90 90),(R u37 Z1906 37),Z2813⟩,⟨(R u71 Z369 71),Z1121,(R Z2194 u171 171),Z3318⟩,⟨Z576,(R u57 (R u26 Z1239 26) 57),Z2394,Z3696⟩,⟨Z768,Z1649,Z2650,Z3970⟩⟩,⟨⟨⟨Z179,(R Z4102 u127 127),Z179,Z179⟩,Z947,(R u37 (R u7 Z1962 7) 37),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u42 Z447 42),(R u71 Z1161 71),Z2228,Z3385⟩,⟨(R (R Z620 u5 5) u29 29),(R (R Z1365 u28 28) u155 155),Z2473,Z3822⟩,⟨Z788,(R u42 Z1727 42),Z2666,Z3991⟩⟩,⟨⟨⟨Z291,Z4123,Z291,Z291⟩,Z982,Z2034,(R u57 Z2920 57)⟩,⟨(R (R Z492 u90 90) u106 106),Z1193,Z2256,Z3491⟩,⟨(R Z699 u94 94),(R u93 Z1487 93),Z2541,Z3924⟩,⟨(R u1 Z814 1),(R Z1791 u3 3),(R u37 Z2706 37),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4035,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u65 Z840 65),Z1818,Z2755⟩,⟨⟨(R u7 Z304 7),(R Z4130 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z996 u28 28) u148 148),Z2052,(R u57 Z2928 57)⟩,⟨Z500,Z1198,(R (R Z2275 u106 106) u124 124),Z3505⟩,⟨Z705,Z1553,(R (R Z2565 u58 58) u178 178),(R Z3936 u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4068,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u26 Z882 26),Z1867,Z2777⟩,⟨⟨(R u7 Z341 7),(R Z4157 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1072 u69 69) u117 117),(R (R (R u42 Z2138 42) u58 58) u170 170),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z540,Z1221,(R u42 Z2347 42),Z3647⟩,⟨(R u71 Z746 71),(R u93 Z1590 93),(R Z2619 u179 179),Z3956⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4089,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z921,(R u37 Z1913 37),Z2830⟩,⟨(R u1 Z392 1),(R Z1127 u94 94),(R (R Z2217 u105 105) u123 123),Z3323⟩,⟨Z586,(R u26 Z1296 26),(R (R Z2429 u109 109) u127 127),Z3753⟩,⟨Z773,(R Z1656 u94 94),(R u60 Z2655 60),Z3976⟩⟩,⟨⟨⟨Z185,Z4109,Z185,Z185⟩,Z956,(R u101 (R u71 Z1997 71) 101),Z2899⟩,⟨(R u42 Z455 42),(R u71 Z1171 71),(R u42 Z2234 42),Z3425⟩,⟨(R (R Z647 u69 69) u109 109),(R (R Z1390 u89 89) u123 123),Z2484,Z3868⟩,⟨Z796,Z1750,Z2679,(R Z3997 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4039,(R u65 Z23 65),(R u65 Z23 65)⟩,Z864,Z1831,Z2762⟩,⟨⟨(R u71 Z321 71),Z4142,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1002,Z2057,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z514 u3 3),Z1202,(R u42 Z2330 42),Z3548⟩,⟨(R u7 Z716 7),Z1562,(R (R Z2589 u113 113) u122 122),Z3941⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4073,(R u65 Z63 65),(R u65 Z63 65)⟩,Z894,(R u37 Z1875 37),Z2795⟩,⟨⟨(R u71 Z361 71),(R Z4163 u126 126),(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1102 u30 30) u150 150),Z2170,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨Z548,Z1225,Z2370,Z3663⟩,⟨Z754,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2642 u113 113) u123 123),Z3961⟩⟩,⟨⟨⟨Z158,Z4093,Z158,Z158⟩,Z932,(R u101 Z1937 101),(R (R Z2856 u117 117) u127 127)⟩,⟨(R u65 Z418 65),(R u7 Z1137 7),(R Z2221 u123 123),Z3327⟩,⟨Z592,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2439,Z3769⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),Z2659,Z3982⟩⟩,⟨⟨⟨Z189,Z4116,Z189,Z189⟩,Z966,Z2022,Z2904⟩,⟨(R u42 (R u26 Z459 26) 42),Z1177,(R u42 Z2238 42),Z3443⟩,⟨(R (R Z673 u30 30) u142 142),Z1426,(R u57 Z2490 57),Z3902⟩,⟨Z800,(R Z1760 u106 106),Z2686,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4044,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u26 Z873 26),(R Z1843 u164 164),Z2767⟩,⟨⟨(R u71 Z332 71),Z4147,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1018,(R u57 (R u42 Z2070 42) 57),(R u57 Z3012 57)⟩,⟨Z522,Z1209,Z2339,Z3611⟩,⟨(R u7 Z725 7),(R Z1574 u29 29),(R Z2593 u122 122),Z3947⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4078 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,Z906,(R u101 Z1890 101),Z2807⟩,⟨(R u71 Z365 71),Z1112,Z2188,(R (R (R Z3312 u124 124) u126 126) u127 127)⟩,⟨(R (R Z571 u28 28) u140 140),Z1229,Z2385,Z3670⟩,⟨Z762,Z1639,Z2647,Z3967⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z4099 u126 126),(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z943 u3 3),(R u101 Z1941 101),Z2862⟩,⟨(R u26 Z443 26),(R u7 Z1146 7),(R u42 Z2225 42),Z3359⟩,⟨Z596,(R (R Z1362 u28 28) u155 155),(R (R Z2460 u64 64) u176 176),Z3816⟩,⟨Z782,(R u101 (R u65 Z1698 65) 101),Z2663,Z3987⟩⟩,⟨⟨⟨Z284,Z4120,Z284,Z284⟩,Z971,Z2030,Z2909⟩,⟨(R (R Z489 u90 90) u106 106),Z1187,(R u60 Z2242 60),Z3472⟩,⟨Z682,(R (R Z1443 u90 90) u124 124),(R u57 Z2503 57),Z3916⟩,⟨Z804,Z1773,(R Z2695 u124 124),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4049 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u26 Z878 26),Z1858,Z2771⟩,⟨⟨(R u7 Z337 7),(R Z4152 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1022,(R u42 Z2124 42),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z529,Z1215,Z2343,Z3635⟩,⟨(R u71 Z739 71),(R u93 Z1581 93),Z2607,Z3952⟩⟩,⟨⟨⟨Z87,Z4083,Z87,Z87⟩,(R Z915 u90 90),(R u37 Z1907 37),Z2815⟩,⟨(R u71 Z370 71),(R Z1123 u94 94),(R Z2195 u171 171),Z3319⟩,⟨Z577,(R u57 (R u26 Z1244 26) 57),Z2401,Z3742⟩,⟨Z769,Z1650,Z2651,Z3972⟩⟩,⟨⟨⟨Z181,Z4104,Z181,Z181⟩,Z948,(R u37 (R u7 Z1971 7) 37),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u42 (R u26 Z450 26) 42),(R u71 Z1163 71),(R u60 Z2229 60),Z3386⟩,⟨(R (R Z625 u5 5) u29 29),(R (R Z1366 u28 28) u155 155),Z2479,Z3823⟩,⟨Z790,Z1728,(R u60 Z2667 60),Z3992⟩⟩,⟨⟨⟨Z293,Z4124,Z293,Z293⟩,(R (R Z991 u28 28) u148 148),Z2035,(R u57 Z2921 57)⟩,⟨Z493,Z1194,Z2258,Z3496⟩,⟨(R Z701 u94 94),(R u125 (R u93 Z1488 93) 125),Z2551,Z3926⟩,⟨(R u1 Z821 1),Z1799,(R u37 Z2710 37),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4036,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z843 65),Z1819,Z2757⟩,⟨⟨(R u7 Z305 7),(R Z4131 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,Z997,Z2054,(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185)⟩,⟨Z503,Z1199,(R u37 Z2278 37),Z3506⟩,⟨(R u7 Z710 7),Z1558,(R (R Z2567 u58 58) u178 178),(R Z3938 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4069,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u26 Z884 26),Z1868,Z2778⟩,⟨⟨(R u7 Z342 7),Z4158,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1076,(R (R (R u42 Z2140 42) u58 58) u170 170),Z3231⟩,⟨Z541,Z1222,(R u42 Z2348 42),Z3649⟩,⟨(R u71 Z748 71),(R u93 Z1591 93),(R Z2620 u179 179),(R Z3958 u126 126)⟩⟩,⟨⟨⟨Z141,Z4090,Z141,Z141⟩,Z922,(R u101 Z1933 101),Z2832⟩,⟨(R u1 Z396 1),(R Z1128 u94 94),(R Z2218 u105 105),Z3324⟩,⟨Z587,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R Z2432 u109 109) u127 127),Z3754⟩,⟨Z774,Z1657,(R u60 Z2656 60),(R Z3978 u126 126)⟩⟩,⟨⟨⟨Z186,Z4110,Z186,Z186⟩,Z958,(R u101 (R u71 Z1999 71) 101),Z2900⟩,⟨(R u42 (R u26 Z456 26) 42),(R u71 Z1172 71),(R u60 (R u42 Z2235 42) 60),Z3427⟩,⟨Z652,(R (R Z1391 u89 89) u123 123),Z2485,Z3896⟩,⟨Z797,Z1751,Z2680,(R Z3998 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4040,(R u65 Z25 65),(R u65 Z25 65)⟩,Z865,(R Z1839 u164 164),Z2764⟩,⟨⟨(R u71 Z322 71),Z4143,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1004,Z2060,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z515 u3 3),Z1203,Z2332,Z3550⟩,⟨(R u7 Z720 7),Z1563,(R Z2590 u113 113),Z3943⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4074,(R u65 Z64 65),(R u65 Z64 65)⟩,Z897,(R u37 Z1885 37),Z2798⟩,⟨⟨(R u71 Z362 71),(R Z4164 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1105,Z2175,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨(R Z568 u140 140),Z1226,(R (R (R Z2376 u106 106) u109 109) u126 126),Z3665⟩,⟨Z758,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2643 u113 113),Z3963⟩⟩,⟨⟨⟨Z159,Z4094,Z159,Z159⟩,Z935,(R u101 Z1938 101),(R (R Z2858 u117 117) u127 127)⟩,⟨(R u65 Z424 65),(R u7 Z1139 7),(R (R Z2222 u105 105) u123 123),Z3328⟩,⟨Z593,Z1341,Z2444,Z3774⟩,⟨Z778,(R u37 (R u1 Z1677 1) 37),Z2660,Z3984⟩⟩,⟨⟨⟨Z190,Z4117,Z190,Z190⟩,Z968,Z2023,Z2906⟩,⟨(R u42 (R u26 Z460 26) 42),Z1182,(R u60 (R u42 Z2239 42) 60),Z3445⟩,⟨(R Z674 u142 142),Z1428,(R u57 Z2493 57),Z3906⟩,⟨Z801,(R Z1762 u106 106),Z2689,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4045,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u26 Z875 26),(R Z1844 u164 164),Z2768⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4148,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1019,(R u57 (R u42 Z2074 42) 57),(R u57 Z3013 57)⟩,⟨Z523,Z1210,(R u42 Z2340 42),Z3612⟩,⟨(R Z728 u143 143),(R Z1577 u29 29),Z2594,Z3948⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4079,(R u65 Z69 65),(R u65 Z69 65)⟩,Z909,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z2808⟩,⟨(R u71 Z366 71),Z1114,(R Z2191 u171 171),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,⟨(R (R Z572 u28 28) u140 140),Z1231,Z2388,Z3689⟩,⟨Z764,Z1641,Z2648,Z3968⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z4100 u126 126),(R Z164 u3 3),(R Z164 u3 3)⟩,Z944,Z1957,Z2863⟩,⟨(R u42 Z444 42),(R u7 Z1148 7),(R u60 (R u42 Z2226 42) 60),Z3382⟩,⟨Z597,(R (R Z1363 u28 28) u155 155),(R (R Z2461 u64 64) u176 176),Z3820⟩,⟨Z785,Z1712,(R u60 Z2664 60),Z3988⟩⟩,⟨⟨⟨Z287,Z4121,Z287,Z287⟩,Z973,Z2031,Z2910⟩,⟨(R (R Z490 u90 90) u106 106),Z1189,(R u60 Z2243 60),Z3475⟩,⟨Z683,(R (R Z1444 u90 90) u124 124),(R u57 Z2506 57),Z3919⟩,⟨Z806,(R Z1787 u3 3),(R Z2699 u124 124),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4065,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u26 Z879 26),Z1861,Z2772⟩,⟨⟨(R u7 Z338 7),Z4153,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1049 u5 5) u29 29),(R u42 Z2126 42),(R (R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64) u190 190)⟩,⟨Z531,Z1217,Z2344,Z3641⟩,⟨(R u71 Z740 71),(R u93 Z1582 93),(R Z2615 u179 179),Z3953⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4084,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z916 u90 90),(R u37 Z1908 37),Z2817⟩,⟨Z386,(R Z1124 u94 94),(R Z2196 u171 171),Z3320⟩,⟨Z578,(R u57 (R u26 Z1245 26) 57),Z2404,Z3743⟩,⟨Z770,(R Z1653 u94 94),(R u60 Z2652 60),Z3973⟩⟩,⟨⟨⟨Z182,Z4106,Z182,Z182⟩,Z950,(R u37 (R u7 Z1973 7) 37),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u26 Z452 26),(R u71 Z1165 71),(R u60 Z2231 60),Z3388⟩,⟨Z626,Z1384,Z2480,Z3824⟩,⟨Z791,(R u42 Z1729 42),Z2674,Z3993⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4125,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z992 u28 28) u148 148),Z2048,(R u57 Z2922 57)⟩,⟨Z494,Z1195,Z2267,Z3500⟩,⟨(R Z702 u94 94),(R u125 (R u93 Z1489 93) 125),Z2560,Z3928⟩,⟨(R u1 Z823 1),Z1813,(R u37 Z2712 37),Z4013⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477828 ok2477828)
